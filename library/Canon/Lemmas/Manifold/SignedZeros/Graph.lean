/-
The signed number of zeros of a function that is paired with a coordinate.
-/
import Canon.Lemmas.Manifold.SignedZeros.Product
import Canon.Lemmas.Manifold.SignedZeros.Restrict

/-!
# Zeros over a graph

## Main results

* `SignedZeros.IsOrientedAtlas.exists_hasZeroNumber`: a compact set of zeros has a number.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_graph`: the zeros of a function `z` of `x` on the graph
  `ψ₀ y = ψ x`.
-/

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X Y E E' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [T2Space X]
  {κ : X → OpenPartialHomeomorph X E} {κ' : Y → OpenPartialHomeomorph Y E'}
  {V : Set X} {V' : Set Y} {z : X → E} {ψ : X → E'} {ψ₀ : Y → E'} {n : ℤ} {s : SignType}

/-- The determinant of a triangular map. -/
theorem det_triangular (A : E →L[ℝ] E) (C : E →L[ℝ] E') (D : E' →L[ℝ] E') :
    ((A ∘L .fst ℝ E E').prod (D ∘L .snd ℝ E E' - C ∘L .fst ℝ E E')).det = A.det * D.det := by
  let b := Module.finBasis ℝ E
  let b' := Module.finBasis ℝ E'
  have h : LinearMap.toMatrix (b.prod b') (b.prod b')
      ((A ∘L .fst ℝ E E').prod (D ∘L .snd ℝ E E' - C ∘L .fst ℝ E E')).toLinearMap =
        Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (-LinearMap.toMatrix b b' C)
          (LinearMap.toMatrix b' b' D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (b.prod b'), h,
    Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- A compact set of zeros has a number. -/
theorem IsOrientedAtlas.exists_hasZeroNumber (hκ : IsOrientedAtlas κ) (hV : IsOpen V)
    (hz : ContinuousOn z V) (hc : IsCompact (V ∩ z ⁻¹' {0})) : ∃ n, HasZeroNumber κ V z n := by
  obtain ⟨n, hn⟩ := hκ.exists_eventually_hasZeroNumber (Ω := univ ×ˢ V) (F := fun _ => z)
    (isOpen_univ.prod hV) (hz.comp continuousOn_snd fun _ hq => hq.2) (by
      convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hc using 1
      ext q
      exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨trivial, h.2.1⟩, h.1, h.2.2⟩⟩)
    (left_mem_Icc.2 zero_le_one)
  exact ⟨n, by simpa using hn.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)⟩

/-- **The zeros over a graph**: the function `z` of `x`, together with the equation `ψ₀ y = ψ x`
that determines `y`, has as many zeros as `z`, up to the sign of `ψ₀`. -/
theorem IsOrientedAtlas.hasZeroNumber_graph [T2Space Y] [Nonempty Y] (hκ : IsOrientedAtlas κ)
    (hκ' : IsOrientedAtlas κ') (hV : IsOpen V) (hV' : IsOpen V') (hz : ContinuousOn z V)
    (hψ : ∀ x ∈ V, SmoothAt κ ψ x) (hψ₀ : ∀ y ∈ V', SmoothAt κ' ψ₀ y)
    (hs : ∀ y ∈ V', jacobianSign κ' ψ₀ y = s) (hs0 : s ≠ 0) (hi : InjOn ψ₀ V')
    (h0 : ∀ x ∈ V, z x = 0 → ψ x ∈ ψ₀ '' V') (h : HasZeroNumber κ V z n) :
    HasZeroNumber (fun r : X × Y => (κ r.1).prod (κ' r.2)) (V ×ˢ V')
      (fun r => (z r.1, ψ₀ r.2 - ψ r.1)) (s * n) := by
  have hκκ' := hκ.prod hκ'
  have hs1 : ∀ y ∈ V', jacobianSign κ' ψ₀ y ≠ 0 := fun y hy => by
    rw [hs y hy]
    exact (by decide : ∀ s : SignType, s ≠ 0 → (s : ℤ) ≠ 0) s hs0
  -- the solution of the equation
  let w : X → Y := fun x => invFunOn ψ₀ V' (ψ x)
  have hw : ∀ x, ψ x ∈ ψ₀ '' V' → w x ∈ V' ∧ ψ₀ (w x) = ψ x := fun x hx =>
    ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hw' : ∀ x, ∀ y ∈ V', ψ₀ y = ψ x → w x = y := fun x y hy hxy =>
    hi (hw x ⟨y, hy, hxy⟩).1 hy ((hw x ⟨y, hy, hxy⟩).2.trans hxy.symm)
  have hwn : ∀ x ∈ V, ψ x ∈ ψ₀ '' V' → ∀ N ∈ 𝓝 (w x), ∀ᶠ x' in 𝓝 x, ψ x' ∈ ψ₀ '' V' ∧ w x' ∈ N :=
    fun x hx hx' N hN => by
      have h1 := (hκ'.exists_injOn (hψ₀ _ (hw x hx').1) (hs1 _ (hw x hx').1)).2 (N ∩ V')
        (inter_mem hN (hV'.mem_nhds (hw x hx').1))
      rw [(hw x hx').2] at h1
      filter_upwards [(hκ.continuousAt (hψ x hx)).eventually h1] with x' hx1
      obtain ⟨y, hy, hyx⟩ := hx1
      exact ⟨⟨y, hy.2, hyx⟩, by rw [hw' x' y hy.2 hyx]; exact hy.1⟩
  have hwc : ∀ x ∈ V, ψ x ∈ ψ₀ '' V' → ContinuousAt w x := fun x hx hx' N hN =>
    (hwn x hx hx' N hN).mono fun _ h => h.2
  let H (z : X → E) (r : X × Y) : E × E' := (z r.1, ψ₀ r.2 - ψ r.1)
  have hH0 : ∀ (g : X → E) (r : X × Y), H g r = 0 ↔ g r.1 = 0 ∧ ψ₀ r.2 = ψ r.1 := fun g r => by
    simp [H, sub_eq_zero]
  have hψc : ContinuousOn ψ V := fun x hx => (hκ.continuousAt (hψ x hx)).continuousWithinAt
  have hψ₀c : ContinuousOn ψ₀ V' := fun x hx => (hκ'.continuousAt (hψ₀ x hx)).continuousWithinAt
  have hHc : ContinuousOn (H z) (V ×ˢ V') :=
    (hz.comp continuousOn_fst fun r hr => hr.1).prodMk
      ((hψ₀c.comp continuousOn_snd fun r hr => hr.2).sub
        (hψc.comp continuousOn_fst fun r hr => hr.1))
  have hc : IsCompact (V ×ˢ V' ∩ H z ⁻¹' {0}) := by
    convert (h.isCompact hz).image_of_continuousOn (f := fun x => (x, w x)) fun x hx =>
      (continuousAt_id.prodMk (hwc x hx.1 (h0 x hx.1 hx.2))).continuousWithinAt using 1
    ext r
    constructor
    · rintro ⟨hr, h1⟩
      obtain ⟨h2, h3⟩ := (hH0 z r).1 h1
      exact ⟨r.1, ⟨hr.1, h2⟩, Prod.ext rfl (hw' _ _ hr.2 h3)⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := hw x (h0 x hx.1 hx.2)
      exact ⟨⟨hx.1, h1.1⟩, (hH0 z _).2 ⟨hx.2, h1.2⟩⟩
  obtain ⟨N, hN⟩ := hκκ'.exists_hasZeroNumber (hV.prod hV') hHc hc
  suffices h1 : N = s * n by rwa [h1] at hN
  -- a smooth map near `z`
  obtain ⟨K, ε, hK, hKV, hKz, hε, hn⟩ := h
  obtain ⟨K', ε', hK', hKV', hKz', hε', hn'⟩ := hN
  let P : X → Prop := fun x => x ∈ K ∧ ψ x ∈ ψ₀ '' V' ∧ (x, w x) ∈ K'
  have hP : ∀ x ∈ V, z x = 0 → ∀ᶠ x' in 𝓝 x, P x' := fun x hx hx0 => by
    have h1 := h0 x hx hx0
    have h2 : ContinuousAt (fun x => (x, w x)) x := continuousAt_id.prodMk (hwc x hx h1)
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKz x hx hx0), hwn x hx h1 univ univ_mem,
      h2.eventually (mem_interior_iff_mem_nhds.1 (hKz' (x, w x) ⟨hx, (hw x h1).1⟩
        ((hH0 z _).2 ⟨hx0, (hw x h1).2⟩)))] with x' h3 h4 h5 using ⟨h3, h4.1, h5⟩
  have hK₃ : IsCompact (K ∪ Prod.fst '' K') := hK.union (hK'.image continuous_fst)
  have hK₃V : K ∪ Prod.fst '' K' ⊆ V := union_subset hKV (by
    rintro _ ⟨r, hr, rfl⟩
    exact (hKV' hr).1)
  have hzc : ∀ x ∈ K ∪ Prod.fst '' K', ContinuousAt z x := fun x hx =>
    hz.continuousAt (hV.mem_nhds (hK₃V hx))
  obtain ⟨m, hm, hmz⟩ := exists_pos_le_norm (hK₃.diff (isOpen_setOfPred_eventually_nhds (p := P)))
    (fun x hx => hzc x hx.1) fun x hx h1 => hx.2 (hP x (hK₃V hx.1) h1)
  obtain ⟨g, hg, hgr, hgz⟩ := hκ.exists_smooth_regular hK₃ hzc (lt_min (lt_min hε hε') hm)
  have hgP : ∀ x ∈ K ∪ Prod.fst '' K', g x = 0 → P x := fun x hx h1 => by
    by_contra h2
    have h3 := hgz x hx
    rw [h1, zero_sub, norm_neg] at h3
    exact absurd (hmz x ⟨hx, fun h => h2 h.self_of_nhds⟩)
      (not_le.2 (h3.trans_le (min_le_right _ _)))
  have hjac : ∀ x ∈ K ∪ Prod.fst '' K', ∀ y ∈ V', SmoothAt (fun r : X × Y => (κ r.1).prod (κ' r.2))
      (H g) (x, y) ∧ jacobianSign (fun r : X × Y => (κ r.1).prod (κ' r.2)) (H g) (x, y) =
        s * jacobianSign κ g x := fun x hx y hy => by
    let q : E × E' := (κ x x, κ' y y)
    have hg1 : ContDiffAt ℝ ∞ (g ∘ (κ x).symm) q.1 := hg x hx
    have hψ1 : ContDiffAt ℝ ∞ (ψ ∘ (κ x).symm) q.1 := hψ x (hK₃V hx)
    have hψ2 : ContDiffAt ℝ ∞ (ψ₀ ∘ (κ' y).symm) q.2 := hψ₀ y hy
    refine ⟨(hg1.comp q contDiffAt_fst).prodMk
      ((hψ2.comp q contDiffAt_snd).sub (hψ1.comp q contDiffAt_fst)), ?_⟩
    have h5 := (((hg1.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
      (((hψ2.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_snd).sub
        ((hψ1.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst))).fderiv
    have h6 := congrArg (fun L => (SignType.sign (ContinuousLinearMap.det L) : ℤ)) h5
    refine h6.trans ?_
    rw [det_triangular, sign_mul, SignType.coe_mul, mul_comm]
    exact congrArg (· * _) (hs y hy)
  have hKg := hn g (fun x hx => hg x (.inl hx)) (fun x hx => hgr x (.inl hx)) fun x hx =>
    (hgz x (.inl hx)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hKH := hn' (H g) (fun r hr => (hjac r.1 (.inr ⟨r, hr, rfl⟩) r.2 (hKV' hr).2).1)
    (fun r hr h1 => ?_) fun r hr => ?_
  · rw [← hKH, ← hKg, count, count, mul_finsum_mem]
    refine (finsum_mem_eq_of_bijOn (fun x => (x, w x)) ⟨fun x hx => ?_, fun x _ y _ h1 => ?_,
      fun r hr => ?_⟩ fun x hx => ?_).symm
    · obtain ⟨-, h1, h2⟩ := hgP x (.inl hx.1) hx.2
      exact ⟨h2, (hH0 g _).2 ⟨hx.2, (hw x h1).2⟩⟩
    · exact congrArg Prod.fst h1
    · obtain ⟨h1, h2⟩ := (hH0 g r).1 hr.2
      exact ⟨r.1, ⟨(hgP r.1 (.inr ⟨r, hr.1, rfl⟩) h1).1, h1⟩,
        Prod.ext rfl (hw' _ _ (hKV' hr.1).2 h2)⟩
    · exact ((hjac x (.inl hx.1) (w x) (hw x (hgP x (.inl hx.1) hx.2).2.1).1).2).symm
  · rw [(hjac r.1 (.inr ⟨r, hr, rfl⟩) r.2 (hKV' hr).2).2]
    obtain ⟨h2, h3⟩ := (hH0 g r).1 h1
    exact mul_ne_zero ((by decide : ∀ s : SignType, s ≠ 0 → (s : ℤ) ≠ 0) s hs0)
      (hgr _ (.inr ⟨r, hr, rfl⟩) h2)
  · have h1 : H g r - H z r = (g r.1 - z r.1, 0) := Prod.ext rfl (by simp [H])
    show ‖H g r - H z r‖ < ε'
    rw [h1, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact (hgz r.1 (.inr ⟨r, hr, rfl⟩)).trans_le ((min_le_left _ _).trans (min_le_right _ _))

end SignedZeros
