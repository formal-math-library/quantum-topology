/-
Isotopies supported in embedded balls, and locally finite families of supported isotopies.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.Topology.AlexanderStar
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph

/-!
# Supported isotopies

A homeomorphism that rests outside an embedded closed ball is the end of an isotopy that rests
there too, by the Alexander trick; in a normed space its stages are the conjugates by the
homotheties.  Isotopies supported in the members of a locally finite family of disjoint closed sets
make one isotopy.

## Main results

* `Manifold3.SmoothUniqueness.exists_supportedIsotopy_of_ball`
* `Manifold3.SmoothUniqueness.exists_supportedIsotopy_smul`
* `Manifold3.SmoothUniqueness.exists_supportedIsotopy_iUnion`
-/

open Set Function Filter Topology Metric
open scoped unitInterval

namespace Manifold3.SmoothUniqueness

open DecompositionSpace

variable {M : Type*} [TopologicalSpace M]

/-- An isotopy supported in a set is supported in every larger set. -/
def supportedIsotopyMono {O P : Set M} (Φ : SupportedIsotopy M O) (h : O ⊆ P) :
    SupportedIsotopy M P where
  track := Φ.track
  fst_track := Φ.fst_track
  track_zero := Φ.track_zero
  track_of_notMem τ x hx := Φ.track_of_notMem τ x fun hO => hx (h hO)

/-- A homeomorphism that rests outside the image of the closed unit ball under an open embedding
is the end of an isotopy from the identity that rests there too. -/
theorem exists_supportedIsotopy_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [T2Space M] {ι : E → M} (hι : IsOpenEmbedding ι) (T : M ≃ₜ M) (τ : E ≃ₜ E)
    (hτ : ∀ y, 1 ≤ ‖y‖ → τ y = y) (hTι : ∀ y, T (ι y) = ι (τ y))
    (hT : ∀ p ∉ ι '' closedBall 0 1, T p = p) :
    ∃ Ψ : SupportedIsotopy M (ι '' closedBall 0 1), ∀ x, Ψ.slice 1 x = T x := by
  have hball : ∀ ρ : E ≃ₜ E, (∀ y, 1 ≤ ‖y‖ → ρ y = y) → ∀ y ∈ closedBall (0 : E) 1,
      ρ y ∈ closedBall (0 : E) 1 := fun ρ hρ y hy => by
    by_contra h
    have h1 : 1 ≤ ‖ρ y‖ := (not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h')).le
    exact h ((ρ.injective (hρ _ h1)).symm ▸ hy)
  have hτ' : ∀ y, 1 ≤ ‖y‖ → τ.symm y = y := fun y hy => (τ.symm_apply_eq).2 (hτ y hy).symm
  let h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
    { toFun := fun y => ⟨τ y, hball τ hτ y y.2⟩
      invFun := fun y => ⟨τ.symm y, hball τ.symm hτ' y y.2⟩
      left_inv := fun y => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F, hF0, hF1, hF, hFs⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one h
    fun y hy => Subtype.ext (hτ y hy.ge)
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let A : I × closedBall (0 : E) 1 ≃ I × closedBall (0 : E) 1 :=
    Equiv.ofBijective (fun q => (q.1, F q)) ⟨fun p q hpq => by
      obtain ⟨s, x⟩ := p
      obtain ⟨t, y⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hpq
      rw [(hF s).injective h2], fun q => by
      obtain ⟨y, hy⟩ := (hF q.1).surjective q.2
      exact ⟨(q.1, y), Prod.ext rfl hy⟩⟩
  have hA : Continuous A := continuous_fst.prodMk F.continuous
  let Φ : SupportedIsotopy (closedBall (0 : E) 1) {y | ‖(y : E)‖ < 1} :=
    { track := hA.homeoOfEquivCompactToT2
      fst_track := fun _ => rfl
      track_zero := fun y => Prod.ext rfl (hF0 y)
      track_of_notMem := fun t y hy => Prod.ext rfl
        (hFs t y ((mem_closedBall_zero_iff.1 y.2).antisymm (not_lt.1 hy))) }
  have himage : (fun y : closedBall (0 : E) 1 => ι y) '' {y | ‖(y : E)‖ < 1} = ι '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, mem_ball_zero_iff.2 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := SupportedIsotopy.exists_glue (ι := Unit)
    (W := closedBall (0 : E) 1) (e := fun _ y => ι y) (O := {y | ‖(y : E)‖ < 1})
    (fun _ => hι.continuous.comp continuous_subtype_val)
    (fun _ => hι.injective.comp Subtype.val_injective)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => himage ▸ hι.isOpenMap _ isOpen_ball) (fun _ => Φ) (P := ι '' closedBall 0 1)
    (fun _ => himage ▸ image_mono ball_subset_closedBall)
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : x ∈ ι '' closedBall 0 1
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [hTι]
    exact (hΨ () 1 ⟨y, hy⟩).trans (congrArg (fun z : closedBall (0 : E) 1 => ι z) (hF1 ⟨y, hy⟩))
  · rw [hT x hx, Ψ.slice_of_notMem 1 hx]

/-- The conjugates by homotheties of a homeomorphism at bounded distance from the identity extend
continuously by the identity at time zero. -/
private theorem exists_continuousMap_conj_homothety {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : V ≃ₜ V) {R : ℝ} (hR : ∀ z, ‖T z - z‖ ≤ R) :
    ∃ F : C(ℝ × V, V), (∀ z, F (0, z) = z) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ z, F (t, z) = t • T (t⁻¹ • z) := by
  have hg : Continuous fun p : ℝ × V => p.1 • (T (p.1⁻¹ • p.2) - p.1⁻¹ • p.2) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases eq_or_ne q.1 0 with h | h
    · have hc : Continuous fun p : ℝ × V => |p.1| * R := continuous_fst.abs.mul continuous_const
      have h0 : Tendsto (fun p : ℝ × V => |p.1| * R) (𝓝 q) (𝓝 0) := by
        simpa [h] using hc.tendsto q
      have hb : ∀ p : ℝ × V, ‖p.1 • (T (p.1⁻¹ • p.2) - p.1⁻¹ • p.2)‖ ≤ |p.1| * R := fun p => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)
      have hq : q.1 • (T (q.1⁻¹ • q.2) - q.1⁻¹ • q.2) = 0 := by simp [h]
      show Tendsto (fun p : ℝ × V => p.1 • (T (p.1⁻¹ • p.2) - p.1⁻¹ • p.2)) (𝓝 q)
        (𝓝 (q.1 • (T (q.1⁻¹ • q.2) - q.1⁻¹ • q.2)))
      rw [hq]
      exact squeeze_zero_norm hb h0
    · have hi : ContinuousAt (fun p : ℝ × V => p.1⁻¹ • p.2) q :=
        (continuousAt_fst.inv₀ h).smul continuousAt_snd
      have hTi : ContinuousAt (fun p : ℝ × V => T (p.1⁻¹ • p.2)) q :=
        T.continuous.continuousAt.comp hi
      exact continuousAt_fst.smul (hTi.sub hi)
  refine ⟨⟨fun p => p.2 + p.1 • (T (p.1⁻¹ • p.2) - p.1⁻¹ • p.2), continuous_snd.add hg⟩,
    fun z => ?_, fun t ht z => ?_⟩
  · show z + (0 : ℝ) • (T ((0 : ℝ)⁻¹ • z) - (0 : ℝ)⁻¹ • z) = z
    rw [zero_smul, add_zero]
  · show z + t • (T (t⁻¹ • z) - t⁻¹ • z) = t • T (t⁻¹ • z)
    rw [smul_sub, smul_inv_smul₀ ht, add_sub_cancel]

/-- A homeomorphism of a normed space that rests outside a bounded set star-convex about the origin
is the end of an isotopy that rests there too, through its conjugates by homotheties. -/
theorem exists_supportedIsotopy_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA : StarConvex ℝ (0 : V) A) (hAb : Bornology.IsBounded A) (T : V ≃ₜ V)
    (hT : ∀ z ∉ A, T z = z) :
    ∃ Φ : SupportedIsotopy V A, ∀ t : I, (t : ℝ) ≠ 0 → ∀ z,
      Φ.slice t z = (t : ℝ) • T ((t : ℝ)⁻¹ • z) := by
  obtain ⟨M, hM⟩ := T.exists_norm_sub_le_of_isBounded hAb hT
  obtain ⟨F, hF0, hF⟩ := exists_continuousMap_conj_homothety T hM
  obtain ⟨G, hG0, hG⟩ := exists_continuousMap_conj_homothety T.symm (R := M) fun z => by
    rw [norm_sub_rev]
    simpa using hM (T.symm z)
  let Φ : I × V ≃ₜ I × V :=
    { toFun := fun q => (q.1, F (q.1, q.2))
      invFun := fun q => (q.1, G (q.1, q.2))
      left_inv := fun q => Prod.ext rfl (by
        rcases eq_or_ne (q.1 : ℝ) 0 with h | h
        · simp [h, hF0, hG0]
        · simp [hF _ h, hG _ h, h])
      right_inv := fun q => Prod.ext rfl (by
        rcases eq_or_ne (q.1 : ℝ) 0 with h | h
        · simp [h, hF0, hG0]
        · simp [hF _ h, hG _ h, h])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨Φ, fun _ => rfl, fun z => Prod.ext rfl (hF0 z), fun t z hz => Prod.ext rfl ?_⟩,
    fun t ht z => hF _ ht z⟩
  show F (t, z) = z
  rcases eq_or_ne (t : ℝ) 0 with h | h
  · rw [h, hF0]
  · have hz' : (t : ℝ)⁻¹ • z ∉ A := fun h' => hz (by
      simpa [smul_smul, h] using hA.smul_mem h' t.2.1 t.2.2)
    rw [hF _ h, hT _ hz', smul_inv_smul₀ h]

/-- Isotopies supported in the members of a locally finite family of pairwise disjoint closed sets
are glued to one isotopy. -/
theorem exists_supportedIsotopy_iUnion {κ : Type*} {C : κ → Set M} (hC : ∀ i, IsClosed (C i))
    (hfin : LocallyFinite C) (hd : Pairwise (Disjoint on C)) (Φ : ∀ i, SupportedIsotopy M (C i)) :
    ∃ Ψ : SupportedIsotopy M (⋃ i, C i),
      ∀ t i x, (∀ j, j ≠ i → x ∉ C j) → Ψ.slice t x = (Φ i).slice t x := by
  obtain ⟨H, hH, hH'⟩ := Homeomorph.exists_eq_of_disjoint_supports (fun i => (Φ i).track)
    (C := fun i => (univ : Set I) ×ˢ C i) (fun i => isClosed_univ.prod (hC i)) (fun q => by
      obtain ⟨V, hV, hVf⟩ := hfin q.2
      refine ⟨univ ×ˢ V, prod_mem_nhds univ_mem hV, hVf.subset fun i ⟨p, hp, hp'⟩ => ?_⟩
      exact ⟨p.2, hp.2, hp'.2⟩)
    (fun i j hij => disjoint_left.2 fun q hq hq' => disjoint_left.1 (hd hij) hq.2 hq'.2)
    fun i q hq => (Φ i).track_of_notMem q.1 q.2 fun h => hq ⟨mem_univ _, h⟩
  have key : ∀ (t : I) (x : M), (∃ i, ∀ j, j ≠ i → x ∉ C j) ∨ ∀ i, x ∉ C i := fun _ x => by
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      exact .inl ⟨i, fun j hj hxj => disjoint_left.1 (hd hj) hxj hi⟩
    · exact .inr fun i hi => h ⟨i, hi⟩
  have hon : ∀ (t : I) i x, (∀ j, j ≠ i → x ∉ C j) → H (t, x) = (Φ i).track (t, x) :=
    fun t i x hx => hH i (t, x) fun j hj h => hx j hj h.2
  have hoff : ∀ (t : I) x, (∀ i, x ∉ C i) → H (t, x) = (t, x) :=
    fun t x hx => hH' (t, x) fun i h => hx i h.2
  refine ⟨⟨H, fun q => ?_, fun x => ?_,
    fun t x hx => hoff t x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)⟩,
    fun t i x hx => congrArg Prod.snd (hon t i x hx)⟩
  · obtain ⟨i, hi⟩ | h := key q.1 q.2
    · rw [← Prod.mk.eta (p := q), hon q.1 i q.2 hi, (Φ i).fst_track]
    · rw [← Prod.mk.eta (p := q), hoff q.1 q.2 h]
  · obtain ⟨i, hi⟩ | h := key 0 x
    · rw [hon 0 i x hi, (Φ i).track_zero]
    · exact hoff 0 x h

end Manifold3.SmoothUniqueness
