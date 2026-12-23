/-
A height over a surface whose graphs over a part of the boundary are parallel to the boundary.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Manifold3.BoundaryParallel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Graphs over a part of the boundary are boundary-parallel

On a compact manifold `S` with boundary there is a smooth function that vanishes exactly on the
boundary and grows inwards, and has this property: if `S` is embedded in the boundary of `M` and is
pushed into `M` along the lines of a collar, by a distance proportional to the function, the result
is parallel to the boundary.  The region between them is swept by pushes of `S` into itself.

## Main results

* `Manifold3.isBoundaryParallelRel_range`: a map of the product `S × [0, 1]` as the region.
* `Manifold3.exists_boundaryHeight`: the function, and the pushes.
* `Manifold3.isBoundaryParallel_range_graph`: the surface over the boundary is parallel to it.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A continuous injective map of `S × [0, 1]` that ends in `B` shows that its start is parallel
into `B`. -/
theorem isBoundaryParallelRel_range {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] [T2Space M] {B : Set M} {H : S × unitInterval → M} (hH : Continuous H)
    (hi : Injective H) (h1 : ∀ x, H (x, 1) ∈ B) (hs : ∀ x, H (x, 0) ∈ B → ∀ t, H (x, t) ∈ B) :
    IsBoundaryParallelRel B (range fun x => H (x, 0)) := by
  have h0 : IsClosedEmbedding fun x => H (x, 0) :=
    (hH.comp (Continuous.prodMk_left 0)).isClosedEmbedding fun x y h => congrArg Prod.fst (hi h)
  let e := h0.isEmbedding.toHomeomorph
  have he : ∀ s, H (e.symm s, 0) = s := fun s => congrArg Subtype.val (e.apply_symm_apply s)
  exact ⟨fun p => H (e.symm p.1, p.2), (hH.isClosedEmbedding hi).isEmbedding.comp
    (e.symm.isEmbedding.prodMap .id), he, fun s => h1 _, fun s hsB t => hs _ (he s ▸ hsB) t⟩

open Manifold in
/-- A compact manifold `S` with boundary has a smooth function `w ≥ 0` that vanishes exactly on the
boundary and grows inwards, and injective maps `φ t` of `S` into itself, for `0 ≤ t ≤ 1`, that push
along `w`: if a point comes late to a place where another one has been before, it started lower. -/
theorem exists_boundaryHeight (m : ℕ) (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) S] [IsManifold (𝓡∂ (m + 1)) ∞ S] :
    ∃ (w : S → ℝ) (φ : unitInterval × S → S), ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, w x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧
      (∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → ∃ v, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ) w x v ≠ 0) ∧
      Continuous φ ∧ (∀ x, φ (0, x) = x) ∧ (∀ t x y, φ (t, x) = φ (t, y) → x = y) ∧
      ∀ s t x y, s < t → φ (t, x) = φ (s, y) → w x ≤ w y ∧ 0 < w y := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary S) :=
    BoundaryChart.boundaryChartedSpace (m + 1) S
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary S) :=
    BoundaryChart.isManifold_boundary (m + 1) S
  have : CompactSpace ((𝓡∂ (m + 1)).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := S) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hco, hc0, hint⟩ := exists_collar_boundary_halfSpace (m := m) (M := S)
  have hci := hco.injective
  -- the profile of the function
  let θ : ℝ → ℝ := fun p => Real.exp 1 * expNegInvGlue (1 - p)
  have hθs : ContDiff ℝ ∞ θ := contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))
  have hθ1 : ∀ p, 1 ≤ p → θ p = 0 := fun p hp => by
    simp [θ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hp)]
  have hθ0 : θ 0 = 1 := by
    simp [θ, expNegInvGlue, ← Real.exp_add]
  have hθm : Antitone θ := fun p q h =>
    mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (Real.exp_pos 1).le
  have hθlt : ∀ p, 0 < p → θ p < 1 := fun p hp => by
    rcases le_or_gt 1 p with h | h
    · simp [hθ1 p h]
    · have h1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ (by linarith)).2 (by linarith)
      simpa [θ, expNegInvGlue, not_le.2 h, ← Real.exp_add] using h1
  have hθd : HasDerivAt θ (-1) 0 := by
    have h := ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - 0)).comp_const_sub 1
      0).const_mul (Real.exp 1)
    have h1 : Real.exp 1 * expNegInvGlue 1 = 1 := by simpa [θ] using hθ0
    simpa [h1] using h
  -- the profile of the pushes
  let σ : unitInterval → ℝ → ℝ := fun t p => p + t * max 0 (1 - p) / 2
  have hσc : Continuous (uncurry σ) := by
    simp only [σ, uncurry_def]
    fun_prop
  have hσ1 : ∀ t p, 1 ≤ p → σ t p = p := fun t p hp => by
    simp [σ, max_eq_left (sub_nonpos.2 hp)]
  have hσ0 : ∀ t p, 0 ≤ p → 0 ≤ σ t p := fun t p hp =>
    add_nonneg hp (div_nonneg (mul_nonneg t.2.1 (le_max_left _ _)) zero_le_two)
  have hσm : ∀ t, StrictMono (σ t) := fun t p q h => by
    have h1 := t.2.1
    have h2 := t.2.2
    have h3 : max 0 (1 - p) ≤ max 0 (1 - q) + (q - p) := by
      refine max_le (add_nonneg (le_max_left _ _) (sub_nonneg.2 h.le)) ?_
      linarith [le_max_right 0 (1 - q)]
    show p + t * max 0 (1 - p) / 2 < q + t * max 0 (1 - q) / 2
    nlinarith
  have hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ fun x => 1 - collarFun c θ x :=
    contMDiff_const.sub (contMDiff_collarFun hc hci hθs hθ1)
  refine ⟨_, fun q => collarTwist c (σ q.1) q.2, hw, fun x => ?_, fun x => ?_,
    fun x hx => ?_, continuous_collarTwist_family hco hσc hσ1, fun x => ?_, fun t x y h => ?_,
    fun s t x y hst h => ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [collarFun_apply hci, sub_nonneg, ← hθ0]
      exact hθm (halfLineCoord_nonneg _)
    · simp [collarFun_of_notMem_range hx]
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hx : x ∈ range c
      · obtain ⟨q, rfl⟩ := hx
        rw [collarFun_apply hci, sub_eq_zero] at h
        have h0 : halfLineCoord q.1 = 0 := by
          by_contra h0
          exact (hθlt _ ((halfLineCoord_nonneg _).lt_of_ne' h0)).ne h.symm
        have h1 : q.1 = halfLineMk 0 := halfLine_ext (by simp [h0])
        rw [show q = (halfLineMk 0, q.2) from Prod.ext h1 rfl, hc0]
        exact q.2.2
      · simp [collarFun_of_notMem_range hx] at h
    · obtain ⟨b, rfl⟩ : ∃ b, c (halfLineMk 0, b) = x := ⟨⟨x, h⟩, hc0 _⟩
      rw [collarFun_apply hci]
      simp [hθ0]
  · obtain ⟨b, rfl⟩ : ∃ b, c (halfLineMk 0, b) = x := ⟨⟨x, hx⟩, hc0 _⟩
    have hγ : ContMDiff (𝓡∂ 1) (𝓡∂ (m + 1)) ∞ fun t => c (t, b) :=
      hc.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have h1 := (hw.mdifferentiableAt (x := c (halfLineMk 0, b)) (by simp)).hasMFDerivAt.comp
      (halfLineMk 0) (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasDerivAt (fun p => 1 - θ p) 1 (halfLineCoord (halfLineMk 0)) := by
      simpa using hθd.const_sub 1
    have h3 := h2.hasFDerivAt.hasMFDerivAt.comp _ (hasMFDerivAt_halfLineCoord (halfLineMk 0))
    have h4 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq (.of_forall fun q => by
      simp [collarFun_apply hci])) h3
    have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 0 1)) h4
    refine ⟨mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => c (t, b)) (halfLineMk 0)
      (EuclideanSpace.single 0 1), ?_⟩
    have h6 : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (EuclideanSpace.single 0 1) = 1 := by simp
    exact fun h0 => one_ne_zero (α := ℝ) ((h5.trans h6).symm.trans h0)
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      exact collarTwist_apply_of_eq hci (by simp [σ])
    · exact collarTwist_of_notMem_range hx _
  · exact injective_collarTwist hci (hσ0 t) (hσm t).injective.injOn h
  · dsimp only at h ⊢
    by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [collarTwist_apply hci, collarTwist_apply hci] at h
      have h1 : halfLineMap (σ t) p.1 = halfLineMap (σ s) q.1 := congrArg Prod.fst (hci h)
      have h2 := congrArg halfLineCoord h1
      have hp := halfLineCoord_nonneg p.1
      have hq := halfLineCoord_nonneg q.1
      rw [halfLineCoord_map (hσ0 _ _ hp), halfLineCoord_map (hσ0 _ _ hq)] at h2
      rw [collarFun_apply hci, collarFun_apply hci]
      have hst' : (s : ℝ) < t := hst
      have h3 : halfLineCoord p.1 ≤ halfLineCoord q.1 := by
        by_contra! h3
        have h4 := hσm s h3
        have h5 : σ s (halfLineCoord p.1) ≤ σ t (halfLineCoord p.1) := by
          have := le_max_left 0 (1 - halfLineCoord p.1)
          show halfLineCoord p.1 + s * max 0 (1 - halfLineCoord p.1) / 2 ≤
            halfLineCoord p.1 + t * max 0 (1 - halfLineCoord p.1) / 2
          gcongr
        linarith
      refine ⟨sub_le_sub_left (hθm h3) 1, sub_pos.2 (hθlt _ (hq.lt_of_ne' fun h0 => ?_))⟩
      rw [h0] at h2 h3
      rw [le_antisymm h3 hp] at h2
      simp [σ] at h2
      linarith
    · obtain ⟨p, rfl⟩ := hx
      rw [collarTwist_of_notMem_range hy, collarTwist_apply hci] at h
      exact (hy ⟨_, h⟩).elim
    · obtain ⟨q, rfl⟩ := hy
      rw [collarTwist_of_notMem_range hx, collarTwist_apply hci] at h
      exact (hx ⟨_, h.symm⟩).elim
    · simp [collarFun_of_notMem_range hx, collarFun_of_notMem_range hy]

open Manifold in
/-- With a function `w` and pushes `φ` as in `exists_boundaryHeight`: a surface that stands over a part of
the boundary, at a height proportional to `w`, is parallel to the boundary. -/
theorem isBoundaryParallel_range_graph {S M B : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace B] {w : S → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) {φ : unitInterval × S → S} (hφ : Continuous φ) (hφ0 : ∀ x, φ (0, x) = x)
    (hφi : ∀ t x y, φ (t, x) = φ (t, y) → x = y)
    (hφw : ∀ s t x y, s < t → φ (t, x) = φ (s, y) → w x ≤ w y ∧ 0 < w y)
    {c : EuclideanHalfSpace 1 × B → M} (hc : Continuous c) (hci : Injective c)
    (hcb : ∀ p, c p ∈ TopManifold.boundary 3 M ↔ halfLineCoord p.1 = 0) {f : S → B}
    (hf : Continuous f) (hfi : Injective f) {ε : ℝ} (hε : 0 < ε) :
    IsBoundaryParallel (range fun x => c (halfLineMk (ε * w x), f x)) := by
  let h : S × unitInterval → ℝ := fun p => ε * ((1 - p.2) * w p.1)
  have hh : ∀ p, 0 ≤ h p := fun p =>
    mul_nonneg hε.le (mul_nonneg (sub_nonneg.2 p.2.2.2) (hw0 _))
  have key := isBoundaryParallelRel_range (B := TopManifold.boundary 3 M)
    (H := fun p => c (halfLineMk (h p), f (φ (p.2, p.1)))) ?_ ?_ ?_ ?_
  · simpa [IsBoundaryParallel, h, hφ0] using key
  · exact hc.comp ((continuous_halfLineMk.comp (by fun_prop)).prodMk (by fun_prop))
  · -- the later one of two points that meet would be lower
    have hlt : ∀ {s t : unitInterval} {x y}, s < t → φ (t, x) = φ (s, y) → h (x, t) ≠ h (y, s) := by
      intro s t x y hst he
      obtain ⟨h1, h2⟩ := hφw s t x y hst he
      have h3 : (s : ℝ) < t := hst
      have h4 := t.2.2
      refine (mul_lt_mul_of_pos_left ?_ hε).ne
      show (1 - t) * w x < (1 - s) * w y
      nlinarith
    rintro ⟨x, t⟩ ⟨y, s⟩ he
    have h1 := hci he
    have h2 : h (x, t) = h (y, s) := by
      simpa [hh] using congrArg (fun q => halfLineCoord q.1) h1
    have h3 : φ (t, x) = φ (s, y) := hfi (congrArg Prod.snd h1)
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact (hlt hst h3 h2).elim
    · rw [hφi _ _ _ h3]
    · exact (hlt hst h3.symm h2.symm).elim
  · intro x
    simp [hcb, h]
  · intro x hx t
    rw [hcb, halfLineCoord_mk_of_nonneg (hh _)] at hx ⊢
    have h0 : w x = 0 := by simpa [h, hε.ne'] using hx
    simp [h, h0]

end Manifold3
