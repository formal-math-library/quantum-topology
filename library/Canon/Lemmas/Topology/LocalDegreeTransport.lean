/-
Local degree one and linear changes of coordinates, on normed spaces.
-/
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Local degree one under changes of coordinates

For a finite-dimensional real normed space, not necessarily an inner product space:

* `isOrientationPreservingAt_linear_comp_iff`, `isOrientationPreservingAt_comp_linear_iff`: a
  linear equivalence on either side;
* `IsOrientationPreservingAt.of_comp_left`, `IsOrientationPreservingAt.of_comp_right`: a factor
  of local degree one can be cancelled from a composite of local degree one;
* `LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg`,
  `LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg`,
  `LocalDegree.eventually_isOrientationPreservingAt'`: in dimension at least two, the dichotomy of
  `LocalDegree.isOrientationPreservingAt_or_comp`, and openness, for any norm.
-/

open Filter Topology Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local degree one read at a translated point. -/
theorem isOrientationPreservingAt_comp_add_iff {g : E → E} {v : E} :
    IsOrientationPreservingAt (fun y => g (v + y)) 0 ↔ IsOrientationPreservingAt g v := by
  constructor
  · intro h
    have h1 : IsOrientationPreservingAt (fun y : E => y + -v) v :=
      isOrientationPreservingAt_add_right _ _
    have h2 : IsOrientationPreservingAt (fun y => g (v + y)) ((fun y : E => y + -v) v) := by
      simpa using h
    exact (IsOrientationPreservingAt.comp (g := fun y : E => y + -v) h2 h1).congr
      (Eventually.of_forall fun y => by simp)
  · intro h
    have h1 : IsOrientationPreservingAt (fun y : E => v + y) 0 :=
      isOrientationPreservingAt_add_left v 0
    exact IsOrientationPreservingAt.comp (g := fun y : E => v + y) (x := 0)
      (by simpa using h) h1

/-- A linear equivalence of positive determinant after the map. -/
theorem isOrientationPreservingAt_linear_comp_iff (L : E ≃L[ℝ] E)
    (hL : 0 < LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E)) {g : E → E} {x : E} :
    IsOrientationPreservingAt (L ∘ g) x ↔ IsOrientationPreservingAt g x := by
  have hL' : 0 < ((L.symm : E ≃L[ℝ] E) : E →L[ℝ] E).det := by
    change 0 < LinearMap.det (L.symm.toLinearEquiv : E →ₗ[ℝ] E)
    have : LinearMap.det (L.symm.toLinearEquiv : E →ₗ[ℝ] E) *
        LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, show (L.symm.toLinearEquiv : E →ₗ[ℝ] E).comp
        (L.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id from LinearMap.ext fun v => by simp,
        LinearMap.det_id]
    nlinarith
  refine ⟨fun h => ?_,
    fun h => ((L : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hL _).comp h⟩
  exact ((((L.symm : E ≃L[ℝ] E) : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hL' _).comp h
    ).congr (Eventually.of_forall fun y => L.symm_apply_apply (g y))

/-- A linear equivalence before the map is one after it, read at the image point. -/
theorem isOrientationPreservingAt_comp_linear_iff (L : E ≃L[ℝ] E) {g : E → E} {x : E} :
    IsOrientationPreservingAt (g ∘ L) x ↔ IsOrientationPreservingAt (L ∘ g) (L x) := by
  have e : (L ∘ (g ∘ L) ∘ L.symm : E → E) = L ∘ g := funext fun y => by simp
  rw [← isOrientationPreservingAt_conj_iff L, e]

/-- An injective continuous map of an open set has a local inverse. -/
theorem LocalDegree.exists_local_inverse {g : E → E} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : E} (hx : x ∈ U) :
    ∃ k : E → E, k (g x) = x ∧ (∀ᶠ z in 𝓝 (g x), ContinuousAt k z) ∧
      (∀ᶠ z in 𝓝 (g x), g (k z) = z) ∧ ∀ᶠ y in 𝓝 x, k (g y) = y := by
  have hleft : ∀ y ∈ U, Function.invFunOn g U (g y) = y := fun y hy =>
    hi.leftInvOn_invFunOn hy
  have hmem : g '' U ∈ 𝓝 (g x) :=
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hc hi).mem_nhds (mem_image_of_mem g hx)
  refine ⟨Function.invFunOn g U, hleft x hx, ?_, ?_, ?_⟩
  · refine mem_of_superset hmem ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ofPred_eq, ContinuousAt, hleft y hy]
    intro N hN
    rw [Filter.mem_map]
    refine mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
      (hU.inter isOpen_interior) (hc.mono inter_subset_left) (hi.mono inter_subset_left)).mem_nhds
        (mem_image_of_mem g ⟨hy, mem_interior_iff_mem_nhds.2 hN⟩)) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, hleft w hw.1]
    exact interior_subset hw.2
  · exact mem_of_superset hmem fun z hz => Function.invFunOn_eq hz
  · exact mem_of_superset (hU.mem_nhds hx) hleft

/-- If an injective continuous map `g` and a composite `g ∘ f` have local degree one, so has
`f`. -/
theorem IsOrientationPreservingAt.of_comp_left {g f : E → E} {x : E}
    (h : IsOrientationPreservingAt (g ∘ f) x) (hg : IsOrientationPreservingAt g (f x))
    {U : Set E} (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U) (hx : f x ∈ U)
    (hf : ContinuousAt f x) : IsOrientationPreservingAt f x := by
  obtain ⟨k, hk, hkc, hgk, hkg⟩ := LocalDegree.exists_local_inverse hU hc hi hx
  have hk' : IsOrientationPreservingAt k ((g ∘ f) x) := hg.of_leftInverse hk hkc hgk
  exact (IsOrientationPreservingAt.comp (g := g ∘ f) (x := x) hk' h).congr (hf.eventually hkg)

/-- If an injective continuous map `f` and a composite `g ∘ f` have local degree one, so has
`g`. -/
theorem IsOrientationPreservingAt.of_comp_right {g f : E → E} {x : E}
    (h : IsOrientationPreservingAt (g ∘ f) x) (hf : IsOrientationPreservingAt f x)
    {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) (hx : x ∈ U) :
    IsOrientationPreservingAt g (f x) := by
  obtain ⟨k, hk, hkc, hfk, -⟩ := LocalDegree.exists_local_inverse hU hc hi hx
  have h' : IsOrientationPreservingAt (g ∘ f) (k (f x)) := by rwa [hk]
  exact (h'.comp (hf.of_leftInverse hk hkc hfk)).congr (hfk.mono fun z hz => congrArg g hz)

namespace LocalDegree

variable {g : E → E} {U : Set E}

/-- Openness of local degree one, for any norm. -/
theorem eventually_isOrientationPreservingAt' (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {x : E} (hx : x ∈ U) (hg : IsOrientationPreservingAt g x) :
    ∀ᶠ p in 𝓝 x, IsOrientationPreservingAt g p := by
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hmaps : MapsTo Λ.symm (Λ '' U) U := by rintro _ ⟨y, hy, rfl⟩; simpa using hy
  have h := eventually_isOrientationPreservingAt (g := Λ ∘ g ∘ Λ.symm)
    (Λ.toHomeomorph.isOpenMap U hU)
    (Λ.continuous.comp_continuousOn (hc.comp Λ.symm.continuous.continuousOn hmaps))
    (fun a ha b hb e => Λ.symm.injective (hi (hmaps ha) (hmaps hb) (Λ.injective e)))
    (mem_image_of_mem Λ hx) (hg.conj Λ)
  exact (Λ.continuous.continuousAt.eventually h).mono fun p hp =>
    (isOrientationPreservingAt_conj_iff Λ).1 hp

/-- In dimension at least two an injective continuous map of an open set, or its composite with a
linear equivalence of negative determinant, has local degree one at each point. -/
theorem isOrientationPreservingAt_or_comp_of_det_neg (hE : 2 ≤ finrank ℝ E) (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : E} (hx : x ∈ U) (L : E ≃L[ℝ] E)
    (hL : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0) :
    IsOrientationPreservingAt g x ∨ IsOrientationPreservingAt (L ∘ g) x := by
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp only [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (finrank ℝ E)))
  let R := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  have hmaps : MapsTo Λ.symm (Λ '' U) U := by rintro _ ⟨y, hy, rfl⟩; simpa using hy
  rcases isOrientationPreservingAt_or_comp (g := Λ ∘ g ∘ Λ.symm) (by simpa using hE)
      (Λ.toHomeomorph.isOpenMap U hU)
      (Λ.continuous.comp_continuousOn (hc.comp Λ.symm.continuous.continuousOn hmaps))
      (fun a ha b hb e => Λ.symm.injective (hi (hmaps ha) (hmaps hb) (Λ.injective e)))
      (mem_image_of_mem Λ hx) R hR with h | h
  · exact Or.inl ((isOrientationPreservingAt_conj_iff Λ).1 h)
  · -- the reflection carried back, and then `L` after it
    let S : E ≃L[ℝ] E := (Λ.trans R.toContinuousLinearEquiv).trans Λ.symm
    have hdet : 0 < LinearMap.det ((S.symm.trans L).toLinearEquiv : E →ₗ[ℝ] E) := by
      have hS : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
        rw [← hR, ← LinearMap.det_conj (R.toLinearEquiv : _ →ₗ[ℝ] _) Λ.toLinearEquiv.symm]
        rfl
      have hmul : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) =
          LinearMap.det ((S.symm.trans L).toLinearEquiv : E →ₗ[ℝ] E) *
            LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) := by
        rw [← LinearMap.det_comp]
        exact congrArg _ (LinearMap.ext fun w => by simp)
      rw [hS] at hmul
      linarith
    refine Or.inr ?_
    have h2 := h.conj Λ.symm
    rw [Λ.symm_apply_apply] at h2
    have h3 : IsOrientationPreservingAt (S ∘ g) x :=
      h2.congr (Eventually.of_forall fun y => by simp [S, R])
    exact ((isOrientationPreservingAt_linear_comp_iff _ hdet).2 h3).congr
      (Eventually.of_forall fun y => by simp)

/-- An injective continuous map of an open set and its composite with a linear equivalence of
negative determinant do not both have local degree one at a point. -/
theorem not_isOrientationPreservingAt_comp_of_det_neg (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {x : E} (hx : x ∈ U) (L : E ≃L[ℝ] E)
    (hL : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0)
    (h : IsOrientationPreservingAt g x) : ¬ IsOrientationPreservingAt (L ∘ g) x := fun h' =>
  not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg
    (L : E →L[ℝ] E).hasFDerivAt hL (h'.of_comp_right h hU hc hi hx)

end LocalDegree
