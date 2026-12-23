/-
Orientation preservation: reversed orientations, descent along local diffeomorphisms, and the
determinant criterion for manifolds modelled on the same vector space.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Orientation preservation: signs and descent

Further calculus of `Manifold.Orientation.PreservesAt`:

* `Manifold.Orientation.PreservesAt.neg_neg`, `Manifold.Orientation.PreservesAt.of_neg_left`,
  `Manifold.Orientation.PreservesAt.of_neg_right`: reversing both orientations changes nothing,
  and reversing the source orientation amounts to reversing the target orientation;
* `Manifold.Orientation.PreservesAt.of_semiconj`: descent of orientation preservation along a
  commutative square whose vertical maps preserve orientation (for instance covering maps);
* `Manifold.Orientation.preservesAt_of_det_mfderiv_pos`,
  `Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg`: if two manifolds are modelled on the
  same vector space and their orientations at `x` and at `f x` read the same in that space, then
  `f` preserves or reverses orientation at `x` according to the sign of the determinant of its
  differential;
* `Manifold.Orientation.eq_of_preserves_of_surjective`: an orientation is determined by a
  surjective orientation-preserving map onto its manifold.
-/

open Set Filter Topology Module
open scoped Manifold

noncomputable section

namespace Manifold

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Transport of the opposite orientation along a linear equivalence, with reindexing. -/
theorem Orientation.PreservesAt.reindex_map_neg {n m : ℕ} (A : V ≃ₗ[ℝ] W) (h : n = m)
    (o : _root_.Orientation ℝ V (Fin n)) :
    _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A (-o)) =
      -_root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) := by
  rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg]

/-- A linear equivalence carries `-o` to `o'` exactly when it carries `o` to `-o'`. -/
theorem Orientation.PreservesAt.reindex_map_neg_eq_iff {n m : ℕ} (A : V ≃ₗ[ℝ] W) (h : n = m)
    (o : _root_.Orientation ℝ V (Fin n)) (o' : _root_.Orientation ℝ W (Fin m)) :
    _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A (-o)) = o' ↔
      _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) = -o' := by
  rw [Orientation.PreservesAt.reindex_map_neg]
  generalize _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) = X
  constructor
  · rintro rfl
    exact (_root_.neg_neg X).symm
  · rintro rfl
    exact _root_.neg_neg o'

/-- A linear equivalence carries `-o` to `-o'` exactly when it carries `o` to `o'`. -/
theorem Orientation.PreservesAt.reindex_map_neg_eq_neg_iff {n m : ℕ} (A : V ≃ₗ[ℝ] W) (h : n = m)
    (o : _root_.Orientation ℝ V (Fin n)) (o' : _root_.Orientation ℝ W (Fin m)) :
    _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A (-o)) = -o' ↔
      _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) = o' := by
  rw [Orientation.PreservesAt.reindex_map_neg]
  generalize _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) = X
  constructor
  · intro h1
    exact ((_root_.neg_neg X).symm.trans (congrArg Neg.neg h1)).trans (_root_.neg_neg o')
  · rintro rfl
    rfl

/-- A linear automorphism fixes an orientation exactly when its determinant is positive. -/
theorem Orientation.PreservesAt.reindex_map_eq_self_iff [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V)
    (h : finrank ℝ V = finrank ℝ V) (ω : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    _root_.Orientation.reindex ℝ V (finCongr h)
        (_root_.Orientation.map (Fin (finrank ℝ V)) A ω) = ω ↔
      0 < LinearMap.det (A : V →ₗ[ℝ] V) := by
  simp only [finCongr_refl, _root_.Orientation.reindex_refl]
  exact _root_.Orientation.map_eq_iff_det_pos ω A (Fintype.card_fin _)

/-- A linear automorphism reverses an orientation exactly when its determinant is negative. -/
theorem Orientation.PreservesAt.reindex_map_eq_neg_iff [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V)
    (h : finrank ℝ V = finrank ℝ V) (ω : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    _root_.Orientation.reindex ℝ V (finCongr h)
        (_root_.Orientation.map (Fin (finrank ℝ V)) A ω) = -ω ↔
      LinearMap.det (A : V →ₗ[ℝ] V) < 0 := by
  simp only [finCongr_refl, _root_.Orientation.reindex_refl]
  exact _root_.Orientation.map_eq_neg_iff_det_neg ω A (Fintype.card_fin _)

end LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Reversing both orientations does not change whether a map preserves orientation at a
point. -/
theorem Orientation.PreservesAt.neg_neg {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt o' f x) : (-o).PreservesAt (-o') f x := by
  obtain ⟨A, hA, hAo⟩ := h
  exact ⟨A, hA, (Orientation.PreservesAt.reindex_map_neg_eq_neg_iff A A.finrank_eq (o.toFun x)
    (o'.toFun (f x))).2 hAo⟩

/-- A map that preserves orientation at a point after the source orientation is reversed
reverses orientation there. -/
theorem Orientation.PreservesAt.of_neg_left {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : (-o).PreservesAt o' f x) : o.PreservesAt (-o') f x := by
  obtain ⟨A, hA, hAo⟩ := h
  exact ⟨A, hA, (Orientation.PreservesAt.reindex_map_neg_eq_iff A A.finrank_eq (o.toFun x)
    (o'.toFun (f x))).1 hAo⟩

/-- A map that reverses orientation at a point preserves it after the source orientation is
reversed. -/
theorem Orientation.PreservesAt.of_neg_right {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt (-o') f x) : (-o).PreservesAt o' f x := by
  obtain ⟨A, hA, hAo⟩ := h
  exact ⟨A, hA, (Orientation.PreservesAt.reindex_map_neg_eq_iff A A.finrank_eq (o.toFun x)
    (o'.toFun (f x))).2 hAo⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  {E₁' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
  {H₁' : Type*} [TopologicalSpace H₁'] {I₁' : ModelWithCorners ℝ E₁' H₁'}
  {M₁' : Type*} [TopologicalSpace M₁'] [ChartedSpace H₁' M₁'] [IsManifold I₁' 1 M₁']

/-- Descent along a commutative square.  Let `π : M₁ → M` and `π' : M₁' → M'` preserve
orientation at `p` and at `G p`, and let `F ∘ π = π' ∘ G`.  If `G` preserves orientation at `p`,
then `F` preserves orientation at `π p`.  All four maps are differentiable at the relevant
points. -/
theorem Orientation.PreservesAt.of_semiconj {o₁ : Orientation I₁ M₁} {o₁' : Orientation I₁' M₁'}
    {o : Orientation I M} {o' : Orientation I' M'} {π : M₁ → M} {π' : M₁' → M'} {F : M → M'}
    {G : M₁ → M₁'} {p : M₁} (hG : o₁.PreservesAt o₁' G p) (hπ : o₁.PreservesAt o π p)
    (hπ' : o₁'.PreservesAt o' π' (G p)) (hFG : ∀ q, F (π q) = π' (G q))
    (hGd : MDifferentiableAt I₁ I₁' G p) (hπd : MDifferentiableAt I₁ I π p)
    (hπd' : MDifferentiableAt I₁' I' π' (G p)) (hFd : MDifferentiableAt I I' F (π p)) :
    o.PreservesAt o' F (π p) := by
  have h1 : o₁.PreservesAt o' (π' ∘ G) p := hπ'.comp hG hπd' hGd
  have h2 : π' ∘ G = F ∘ π := funext fun q => (hFG q).symm
  rw [h2] at h1
  exact hπ.of_comp_right h1 hFd hπd

/-- An orientation of `M'` is determined by one surjective map onto `M'` that preserves
orientation: if `f` is surjective and preserves orientation both into `o₁'` and into `o₂'`, then
`o₁' = o₂'`. -/
theorem Orientation.eq_of_preserves_of_surjective {o : Orientation I M}
    {o₁' o₂' : Orientation I' M'} {f : M → M'} (hf : Function.Surjective f)
    (h₁ : o.Preserves o₁' f) (h₂ : o.Preserves o₂' f) : o₁' = o₂' := by
  have key : ∀ y, o₁'.toFun y = o₂'.toFun y := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨A, hA, hAo⟩ := h₁ x
    obtain ⟨B, hB, hBo⟩ := h₂ x
    have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    subst hAB
    exact hAo.symm.trans hBo
  cases o₁' with
  | mk t₁ c₁ =>
    cases o₂' with
    | mk t₂ c₂ =>
      have : t₁ = t₂ := funext key
      subst this
      rfl

section SameModel

variable [FiniteDimensional ℝ E] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]

/-- Determinant criterion.  Let `M` and `M₂` be modelled on the same vector space `E`, and let
the orientation of `M` at `x` and the orientation of `M₂` at `f x` both read as the orientation
`ω` of `E`.  If the differential `D` of `f` at `x`, an endomorphism of `E`, has positive
determinant, then `f` preserves orientation at `x`. -/
theorem Orientation.preservesAt_of_det_mfderiv_pos {o : Orientation I M} {o₂ : Orientation I₂ M₂}
    {f : M → M₂} {x : M} {ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))} (ho : o.toFun x = ω)
    (ho₂ : o₂.toFun (f x) = ω) {D : E →L[ℝ] E} (hD : mfderiv I I₂ f x = D)
    (hdet : 0 < LinearMap.det (D : E →ₗ[ℝ] E)) : o.PreservesAt o₂ f x := by
  have hu : IsUnit (LinearMap.det (D : E →ₗ[ℝ] E)) := isUnit_iff_ne_zero.2 hdet.ne'
  let A : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet hu
  have hAdet : 0 < LinearMap.det (A : E →ₗ[ℝ] E) := by
    rw [LinearMap.coe_equivOfIsUnitDet]
    exact hdet
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hD]
    exact LinearMap.equivOfIsUnitDet_apply hu v
  · exact (congrArg (fun t => _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A t)) ho).trans
      (((Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ω).2 hAdet).trans
        ho₂.symm)

/-- Determinant criterion, reversing case: as
`Manifold.Orientation.preservesAt_of_det_mfderiv_pos`, with a negative determinant. -/
theorem Orientation.preservesAt_neg_of_det_mfderiv_neg {o : Orientation I M}
    {o₂ : Orientation I₂ M₂} {f : M → M₂} {x : M}
    {ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))} (ho : o.toFun x = ω)
    (ho₂ : o₂.toFun (f x) = ω) {D : E →L[ℝ] E} (hD : mfderiv I I₂ f x = D)
    (hdet : LinearMap.det (D : E →ₗ[ℝ] E) < 0) : o.PreservesAt (-o₂) f x := by
  have hu : IsUnit (LinearMap.det (D : E →ₗ[ℝ] E)) := isUnit_iff_ne_zero.2 hdet.ne
  let A : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet hu
  have hAdet : LinearMap.det (A : E →ₗ[ℝ] E) < 0 := by
    rw [LinearMap.coe_equivOfIsUnitDet]
    exact hdet
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hD]
    exact LinearMap.equivOfIsUnitDet_apply hu v
  · exact (congrArg (fun t => _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A t)) ho).trans
      (((Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ω).2 hAdet).trans
        (congrArg Neg.neg ho₂.symm))

end SameModel

end Manifold
