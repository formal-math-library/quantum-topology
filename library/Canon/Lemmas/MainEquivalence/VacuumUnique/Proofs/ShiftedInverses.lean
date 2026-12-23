import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasTwist
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong

/-!
# Shifted inverses of sheaves

Maps out of a sheaf `y` are cohomology twisted by a sheaf `x`, up to a shift, when the product of
both is a shift of the structure sheaf.  Such pairs are closed under products and inverse images.

## Main definitions

* `MainEquivalence.VacuumUnique.IsShiftedInverse`: shifted inverses.

## Main results

* `MainEquivalence.VacuumUnique.IsShiftedInverse.isMapsAlong`: twisted cohomology.
* `MainEquivalence.VacuumUnique.IsShiftedInverse.tensor`: products.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf point toPoint)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k] {Z Z' : Prestack k}

/-- The product of the sheaves `y` and `x` is the structure sheaf, shifted by `-n`. -/
def IsShiftedInverse (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (y : (QCoh Z : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ v, IsShift (QCoh Z : SSet.{u + 1}) (-n) (structureSheaf Z) v ∧
    IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh Z) (SSet.const v)

/-- Shifts add up. -/
theorem isShift_trans {C : SSet.{u}} (hC : IsStableCategory C) {m n : ℤ} {x y z : C _⦋0⦌}
    (h : IsShift C m x y) (h' : IsShift C n y z) : IsShift C (m + n) x z := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC m x y).1 h
  obtain ⟨b⟩ := (isShift_iff (suspensionShiftIso hC) hC n y z).1 h'
  exact (isShift_iff (suspensionShiftIso hC) hC (m + n) x z).2
    ⟨(shiftFunctorAdd _ m n).app _ ≪≫ (shiftFunctor _ n).mapIso a ≪≫ b⟩

/-- Functors that preserve small colimits carry shifts to shifts. -/
theorem isShift_map {C D : SSet.{u + 1}} (hC : IsStableCategory C) (hD : IsStableCategory D)
    {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{u} F) {n : ℤ} {a b : C _⦋0⦌}
    (h : IsShift C n a b) : IsShift D n (F.app _ a) (F.app _ b) := by
  have := hC.quasicategory
  have := hD.quasicategory
  exact h.map fun a b => isSuspension_map ((preservesSmallColimits_iff _).1 hF _ fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _)
    fun v hv => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero hv

/-- Shifts of constant functors are shifts of their values. -/
theorem isShift_of_const {C : SSet.{u + 1}} (hC : IsStableCategory C)
    (hc : SSet.IsCocomplete.{u} C) {n : ℤ} {a b : C _⦋0⦌}
    (h : IsShift ((ihom (Δ[0] : SSet.{u + 1})).obj C) n (homVertexEquiv _ _ (SSet.const a))
      (homVertexEquiv _ _ (SSet.const b))) : IsShift C n a b := by
  have := hC.quasicategory
  have h' := isShift_map (isStableCategory_ihom _ hC) hC
    (F := SSet.evalAt C (stdSimplex.obj₀Equiv.symm 0))
    ((preservesSmallColimits_iff _).2 fun _ hL _ _ hh => hh.evalAt (fun _ =>
      hasColimitsOfShape_of_isCocomplete hc hL _) _) h
  have he (x : C _⦋0⦌) : (SSet.evalAt C (stdSimplex.obj₀Equiv.symm 0)).app _
      (homVertexEquiv _ _ (SSet.const x : Δ[0] ⟶ _)) = x :=
    (evalAt_app_diagramVertex _ _).trans (SSet.const_app_vertex x _)
  rwa [he, he] at h'

/-- **The product with a shift of the structure sheaf** is the shift. -/
theorem isShift_tensor_unit {v a b : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hv : IsShift (QCoh Z : SSet.{u + 1}) n (structureSheaf Z) v)
    (h : IsTensorWith v (SSet.const a : Δ[0] ⟶ QCoh Z) (SSet.const b)) :
    IsShift (QCoh Z : SSet.{u + 1}) n a b := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh Z
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  exact isShift_of_const hS (Prestack.isCocomplete_qcoh _)
    (h.isShift hZ hS (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field Z)
      (Prestack.isUnitVertex_structureSheaf Z) hv)

/-- Products of two sheaves exist. -/
theorem exists_isTensorWith_const (x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ z, IsTensorWith y (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const z) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT⟩ := exists_isTensorWith
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z) y
    (SSet.const x : Δ[0] ⟶ QCoh Z)
  obtain ⟨z, rfl⟩ := exists_eq_const T
  exact ⟨z, hT⟩

/-- The structure sheaf is a unit. -/
theorem isTensorWith_structureSheaf (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    IsTensorWith x (SSet.const (structureSheaf Z) : Δ[0] ⟶ QCoh Z) (SSet.const x) := by
  have := quasicategory_dgAlgebra k
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨t, ht⟩ := exists_isTensorWith_const x (structureSheaf Z)
  exact (ht.congr hZ (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (ht.unit hZ (Prestack.isUnitVertex_structureSheaf Z))).comm hZ

/-- Products of isomorphic sheaves. -/
theorem isTensorWith_const_congr {x y z x' y' z' : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorWith y (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const z))
    (hx : Nonempty (hoObj x ≅ hoObj x')) (hy : Nonempty (hoObj y ≅ hoObj y'))
    (hz : Nonempty (hoObj z ≅ hoObj z')) :
    IsTensorWith y' (SSet.const x' : Δ[0] ⟶ QCoh Z) (SSet.const z') := by
  have := quasicategory_dgAlgebra k
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  have hc {a b : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (h : Nonempty (hoObj a ≅ hoObj b)) :
      AreNaturallyEquivalent (SSet.const a : Δ[0] ⟶ QCoh Z) (SSet.const b) := by
    obtain ⟨i⟩ := h
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he
  exact h.congr (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z)
    (hc hx) (hc hy) (hc hz)

variable {x y x₁ y₁ x₂ y₂ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {n n₁ n₂ : ℤ}

/-- Shifted inverses have inverses. -/
theorem IsShiftedInverse.exists_inverse (h : IsShiftedInverse x n y) :
    ∃ y', IsTensorWith y' (SSet.const y : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)) := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh Z
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨v, hv, hy⟩ := h
  obtain ⟨v', hv'⟩ := exists_isShift_of_isStableCategory hS n (structureSheaf Z)
  obtain ⟨y', hy'⟩ := exists_isTensorWith_const x v'
  obtain ⟨s, hs⟩ := exists_isTensorWith_const v v'
  have h₀ := hv.neg hS
  rw [neg_neg] at h₀
  exact ⟨y', isTensorWith_const_congr (hy.assoc hZ hs hy') ⟨.refl _⟩ ⟨.refl _⟩
    ((isShift_tensor_unit hv' hs).nonempty_iso hS (.refl _) h₀)⟩

/-- The product of an inverse with a shift of the structure sheaf is a shifted inverse. -/
theorem isShiftedInverse_of_isTensorWith {x' v : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)))
    (hv : IsShift (QCoh Z : SSet.{u + 1}) (-n) (structureSheaf Z) v)
    (hy : IsTensorWith x' (SSet.const v : Δ[0] ⟶ QCoh Z) (SSet.const y)) :
    IsShiftedInverse x n y := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh Z
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨s, hs⟩ := exists_isTensorWith_const (structureSheaf Z) v
  -- `y ⊗ x = (x' ⊗ v) ⊗ x = (x ⊗ x') ⊗ v`
  exact ⟨v, hv, isTensorWith_const_congr ((hx.assoc hZ hs (hy.comm hZ)).comm hZ) ⟨.refl _⟩
    ⟨.refl _⟩ ((isShift_tensor_unit hv hs).nonempty_iso hS (.refl _) hv)⟩

/-- Inverse images of shifts of the structure sheaf. -/
theorem isShift_pullback_structureSheaf (f : Z' ⟶ Z) {v : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hv : IsShift (QCoh Z : SSet.{u + 1}) n (structureSheaf Z) v) :
    IsShift (QCoh Z' : SSet.{u + 1}) n (structureSheaf Z') ((underlyingPullback f).app _ v) := by
  have h := isShift_map (Prestack.isStableCategory_qcoh Z) (Prestack.isStableCategory_qcoh Z')
    (Prestack.preservesSmallColimits_underlyingPullback_field f) hv
  rwa [show (underlyingPullback f).app _ (structureSheaf Z) = structureSheaf Z' from
    Subtype.ext (Prestack.pullback_structureSheaf f)] at h

/-- Inverse images of shifted inverses. -/
theorem IsShiftedInverse.pullback (h : IsShiftedInverse x n y) (f : Z' ⟶ Z) :
    IsShiftedInverse ((underlyingPullback f).app _ x) n ((underlyingPullback f).app _ y) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨v, hv, hy⟩ := h
  have hy' := hy.pullback (isCoCartesianFamily_moduleFamilyProj k) f
  rw [const_comp, const_comp] at hy'
  exact ⟨_, isShift_pullback_structureSheaf f hv, hy'⟩

/-- **Products of shifted inverses.** -/
theorem IsShiftedInverse.tensor (h₁ : IsShiftedInverse x₁ n₁ y₁) (h₂ : IsShiftedInverse x₂ n₂ y₂)
    (hx : IsTensorWith x₂ (SSet.const x₁ : Δ[0] ⟶ QCoh Z) (SSet.const x))
    (hy : IsTensorWith y₂ (SSet.const y₁ : Δ[0] ⟶ QCoh Z) (SSet.const y)) :
    IsShiftedInverse x (n₁ + n₂) y := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh Z
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨v₁, hv₁, h₁⟩ := h₁
  obtain ⟨v₂, hv₂, h₂⟩ := h₂
  obtain ⟨v, hv⟩ := exists_isTensorWith_const v₁ v₂
  obtain ⟨a, ha⟩ := exists_isTensorWith_const x₁ v₂
  -- `y₂ ⊗ x = v₂ ⊗ x₁` and `y₁ ⊗ (x₁ ⊗ v₂) = v₁ ⊗ v₂`
  have h₃ := h₂.assoc hZ (ha.comm hZ) (hx.comm hZ)
  have h₄ := h₁.assoc hZ hv ha
  refine ⟨v, ?_, ((h₃.comm hZ).assoc hZ (h₄.comm hZ) (hy.comm hZ)).comm hZ⟩
  rw [neg_add]
  exact isShift_trans hS hv₁ (isShift_tensor_unit hv₂ hv)

/-- **Twisted cohomology is maps out of a shifted inverse** of the twist. -/
theorem IsShiftedInverse.isMapsAlong (h : IsShiftedInverse x n y)
    (hZ : HasSmallFillers.{u} (QCoh Z : SSet.{u + 1})) {x' : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)))
    {Y : SSet.{u + 1}} {Q : Y ⟶ QCoh Z} {c : Y ⟶ QCoh (point k)}
    (hc : IsTwistedCohomology Q x n c) : IsMapsAlong (toPoint Z) y Q c := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hpt := Prestack.isStableCategory_qcoh (point k)
  have hS := Prestack.isStableCategory_qcoh Z
  have := hpt.quasicategory
  have := hS.quasicategory
  have hZ' := Prestack.isSymmetricMonoidal_qcohProj hM Z
  obtain ⟨w, y₀, Ψ, hw, hy₀, hΨ, hc⟩ := IsTwistedCohomology.exists_untwist hM hpt
    (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field _)
    (fun d => exists_isStronglyFinal_overObjects (Prestack.isPresentable_qcoh_point inferInstance)
      hZ _ ((preservesSmallColimits_iff _).1
        (Prestack.preservesSmallColimits_underlyingPullback_field _)) d) hx hc
  obtain ⟨v, hv, h⟩ := h
  -- `y = (y ⊗ x) ⊗ x' = v ⊗ x'`
  obtain ⟨o, ho⟩ := exists_isTensorWith_const v x'
  have hy : IsShift (QCoh Z : SSet.{u + 1}) 0 y o :=
    isShift_tensor_unit (n := 0) ⟨.refl _⟩ (h.assoc hZ' ho hx)
  obtain ⟨i₁⟩ := hy
  obtain ⟨i₂⟩ := (isShift_of_isTensorWith hw hy₀ hx).nonempty_iso hS (.refl _)
    (isShift_tensor_unit hv (ho.comm hZ'))
  let i := i₂ ≪≫ i₁.symm
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨Ψ, hΨ.congr hZ' (areNaturallyEquivalent_refl _)
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he)
    (areNaturallyEquivalent_refl _), hc⟩

end MainEquivalence.VacuumUnique

end
