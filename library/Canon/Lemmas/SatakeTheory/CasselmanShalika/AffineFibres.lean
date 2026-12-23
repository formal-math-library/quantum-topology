import Canon.Lemmas.LanglandsSatake.Fibre.AffineSpaceConstant
import Canon.Lemmas.LanglandsSatake.Fibre.JetProducts
import Canon.Lemmas.SatakeTheory.CasselmanShalika.NonDominant
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates

/-!
# Twisted cohomology along affine spaces

The cohomology of a constant complex on an affine space of dimension `m` is the complex, shifted by
`2 m`.  So the twisted cohomology of an inverse image along a product with this affine space is that
of the complex, shifted by `2 m`, when the function of the twist is an inverse image too.

## Main results

* `SatakeTheory.nonempty_push_twist_pull_iso`: the twisted cohomology.
* `SatakeTheory.exists_prodVariety_iso`: products of affine varieties.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

section Cohomology

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {m : ℕ}

/-- The cohomology of constant complexes, if these are fully faithful. -/
theorem nonempty_push_pull_iso_shift {V : SmoothVariety k} [SmoothOfRelativeDimension m V.obj.hom]
    (h : (Q.holPull (toPoint V)).FullyFaithful) (K : Hol.{w} (point (k := k))) :
    Nonempty ((Q.holPush (toPoint V)).obj ((Q.holPull (toPoint V)).obj K) ≅ K⟦(2 * m : ℤ)⟧) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨adj⟩ := nonempty_shift_pull_toPoint_adjunction_push I V m
  have h' := h.comp (.ofFullyFaithful (shiftFunctor (Hol.{w} V) (-(2 * m : ℤ))))
  have : (I.operations.pull (toPoint V) ⋙ shiftFunctor (Hol.{w} V) (-(2 * m : ℤ))).Full := h'.full
  have : (I.operations.pull (toPoint V) ⋙ shiftFunctor (Hol.{w} V) (-(2 * m : ℤ))).Faithful :=
    h'.faithful
  have : IsIso (adj.unit.app K) := inferInstance
  exact ⟨((shiftFunctor _ (2 * m : ℤ)).mapIso (asIso (adj.unit.app K)) ≪≫
    (((Q.holPush (toPoint V)).commShiftIso (2 * m : ℤ)).symm.app _) ≪≫
    (Q.holPush (toPoint V)).mapIso
      ((shiftFunctorCompIsoId _ (-(2 * m : ℤ)) (2 * m : ℤ) (by ring)).app _)).symm⟩

/-- **Twisted cohomology along an affine space.** -/
theorem nonempty_push_twist_pull_iso {Y T : SmoothVariety k} {a : T ⟶ Y}
    {q : T ⟶ algebraVariety (affineAlgebra k m)}
    (h : IsPullback (toSchemeHom a) (toSchemeHom q) (toSchemeHom (toPoint Y))
      (toSchemeHom (toPoint _))) (F : Γ(Y.obj.left, ⊤)) {M M' : Hol.{w} Y} {n n' : ℤ}
    (i : M ≅ M'⟦n⟧) (hn : n + 2 * m = n') :
    Nonempty ((Q.holPush (toPoint T)).obj ((E.twist T (pullFunction a F)).obj
      ((Q.holPull a).obj M)) ≅ ((Q.holPush (toPoint Y)).obj ((E.twist Y F).obj M'))⟦n'⟧) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨u⟩ := I.operations.baseChange a q (toPoint Y) (toPoint _) h
  obtain ⟨t⟩ := E.pull a F
  obtain ⟨c⟩ := I.operations.pushComp q (toPoint (algebraVariety (affineAlgebra k m)))
  have : SmoothOfRelativeDimension m (algebraVariety (affineAlgebra k m)).obj.hom :=
    smoothOfRelativeDimension_affineSpaceOver k m
  obtain ⟨e⟩ := nonempty_push_pull_iso_shift (m := m) (V := algebraVariety (affineAlgebra k m))
    (nonempty_fullyFaithful_holPull_toPoint_affineSpace Q m).some
    ((Q.holPush (toPoint Y)).obj ((E.twist Y F).obj M))
  rw [hom_ext_point (toPoint T) (q ≫ toPoint _)]
  exact ⟨(Q.holPush _).mapIso (t.symm.app M) ≪≫ c.symm.app _ ≪≫
    (Q.holPush (toPoint _)).mapIso (u.symm.app _) ≪≫ e ≪≫ (shiftFunctor _ (2 * m : ℤ)).mapIso
      ((E.twist Y F ⋙ Q.holPush (toPoint Y)).mapIso i ≪≫
        ((E.twist Y F ⋙ Q.holPush (toPoint Y)).commShiftIso n).app M') ≪≫
          (shiftFunctorAdd' _ n (2 * m : ℤ) n' hn).symm.app _⟩

end Cohomology

variable {k : Type u} [Field k] (R S : CommAlgCat.{u} k) [Algebra.Smooth k R] [Algebra.Smooth k S]

/-- The product of affine varieties. -/
theorem exists_prodVariety_iso :
    ∃ κ : prodVariety (algebraVariety S) (algebraVariety R) ≅ algebraVariety (.of k (R ⊗[k] S)),
      κ.hom ≫ algebraVarietyMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) =
        prodVarietyFst _ _ ∧
      κ.hom ≫ algebraVarietyMap (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft) =
        prodVarietySnd _ _ := by
  have := isIso_lift_baseMap_include (k := k) R S
  let f := prod.lift (baseMap k (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S))
    (baseMap k (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S))
  have : IsIso f := this
  have h₁ : inv f ≫ baseMap k Algebra.TensorProduct.includeLeft = prod.fst := by
    rw [IsIso.inv_comp_eq, prod.lift_fst]
  have h₂ : inv f ≫ baseMap k Algebra.TensorProduct.includeRight = prod.snd := by
    rw [IsIso.inv_comp_eq, prod.lift_snd]
  refine ⟨(smoothSeparated k).isoMk (prod.braiding _ _ ≪≫ (asIso f).symm),
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (prod.lift_snd _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (prod.lift_fst _ _))

end SatakeTheory

end
