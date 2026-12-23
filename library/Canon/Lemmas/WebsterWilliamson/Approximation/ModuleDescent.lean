import Canon.Lemmas.WebsterWilliamson.Approximation.ChartDescent

/-!
# Descent of `ℓ`-adic systems from the space along a map with affine fibres

Let `φ : S → T` be a smooth map of quotient stacks with affine fibres that is injective on the
groups. An `ℓ`-adic system on `S` whose inverse image on the space of `S` comes from the space of
`T` comes from `T`.

## Main result

* `WebsterWilliamson.exists_adicInverseImage_iso`
-/

open CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [T.IsAlgebraic] {F : Type}
  [Field F] [Algebra k F]

/-- A sheaf on the charts is a system of modules over `O / ℓ ^ m`, if its inverse image on the space
is one. -/
theorem isModule_of_fromSpace [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}
    {V : Charts.WeilSheaf T F R}
    (h : Adic.IsModule ℓ ((toSystem _ F R).obj ((inverseImage T.isSmooth_fromSpace R).obj V))) :
    Adic.IsModule ℓ ((toSystem T F R).obj V) := by
  rw [Adic.isModule_toSystem_iff] at h ⊢
  intro q s
  obtain ⟨p, ⟨e⟩⟩ := exists_retract_chart T q
  have hs : V.obj.map e.i.op (V.obj.map e.r.op s) = s := congr($((e.op.map V.obj).retract) s)
  rw [← hs, ← map_nsmul, le_antisymm e.i.level_le e.r.level_le]
  exact (congrArg _ (h p _)).trans (map_zero _)

variable [S.IsAlgebraic] [IsAlgClosure k F] {φ : Map S T} (hφ : φ.IsSmooth)
  (hφ' : φ.onSpace.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- An `ℓ`-adic system on the source comes from the target, if its inverse image on the space comes
from a system on the space of the target that is the direct image of its inverse image. -/
theorem exists_adicInverseImage_iso
    (hu : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
        (x : S.Points B), Algebra.FiniteType A B ∧ φ.IsUniversal y x 1)
    (hφi : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Injective (φ.onGroup C))
    {W : Adic.ModuleSystem S F E} {U : Adic.ModuleSystem T.spaceStack F E}
    (e : (adicInverseImage F S.isSmooth_fromSpace E).obj W ≅ (adicInverseImage F hφ' E).obj U)
    (hU : IsIso ((Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ' _)).unit.app U.obj)) :
    ∃ V : Adic.ModuleSystem T F E, Nonempty ((adicInverseImage F hφ E).obj V ≅ W) ∧
      Nonempty ((adicInverseImage F T.isSmooth_fromSpace E).obj V ≅ U) := by
  let τ := toSystem S F (IntegerRing E)
  let τ' := toSystem T.spaceStack F (IntegerRing E)
  let w := τ.objObjPreimageIso W.obj
  let u := τ'.objObjPreimageIso U.obj
  have e₀ : (inverseImage S.isSmooth_fromSpace _).obj (τ.objPreimage W.obj) ≅
      (inverseImage hφ' _).obj (τ'.objPreimage U.obj) :=
    (toSystem S.spaceStack F _).preimageIso
      ((inverseImageSystemIso F S.isSmooth_fromSpace _).app _ ≪≫
        (Weil.inverseImage F _ _).mapIso w ≪≫ (adicι _ F E).mapIso e ≪≫
          (Weil.inverseImage F _ _).mapIso u.symm ≪≫ (inverseImageSystemIso F hφ' _).symm.app _)
  obtain ⟨V, ⟨i⟩, ⟨j⟩⟩ := exists_inverseImage_iso hφ hφ' hu hφi e₀
    (Adjunction.isIso_unit_app_of_fullyFaithful _ (.ofIsLeftAdjoint _)
      (inverseImageSystemIso F hφ' _) ((NatTrans.isIso_app_iff_of_iso _ u).2 hU))
  have hV : Adic.IsModule ℓ ((toSystem T F _).obj V) := isModule_of_fromSpace
    (ObjectProperty.prop_of_iso _ (τ'.mapIso j ≪≫ u).symm U.property)
  exact ⟨⟨_, hV⟩,
    ⟨ObjectProperty.isoMk _ ((inverseImageSystemIso F hφ _).symm.app V ≪≫ τ.mapIso i ≪≫ w)⟩,
    ⟨ObjectProperty.isoMk _ ((inverseImageSystemIso F _ _).symm.app V ≪≫ τ'.mapIso j ≪≫ u)⟩⟩

end WebsterWilliamson
