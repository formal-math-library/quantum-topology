import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FilteredPoints
import Mathlib.RingTheory.Etale.Descent

/-!
# Algebras over an infinite extension of the ground field

Let `F` be an algebraic extension of a field `L` and `B` an algebra over `L`. The algebra `F ⊗ B` is
the union of the algebras `K ⊗ B` for the finite extensions `K` of `L` in `F`. So a point of an
algebraic quotient stack with values in `F ⊗ B` comes from one of them, and so does a map from an
algebra of finite type.

## Main results

* `WebsterWilliamson.QuotientStack.exists_map_tensorMap`: an element of the value at `F ⊗ B` of a
  functor that preserves filtered colimits comes from a finite extension of `L`.
* `WebsterWilliamson.QuotientStack.preservesFilteredColimits_coyoneda`: the maps from an algebra of
  finite type are such a functor.
* `RingHom.Etale.of_tensorProduct_map`: a map of algebras over a field is étale, if it is étale over
  an extension of the field.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

section Etale

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The base change of an étale algebra is étale. -/
theorem RingHom.Etale.includeRight {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.Etale R A] :
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.Etale :=
  RingHom.Etale.isStableUnderBaseChange R A B (A ⊗[R] B) (RingHom.etale_algebraMap.2 inferInstance)

/-- A map of algebras over a field is étale, if it is étale over an extension of the field. -/
theorem RingHom.Etale.of_tensorProduct_map {L A B : Type} (F : Type) [Field L] [Field F]
    [Algebra L F] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] {u : A →ₐ[L] B}
    (h : (Algebra.TensorProduct.map u (AlgHom.id L F)).toRingHom.Etale) : u.toRingHom.Etale := by
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra (A ⊗[L] F) (B ⊗[L] F) :=
    (Algebra.TensorProduct.map u (AlgHom.id L F)).toRingHom.toAlgebra
  have : IsScalarTower L A B := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : IsScalarTower A (A ⊗[L] F) (B ⊗[L] F) := .of_algebraMap_eq fun a ↦
    (Algebra.TensorProduct.map_tmul u (AlgHom.id L F) a 1).symm
  have : Algebra.IsPushout A B (A ⊗[L] F) (B ⊗[L] F) := .tensorProduct_tensorProduct L F A B (by
    ext c
    exact (Algebra.TensorProduct.map_tmul u (AlgHom.id L F) 1 c).trans (by simp))
  exact RingHom.Etale.codescendsAlong_faithfullyFlat
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance) h

end Etale

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [Field k]

/-- A point of the group of an algebraic quotient stack is determined by its image in a larger
algebra. -/
theorem mapGroup_injective {S : QuotientStack k} [S.IsAlgebraic] {A B : Type} [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] {f : A →ₐ[k] B} (hf : Function.Injective f) :
    Function.Injective (mapGroup (S := S) f) := by
  obtain ⟨H, -, ⟨hH⟩⟩ := exists_corepresentableBy_group S
  have h (u : H ⟶ .of k A) : mapGroup f (hH.homEquiv u) = hH.homEquiv (u ≫ CommAlgCat.ofHom f) :=
    (hH.homEquiv_comp (CommAlgCat.ofHom f) u).symm
  intro g g' e
  obtain ⟨u, rfl⟩ := hH.homEquiv.surjective g
  obtain ⟨u', rfl⟩ := hH.homEquiv.surjective g'
  have e' := hH.homEquiv.injective ((h u).symm.trans (e.trans (h u')))
  exact congrArg hH.homEquiv (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ hf congr(($e').hom a)))

open AlgebraicGeometry in
/-- The maps from an algebra of finite type over a field to a filtered colimit of algebras are the
colimit of the maps to the algebras. -/
theorem preservesFilteredColimits_coyoneda (A : CommAlgCat.{0} k) [Algebra.FiniteType k A] :
    PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (.op A)) := by
  let X := (algSpec (.of k)).obj (.op A)
  have h : (algebraMap k A).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.2 (Algebra.FinitePresentation.of_finiteType.1 ‹_›)
  have : LocallyOfFinitePresentation X.hom := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFinitePresentation) (φ := CommRingCat.ofHom (algebraMap k A))).2 h
  have := preservesFilteredColimits_algSpec_yoneda X
  let e : (algSpec (.of k)).rightOp ⋙ yoneda.obj X ≅ coyoneda.obj (.op A) :=
    NatIso.ofComponents fun B ↦ (algSpec.fullyFaithful.homEquiv.symm.trans (opEquiv _ _)).toIso
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e⟩

end

variable (k L K F B : Type) [Field k] [Field L] [Field K] [Field F] [CommRing B] [Algebra k L]
  [Algebra k K] [Algebra k F] [Algebra L K] [Algebra L F] [Algebra K F] [Algebra L B]
  [IsScalarTower L K F] [IsScalarTower k L K] [IsScalarTower k L F]

/-- The map from the extension of scalars to a field `K` to the extension of scalars to a larger
field `F`. -/
def tensorMap : K ⊗[L] B →ₐ[k] F ⊗[L] B :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom L K F) (AlgHom.id L B)).restrictScalars k

theorem tensorMap_injective : Function.Injective (tensorMap k L K F B) :=
  Module.Flat.rTensor_preserves_injective_linearMap (IsScalarTower.toAlgHom L K F).toLinearMap
    (algebraMap K F).injective

variable {L F} in
theorem monotone_range_tensorMap :
    Monotone fun K : IntermediateField L F ↦ (tensorMap k L K F B).range := by
  rintro K K' h _ ⟨x, rfl⟩
  induction x with
  | zero => exact zero_mem _
  | tmul c b => exact ⟨IntermediateField.inclusion h c ⊗ₜ b, rfl⟩
  | add x y hx hy => exact (map_add (tensorMap k L K F B) x y).symm ▸ add_mem hx hy

variable {k L F B}

open IntermediateField in
/-- An element of the value at `F ⊗ B` of a functor that preserves filtered colimits comes from
`K ⊗ B`, if the field `K` contains a certain finite part of `F`. -/
theorem exists_map_tensorMap (G : CommAlgCat.{0} k ⥤ Type)
    [PreservesFilteredColimitsOfSize.{0, 0} G] (x : G.obj (.of k (F ⊗[L] B))) :
    ∃ s : Finset F, ∀ K : IntermediateField L F, (s : Set F) ⊆ K →
      ∃ y : G.obj (.of k (K ⊗[L] B)), G.map (CommAlgCat.ofHom (tensorMap k L K F B)) y = x := by
  let T (s : Finset F) := (tensorMap k L (adjoin L (s : Set F)) F B).range
  have hT : Monotone T := (monotone_range_tensorMap k B).comp fun _ _ ↦ adjoin.mono L _ _
  have h : ⨆ s, T s = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    induction x with
    | zero => exact zero_mem _
    | tmul c b => exact le_iSup T {c} ⟨⟨c, subset_adjoin L _ (by simp)⟩ ⊗ₜ b, rfl⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  obtain ⟨s, y, rfl⟩ := (exists_map_subalgebra_val G hT.directed_le h).1 x
  refine ⟨s, fun K hK ↦ ?_⟩
  let e := AlgEquiv.ofInjective _ (tensorMap_injective k L K F B)
  let i := Subalgebra.inclusion (monotone_range_tensorMap k B (adjoin_le_iff.2 hK))
  exact ⟨G.map (CommAlgCat.ofHom (e.symm.toAlgHom.comp i)) y, congr($(G.map_comp _ _) y).symm.trans
    congr(G.map $(CommAlgCat.hom_ext (AlgHom.ext fun z ↦
      congrArg Subtype.val (e.apply_symm_apply (i z)))) y)⟩

end WebsterWilliamson.QuotientStack
