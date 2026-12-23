import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratedComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DerivedHalf.Proofs.HigherConnected
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.RigidifiedAssembly

/-!
# Local systems rigidified at a point and their deformations

Let `Z` be the classifying stack of a commutative affine group, `e` a point of it with value the
trivial torsor and `R` the local systems on `X` rigidified along `e` at a point.  Then `R` has the
constant family as a section and an operation with both shears bijective on components, and is
local along the squares of split sequences.

## Main definitions

* `LanglandsSpectral.rigidifiedUnit`: the constant family.

## Main results

* `LanglandsSpectral.exists_rigidifiedShears`.
* `LanglandsSpectral.isLocalAlong_cone_rigidified`.
* `LanglandsSpectral.subsingleton_π₀_loops_of_overFibreMap`: discrete loops along a model.
* `LanglandsSpectral.mapπ₀_eq_sectionValue_of_ground`: constancy from the ground field.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open CommDGAlgCat
open SSet (overFibreMap leftFibrations hoObj)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Sections

variable {S : SSet.{u}} [SSet.Quasicategory S] {W : Over S} (hW : leftFibrations W.hom)

include hW

/-- Sections that agree at a strongly initial vertex are equivalent. -/
theorem areNaturallyEquivalentOver_sections {b : S _⦋0⦌} (hb : InfinityCat.IsStronglyInitial b)
    {e e' : Over.mk (𝟙 S) ⟶ W} (h : e.left.app _ b = e'.left.app _ b) :
    AreNaturallyEquivalentOver W.hom e.left e'.left := by
  obtain ⟨F, h₀, h₁, hF⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hW hb
    e.left e'.left ((Over.w e).trans (Over.w e').symm) h
  exact SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (𝟙 S)) hW F h₀ h₁
    (hF.trans (congrArg (fst S Δ[1] ≫ ·) (Over.w e)))

/-- Translations at equivalent points are equivalent. -/
theorem areNaturallyEquivalentOver_translations
    (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W) {e e' : Over.mk (𝟙 S) ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom e.left e'.left) :
    AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left
      (pathFibreProduct.translation m e').left := by
  have := hW.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom) m.left (Over.w m) ?_
  refine areNaturallyEquivalentOver_pairs hW hW ?_ ?_
  · rw [pathFibreProduct.graphSection_left_fst, pathFibreProduct.graphSection_left_fst]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (pathFibreProduct.toBase W).left h
  · rw [pathFibreProduct.graphSection_left_snd, pathFibreProduct.graphSection_left_snd]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

end Sections

section Ground

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {W O : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A map from a fibration connected over ordinary algebras that is constant at the ground ring is
constant over all of them. -/
theorem mapπ₀_eq_sectionValue_of_ground (hW : leftFibrations W.hom) (hO : leftFibrations O.hom)
    (b : O ⟶ W) (ε : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ W)
    (hOd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      Nonempty (Unique (SSet.π₀ (algebraFibre O B))))
    (hbk : ∀ o, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) o =
      SSet.π₀.mk (LanglandsSpectral.sectionValue ε _))
    (B : CommDGAlgCat.{u} k) (hB : ∀ i ≠ 0, B.obj.deg i = ⊥)
    (o : SSet.π₀ (algebraFibre O B)) :
    SSet.mapπ₀ (overFibreMap b (resolvedPoint B)) o =
      SSet.π₀.mk (LanglandsSpectral.sectionValue ε _) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨u⟩ := hOd B hB
  obtain ⟨u₀⟩ := hOd (CommDGAlgCat.ofAlgebra k k) fun i hi =>
    (Submodule.eq_bot_iff _).2 fun _ hx => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi hx
  let g : CommDGAlgCat.ofAlgebra k k ⟶ B := ObjectProperty.homMk
    { toAlgHom := Algebra.ofId k _
      map_mem := fun {i x} hx => by
        by_cases h : i = 0
        · subst h
          exact SetLike.algebraMap_mem_graded B.obj.deg _
        · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg h hx, map_zero]
          exact zero_mem _
      map_d := fun x => by
        exact (map_zero (Algebra.ofId k B.obj.carrier)).trans (d_algebraMap B x).symm }
  rw [u.uniq o, ← u.uniq (transportComponents hO (resolvedClass g) u₀.default),
    mapπ₀_transportComponents hO hW, hbk, transportComponents_sectionValue]

end Ground

section Loops

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {J R : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A fibre equivalent to one with contractible loops has discrete loops. -/
theorem subsingleton_π₀_loops_of_overFibreMap (hJ : leftFibrations J.hom)
    (hR : leftFibrations R.hom) (a : J ⟶ R) (B : CommDGAlgCat.{u} k)
    (ha : HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B)))
    (hJd : ∀ z : Δ[0] ⟶ algebraFibre J B,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (z : Δ[0] ⟶ algebraFibre R B) : Subsingleton (SSet.π₀ (HigherCat.hoPullback z z)) := by
  have := animatedAlgebras.quasicategory k
  have := kanComplex_fibre_of_leftFibration hJ (resolvedPoint B)
  have := kanComplex_fibre_of_leftFibration hR (resolvedPoint B)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  obtain ⟨t, ht⟩ := ha.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv z))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective t
  let w : Δ[0] ⟶ algebraFibre J B := SSet.yonedaEquiv.symm y
  refine HigherCat.subsingleton_π₀_loops_congr (p := w ≫ overFibreMap a _)
    (by rw [← ht, SSet.mapπ₀_mk, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]) ?_
  have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u + 1})) :=
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
  have : Subsingleton (SSet.π₀ (HigherCat.hoPullback w w)) :=
    (hJd w).bijective_mapπ₀.1.subsingleton
  exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) ha
    (f := w) (g := w) (f' := w ≫ overFibreMap a _) (g' := w ≫ overFibreMap a _)
    (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton

end Loops

section Rigidified

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

attribute [local instance] DivisionRing.toRatAlgebra

/-- The constant family, rigidified. -/
abbrev rigidifiedUnit : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e :=
  mappingFibration.constantsRigidSection e (𝟙 _) (pointSection p)

omit [Coalgebra.IsCocomm k H] [CharZero k] in
/-- Its values are the constant points. -/
theorem π₀_mk_rigidifiedUnit (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) s) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantsPoint e (𝟙 _) p s)) := by
  refine congrArg SSet.π₀.mk (fibre_point_ext ?_)
  rw [fst_app_overFibreMap, ← SSet.yonedaEquiv_comp]
  simp only [constantsPoint, mappingFibration.sectionFibrePoint]
  erw [pullback.lift_fst]
  rw [SSet.const_comp, SSet.yonedaEquiv_const]
  exact congrArg _ ((exists_fibre_point (W := Over.mk (𝟙 _)) s rfl).choose_spec)

/-- The multiplication of the classifying stack, translation at `e` being the identity. -/
theorem exists_shearMap_of_value (hη : IsClassifyingStack k H η)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H)) :
    ∃ m : Over.mk (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) ⟶ Z.obj,
      IsEquivalenceOver (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom)
          (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) (pathFibreProduct.shearMap m).left ∧
        AreNaturallyEquivalentOver Z.obj.hom (pathFibreProduct.translation m e).left
          (𝟙 Z.obj.left) ∧
        AreNaturallyEquivalentOver Z.obj.hom (baseProd.swap Z.obj Z.obj ≫ m).left m.left := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, e', hm, he', hc, hv'⟩ := ClassicalPrestack.exists_shearMap_translation_classifying
    hT (fun R => inferInstance)
    (fun R g h => @mul_comm (HopfAlgebra.Points k H R) _ g h) hη
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  have hee : AreNaturallyEquivalentOver Z.obj.hom e.left e'.left :=
    areNaturallyEquivalentOver_sections Z.property (isStronglyInitial_ofAlgebraFunctor_self hT)
      (hv.trans ((congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hv'.symm))
  exact ⟨m, hm, CatTransfer.areNaturallyEquivalentOver_trans
    (SSet.leftFibrations.isCoCartesianFibration Z.property)
    (areNaturallyEquivalentOver_translations Z.property m hee) he', hc⟩

/-- **The rigidified local systems have an operation with bijective shears.** -/
theorem exists_rigidifiedShears (hη : IsClassifyingStack k H η)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H)) :
    ∃ μ : baseProd (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
          (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e) ⟶
        pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e,
      (∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap (baseProd.fst _ _) v) c,
        SSet.mapπ₀ (overFibreMap μ v) c)) ∧
      ∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap μ v) c,
        SSet.mapπ₀ (overFibreMap (baseProd.snd _ _) v) c) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨m, hm, he, hc⟩ := exists_shearMap_of_value e hη hv
  obtain ⟨Φ, hΦ, hp⟩ := exists_isEquivalenceOver_rigidified_prod Z p e m hm he
  obtain ⟨M, hev, hMc, hM⟩ := mappingFibration.exists_operation (N := _) Z.property
    (pointSection p) m hm hc
  exact exists_bijective_shear_of_split e m he M hev hMc hM Φ hΦ hp

omit [Coalgebra.IsCocomm k H] in
/-- **The rigidified local systems are local along the squares of split sequences.** -/
theorem isLocalAlong_cone_rigidified [Algebra.FiniteType k H] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] (hη : IsClassifyingStack k H η) {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] {φ : R →ₐ[k] R'} {M M₁ M₀ : Type u}
    [AddCommGroup M] [Module R M] [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [IsScalarTower k R M]
    [AddCommGroup M₁] [Module R' M₁] [Module k M₁] [Module R'ᵐᵒᵖ M₁] [IsCentralScalar R' M₁]
    [IsScalarTower k R' M₁]
    [AddCommGroup M₀] [Module R' M₀] [Module k M₀] [Module R'ᵐᵒᵖ M₀] [IsCentralScalar R' M₀]
    [IsScalarTower k R' M₀]
    (Q : SplitSemilinearSequence φ M M₁ M₀) (n : ℕ) (hn : n ≠ 0 ∨ Subsingleton M₀) :
    SSet.IsLocalAlong (coneInclusion (Q.cone (n : ℤ)))
      (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e) := by
  have := animatedAlgebras.quasicategory k
  have := mono_coneInclusion (Q.cone (n : ℤ))
  refine isLocalAlong_pathFibreProduct _ _ _ (localSystems X Z).property (leftFibrations_id _)
    Z.property (isLocalAlong_cone_localSystems Q n X hη hn) ?_
    (Q.isLocalAlong_cone_classifyingStack n hη hn)
  have : Mono (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    inferInstanceAs (Mono (𝟙 (animatedAlgebras k : SSet.{u + 1})))
  exact SSet.isLocalAlong_of_mono _ (MorphismProperty.rlp_of_isIso _ (𝟙 _))
    fun _ => ⟨Over.homMk (Over.mk _).hom⟩

end Rigidified

end SatakeTheory.RankOne.LanglandsSpectral

end
