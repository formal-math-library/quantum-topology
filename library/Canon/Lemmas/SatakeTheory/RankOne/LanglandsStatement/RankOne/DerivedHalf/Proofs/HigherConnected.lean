import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiDescent.Proofs.BasicCovers
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.OverlapLoops
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DerivedHalf.ChartCoverComponent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DerivedHalf.ConstantsChart

/-!
# Local systems rigidified at a point have one trivial component over `T ⊕ N[m]`, `m ≥ 2`

Let `X` be covered by two opens, each with a coordinate that has a chart sheet along which only the
constants have derivative zero, and their intersection too, and `e` a point of the classifying
stack whose value at the ground field is the trivial torsor.  Over `T ⊕ N[m]`, `m ≥ 2`, the
families rigidified along `e` at a point of the intersection that lead to the constant family over
the quotient form one component.

## Main results

* `LanglandsStatement.exists_comp_sliceEnd_eq`: a point of the stack lifts to the arrows out of
  the trivial torsor.
* `LanglandsStatement.subsingleton_π₀_loops_constantsPoint_of_slice`: connected loops along the
  arrows give connected loops along the point.
* `LanglandsStatement.π₀_mk_eq_constants_of_two_le`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization HigherCat
open DGQuotient SquareZeroIdeals
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open SatakeTheory.RankOne.InfinityCat.mappingFibration (constantFamilyPoint)
open SSet (leftFibrations overFibreMap)
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl thickPoint IsChartSheet)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
  (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm (CommAlgCat.of k k))) = torsorVertex H η)

include he in
omit [CharZero k] in
/-- **A point of the stack with the trivial torsor as value at the ground field lifts to the
arrows out of it.** -/
theorem exists_comp_sliceEnd_eq (hk : IsStronglyInitial
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    ∃ τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom),
      τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) = e := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  let v := torsorVertex H η
  let t₀ : Δ[0] ⟶ slice v := sliceLift (SSet.const v) (SSet.comp_const _ _)
  have ht₀ : t₀ ≫ sliceEnd v = SSet.const v := by
    refine (sliceLift_sliceEnd _ _).trans ?_
    exact SSet.comp_const _ _
  let p := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  have w : t₀ ≫ sliceEnd v = SSet.yonedaEquiv.symm p ≫ e.left := by
    rw [ht₀, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine he.symm.trans (congrArg (e.left.app _) ?_)
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  have := hk.leftAnodyne (sliceEnd v) (leftFibrations_sliceEnd v)
  have sq : CommSq t₀ (SSet.yonedaEquiv.symm p) (sliceEnd v) e.left := ⟨w⟩
  refine ⟨Over.homMk sq.lift ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Z.obj.hom) sq.fac_right).trans (Over.w e))), Over.OverMorphism.ext ?_⟩
  exact sq.fac_right

variable {U : Over (Spec (CommRingCat.of k))} (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U)

omit [CharZero k] in
/-- **Connected loops along the arrows out of the trivial torsor give them along a point.** -/
theorem subsingleton_π₀_loops_constantsPoint_of_slice (hk : IsStronglyInitial
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (hτ : τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) = e)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (h : Subsingleton (SSet.π₀ (hoPullback
      (constantsPoint (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ p s)
      (constantsPoint (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ p s)))) :
    Subsingleton (SSet.π₀ (hoPullback (constantsPoint e (𝟙 _) p s)
      (constantsPoint e (𝟙 _) p s))) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  let ev := mappingFibration.evalSection (pointSection p) Z.obj
  have h1 : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) Z.property
  have hM := mappingFibration.leftFibrations_hom (N := (schemeDeRham U).obj) Z.property
  have := kanComplex_fibre_of_leftFibration h1 s
  have := kanComplex_fibre_of_leftFibration hS s
  have := kanComplex_fibre_of_leftFibration hM s
  have := kanComplex_fibre_of_leftFibration Z.property s
  have := kanComplex_fibre_of_leftFibration (pathFibreProduct.leftFibrations_hom ev e hM h1
    Z.property) s
  have := kanComplex_fibre_of_leftFibration (pathFibreProduct.leftFibrations_hom ev π hM hS
    Z.property) s
  have : SSet.KanComplex (hoPullback (overFibreMap ev s) (overFibreMap e s)) :=
    kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback (overFibreMap ev s) (overFibreMap π s)) :=
    kanComplex_hoPullback _ _
  have := kanComplex_stdSimplex_zero.{u + 1}
  have hc : Subsingleton (SSet.π₀ (pullback (Over.mk (sliceEnd (torsorVertex H η) ≫
      Z.obj.hom)).hom (SSet.const (X := Δ[0]) s))) :=
    SSet.subsingleton_π₀_fibre_of_rlp (rlp_slice_torsorVertex H η Z.property hk) s
  -- the map of fibres
  have hτs : HigherCat.IsWeakEquivalence (overFibreMap τ s) := by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (g := toUnit (pullback (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom
        (SSet.const (X := Δ[0]) s))) ?_ ?_
    · exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
        ((HigherCat.isWeakEquivalence_of_rlp_monomorphisms
          (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
            _ (SSet.const (X := Δ[0]) s) (rlp_slice_torsorVertex H η Z.property hk))).comp
          HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)
    · have : IsIso (pullback.snd (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
          (SSet.const (X := Δ[0]) s)) := inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
      exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
        ((HigherCat.isWeakEquivalence_of_isIso (pullback.snd
          (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) s))).comp
          HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)
  let ν : hoPullback (overFibreMap ev s) (overFibreMap e s) ⟶
      hoPullback (overFibreMap ev s) (overFibreMap π s) :=
    hoPullback.map (𝟙 _) (overFibreMap τ s) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans ((congrArg (fun m => overFibreMap m s) hτ.symm).trans
        (pathFibreProduct.overFibreMap_comp_eq _ _)))
  have hν : HigherCat.IsWeakEquivalence ν :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hτs
      (isWeakEquivalence_id _) _ _
  let we := constantsPoint e (𝟙 _) p s ≫ pathFibreProduct.toFibreMaps ev e s
  let wπ := constantsPoint π τ p s ≫ pathFibreProduct.toFibreMaps ev π s
  obtain ⟨he₁, -, -⟩ := pathFibreProduct.toFibreMaps_components (s := s) ev e
  obtain ⟨hπ₁, -, -⟩ := pathFibreProduct.toFibreMaps_components (s := s) ev π
  have hsame : SSet.π₀.mk (SSet.yonedaEquiv wπ) = SSet.π₀.mk (SSet.yonedaEquiv (we ≫ ν)) := by
    refine mappingFibration.π₀_mk_rigidified_eq π τ (pointSection p) s Z.property hS ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hπ₁]
      exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans
        (π₀_mk_fst_constantsPoint π τ p s)
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hoPullback.map_fst, Category.comp_id,
        Category.assoc, he₁, hτ]
      refine ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans
        (π₀_mk_fst_constantsPoint e (𝟙 _) p s)).trans ?_
      rw [Category.id_comp]
  have hwπ : Subsingleton (SSet.π₀ (hoPullback wπ wπ)) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _)
      (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreMaps ev π s))
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton
  have hwe := subsingleton_π₀_loops_congr hsame hwπ
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _)
    ((HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreMaps ev e s)).comp hν)
    (f := constantsPoint e (𝟙 _) p s) (g := constantsPoint e (𝟙 _) p s)
    (f' := we ≫ ν) (g' := we ≫ ν)
    (by simp only [we, Category.assoc, Category.id_comp])
    (by simp only [we, Category.assoc, Category.id_comp])).bijective_mapπ₀.1.subsingleton

include he in
/-- **Connected loops along a point on a chart over `T ⊕ N[n]`, `n ≥ 2`.** -/
theorem subsingleton_π₀_loops_constantsPoint_of_hasConstantsChart [Algebra.Smooth k H]
    [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
        (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (hU : HasConstantsChart U)
    (T N : Type u) [CommRing T] [Algebra k T] [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SSet.π₀ (hoPullback
      (constantsPoint e (𝟙 _) p (resolvedPoint (squareZeroShift k T N (n : ℕ))))
      (constantsPoint e (𝟙 _) p (resolvedPoint (squareZeroShift k T N (n : ℕ)))))) := by
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨τ, hτ⟩ := exists_comp_sliceEnd_eq η e he hk
  obtain ⟨_, hmap, t, ht, hconst⟩ := hU
  exact subsingleton_π₀_loops_constantsPoint_of_slice η e p hk τ hτ _
    (subsingleton_π₀_loops_rigidified_of_isChartSheet hT (hmap := hmap) ht hconst η hloop τ p T N
      hn)

include he in
/-- **One trivial component over `T ⊕ N[m]`, `m ≥ 2`.** -/
theorem π₀_mk_eq_constants_of_two_le [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
        (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (hstack : IsDerivedStack Z.obj) (hlZ : IsPostnikovLocal Z.obj)
    {X W U₁ U₂ : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType W.hom] [IsSeparated W.hom] [LocallyOfFiniteType U₁.hom]
    [IsSeparated U₁.hom] [LocallyOfFiniteType U₂.hom] [IsSeparated U₂.hom]
    {a : W ⟶ U₁} {b : W ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    (hW : HasConstantsChart W) (h₁ : HasConstantsChart U₁) (h₂ : HasConstantsChart U₂)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ W) (hq : q ≫ a ≫ c = p)
    (T N : Type u) [CommRing T] [Algebra k T] [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {m : ℕ} (hm : 2 ≤ m)
    (x : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
      (squareZeroShift k T N (m : ℕ))) _⦋0⦌)
    {y : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
      (commQuotient (splitSquareZero k T N m).isDGIdeal_ann)) _⦋0⦌}
    (hxy : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T N m).isDGIdeal_ann)) x y)
    (hy : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) _).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham X).obj) (𝟙 _ ≫ e)
        (resolvedPoint (commQuotient (splitSquareZero k T N m).isDGIdeal_ann))))) :
    SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv
      (constantsPoint e (𝟙 _) p (resolvedPoint (squareZeroShift k T N (m : ℕ))))) := by
  have := animatedAlgebras.quasicategory k
  have h1 : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hpt : ∀ s, Subsingleton (SSet.π₀ (pullback
      (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) s))) :=
    fun s => SSet.subsingleton_π₀_fibre_of_rlp (MorphismProperty.rlp_of_isIso _ (𝟙 _)) s
  have hbase : ∀ {A B : Over (animatedAlgebras k : SSet.{u + 1})} (g : A ⟶ B),
      SSet.IsLocalAlong g (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := fun {A B} g => by
    have : Mono (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
      inferInstanceAs (Mono (𝟙 (animatedAlgebras k : SSet.{u + 1})))
    exact SSet.isLocalAlong_of_mono g (MorphismProperty.rlp_of_isIso _ (𝟙 _))
      fun _ => ⟨Over.homMk B.hom⟩
  have hlS : IsPostnikovLocal (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) :=
    ⟨fun A hA _ => ⟨hbase _, fun n => hbase _⟩, fun T _ _ N _ _ _ _ _ _ m => hbase _⟩
  refine π₀_mk_eq_constants_of_chartCover e (𝟙 _) h1 hpt T N hab hcov
    (restricts_unitArrows_of_isDerivedStack hT hstack) q hq m (fun {V} v hV => ?_)
    (fun {V} v hV => ?_)
    (subsingleton_π₀_loops_constantsPoint_of_hasConstantsChart η e he q hT hloop hW T N hm)
    x hxy hy
  · have hlV : IsPostnikovLocal (mappingFibration (schemeDeRham V).obj Z.obj) := by
      rcases hV with rfl | rfl <;>
        exact isPostnikovLocal_mappingFibration_schemeDeRham hT _ Z.property hlZ
    exact (IsPostnikovLocal.pathFibreProduct (mappingFibration.leftFibrations_hom Z.property) h1
      Z.property hlV hlS hlZ _ e).split T N m
  · rcases hV with rfl | rfl
    · exact subsingleton_π₀_loops_constantsPoint_of_hasConstantsChart η e he v hT hloop h₁ T N
        (by omega)
    · exact subsingleton_π₀_loops_constantsPoint_of_hasConstantsChart η e he v hT hloop h₂ T N
        (by omega)

end SatakeTheory.RankOne.LanglandsStatement

end
