import Canon.Lemmas.InfinityCat.NerveSectionsLoops
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.Contractible

/-!
# Rigidified local systems over an ordinary algebra as sections of torsors

Over an ordinary algebra `R` the maps out of the de Rham prestack of `X` into a classifying stack
are sections of torsors over the points of finite type and the rational point `p`.  So when such
sections with trivial value at `p` have no automorphisms that are the identity there, and any
isomorphism between two of them can be changed into one that is the identity there, the rigidified
local systems over `R` have points as loops and their classes are the classes of local systems
whose value at `p` is the trivial one.

## Main definitions

* `LanglandsStatement.indexValues`: local systems over `R` on the points and the rational point.
* `LanglandsStatement.sectionVertex`: the value over `R` of a section of a prestack.

## Main results

* `LanglandsStatement.isWeakEquivalence_indexValues`, `LanglandsStatement.indexValues_evalSection`
* `LanglandsStatement.loops_and_injective_fibre_rigidified`
* `LanglandsStatement.exists_mapπ₀_fibre_rigidified_eq_iff`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack InfinityCat
open InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration HomotopicalAlgebra
  SSet.modelCategoryQuillen
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints SSet.ArrowRetraction
open InfinityCat.LeftLocalization (sliceEnd)
open SSet (leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [Field k] {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {X : Over (Spec (CommRingCat.of k))} (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (R : CommAlgCat.{u} k) {Z : Prestack k}

/-- The local systems over `R` as maps out of the points of finite type and the rational point. -/
abbrev indexValues :
    pullback (mappingFibration (schemeDeRham X).obj Z.obj).hom (SSet.const (X := Δ[0]) (vertex R)) ⟶
      mapOver (nerveMap (values Ψ p R) ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom :=
  fibrePairs (vertex R) ≫ mapOver.precomp (pairs hΨ p R) (pairs_hom hΨ p R) Z.obj.hom

variable (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

/-- The value of a section over `R`. -/
abbrev sectionVertex : Δ[0] ⟶ pullback Z.obj.hom (SSet.const (X := Δ[0]) (vertex R)) :=
  pullback.lift (SSet.const (e.left.app _ (vertex R))) (𝟙 _) (by
    rw [SSet.const_comp, Category.id_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Over.w e) (op ⦋0⦌)) _))

/-- The points of the torsors over `R` as points of the prestack. -/
abbrev torsorValue {H : Type u} [CommRing H] [HopfAlgebra k H]
    (ψ : (torsors k H).animatedPoints ⟶ Z.obj) :
    pullback (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) ⟶
      pullback Z.obj.hom (SSet.const (X := Δ[0]) (vertex R)) :=
  pullback.map _ _ _ _ ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)

/-- The values lie over the algebra at the rational point. -/
theorem ratIndex_values_ofAlgebraFunctor :
    SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫
        nerveMap (values Ψ p R) ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.const (vertex R) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
      (ProjectiveLine.ratIndex_values R p)).trans (SSet.const_comp _ _))

/-- Evaluation at the rational point is restriction to its index. -/
theorem indexValues_evalSection :
    indexValues hΨ p R ≫
        mapOver.restrictVertex (nerveMap (values Ψ p R) ≫ animatedAlgebras.ofAlgebraFunctor k)
          Z.obj.hom _ (ratIndex_values_ofAlgebraFunctor p R) =
      SSet.pullbackFibreMap (evalSection (pointSection p) Z.obj).left
        (Over.w (evalSection (pointSection p) Z.obj)) (SSet.const (X := Δ[0]) (vertex R)) := by
  have hcongr : ∀ {A : SSet.{u + 1}} {g : A ⟶ animatedAlgebras k} {B : SSet.{u + 1}}
      {z : B ⟶ animatedAlgebras k} (f f' : A ⟶ B) (hf : f ≫ z = g) (hf' : f' ≫ z = g),
      f = f' → mapOver.precomp f hf Z.obj.hom = mapOver.precomp f' hf' Z.obj.hom := by
    rintro _ _ _ _ f _ _ _ rfl
    rfl
  rw [← fibrePairs_precomp_sectionPair, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) ((SSet.ArrowRetraction.precomp_comp _ _ _ _ _).trans ?_)
  exact hcongr _ _ _ _ (pairs_none hΨ p R)

variable [CharZero k] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

/-- **Local systems over `R` are maps out of the points and the rational point.** -/
theorem isWeakEquivalence_indexValues (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    HigherCat.IsWeakEquivalence (indexValues hΨ p R (Z := Z)) := by
  have := animatedAlgebras.quasicategory k
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_precomp_pairs hΨ p R hT Z.property)

omit [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CharZero k] in
/-- **Classes of rigidified local systems over `R`** map onto the classes of local systems with
the value of the section at the rational point. -/
theorem exists_mapπ₀_fibre_rigidified_eq_iff
    (c : SSet.π₀ (pullback (mappingFibration (schemeDeRham X).obj Z.obj).hom
      (SSet.const (X := Δ[0]) (vertex R)))) :
    (∃ d, SSet.mapπ₀ (SSet.pullbackFibreMap
        (pathFibreProduct.fst (evalSection (pointSection p) Z.obj) e).left (Over.w _)
        (SSet.const (X := Δ[0]) (vertex R))) d = c) ↔
      SSet.mapπ₀ (SSet.pullbackFibreMap (evalSection (pointSection p) Z.obj).left
          (Over.w (evalSection (pointSection p) Z.obj)) (SSet.const (X := Δ[0]) (vertex R))) c =
        SSet.π₀.mk (SSet.yonedaEquiv (sectionVertex R e)) := by
  have := animatedAlgebras.quasicategory k
  have hS : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have := fibration_pullbackFibreMap_evalSection (vertex R) (pointSection p) Z.property
  have := InfinityCat.kanComplex_fibre_of_leftFibration Z.property (vertex R)
  let u₀ : Δ[0] ⟶ pullback (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
      (SSet.const (X := Δ[0]) (vertex R)) :=
    pullback.lift (SSet.const (vertex R)) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (pullback.snd (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
      (SSet.const (X := Δ[0]) (vertex R))) := pullback_snd_iso_of_left_iso _ _
  obtain ⟨G, hG, hGf⟩ := pathFibreProduct.exists_isWeakEquivalence_fibre
    (evalSection (pointSection p) Z.obj) e (leftFibrations_hom Z.property) hS Z.property (vertex R)
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      ((HigherCat.isWeakEquivalence_of_isIso (pullback.snd _ _)).comp
        HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)) u₀
  have hy : u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R)) =
      sectionVertex R e := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [u₀, sectionVertex, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact SSet.const_comp _ _
  have hG' := congrArg SSet.mapπ₀ hGf
  refine Iff.trans ?_ ((HigherCat.exists_mapπ₀_pullback_fst_eq_iff (c := c)).trans
    (iff_of_eq (congrArg (fun y => _ = SSet.π₀.mk (SSet.yonedaEquiv y)) hy)))
  refine ⟨fun ⟨d, hd⟩ => ?_, fun ⟨d, hd⟩ => ⟨SSet.mapπ₀ G d, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := hG.bijective_mapπ₀.2 d
    exact ⟨d, by rw [← hd, ← hG', SSet.mapπ₀_comp_apply]⟩
  · rw [← hd, ← hG', SSet.mapπ₀_comp_apply]

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

include hΨ in
/-- **Rigidified local systems over `R` with no automorphisms.** -/
theorem loops_and_injective_fibre_rigidified (hT : InfinityCat.IsEquivalence (toAnimated k))
    (ψ : (torsors k H).animatedPoints ⟶ Z.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (torsorValue A ψ))
    (he : SSet.π₀.mk (SSet.yonedaEquiv (ProjectiveLine.trivialVertex H R ≫ torsorValue R ψ)) =
      SSet.π₀.mk (SSet.yonedaEquiv (sectionVertex R e)))
    (hthin : ∀ (s s' : Index Ψ p ⥤ LocallyTrivialTorsor k H)
      (hs : s ⋙ LocallyTrivialTorsor.forget k H = values Ψ p R)
      (hs' : s' ⋙ LocallyTrivialTorsor.forget k H = values Ψ p R)
      (h : s.obj (ratIndex Ψ p) = ProjectiveLine.trivialPoint H R)
      (h' : s'.obj (ratIndex Ψ p) = ProjectiveLine.trivialPoint H R) (f g : s ⟶ s'),
      (∀ i, (LocallyTrivialTorsor.forget k H).map (f.app i) =
        eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) →
      (∀ i, (LocallyTrivialTorsor.forget k H).map (g.app i) =
        eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) →
      f.app (ratIndex Ψ p) = eqToHom (h.trans h'.symm) →
      g.app (ratIndex Ψ p) = eqToHom (h.trans h'.symm) → f = g)
    (hadj : ∀ (s s' : Index Ψ p ⥤ LocallyTrivialTorsor k H)
      (hs : s ⋙ LocallyTrivialTorsor.forget k H = values Ψ p R)
      (hs' : s' ⋙ LocallyTrivialTorsor.forget k H = values Ψ p R)
      (h : s.obj (ratIndex Ψ p) = ProjectiveLine.trivialPoint H R)
      (h' : s'.obj (ratIndex Ψ p) = ProjectiveLine.trivialPoint H R) (f : s ⟶ s'),
      (∀ i, (LocallyTrivialTorsor.forget k H).map (f.app i) =
        eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) →
      ∃ g : s ⟶ s', (∀ i, (LocallyTrivialTorsor.forget k H).map (g.app i) =
        eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) ∧
        g.app (ratIndex Ψ p) = eqToHom (h.trans h'.symm)) :
    (∀ z : Δ[0] ⟶ pullback (pathFibreProduct (evalSection (pointSection p) Z.obj) e).hom
        (SSet.const (X := Δ[0]) (vertex R)),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) ∧
    Function.Injective (SSet.mapπ₀ (SSet.pullbackFibreMap
        (pathFibreProduct.fst (evalSection (pointSection p) Z.obj) e).left (Over.w _)
        (SSet.const (X := Δ[0]) (vertex R)))) := by
  have := animatedAlgebras.quasicategory k
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have hW : leftFibrations Z.obj.hom := Z.property
  have hS : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have := fibration_pullbackFibreMap_evalSection (vertex R) (pointSection p) hW
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (leftFibrations_hom (N := (schemeDeRham X).obj) hW) (vertex R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW (vertex R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom (evalSection (pointSection p) Z.obj) e
      (leftFibrations_hom (N := (schemeDeRham X).obj) hW) hS hW) (vertex R)
  -- the fibre is a strict fibre of evaluation
  let u₀ : Δ[0] ⟶ pullback (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
      (SSet.const (X := Δ[0]) (vertex R)) :=
    pullback.lift (SSet.const (vertex R)) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (pullback.snd (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
      (SSet.const (X := Δ[0]) (vertex R))) := pullback_snd_iso_of_left_iso _ _
  obtain ⟨G, hG, hGf⟩ := pathFibreProduct.exists_isWeakEquivalence_fibre
    (evalSection (pointSection p) Z.obj) e (leftFibrations_hom hW) hS hW (vertex R)
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      ((HigherCat.isWeakEquivalence_of_isIso (pullback.snd _ _)).comp
        HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)) u₀
  have hy : u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R)) =
      sectionVertex R e := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [u₀, sectionVertex, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact SSet.const_comp _ _
  suffices h : (∀ z : Δ[0] ⟶ pullback (SSet.pullbackFibreMap
        (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
        (SSet.const (X := Δ[0]) (vertex R)))
        (u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R))),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) ∧
      Function.Injective (SSet.mapπ₀ (pullback.fst (SSet.pullbackFibreMap
        (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
        (SSet.const (X := Δ[0]) (vertex R)))
        (u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R))))) by
    have : SSet.KanComplex (pullback (SSet.pullbackFibreMap
        (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
        (SSet.const (X := Δ[0]) (vertex R)))
        (u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R)))) := by
      have : Fibration (pullback.snd (SSet.pullbackFibreMap
          (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
          (SSet.const (X := Δ[0]) (vertex R)))
          (u₀ ≫ SSet.pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) (vertex R)))) :=
        HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
      exact CobordismProgram.kanComplex_of_fibration (pullback.snd _ _)
    refine ⟨HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hG h.1, ?_⟩
    have h₂ := h.2
    rw [← hGf] at h₂
    exact (Function.Injective.of_comp_iff' _ hG.bijective_mapπ₀).1
      fun a b hab => h₂ (by simpa only [SSet.mapπ₀_comp_apply, Function.comp_apply] using hab)
  refine Eq.mpr (congrArg (fun y ↦ (∀ z : Δ[0] ⟶ pullback (SSet.pullbackFibreMap
      (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
      (SSet.const (X := Δ[0]) (vertex R))) y,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) ∧
    Function.Injective (SSet.mapπ₀ (pullback.fst (SSet.pullbackFibreMap
      (evalSection (pointSection p) Z.obj).left (Over.w (evalSection (pointSection p) Z.obj))
      (SSet.const (X := Δ[0]) (vertex R))) y))) hy) ?_
  -- maps out of the points into the prestack, then into the torsors
  let w := animatedAlgebras.ofAlgebraFunctor k
  let D := values Ψ p R
  let q := (torsors k H).pointsProjection
  have hq : leftFibrations q := (torsors k H).leftFibrations_pointsProjection
  let E := mapOver.restrictVertex (nerveMap D ≫ w) Z.obj.hom _
    (ratIndex_values_ofAlgebraFunctor (Ψ := Ψ) p R)
  let E' := mapOver.restrictVertex (nerveMap D) q _ (ProjectiveLine.ratIndex_values R p)
  have := hW.fibration_restrictVertex _ _ (ratIndex_values_ofAlgebraFunctor (Ψ := Ψ) p R)
  have := hq.fibration_restrictVertex _ _ (ProjectiveLine.ratIndex_values (Ψ := Ψ) R p)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hq (nerveEquiv.symm R)
  have := hW.kanComplex_mapOver (nerveMap D ≫ w)
  have := hq.kanComplex_mapOver (nerveMap D)
  have h₁ := HigherCat.loops_and_injective_pullback_iff_of_map (f' := E)
    (isWeakEquivalence_indexValues hΨ p R (Z := Z) hT) (HigherCat.isWeakEquivalence_id _)
    ((Category.comp_id _).trans (indexValues_evalSection hΨ p R).symm)
    (y := sectionVertex R e) (y' := sectionVertex R e)
    (congrArg (fun m ↦ SSet.π₀.mk (SSet.yonedaEquiv m)) (Category.comp_id _))
  rw [h₁.1, h₁.2]
  have hev : (mapOver.ev (nerveMap D) q ≫ ψ.left) ≫ Z.obj.hom = fst _ _ ≫ nerveMap D ≫ w :=
    (Category.assoc _ _ _).trans ((congrArg (mapOver.ev _ _ ≫ ·) (Over.w ψ)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w) (mapOver.ev_comp _ _)).trans (Category.assoc _ _ _))))
  have h₂ := HigherCat.loops_and_injective_pullback_iff_of_map (f := E') (f' := E)
    (TorsorValues.isWeakEquivalence_curry_ev_comp ψ hψ (nerveMap D) hev) (hψ R)
    (mapOver.restrictVertex_comp_map (nerveMap D) q _ (ProjectiveLine.ratIndex_values R p)
      Z.obj.hom ψ.left (Over.w ψ) (ratIndex_values_ofAlgebraFunctor p R)
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm) hev)
    (y := ProjectiveLine.trivialVertex H R) (y' := sectionVertex R e) he
  rw [← h₂.1, ← h₂.2]
  have hx : ProjectiveLine.trivialVertex H R ≫ pullback.fst q _ =
      SSet.const (nerveEquiv.symm (ProjectiveLine.trivialPoint H R)) :=
    pullback.lift_fst _ _ _
  have : SSet.KanComplex (mapOver (nerveMap D) (nerveMap (LocallyTrivialTorsor.forget k H))) :=
    hq.kanComplex_mapOver _
  exact ⟨isWeakEquivalence_toUnit_loops_fibre_restrictVertex
      (p := LocallyTrivialTorsor.forget k H) (D := D) (ProjectiveLine.ratIndex_values R p) hx hthin,
    injective_mapπ₀_fibre_restrictVertex
      (p := LocallyTrivialTorsor.forget k H) (D := D) (ProjectiveLine.ratIndex_values R p) hx hadj⟩

end SatakeTheory.RankOne.LanglandsStatement

end
