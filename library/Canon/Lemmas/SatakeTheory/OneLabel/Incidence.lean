import Canon.Lemmas.LanglandsSpectral.HK.Family.IncidenceLifts
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Incidences over tuples with one point

Over a tuple with values in a reduced algebra and Hecke output all whose labels have one point,
the only incidence is this point, so incidences exist and are unique over maps to the tuples all
whose vertices are such tuples.

## Main definitions and results

* `SatakeTheory.OneLabel.HasOnePoint`: the tuples with one point and Hecke output.
* `SatakeTheory.OneLabel.exists_incidence`: the incidences over maps to such tuples.
* `SatakeTheory.OneLabel.incidence_ext`: they are unique.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {M : SSet.{u + 1}}

variable (X) in
/-- A tuple over an operation with Hecke output all whose labels have one point. -/
def HasOnePoint : ObjectProperty (operationTupleFunctor X).Elements := fun e =>
  (FactorisationOperation.colour e.1.1).isHecke = true ∧ ∀ i j, e.2.down.1 i = e.2.down.1 j

/-- A reduced algebra has one point under a point of the graphs of equal points. -/
theorem eq_of_liesInGraphs [IsSeparated X.hom] {R : CommAlgCat.{u} k} [_root_.IsReduced R] {ι : Type*}
    {x : ι → (testScheme R ⟶ X)} {y : testScheme R ⟶ X} {i : ι} (hx : ∀ j, x j = x i)
    (h : LiesInGraphs (fun j => (x j).left) (𝟙 _) y.left) : y = x i := by
  have : IsReduced (testScheme R).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  refine Over.OverMorphism.ext (ext_of_fromSpecResidueField_eq _ _ X.hom Set.univ dense_univ
    (fun t _ => ?_) ((Over.w y).trans (Over.w (x i)).symm))
  obtain ⟨j, hj⟩ := h t
  simp only [Category.id_comp, hx j] at hj
  exact hj

/-- A part of a tuple with one point that has Hecke output has one point. -/
theorem HasOnePoint.of_hom {e e' : (operationTupleFunctor X).Elements} (h : HasOnePoint X e)
    (f : e ⟶ e') (hc : (FactorisationOperation.colour e'.1.1).isHecke = true) :
    HasOnePoint X e' := by
  refine ⟨hc, fun i j => ?_⟩
  rw [← f.2]
  change _ ≫ e.2.down.1 _ = _ ≫ e.2.down.1 _
  rw [h.2]

variable (X) in
/-- The incidence of a tuple with one point: that point. -/
def onePointIncidence : (HasOnePoint X).FullSubcategory ⥤
    (operationIncidenceProperty X).FullSubcategory where
  obj e := ⟨⟨e.1.1, ⟨(e.1.2.down, e.1.2.down.1 (0 : Fin _))⟩⟩, e.2.1,
    fun _ => ⟨(0 : Fin _), by simp⟩⟩
  map {e e'} f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ f.hom.1
    (congrArg ULift.up (Prod.ext (congrArg ULift.down f.hom.2) (by
      have h := congrArg (fun z => z.down.1 (0 : Fin _)) f.hom.2
      refine Eq.trans ?_ h
      exact congrArg (_ ≫ ·) (e.2.2 _ _)))))
  map_id _ := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _ rfl)

/-- The one-point incidence keeps the tuple. -/
theorem onePointIncidence_comp : onePointIncidence X ⋙ (operationIncidenceProperty X).ι ⋙
    NatTrans.mapElements (operationPairTuple X) = (HasOnePoint X).ι :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

variable (X) in
/-- The tuple of a point of the tuples. -/
def tupleAt (v : (operationTuples X).left _⦋0⦌) : (operationTupleFunctor X).Elements :=
  nerveEquiv ((LanglandsSpectral.tupleChains X).app _ v)

/-- The tuples are over reduced algebras. -/
theorem isReduced_tupleAt (v : (operationTuples X).left _⦋0⦌) :
    _root_.IsReduced (tupleAt X v).1.2 := by
  have h := congrArg (fun c => (nerveEquiv c).2) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (LanglandsSpectral.tupleChains_π X) (op ⦋0⦌)) v)
  change (tupleAt X v).1.2 = _ at h
  rw [h]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- **Incidences over tuples with one point exist.** -/
theorem exists_incidence (t : M ⟶ (operationTuples X).left)
    (ht : ∀ m, HasOnePoint X (tupleAt X (t.app _ m))) :
    ∃ ν : M ⟶ (operationIncidence X).left, ν ≫ (operationIncidence X).hom = t := by
  let T := t ≫ LanglandsSpectral.tupleChains X
  have hmem : ∀ {n : SimplexCategory} (m : M.obj (op n)) (i : Fin (n.len + 1)),
      HasOnePoint X ((T.app _ m : ComposableArrows _ _).obj i) := by
    intro n m i
    have e : (T.app _ m : ComposableArrows _ _).obj i = tupleAt X (t.app _ (vertexOf m i)) := by
      rw [← LanglandsSpectral.vertexOf_nerve, vertexOf_app]
      rfl
    exact e ▸ ht _
  let c : M ⟶ nerve (HasOnePoint X).FullSubcategory :=
    { app := fun d => ↾fun m => (HasOnePoint X).lift (T.app d m) (hmem (n := d.unop) m)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun m => by
        have e := NatTrans.naturality_apply T θ m
        change (HasOnePoint X).lift (T.app d' (M.map θ m)) _ =
          (HasOnePoint X).lift ((nerve _).map θ (T.app d m)) _
        congr 1 }
  have hc : c ≫ nerveMap (HasOnePoint X).ι = T := rfl
  have hc' : (c ≫ nerveMap (onePointIncidence X)) ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
      NatTrans.mapElements (operationPairTuple X)) = T := by
    exact Eq.trans (by rw [Category.assoc]; rfl) ((congrArg (fun F => c ≫ nerveMap F)
      (onePointIncidence_comp (X := X))).trans hc)
  refine ⟨pullback.lift (t ≫ (operationTuples X).hom) (c ≫ nerveMap (onePointIncidence X)) ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·)
      (LanglandsSpectral.tupleChains_π X).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hc'.symm).trans ((Category.assoc _ _ _).trans rfl))))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          hc')))

/-- **Incidences over tuples with one point are unique.** -/
theorem incidence_ext [IsSeparated X.hom] {f g : M ⟶ (operationIncidence X).left}
    (h : f ≫ (operationIncidence X).hom = g ≫ (operationIncidence X).hom)
    (ht : ∀ m, HasOnePoint X (tupleAt X ((f ≫ (operationIncidence X).hom).app _ m))) : f = g := by
  have key : ∀ a : M ⟶ (operationIncidence X).left,
      (a ≫ LanglandsSpectral.incidencePoints X) ≫ nerveMap (CategoryOfElements.π _) =
        (a ≫ (operationIncidence X).hom) ≫ ((operationTuples X).hom ≫ reducedChains) ≫
          nerveMap (CategoryTheory.Prod.snd _ _) := fun a => by
    simp only [Category.assoc]
    refine congrArg (a ≫ ·) ?_
    rw [← reassoc_of% LanglandsSpectral.incidencePairs_π X]
    rfl
  have ev : ∀ (a : M ⟶ (operationIncidence X).left) (m : M _⦋0⦌),
      HasOnePoint X (tupleAt X ((a ≫ (operationIncidence X).hom).app _ m)) →
      nerveEquiv ((a ≫ LanglandsSpectral.incidencePoints X).app _ m) =
        ⟨(tupleAt X ((a ≫ (operationIncidence X).hom).app _ m)).1.2,
          (tupleAt X ((a ≫ (operationIncidence X).hom).app _ m)).2.down.1 (0 : Fin _)⟩ := by
    intro a m ha
    let c := nerveEquiv ((a ≫ pullback.snd (reducedChains (k := k))
      (nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X)))).app _ m)
    have hc : tupleAt X ((a ≫ (operationIncidence X).hom).app _ m) =
        (NatTrans.mapElements (operationPairTuple X)).obj c.1 := by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (a ≫ ·) (LanglandsSpectral.incidencePairs_tuple X)) (op ⦋0⦌)) m
      exact congrArg nerveEquiv e.symm
    have hr := isReduced_tupleAt ((a ≫ (operationIncidence X).hom).app _ m)
    change (⟨c.1.1.2, c.1.2.down.2⟩ :
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) = _
    rw [hc] at ha hr ⊢
    have : _root_.IsReduced c.1.1.2 := hr
    exact congrArg (Sigma.mk c.1.1.2) (eq_of_liesInGraphs (fun j => ha.2 j _) c.2.2)
  refine LanglandsSpectral.incidence_hom_ext h (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun z => LanglandsSpectral.elements_chain_ext ?_ ?_))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((key f).trans ((congrArg (· ≫ _) h).trans (key g).symm)) d) z
  · have first : ∀ a : M ⟶ (operationIncidence X).left,
        ((a ≫ LanglandsSpectral.incidencePoints X).app d z : ComposableArrows _ _).obj 0 =
          nerveEquiv ((a ≫ LanglandsSpectral.incidencePoints X).app _
            (vertexOf z 0)) := fun a => by
      rw [← vertexOf_app]
      rfl
    refine (first f).trans (Eq.trans ?_ (first g).symm)
    rw [ev f _ (ht _), ev g _ (h ▸ ht _), h]

end SatakeTheory.OneLabel

end
