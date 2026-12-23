import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.ProductValues
import Canon.Lemmas.InfinityCat.Proofs.PointedObjectsInitial
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GeneratedLifts
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.GeneratedColimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallPoints

/-!
# Families of small infinity-categories with points

The objects of a family of small infinity-categories are the families of objects of its members.
Along a coCartesian edge of pointed families every object comes from one over the source: up to an
equivalence the functor is the projection to the product of some of the members, and the others have
points.  Every object of a colimit comes from a member of the diagram.

## Main results

* `Supplements.hasGeneratedLifts_pointedFamilies`: all this.
* `Supplements.hasGeneratedLifts_smallObjects`: the same with the opposite arrows.
-/

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace Supplements

/-- CoCartesian edges of the left part of a coCartesian fibration are coCartesian in the base. -/
theorem isCoCartesianEdge_app_leftPart {V W : SSet.{1}} {w : W ⟶ V}
    (hw : IsCoCartesianFibration w) {q : V ⟶ NFin.{1}} (hq : IsCoCartesianFibration q)
    {e : (Straightening.leftPart w : SSet.{1}) _⦋1⦌}
    (he : IsCoCartesianEdge (((Straightening.leftPart w).ι ≫ w) ≫ q) e) :
    IsCoCartesianEdge q (((Straightening.leftPart w).ι ≫ w).app _ e) :=
  isCoCartesianEdge_app_of_leftFibrations hq
    (leftFibrations_of_forall_isCoCartesianEdge (Straightening.isCoCartesianFibration_leftPart hw)
      (Straightening.isCoCartesianEdge_leftPart hw)) e he

/-- CoCartesian edges of pointed families are coCartesian among all families. -/
theorem isCoCartesianEdge_pointedFamiliesProj {e : pointedFamilies _⦋1⦌}
    (he : IsCoCartesianEdge (pointedFamiliesProj ≫ CatInftyTimes.proj) e) :
    IsCoCartesianEdge CatInftyTimes.proj (pointedFamiliesProj.app _ e) :=
  isCoCartesianEdge_app_leftPart (isCoCartesianFibration_catElementsProj
    (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)) CatInftyTimes.isCoCartesianFibration_proj he

section Composites

variable {A B : SSet.{2}} (R : A ⟶ B) (Q : B ⟶ CatInfty.{1}) {x : A _⦋0⦌}

/-- The functors of edges under a composite are jointly an equivalence. -/
theorem isEquivalence_pi_comp {n : ℕ} {y : Fin n → A _⦋0⦌} (e : ∀ i, Edge x (y i))
    (h : InfinityCat.IsEquivalence (Limits.Pi.lift fun i =>
      (CatInfty.functor (((e i).map R).map Q)).hom)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift fun i =>
      (CatInfty.functor ((e i).map (R ≫ Q))).hom) :=
  h

/-- What the functor of an edge reaches under a composite. -/
theorem isReached_comp {y : A _⦋0⦌} (e : Edge x y)
    (h : ∀ _ : (CatInfty.obj (Q.app _ (R.app _ x))).obj _⦋0⦌, ∀ c,
      CatInfty.IsReached ((e.map R).map Q) c)
    (hv : Nonempty ((CatInfty.obj ((R ≫ Q).app _ x)).obj _⦋0⦌))
    (c : (CatInfty.obj ((R ≫ Q).app _ y)).obj _⦋0⦌) : CatInfty.IsReached (e.map (R ≫ Q)) c :=
  hv.elim fun v => h v c

end Composites

section Criterion

variable {V X : SSet.{1}} [Quasicategory V] {D D' : SSet.uliftFunctor.{2}.obj V ⟶ CatInfty.{1}}
  {q : V ⟶ NFin.{1}} {U : X ⟶ V}

omit [Quasicategory V] in
/-- The functors of a family stay jointly an equivalence. -/
theorem isEquivalence_pi_of_functor (hD : KeepsReached D D') {n : ℕ} {x : V _⦋0⦌}
    {y : Fin n → V _⦋0⦌} (a : ∀ i, Edge x (y i))
    (h : InfinityCat.IsEquivalence (Limits.Pi.lift fun i =>
      (CatInfty.functor ((Ulift.edgeUp (a i)).map D)).hom))
    {F : ∀ i, (fibre (catElements.proj D') x : SSet.{1}) ⟶
      fibre (catElements.proj D') (y i)}
    (hF : ∀ i, IsAssociatedFunctor (catElements.proj D') (a i) (F i)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift F) :=
  isEquivalence_pi_lift_of_functor _ _ (hD.isEquivalence_pi _ h) hF

/-- An element comes from the source of an edge whose functor reaches all objects. -/
theorem exists_isCoCartesianEdge_of_forall_isReached (hD : KeepsReached D D') {x z : V _⦋0⦌}
    (a : Edge x z) (h : ∀ c, CatInfty.IsReached ((Ulift.edgeUp a).map D) c)
    {y : (catElements D') _⦋0⦌} (hy : (catElements.proj D').app _ y = z) :
    ∃ ε : (catElements D') _⦋1⦌, IsCoCartesianEdge (catElements.proj D') ε ∧
      (catElements.proj D').app _ ε = a.edge ∧ (catElements D').δ 0 ε = y := by
  obtain ⟨c₂, h₂⟩ := exists_object_of_element _ hy
  obtain ⟨c₁, h₁⟩ := hD.exists_isReached c₂
  exact h₂ a (h₁ _ (h c₁))

/-- **A criterion for generated objects.** -/
theorem hasGeneratedLifts_of_isReached (hD : KeepsReached D D') {σ : CatInfty.{0} ⟶ V} [Mono σ]
    (hU : leftFibrations U) (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge (U ≫ q) e →
      IsCoCartesianEdge q (U.app _ e))
    (hp : ∀ {n : ℕ} {x : V _⦋0⦌}, q.app _ x = NFin.pt n → ∀ {y : Fin n → V _⦋0⦌}
      (a : ∀ i, Edge x (y i)), (∀ i, IsCoCartesianEdge q (a i).edge) →
        (∀ i, q.app _ (a i).edge = (NFin.rho n i).edge) →
          InfinityCat.IsEquivalence (Limits.Pi.lift fun i =>
            (CatInfty.functor ((Ulift.edgeUp (a i)).map D)).hom))
    (hr : ∀ {x y : V _⦋0⦌} (a : Edge x y), IsCoCartesianEdge q a.edge →
      Nonempty ((CatInfty.obj (D.app _ ⟨x⟩)).obj _⦋0⦌) →
        ∀ c, CatInfty.IsReached ((Ulift.edgeUp a).map D) c)
    (hv : ∀ x : X _⦋0⦌, Nonempty ((CatInfty.obj (D.app _ ⟨U.app _ x⟩)).obj _⦋0⦌))
    (hs : ∀ (m : CatInfty.{0} _⦋0⦌) (c' : (CatInfty.obj (D.app _ ⟨σ.app _ m⟩)).obj _⦋0⦌),
      ∃ c : (CatInfty.obj m).obj _⦋0⦌, ∀ {x : CatInfty.{0} _⦋0⦌} (e : Edge x m),
        CatInfty.IsReached e c → CatInfty.IsReached ((Ulift.edgeUp (e.map σ)).map D) c')
    (hσ : σ ≫ q = SSet.const (NFin.pt 1))
    (hρ : ∃ ρ : (fibre q (NFin.pt 1) : SSet.{1}) ⟶ CatInfty.{0}, ρ ≫ σ = (fibre q (NFin.pt 1)).ι)
    (hi : ∃ i : (fibre (U ≫ q) (NFin.pt 1) : SSet.{1}) _⦋0⦌, IsStronglyInitial i) :
    HasGeneratedLifts (U ≫ q) U (catElements.proj D') where
  isCoCartesianFibration := isCoCartesianFibration_catElementsProj _
  isEquivalence_pi hx _ e he hr _ hF := isEquivalence_pi_of_functor hD (fun i => (e i).map U)
    (hp hx (fun i => (e i).map U) (fun i => hc _ (he i)) hr) hF
  exists_of_isCoCartesianEdge {e} he _ hy := exists_isCoCartesianEdge_of_forall_isReached hD
    ((Edge.mk' e).map U) (hr _ (hc _ he) (hv _)) hy
  exists_of_isColimitCocone k₀ _ _ hx _ hy :=
    exists_isCoCartesianEdge_of_isColimitCocone hD hs hU hσ hρ hi.choose_spec k₀ hx hy

end Criterion

/-- Small infinity-categories go to products in the next universe. -/
theorem isEquivalence_pi_raise_product {n : ℕ} {x : CatInftyTimes.{0} _⦋0⦌}
    (hx : CatInftyTimes.proj.app _ x = NFin.pt n) {y : Fin n → CatInftyTimes.{0} _⦋0⦌}
    (a : ∀ i, Edge x (y i)) (ha : ∀ i, IsCoCartesianEdge CatInftyTimes.proj (a i).edge)
    (hr : ∀ i, CatInftyTimes.proj.app _ (a i).edge = (NFin.rho n i).edge) :
    InfinityCat.IsEquivalence (Limits.Pi.lift fun i => (CatInfty.functor
      ((Ulift.edgeUp (a i)).map (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product))).hom) :=
  isEquivalence_pi_comp _ _ (fun i => Ulift.edgeUp (a i))
    (CatInftyTimes.isEquivalence_pi_functor_raise hx a ha hr)

/-- The functors of coCartesian edges out of pointed families reach all objects. -/
theorem isReached_raise_product {x y : CatInftyTimes.{0} _⦋0⦌} (a : Edge x y)
    (ha : IsCoCartesianEdge CatInftyTimes.proj a.edge) (hv : Nonempty ((CatInfty.obj
      ((CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app _ ⟨x⟩)).obj _⦋0⦌))
    (c : (CatInfty.obj ((CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app _ ⟨y⟩)).obj _⦋0⦌) :
    CatInfty.IsReached ((Ulift.edgeUp a).map (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)) c :=
  isReached_comp _ _ (Ulift.edgeUp a) (CatInftyTimes.isReached_product
    (e := (Ulift.edgeUp a).map CatInftyTimes.raise.{0})
      (CatInftyTimes.isCoCartesianEdge_raise ha)) hv c

/-- The values at pointed families have objects. -/
theorem nonempty_of_leftPart {K : SSet.{1}} (D : SSet.uliftFunctor.{2}.obj K ⟶ CatInfty.{1})
    (x : (Straightening.leftPart (catElements.proj D) : SSet.{1}) _⦋0⦌) :
    Nonempty ((CatInfty.obj (D.app _ ⟨((Straightening.leftPart (catElements.proj D)).ι ≫
      catElements.proj D).app _ x⟩)).obj _⦋0⦌) :=
  nonempty_object_of_element D (y := x.1) rfl

/-- There is an initial pointed object. -/
theorem exists_isStronglyInitial_of_isPointedObjects {V W : SSet.{1}} {q : V ⟶ NFin.{1}}
    {q' : W ⟶ NFin.{1}} {U : W ⟶ V} (h : IsPointedObjects q q' U) :
    ∃ i : (fibre q' (NFin.pt 1) : SSet.{1}) _⦋0⦌, IsStronglyInitial i := by
  obtain ⟨-, -, -, -, -, i, -, -, -, hi⟩ := h
  exact ⟨i, hi⟩

/-- There is an initial pointed infinity-category. -/
theorem exists_isStronglyInitial_pointed :
    ∃ i : (fibre (pointedFamiliesProj ≫ CatInftyTimes.proj) (NFin.pt 1) : SSet.{1}) _⦋0⦌,
      IsStronglyInitial i :=
  exists_isStronglyInitial_of_isPointedObjects isPointedObjects_pointedFamilies

/-- The objects of a diagram that keeps what products reach are generated. -/
theorem hasGeneratedLifts_of_keepsReached
    {D : SSet.uliftFunctor.{2}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}}
    (hD : KeepsReached (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product) D) :
    HasGeneratedLifts (pointedFamiliesProj ≫ CatInftyTimes.proj) pointedFamiliesProj
      (catElements.proj D) :=
  hasGeneratedLifts_of_isReached hD (leftFibrations_leftPart _)
    (fun _ => isCoCartesianEdge_pointedFamiliesProj) isEquivalence_pi_raise_product
      isReached_raise_product (nonempty_of_leftPart _) (fun _ => exists_isReached_single)
        single_comp_proj exists_singleMember exists_isStronglyInitial_pointed

/-- **The objects of pointed small infinity-categories are generated** under products and
colimits. -/
theorem hasGeneratedLifts_pointedFamilies :
    HasGeneratedLifts (pointedFamiliesProj ≫ CatInftyTimes.proj) pointedFamiliesProj
      smallPointsProj :=
  hasGeneratedLifts_of_keepsReached (KeepsReached.refl _)

/-- **The same with the opposite arrows.** -/
theorem hasGeneratedLifts_smallObjects {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T) :
    HasGeneratedLifts (pointedFamiliesProj ≫ CatInftyTimes.proj) pointedFamiliesProj
      (smallObjectsProj T) :=
  hasGeneratedLifts_of_keepsReached (hT.keepsReached _ _)

end Supplements

end
