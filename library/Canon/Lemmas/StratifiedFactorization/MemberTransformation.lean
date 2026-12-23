/-
The transformation from families of objects over singular manifolds to their members.
-/
import Canon.Lemmas.StratifiedFactorization.MemberFibre
import Canon.Lemmas.Topology.Conical.FamilyCylinderMarks

/-!
# The transformation to the members

For a map `f : E ⟶ snglrNerve` the inclusion of the fibre over `⟨m⟩` of the families of objects
of `E` is joined to the map that takes the member of index `i` by a cylinder over `ρ^i`.  A
marked member of the cylinder follows one member of the family and has its lift.

## Main results

* `BManifold.familyTransformation` and its ends
* `BManifold.familyTransformation_comp_proj`
* `BManifold.isAssociatedFunctor_familyMember`, `BManifold.segal_familyProj`
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve} {m : ℕ} {d k : SimplexCategoryᵒᵖ}

/-- The cylinder of a simplex of families commutes with simplicial operators. -/
theorem map_cylData_eq {σ : snglrTensorNerve.obj d} (h : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) (θ : d ⟶ k)
    (h' : IsOverPt m (snglrTensorNerve.map θ σ)) :
    ((cylData h' i (t.comp θ.unop.toOrderHom.uliftMap)).functor : snglrTensorNerve.obj k) =
      snglrTensorNerve.map θ (cylData h i t).functor :=
  CoherentNerve.RetractData.functor_comap (cylData h i t) θ.unop.toOrderHom.uliftMap

/-- Which member a marking follows does not depend on the way the simplex is given. -/
theorem isUnmark_congr {σ σ' : snglrTensorNerve.obj d} {hσ : IsOverPt m σ}
    (hσ' : IsOverPt m σ') (e : σ = σ') {i : Fin m}
    {t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2} {S : snglrMarkedNerve.obj d} {j : Fin m}
    (h : IsUnmark hσ i t S j) : IsUnmark hσ' i t S j := by
  subst e
  exact h

/-- The member that a marking of the cylinder follows. -/
def unmark {σ : snglrTensorNerve.obj d} (h : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) (θ : d ⟶ k) (S : snglrMarkedNerve.obj k)
    (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ (cylData h i t).functor) :
    Fin m :=
  (exists_isUnmark (isOverPt_map h θ) i _ S
    (hS.trans (map_cylData_eq h i t θ (isOverPt_map h θ)).symm)).choose

theorem isUnmark_unmark {σ : snglrTensorNerve.obj d} (h : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) (θ : d ⟶ k) (S : snglrMarkedNerve.obj k)
    (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ (cylData h i t).functor) :
    IsUnmark (isOverPt_map h θ) i (t.comp θ.unop.toOrderHom.uliftMap) S (unmark h i t θ S hS) ∧
      snglrMarkedNerve.member.app k S =
        snglrMarkedNerve.member.app k (markAt (isOverPt_map h θ) (unmark h i t θ S hS)) :=
  (exists_isUnmark (isOverPt_map h θ) i _ S
    (hS.trans (map_cylData_eq h i t θ (isOverPt_map h θ)).symm)).choose_spec

/-- The simplex of the cylinder with the coordinate `t`. -/
def cylAt (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) :
    Members snglrMarkedNerve.forget snglrMarkedNerve.member f d :=
  ⟨(cylData h i t).functor,
    fun _ θ S hS => x.lift θ (markAt (isOverPt_map h θ) (unmark h i t θ S hS)) (forget_markAt _ _),
    fun k l θ η S hS hS' => by
      have hu : IsUnmark (isOverPt_map h (θ ≫ η)) i (t.comp (θ ≫ η).unop.toOrderHom.uliftMap)
          (snglrMarkedNerve.map η S) (unmark h i t θ S hS) :=
        isUnmark_congr _ (Functor.map_comp_apply snglrTensorNerve θ η x.base).symm
          ((isUnmark_unmark h i t θ S hS).1.map η (isOverPt_map (isOverPt_map h θ) η))
      have hj := (isUnmark_unmark h i t (θ ≫ η) _ hS').1.eq hu
      have e : snglrMarkedNerve.map η (markAt (isOverPt_map h θ) (unmark h i t θ S hS)) =
          markAt (isOverPt_map h (θ ≫ η)) (unmark h i t (θ ≫ η) _ hS') := by
        rw [map_markAt η (isOverPt_map h θ) (isOverPt_map (isOverPt_map h θ) η), hj]
        exact markAt_congr (Functor.map_comp_apply snglrTensorNerve θ η x.base).symm _ _ _
      refine Eq.trans ?_ (x.natural θ η _ (forget_markAt _ _)
        ((congrArg _ e).trans (forget_markAt _ _)))
      exact lift_eq_of_eq rfl e.symm _ _,
    fun k θ S hS => (x.over θ _ (forget_markAt _ _)).trans (isUnmark_unmark h i t θ S hS).2.symm⟩

/-- The cylinder is natural in the simplex. -/
theorem restrict_cylAt (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2)
    (η : d ⟶ k) (h' : IsOverPt m (x.restrict η).base) :
    cylAt (x.restrict η) h' i (t.comp η.unop.toOrderHom.uliftMap) = (cylAt x h i t).restrict η := by
  refine Members.ext' (map_cylData_eq h i t η h') fun l θ S hS hS' => ?_
  show x.lift (η ≫ θ) (markAt (isOverPt_map h' θ) (unmark h' i _ θ S hS)) _ =
    x.lift (η ≫ θ) (markAt (isOverPt_map h (η ≫ θ)) (unmark h i t (η ≫ θ) S _)) _
  have e := (Functor.map_comp_apply snglrTensorNerve η θ x.base).symm
  have hu : IsUnmark (isOverPt_map h (η ≫ θ)) i (t.comp (η ≫ θ).unop.toOrderHom.uliftMap) S
      (unmark h' i _ θ S hS) :=
    isUnmark_congr _ e (isUnmark_unmark h' i _ θ S hS).1
  refine lift_eq_of_eq rfl ?_ _ _
  rw [hu.eq (isUnmark_unmark h i t (η ≫ θ) S
    (hS'.trans (Functor.map_comp_apply snglrTensorNerve η θ _).symm)).1]
  exact markAt_congr e _ _ _

/-- At coordinate `0` the cylinder has the family. -/
theorem cylAt_zero (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) : cylAt x h i (OrderHom.const _ 0) = x := by
  refine Members.ext' (cylData_functor_zero h i) fun k θ S hS hS' => ?_
  exact lift_eq_of_eq rfl
    ((isUnmark_unmark h i (OrderHom.const _ 0) θ S hS).1.markAt_eq hS') _ hS'

/-- At coordinate `1` the cylinder has the member. -/
theorem cylAt_one (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) : cylAt x h i (OrderHom.const _ 1) = memberAt x h i := by
  refine Members.ext' rfl fun k θ S hS hS' => ?_
  exact lift_eq_of_eq rfl (congrArg (markAt (isOverPt_map h θ))
    (isUnmark_unmark h i (OrderHom.const _ 1) θ S hS).1.eq_const_one) _ _

variable (f)

/-- The transformation from the fibre over `⟨m⟩` to the members of index `i`. -/
def familyTransformation (m : ℕ) (i : Fin m) :
    (fibre (familyProj f) (NFin.pt m) : SSet.{1}) ⊗ Δ[1] ⟶
      alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f where
  app d := TypeCat.ofHom fun x => cylAt x.1.1 (isOverPt_base f x.1.2) i (coord x.2)
  naturality d k η := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact restrict_cylAt x.1.1 (isOverPt_base f x.1.2) i (coord x.2) η _

theorem ι₀_comp_familyTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ familyTransformation f m i = (fibre (familyProj f) (NFin.pt m)).ι := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact cylAt_zero x.1 (isOverPt_base f x.2) i

theorem ι₁_comp_familyTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₁ ≫ familyTransformation f m i =
      familyMember f m i ≫ (fibre (familyProj f) (NFin.pt 1)).ι := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact cylAt_one x.1 (isOverPt_base f x.2) i

/-- The underlying families of a simplex over `⟨m⟩`. -/
def fibreBase (m : ℕ) :
    (fibre (familyProj f) (NFin.pt m) : SSet.{1}) ⟶
      (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) where
  app _ := TypeCat.ofHom fun x => ⟨x.1.base, x.2⟩
  naturality _ _ _ := rfl

theorem familyTransformation_comp_toBase (m : ℕ) (i : Fin m) :
    familyTransformation f m i ≫ alongMembers.toBase _ _ _ =
      fibreBase f m ▷ Δ[1] ≫ memberTransformation m i :=
  rfl

/-- The transformation lies over the edge `ρ^i`. -/
theorem familyTransformation_comp_proj (m : ℕ) (i : Fin m) :
    familyTransformation f m i ≫ familyProj f =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{1} m i).edge := by
  rw [← Category.assoc, familyTransformation_comp_toBase, Category.assoc,
    memberTransformation_comp_proj]
  rfl

/-- The map that takes a member is the one along `ρ^i` if the edges to the members are
coCartesian. -/
theorem isAssociatedFunctor_familyMember (m : ℕ) (i : Fin m)
    (hc : ∀ x : (fibre (familyProj f) (NFin.pt m) : SSet.{1}) _⦋0⦌,
      IsCoCartesianEdge (familyProj f)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ familyTransformation f m i))) :
    IsAssociatedFunctor (familyProj f) (NFin.rho m i) (familyMember f m i) :=
  ⟨familyTransformation f m i, ⟨familyTransformation_comp_proj f m i, hc⟩,
    ι₀_comp_familyTransformation f m i, ι₁_comp_familyTransformation f m i⟩

/-- The Segal condition for the families of objects of `E`, when the edges to the members are
coCartesian. -/
theorem segal_familyProj [SSet.InnerFibration (familyProj f)] (m : ℕ)
    (hc : ∀ (i : Fin m) (x : (fibre (familyProj f) (NFin.pt m) : SSet.{1}) _⦋0⦌),
      IsCoCartesianEdge (familyProj f)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ familyTransformation f m i))) :
    ∃ F : Fin m → ((fibre (familyProj f) (NFin.pt m) : SSet.{1}) ⟶
        fibre (familyProj f) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (familyProj f) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) :=
  have : IsIso (Limits.Pi.lift fun i : Fin m => familyMember f m i) :=
    isIso_pi_lift_familyMember f m
  ⟨fun i => familyMember f m i, fun i => isAssociatedFunctor_familyMember f m i (hc i),
    isEquivalence_of_isIso _⟩

end BManifold

end
