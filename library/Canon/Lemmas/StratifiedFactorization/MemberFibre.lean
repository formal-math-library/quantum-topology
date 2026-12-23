/-
The members of families of objects over singular manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.Topology.Conical.FamilyMarks
import Canon.Lemmas.Topology.Conical.FamilySegal

/-!
# The members of families of objects over singular manifolds

For a map `f : E ⟶ snglrNerve` the fibre over `⟨m⟩` of the families of objects of `E` is the
`m`-fold product of the fibre over `⟨1⟩`, by the maps that take the members.  For `Mfld(B)` a
simplex over `⟨m⟩` consists of disks exactly when its members do.

## Main results

* `BManifold.familyMember`, `BManifold.isIso_pi_lift_familyMember`
* `BManifold.mem_disk_iff_familyMember`
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

variable {E : SSet.{1}} (f : E ⟶ snglrNerve)

/-- The structure map of the families of objects over singular manifolds. -/
abbrev familyProj :
    alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f ⟶ NFin.{1} :=
  alongMembers.toBase _ _ _ ≫ snglrTensorNerve.proj

variable {f} {m : ℕ} {d k : SimplexCategoryᵒᵖ}

/-- A restriction of a simplex over `⟨m⟩` is over `⟨m⟩`. -/
theorem isOverPt_map {σ : snglrTensorNerve.obj d} (h : IsOverPt m σ) (θ : d ⟶ k) :
    IsOverPt m (snglrTensorNerve.map θ σ) :=
  h.comap θ.unop.toOrderHom.uliftMap

/-- Taking the members commutes with simplicial operators. -/
theorem map_memberSimplex_eq {σ : snglrTensorNerve.obj d} (h : IsOverPt m σ) (θ : d ⟶ k)
    (h' : IsOverPt m (snglrTensorNerve.map θ σ)) (i : Fin m) :
    (memberSimplex h' i : snglrTensorNerve.obj k) =
      snglrTensorNerve.map θ (memberSimplex h i) :=
  CoherentNerve.RetractData.functor_comap (cylData h i (OrderHom.const _ 1))
    θ.unop.toOrderHom.uliftMap

/-- Equal marked simplices have equal lifts. -/
theorem lift_eq_of_eq {x y : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d}
    (hxy : x = y) {θ : d ⟶ k} {a b : snglrMarkedNerve.obj k} (hab : a = b)
    (ha : snglrMarkedNerve.forget.app k a = snglrTensorNerve.map θ x.base)
    (hb : snglrMarkedNerve.forget.app k b = snglrTensorNerve.map θ y.base) :
    x.lift θ a ha = y.lift θ b hb := by
  subst hxy hab
  rfl

/-- The member of index `i` of a simplex of families over `⟨m⟩`. -/
def memberAt (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) :
    Members snglrMarkedNerve.forget snglrMarkedNerve.member f d :=
  ⟨memberSimplex h i,
    fun _ θ _ _ => x.lift θ (markAt (isOverPt_map h θ) i) (forget_markAt _ _),
    fun k l θ η a ha hb => by
      have e : snglrMarkedNerve.map η (markAt (isOverPt_map h θ) i) =
          markAt (isOverPt_map h (θ ≫ η)) i := by
        rw [map_markAt η (isOverPt_map h θ) (isOverPt_map (isOverPt_map h θ) η) i]
        exact markAt_congr (Functor.map_comp_apply snglrTensorNerve θ η x.base).symm _ _ i
      refine Eq.trans ?_ (x.natural θ η _ (forget_markAt _ _)
        ((congrArg _ e).trans (forget_markAt _ _)))
      exact lift_eq_of_eq rfl e.symm _ _,
    fun k θ a ha => by
      refine (x.over θ _ (forget_markAt _ _)).trans ?_
      have hb : snglrMarkedNerve.forget.app k a =
          memberSimplex (isOverPt_map h θ) i :=
        ha.trans (map_memberSimplex_eq h θ _ i).symm
      obtain ⟨j, hj, -⟩ := existsUnique_markAt (isOverPt_memberSimplex _ i) a hb
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [← hj, member_markAt_memberSimplex]⟩

theorem memberAt_base (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) : (memberAt x h i).base = memberSimplex h i :=
  rfl

/-- The lifts of a member are those of the marking. -/
theorem memberAt_lift (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) (θ : d ⟶ k) (a : snglrMarkedNerve.obj k)
    (ha : snglrMarkedNerve.forget.app k a = snglrTensorNerve.map θ (memberAt x h i).base) :
    (memberAt x h i).lift θ a ha = x.lift θ (markAt (isOverPt_map h θ) i) (forget_markAt _ _) :=
  rfl

/-- Taking a member is natural in the simplex. -/
theorem restrict_memberAt (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (h : IsOverPt m x.base) (i : Fin m) (η : d ⟶ k)
    (h' : IsOverPt m (x.restrict η).base) :
    memberAt (x.restrict η) h' i = (memberAt x h i).restrict η := by
  refine Members.ext' (map_memberSimplex_eq h η h' i) fun l θ a ha hb => ?_
  show x.lift (η ≫ θ) (markAt (isOverPt_map h' θ) i) _ =
    x.lift (η ≫ θ) (markAt (isOverPt_map h (η ≫ θ)) i) _
  exact lift_eq_of_eq rfl
    (markAt_congr (Functor.map_comp_apply snglrTensorNerve η θ x.base).symm _ _ i) _ _

/-- Simplices over `⟨m⟩` with the same members are equal. -/
theorem eq_of_memberAt_eq {x y : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d}
    (hx : IsOverPt m x.base) (hy : IsOverPt m y.base)
    (h : ∀ i, memberAt x hx i = memberAt y hy i) : x = y := by
  refine Members.ext' (eq_of_memberSimplex_eq hx hy fun i => congrArg Members.base (h i))
    fun k θ a ha hb => ?_
  obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_map hx θ) a ha
  obtain ⟨j, hj, -⟩ := existsUnique_markAt (isOverPt_map hy θ) a hb
  obtain rfl : i = j := by
    have e : snglrTensorNerve.map θ x.base = snglrTensorNerve.map θ y.base := ha.symm.trans hb
    refine markAt_injective (isOverPt_map hy θ) ?_
    rw [hj, ← hi]
    exact (markAt_congr e _ _ i).symm
  have hm := forget_markAt (isOverPt_memberSimplex (isOverPt_map hx θ) i) (0 : Fin 1)
  refine (lift_eq_of_eq rfl hi.symm ha (forget_markAt _ _)).trans ?_
  refine Eq.trans ?_ (lift_eq_of_eq rfl hj (forget_markAt _ _) hb)
  rw [← memberAt_lift x hx i θ _ (hm.trans (map_memberSimplex_eq hx θ _ i))]
  refine (lift_eq_of_eq (h i) rfl _ ((hm.trans (map_memberSimplex_eq hx θ _ i)).trans
    (congrArg (fun z => snglrTensorNerve.map θ (Members.base z)) (h i)))).trans ?_
  exact memberAt_lift y hy i θ _ _

/-- Simplices over `⟨1⟩` are the members of one over `⟨m⟩`. -/
theorem exists_memberAt_eq
    (z : Fin m → Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
    (hz : ∀ i, IsOverPt 1 (z i).base) :
    ∃ (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
      (hx : IsOverPt m x.base), ∀ i, memberAt x hx i = z i := by
  obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).base) hz
  have hbase : ∀ i {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k),
      snglrMarkedNerve.forget.app k (markAt (isOverPt_map (hz i) θ) 0) =
        snglrTensorNerve.map θ (z i).base := fun i k θ => forget_markAt _ _
  let idx : ∀ {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k) (a : snglrMarkedNerve.obj k),
      snglrMarkedNerve.forget.app k a = snglrTensorNerve.map θ σ → Fin m := fun θ a ha =>
    (existsUnique_markAt (isOverPt_map hσ θ) a ha).choose
  have hidx : ∀ {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k) (a : snglrMarkedNerve.obj k) ha,
      markAt (isOverPt_map hσ θ) (idx θ a ha) = a := fun θ a ha =>
    (existsUnique_markAt (isOverPt_map hσ θ) a ha).choose_spec.1
  let x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d :=
    ⟨σ, fun k θ a ha => (z (idx θ a ha)).lift θ _ (hbase _ θ),
      fun k l θ η a ha hb => by
        have hi : idx (θ ≫ η) (snglrMarkedNerve.map η a) hb = idx θ a ha := by
          refine markAt_injective (isOverPt_map hσ (θ ≫ η)) ?_
          refine (hidx _ _ hb).trans ?_
          conv_lhs => rw [← hidx θ a ha]
          rw [map_markAt η (isOverPt_map hσ θ) (isOverPt_map (isOverPt_map hσ θ) η)]
          exact markAt_congr (Functor.map_comp_apply snglrTensorNerve θ η σ).symm _ _ _
        show (z (idx (θ ≫ η) _ hb)).lift (θ ≫ η) _ _ = E.map η ((z (idx θ a ha)).lift θ _ _)
        rw [hi]
        generalize idx θ a ha = i
        have e : snglrMarkedNerve.map η (markAt (isOverPt_map (hz i) θ) 0) =
            markAt (isOverPt_map (hz i) (θ ≫ η)) 0 := by
          rw [map_markAt η (isOverPt_map (hz i) θ) (isOverPt_map (isOverPt_map (hz i) θ) η)]
          exact markAt_congr (Functor.map_comp_apply snglrTensorNerve θ η (z i).base).symm _ _ _
        refine Eq.trans ?_ ((z i).natural θ η _ (hbase i θ)
          ((congrArg _ e).trans (hbase i (θ ≫ η))))
        exact lift_eq_of_eq rfl e.symm _ _,
      fun k θ a ha => by
        refine ((z _).over θ _ (hbase _ θ)).trans ?_
        conv_rhs => rw [← hidx θ a ha]
        generalize idx θ a ha = i
        refine Eq.trans ?_ (member_markAt_memberSimplex (isOverPt_map hσ θ) i)
        refine congrArg _ (markAt_congr ?_ _ _ _)
        exact ((map_memberSimplex_eq hσ θ _ i).trans (congrArg _ (hτ i))).symm⟩
  refine ⟨x, hσ, fun i => Members.ext' (hτ i) fun k θ a ha hb => ?_⟩
  show (z (idx θ (markAt (isOverPt_map hσ θ) i) (forget_markAt _ _))).lift θ
    (markAt (isOverPt_map (hz _) θ) 0) (hbase _ θ) = (z i).lift θ a hb
  have hi : idx θ (markAt (isOverPt_map hσ θ) i) (forget_markAt _ _) = i :=
    markAt_injective _ (hidx θ _ (forget_markAt (isOverPt_map hσ θ) i))
  obtain ⟨j, hj, -⟩ := existsUnique_markAt (isOverPt_map (hz i) θ) a hb
  obtain rfl : j = 0 := Subsingleton.elim _ _
  subst hj
  exact lift_eq_of_eq (congrArg z hi)
    (markAt_congr (congrArg (fun j => snglrTensorNerve.map θ (z j).base) hi) _ _ 0) _ _

variable (f)

theorem isOverPt_base {x : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f).obj d}
    (hx : x ∈ (fibre (familyProj f) (NFin.pt m)).obj d) : IsOverPt m x.base :=
  isOverPt_of_mem hx

/-- The map that takes the member of index `i`. -/
def familyMember (m : ℕ) (i : Fin m) :
    (fibre (familyProj f) (NFin.pt m) : SSet.{1}) ⟶
      (fibre (familyProj f) (NFin.pt 1) : SSet.{1}) where
  app d := TypeCat.ofHom fun x => ⟨memberAt x.1 (isOverPt_base f x.2) i,
    mem_of_isOverPt (isOverPt_memberSimplex (isOverPt_base f x.2) i)⟩
  naturality d k η := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact restrict_memberAt x.1 (isOverPt_base f x.2) i η _

/-- The members give the fibre over `⟨m⟩` as a product. -/
theorem isIso_pi_lift_familyMember (m : ℕ) :
    IsIso (Limits.Pi.lift fun i : Fin m => familyMember f m i) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
  · exact Subtype.ext (eq_of_memberAt_eq (isOverPt_base f x.2) (isOverPt_base f y.2)
      fun i => congrArg Subtype.val (h i))
  · obtain ⟨x, hx, hxz⟩ := exists_memberAt_eq (fun i => (z i).1)
      (fun i => isOverPt_base f (z i).2)
    exact ⟨⟨x, mem_of_isOverPt hx⟩, fun i => Subtype.ext (hxz i)⟩

/-! ### Disks -/

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A family over `⟨m⟩` consists of disks exactly when its members do. -/
theorem mem_diskFamilies_iff {x : (mfldTensor B P) _⦋0⦌} (hx : IsOverPt m x.base) :
    x ∈ diskFamilies B P ↔ ∀ i, memberAt x hx i ∈ diskFamilies B P := by
  refine ⟨fun h i a ha => h (markAt (isOverPt_map hx (𝟙 _)) i) (forget_markAt _ _),
    fun h a ha => ?_⟩
  obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_map hx (𝟙 _)) a ha
  subst hi
  have hm := forget_markAt (isOverPt_memberSimplex (isOverPt_map hx (𝟙 _)) i) (0 : Fin 1)
  exact h i _ (hm.trans (map_memberSimplex_eq hx (𝟙 _) _ i))

/-- A simplex over `⟨m⟩` consists of disks exactly when its members do. -/
theorem mem_disk_iff_familyMember
    (x : (fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}).obj d) :
    x.1 ∈ (Disk B P).obj d ↔
      ∀ i, ((familyMember (forgetOn B P) m i).app d x).1 ∈ (Disk B P).obj d := by
  have hx : IsOverPt m x.1.base := isOverPt_base (forgetOn B P) x.2
  have key : ∀ v : ⦋0⦌ ⟶ d.unop, IsOverPt m ((mfldTensor B P).map v.op x.1).base :=
    fun v => isOverPt_map hx v.op
  refine ⟨fun h i v => ?_, fun h v => ?_⟩
  · refine (congrArg (· ∈ diskFamilies B P) ?_).mp ((mem_diskFamilies_iff (key v)).1 (h v) i)
    exact restrict_memberAt x.1 hx i v.op _
  · refine (mem_diskFamilies_iff (key v)).2 fun i => ?_
    refine (congrArg (· ∈ diskFamilies B P) ?_).mpr (h i v)
    exact restrict_memberAt x.1 hx i v.op _

end BManifold

end
