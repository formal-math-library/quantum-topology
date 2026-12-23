import Canon.Lemmas.StatementNotions.Supercohomology.ComponentClasses
import Canon.Lemmas.StatementNotions.Supercohomology.NaturalSum
import Canon.Lemmas.StatementNotions.Supercohomology.OrbitValues
import Canon.Lemmas.StatementNotions.Supercohomology.PointGroup
import Canon.Lemmas.StatementNotions.Supercohomology.WittComparison
import Canon.Lemmas.StatementNotions.Supercohomology.WittPoints

/-!
# Classes with coefficients in the Witt space, modulo those of the point

The fermionic topological orders up to Morita equivalence form the Witt space over `sVect`, the
superspace of degree four of the spectrum `sW`.  Let `h` be a functor to abelian groups whose
elements on a superspace `X` are the homotopy classes of maps from `X` to this space.  The elements
that vanish on all orbits are the supercohomology classes of `X`, as they are translates of the
classes of maps to the component of `sVect`, and every natural sum of these is that of
supercohomology.  The classifying space of a finite supergroup has one vertex, and every component
of the Witt space contains a class of the point.  So every element of `h(BG)` is the sum of a
supercohomology class and an element from the point.

## Main results

* `StatementNotions.exists_addEquiv_orbitKernel`: supercohomology as a part of `h`.
* `StatementNotions.exists_surjective_modPoint`: supercohomology modulo the point is `h(BG)` modulo
  the point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion FurtherProofs

namespace StatementNotions

/-- The space `BG` has one vertex, also after the product with the universal space. -/
noncomputable instance (S : FiniteSupergroup.{0}) :
    Unique (Superspace.Vertices (Superspace.lift.obj (classifyingSuperspace S))) where
  default := (fun _ => oneApp BZTwo.X _, ⟨(Functor.const _).obj (SingleObj.star S.carrier)⟩)
  uniq _ := Prod.ext (funext fun _ => ComposableArrows.ext₀ rfl)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

variable (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) {X Y : Superspace.{0}}

/-- The elements that vanish on all orbits. -/
noncomputable def orbitKernel (X : Superspace.{0}) : AddSubgroup (h.obj (op X)) :=
  ⨅ o : Mod.regular BZTwo.{0}.X ⟶ X, (h.map o.op).hom.ker

theorem mem_orbitKernel_iff {a : h.obj (op X)} :
    a ∈ orbitKernel h X ↔ ∀ o : Mod.regular BZTwo.{0}.X ⟶ X, h.map o.op a = 0 := by
  simp only [orbitKernel, AddSubgroup.mem_iInf]
  rfl

variable {K : Superspace.{1}} [SSet.KanComplex K.X]
  (i : h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses K)

/-- The elements are homotopy classes of maps to `K`. -/
noncomputable def classEquiv (X : Superspace.{0}) :
    h.obj (op X) ≃ SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj X) K) :=
  (i.app (op X)).toEquiv

theorem classEquiv_map (f : X ⟶ Y) (a : h.obj (op Y)) : classEquiv h i X (h.map f.op a) =
    SSet.mapπ₀ (Superspace.mapSpacePre (Superspace.lift.map f) K) (classEquiv h i Y a) :=
  congrArg (fun m => m a) (i.hom.naturality f.op)

theorem sub_mem_orbitKernel_iff {a b : h.obj (op X)} : a - b ∈ orbitKernel h X ↔
    Superspace.values (classEquiv h i X a) = Superspace.values (classEquiv h i X b) := by
  refine (mem_orbitKernel_iff h).trans (Iff.trans (forall_congr' fun o => ?_) values_eq_iff.symm)
  rw [map_sub, sub_eq_zero, ← classEquiv_map, ← classEquiv_map, (classEquiv h i _).injective.eq_iff]

variable (hK : (witt ℂ).AreEquivalent K)

include i hK

/-- The supercohomology classes are the elements that vanish on all orbits. -/
theorem exists_equiv_orbitKernel :
    ∃ J : ∀ X : Superspace.{0}, supercohomologyFour.obj (op X) ≃ orbitKernel h X,
      ∀ {X Y : Superspace.{0}} (f : X ⟶ Y) (a : supercohomologyFour.obj (op Y)),
        (J X (supercohomologyFour.map f.op a) : h.obj (op X)) = h.map f.op (J Y a).1 := by
  obtain ⟨c, hc⟩ := (Superspace.AreEquivalent.exists_component hK).1
    (WittContext.component (Delooping.context (ComplementaryLemmas.SuperFusion.smallSuper ℂ)))
  obtain ⟨e, he⟩ := exists_equiv_wittCover (K := K.component c) hc
    areEquivalent_supercohomologySpace_wittCover
  obtain ⟨w, hw⟩ := exists_values_eq hK c
  let q := classEquiv h i
  let u (X : Superspace.{0}) := (q X).symm
    (SSet.mapπ₀ (Superspace.mapSpacePre (collapse (Superspace.lift.obj X)) K) w)
  let j (X : Superspace.{0}) (x : supercohomologyFour.obj (op X)) := (q X).symm
    (SSet.mapπ₀ (Superspace.mapSpacePost _ (K.componentι c)) (e X x))
  have hu (X) : q X (u X) = _ := (q X).apply_symm_apply _
  have hj (X x) : q X (j X x) = _ := (q X).apply_symm_apply _
  have hu' {X Y : Superspace.{0}} (f : X ⟶ Y) : h.map f.op (u Y) = u X := by
    refine (q X).injective ((classEquiv_map h i f _).trans ?_)
    rw [hu, hu]
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
    rfl
  have hj' {X Y : Superspace.{0}} (f : X ⟶ Y) (y : supercohomologyFour.obj (op Y)) :
      h.map f.op (j Y y) = j X (supercohomologyFour.map f.op y) := by
    refine (q X).injective ((classEquiv_map h i f _).trans ?_)
    rw [hj, hj, he]
    obtain ⟨b, hb⟩ := SSet.π₀.mk_surjective (e Y y)
    rw [← hb]
    rfl
  have hr {X : Superspace.{0}} (a : h.obj (op X)) :
      a ∈ Set.range (j X) ↔ a - u X ∈ orbitKernel h X := by
    have hc : Superspace.values (q X (u X)) = fun _ => c := funext fun p =>
      (congrFun (congrArg Superspace.values (hu X)) p).trans
        ((Superspace.values_pre (collapse _) w p).trans (hw _))
    rw [sub_mem_orbitKernel_iff h i, hc]
    refine Iff.trans ⟨?_, ?_⟩ (Superspace.mem_range_post_componentι_iff.trans funext_iff.symm)
    · rintro ⟨x, rfl⟩
      exact ⟨e X x, (hj X x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨(e X).symm x, (q X).injective ((hj X _).trans
        ((congrArg _ ((e X).apply_symm_apply x)).trans hx))⟩
  refine ⟨fun X => Equiv.ofBijective (fun x => ⟨j X x - u X, (hr _).1 ⟨x, rfl⟩⟩)
    ⟨fun x y hxy => ?_, fun a => ?_⟩, fun f a => ?_⟩
  · exact (e X).injective (Superspace.injective_post_componentι c
      ((q X).symm.injective (sub_left_injective (congrArg Subtype.val hxy))))
  · obtain ⟨x, hx⟩ := (hr (a.1 + u X)).2 (by rw [add_sub_cancel_right]; exact a.2)
    exact ⟨x, Subtype.ext (sub_eq_of_eq_add hx)⟩
  · exact (congrArg₂ (· - ·) (hj' f a).symm (hu' f).symm).trans (map_sub _ _ _).symm

/-- **The supercohomology classes, with their sum, are the elements that vanish on all orbits.** -/
theorem exists_addEquiv_orbitKernel :
    ∃ J : ∀ X : Superspace.{0}, supercohomologyFour.obj (op X) ≃+ orbitKernel h X,
      ∀ {X Y : Superspace.{0}} (f : X ⟶ Y) (a : supercohomologyFour.obj (op Y)),
        (J X (supercohomologyFour.map f.op a) : h.obj (op X)) = h.map f.op (J Y a).1 := by
  obtain ⟨J, hJ⟩ := exists_equiv_orbitKernel h i hK
  have hJ' {X Y : Superspace.{0}} (f : X ⟶ Y) (a : orbitKernel h Y) (b : orbitKernel h X)
      (hab : h.map f.op a.1 = b.1) : (J X).symm b = supercohomologyFour.map f.op ((J Y).symm a) := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext (hab.symm.trans (Eq.trans ?_ (hJ f _).symm))
    rw [Equiv.apply_symm_apply]
  obtain ⟨θ, hθ, hθ'⟩ := exists_equiv_sum (m := fun X a b => (J X).symm (J X a + J X b))
    (fun f a b => hJ' f _ _ ((map_add _ _ _).trans (congrArg₂ (· + ·) (hJ f a) (hJ f b)).symm))
    (u := fun X => (J X).symm 0) (fun f => (hJ' f 0 0 (map_zero _)).symm)
    (fun X a => (congrArg (J X).symm (by rw [Equiv.apply_symm_apply, zero_add])).trans
      ((J X).symm_apply_apply a))
    (fun X a => (congrArg (J X).symm (by rw [Equiv.apply_symm_apply, add_zero])).trans
      ((J X).symm_apply_apply a))
  refine ⟨fun X => { toEquiv := (θ X).symm.trans (J X), map_add' := fun a b => ?_ },
    fun {X Y} f a => ?_⟩
  · have := (hθ' X ((θ X).symm a) ((θ X).symm b)).trans
      (congrArg₂ (· + ·) ((θ X).apply_symm_apply a) ((θ X).apply_symm_apply b))
    exact (congrArg (J X) ((θ X).symm_apply_eq.2 this.symm)).trans ((J X).apply_symm_apply _)
  · have := (hθ f ((θ Y).symm a)).trans (congrArg _ ((θ Y).apply_symm_apply a))
    exact (congrArg (fun x => (J X x).1) ((θ X).symm_apply_eq.2 this.symm)).trans (hJ f _)

/-- **Supercohomology modulo the point consists of the classes of `BG` in `sW` modulo those of the
point**, naturally in the finite supergroup `(G, ε)`.  The coefficients are the Witt space over
`sVect`, here a Kan complex `K` equivalent to it.  The sum of classes is any natural one: `h` is a
functor to abelian groups whose elements are the classes of maps to `K`. -/
theorem exists_surjective_modPoint :
    ∃ r : ∀ S : FiniteSupergroup.{0},
        h.obj (op (classifyingSuperspace S)) →+ SupercohomologyModPoint S,
      (∀ S, Function.Surjective (r S)) ∧
      (∀ S, Function.Exact (h.map (classifyingMap S.toPoint).op) (r S)) ∧
      ∀ {S T : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S T) a,
        r S (h.map (classifyingMap φ).op a) = SupercohomologyModPoint.pullback φ (r T a) := by
  obtain ⟨J, hJ⟩ := exists_addEquiv_orbitKernel h i hK
  let p (S : FiniteSupergroup.{0}) := (h.map (classifyingMap S.toPoint).op).hom
  let f (S : FiniteSupergroup.{0}) := (QuotientAddGroup.mk' (p S).range).comp
    ((orbitKernel h _).subtype.comp (J (classifyingSuperspace S)).toAddMonoidHom)
  have hf (S) : Function.Surjective (f S) := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx⟩ := exists_values_eq hK (Superspace.values (classEquiv h i _ a) default)
    obtain ⟨w, rfl⟩ := (classEquiv h i _).surjective x
    have hab : a - p S w ∈ orbitKernel h _ := (sub_mem_orbitKernel_iff h i).2 (funext fun q => by
      rw [Subsingleton.elim q default]
      refine ((congrArg (Superspace.values · default) (classEquiv_map h i _ w)).trans ?_).symm
      exact (Superspace.values_pre (Superspace.lift.map (classifyingMap S.toPoint)) _ _).trans
        (hx _))
    refine ⟨(J _).symm ⟨a - p S w, hab⟩, QuotientAddGroup.eq.2 ⟨w, ?_⟩⟩
    refine Eq.trans ?_ (congrArg (fun x => -x.1 + a) ((J _).apply_symm_apply ⟨_, hab⟩)).symm
    exact show p S w = -(a - p S w) + a by abel
  have hk (S) : (f S).ker = (supercohomologyFour.map (classifyingMap S.toPoint).op).hom.range := by
    ext a
    refine (QuotientAddGroup.eq_zero_iff _).trans ⟨fun ⟨w, hw⟩ => ?_, ?_⟩
    · have hw' : w ∈ orbitKernel h _ := by
        refine (mem_orbitKernel_iff h).2 fun o => ?_
        have ho : o = orbit ((Functor.const _).obj (SingleObj.star S.carrier)) ≫
            classifyingMap S.toPoint := by
          ext n z
          exact (EmergentFermions.subsingleton_point n.unop.len).elim _ _
        rw [ho, op_comp, h.map_comp]
        exact (congrArg (h.map _) hw).trans ((mem_orbitKernel_iff h).1 (J _ a).2 _)
      exact ⟨(J _).symm ⟨w, hw'⟩, (J _).injective (Subtype.ext ((hJ _ _).trans
        ((congrArg (fun x => p S x.1) ((J _).apply_symm_apply _)).trans hw)))⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, (hJ _ b).symm⟩
  let e (S) := (QuotientAddGroup.quotientAddEquivOfEq (hk S).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (f S) (hf S))
  refine ⟨fun S => (e S).symm.toAddMonoidHom.comp (QuotientAddGroup.mk' (p S).range),
    fun S => (e S).symm.surjective.comp (QuotientAddGroup.mk'_surjective _), fun S a => ?_,
    fun {S T} φ a => ?_⟩
  · exact (map_eq_zero_iff _ (e S).symm.injective).trans (QuotientAddGroup.eq_zero_iff a)
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective ((e T).symm (QuotientAddGroup.mk a))
    obtain ⟨w, hw⟩ := QuotientAddGroup.eq.1 ((e T).eq_symm_apply.1 hx)
    refine (e S).symm_apply_eq.2 (Eq.trans (Eq.symm (QuotientAddGroup.eq.2 ⟨w, ?_⟩))
      (congrArg (fun y => e S (SupercohomologyModPoint.pullback φ y)) hx))
    refine (ConcreteCategory.congr_hom
      (h.map_comp (classifyingMap T.toPoint).op (classifyingMap φ).op) w).trans ?_
    refine (congrArg (h.map (classifyingMap φ).op) hw).trans ((map_add _ _ _).trans ?_)
    exact congrArg (· + h.map _ a) ((map_neg _ _).trans (congrArg _ (hJ _ x).symm))

end StatementNotions
