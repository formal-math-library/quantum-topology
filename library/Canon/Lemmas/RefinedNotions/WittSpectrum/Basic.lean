import Canon.Lemmas.RefinedNotions.WittSpectrum.Component
import Canon.Lemmas.StatementNotions.Supercohomology.FreeOrbit
import Canon.Lemmas.StatementNotions.Supercohomology.Homotopy
import Canon.StatementNotions.Supercohomology

/-!
# Reduced classes with coefficients in an extension of supercohomology

The spectrum `sW` of fermionic topological orders extends the spectrum `SH` of supercohomology by
one homotopy group, the fermionic Witt group in degree `-4`.  For every such extension the reduced
twisted equivariant classes of the space `BG` of a finite supergroup are those of `SH`, as soon as
the new group comes from the equivariant cohomology of the point.

## Main definitions

* `RefinedNotions.SupercohomologyExtension`: the extensions of `SH` by a group in degree `-4`.
* `RefinedNotions.SupercohomologyExtension.ReducedClass`: the reduced classes of `BG`.

## Main results

* `RefinedNotions.SupercohomologyExtension.comparison_bijective`: they are the classes of `SH` modulo
  the point.
* `RefinedNotions.SupercohomologyExtension.exists_addEquiv_ker`: the same in terms of the long exact
  sequence of reduced cohomology.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion StatementNotions FiniteSupergroup

namespace RefinedNotions

/-- The homotopy classes of maps of superspaces to a Kan complex `W`, as a functor. -/
noncomputable def mapClasses (W : Superspace.{0}) [SSet.KanComplex W.X] :
    Superspace.{0}ᵒᵖ ⥤ Type where
  obj X := SSet.π₀ (Superspace.mapSpace X.unop W)
  map f := ↾(SSet.mapπ₀ (Superspace.mapSpacePre f.unop W))
  map_id X := by
    ext x
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rfl

/-- A spectrum with an action of `Bℤ/2` that extends the spectrum `SH` of supercohomology by a group
in degree `-4`, given by its space and its twisted equivariant cohomology in degree four.  The
spectrum `sW` of the source is one, and its new group is the fermionic Witt group.

See more: johnson-freyd-classification-topological-orders p.26 -/
structure SupercohomologyExtension where
  /-- The space of the spectrum in degree four, on which `Bℤ/2` acts. -/
  space : Superspace.{0}
  /-- The space is a Kan complex. -/
  kanComplex : SSet.KanComplex space.X
  /-- The twisted equivariant cohomology in degree four. -/
  cohomology : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}
  /-- Cohomology classes are homotopy classes of maps to the space. -/
  classes : cohomology ⋙ forget AddCommGrpCat ≅ mapClasses space
  /-- The inclusion of the spectrum `SH`, in degree four. -/
  incl : supercohomologySpace ⟶ space
  /-- The inclusion of supercohomology. -/
  inclClass : supercohomologyFour ⟶ cohomology
  /-- The inclusion of supercohomology is given by that of the spaces. -/
  classes_inclClass (X : Superspace.{0}) (a : supercohomologyFour.obj (op X)) :
    classes.hom.app (op X) (inclClass.app (op X) a) =
      SSet.mapπ₀ (Superspace.mapSpacePost X incl) a
  /-- The space `Σ⁴SH` is a path component of the space, so all homotopy groups but the lowest are
  those of `SH`. -/
  isWeakEquivalence_incl : IsWeakEquivalence (liftFull incl.hom (app_mem_reached incl.hom))

instance (E : SupercohomologyExtension) : SSet.KanComplex E.space.X := E.kanComplex

namespace SupercohomologyExtension

variable (E : SupercohomologyExtension) (S : FiniteSupergroup.{0})

/-- The lowest homotopy group, in degree `-4`: the cohomology of the point in degree four without
the action, which is that of the free orbit. -/
abbrev LowestGroup : Type := E.cohomology.obj (op (classifyingSuperspace fermionParity))

/-- Equivariant classes of the point, with the action forgotten. -/
noncomputable abbrev forgetAction :
    E.cohomology.obj (op (classifyingSuperspace point)) →+ E.LowestGroup :=
  (E.cohomology.map (classifyingMap fermionParity.toPoint).op).hom

/-- The reduced twisted equivariant classes of `BG` without anomaly.  A reduced class is a pair of
an anomaly `α`, a class of the point, and a trivialisation `β` of its pullback; for `α = 0` the
trivialisation is a class of `BG`, and it counts up to the classes of the point
(`RefinedNotions.exists_reducedClass_equiv`).

See more: johnson-freyd-classification-topological-orders p.24 -/
def ReducedClass : Type :=
  E.cohomology.obj (op (classifyingSuperspace S)) ⧸
    (E.cohomology.map (classifyingMap S.toPoint).op).hom.range

noncomputable instance : AddCommGroup (E.ReducedClass S) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The pullback of reduced classes along a homomorphism of finite supergroups. -/
noncomputable def ReducedClass.pullback {S T : FiniteSupergroup.{0}} (f : Hom S T) :
    E.ReducedClass T →+ E.ReducedClass S :=
  QuotientAddGroup.map _ _ (E.cohomology.map (classifyingMap f).op).hom <| by
    rintro _ ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← classifyingMap_toPoint f, op_comp, E.cohomology.map_comp]
    rfl

/-- The inclusion of supercohomology, on classes modulo the point. -/
noncomputable def comparison : SupercohomologyModPoint S →+ E.ReducedClass S :=
  QuotientAddGroup.map _ _ (E.inclClass.app (op (classifyingSuperspace S))).hom <| by
    rintro _ ⟨a, rfl⟩
    exact ⟨E.inclClass.app _ a, (NatTrans.naturality_apply E.inclClass _ a).symm⟩

/-- The comparison is natural in the supergroup. -/
theorem comparison_pullback {S T : FiniteSupergroup.{0}} (f : Hom S T)
    (x : SupercohomologyModPoint T) :
    E.comparison S (.pullback f x) = ReducedClass.pullback E f (E.comparison T x) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrArg QuotientAddGroup.mk
    (NatTrans.naturality_apply E.inclClass (classifyingMap f).op x)

variable {E S}

/-- The inclusion of supercohomology is injective. -/
theorem inclClass_injective (X : Superspace.{0}) :
    Function.Injective (E.inclClass.app (op X)) := fun a b h =>
  injective_mapπ₀_of_liftFull E.isWeakEquivalence_incl X ((E.classes_inclClass X a).symm.trans
    ((congrArg (E.classes.hom.app (op X)) h).trans (E.classes_inclClass X b)))

/-- A class of the connected space `BG` is one of supercohomology if it vanishes in the lowest
homotopy group. -/
theorem exists_inclClass_eq {x : E.cohomology.obj (op (classifyingSuperspace S))}
    (h : E.cohomology.map (classifyingMap S.ofFermionParity).op x = 0) :
    ∃ a, E.inclClass.app (op (classifyingSuperspace S)) a = x := by
  let o := freeOrbitUnits (parityInvolution fermionParity) rfl
  obtain ⟨a, ha⟩ := SSet.π₀.mk_surjective (E.classes.hom.app (op (classifyingSuperspace S)) x)
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective
    (0 : supercohomologyFour.obj (op (classifyingSuperspace fermionParity)))
  have h1 : SSet.π₀.mk
      ((Superspace.mapSpacePre (classifyingMap S.ofFermionParity) E.space).app _ a) =
        SSet.π₀.mk ((Superspace.mapSpacePost _ E.incl).app _ z) := by
    refine (congrArg ((mapClasses E.space).map (classifyingMap S.ofFermionParity).op) ha).trans
      ((NatTrans.naturality_apply E.classes.hom _ x).symm.trans ?_)
    refine (congrArg _ (h.trans (map_zero (E.inclClass.app _).hom).symm)).trans
      ((E.classes_inclClass _ 0).trans ?_)
    exact (congrArg (SSet.mapπ₀ (Superspace.mapSpacePost _ E.incl)) hz).symm
  have h2 (p) : a.1.app (op ⦋0⦌) (𝟙 _) p ∈ reached E.incl.hom := by
    have hp : p = ((homotopyFixedPoints.universalSpace BZTwo.{0}.X).map (⦋0⦌.const ⦋0⦌ 0).op
        fun _ => oneApp BZTwo.X _, (classifyingMap S.ofFermionParity).hom.app _
          ((classifyingSuperspace fermionParity).X.map (⦋0⦌.const ⦋0⦌ 0).op o.vertex)) :=
      Prod.ext (funext fun _ => (eq_oneApp _).trans (eq_oneApp _).symm)
        (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _))
    exact ⟨o.evaluation.app _ z, (congrArg (SSet.mapπ₀ o.evaluation) h1).symm.trans
      (congrArg (fun p => SSet.π₀.mk (a.1.app _ (𝟙 _) p)) hp.symm)⟩
  obtain ⟨c, hc⟩ := exists_mapπ₀_eq_of_liftFull E.isWeakEquivalence_incl _ h2
  exact ⟨c, (E.classes.app _).toEquiv.injective ((E.classes_inclClass _ c).trans (hc.trans ha))⟩

/-- The class of the point that a class of `BG` pulls back is seen on the free orbit. -/
theorem map_ofFermionParity_toPoint (a : E.cohomology.obj (op (classifyingSuperspace point))) :
    E.cohomology.map (classifyingMap S.ofFermionParity).op
      (E.cohomology.map (classifyingMap S.toPoint).op a) = E.forgetAction a :=
  (ConcreteCategory.congr_hom (E.cohomology.map_comp _ _) a).symm.trans
    (ConcreteCategory.congr_hom (congrArg (fun f => E.cohomology.map f.op)
      (classifyingMap_toPoint S.ofFermionParity)) a)

/-- Supercohomology does not meet the lowest homotopy group. -/
theorem map_inclClass (a : supercohomologyFour.obj (op (classifyingSuperspace S))) :
    E.cohomology.map (classifyingMap S.ofFermionParity).op (E.inclClass.app _ a) = 0 := by
  have h (b c : supercohomologyFour.obj (op (classifyingSuperspace fermionParity))) : b = c := by
    let o := freeOrbitUnits (parityInvolution fermionParity) rfl
    obtain ⟨b, rfl⟩ := o.mapπ₀_orbitMap_surjective b
    obtain ⟨c, rfl⟩ := o.mapπ₀_orbitMap_surjective c
    induction b with | mk x
    induction c with | mk y
    obtain ⟨d, h1, h0⟩ := exists_edge_supercohomologySpace x y
    exact congrArg _ (SSet.π₀.sound (SSet.Edge.mk d h1 h0))
  rw [← NatTrans.naturality_apply E.inclClass, h (supercohomologyFour.map _ a) 0]
  exact map_zero _

/-- **Reduced classes are the classes of supercohomology modulo the point.**  Let the lowest
homotopy group of an extension of `SH` come from the equivariant cohomology of the point.  Then the
reduced twisted equivariant classes of `BG` without anomaly are those of `SH⁴_{Bℤ/2}(BG)` modulo the
classes of the point.

See more: johnson-freyd-classification-topological-orders p.29 -/
theorem comparison_bijective (h : Function.Surjective E.forgetAction) :
    Function.Bijective (E.comparison S) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun x => ?_⟩
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 hb
    have h0 : E.cohomology.map (classifyingMap point.ofFermionParity).op a = 0 :=
      (map_ofFermionParity_toPoint (S := S) a).symm.trans ((congrArg _ ha).trans (map_inclClass b))
    obtain ⟨c, rfl⟩ := exists_inclClass_eq h0
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨c, inclClass_injective _
      ((NatTrans.naturality_apply E.inclClass _ c).trans ha)⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨a, ha⟩ := h (E.cohomology.map (classifyingMap S.ofFermionParity).op x)
    have h0 : E.cohomology.map (classifyingMap S.ofFermionParity).op
        (x - E.cohomology.map (classifyingMap S.toPoint).op a) = 0 := by
      rw [map_sub, map_ofFermionParity_toPoint, ha, sub_self]
    obtain ⟨b, hb⟩ := exists_inclClass_eq h0
    refine ⟨QuotientAddGroup.mk b, QuotientAddGroup.eq.2 ⟨a, ?_⟩⟩
    change E.cohomology.map (classifyingMap S.toPoint).op a = -E.inclClass.app _ b + x
    rw [hb]
    abel

/-- Let `R` be the group of reduced classes in the long exact sequence of the source, which maps a
reduced class to its anomaly.  The kernel of this map is the group of classes of supercohomology
modulo the point.

See more: johnson-freyd-classification-topological-orders p.24 -/
theorem exists_addEquiv_ker (h : Function.Surjective E.forgetAction) {R A : Type*}
    [AddCommGroup R] [AddCommGroup A]
    (q : E.cohomology.obj (op (classifyingSuperspace S)) →+ R) (anomaly : R →+ A)
    (hq : (E.cohomology.map (classifyingMap S.toPoint).op).hom.range = q.ker)
    (hR : q.range = anomaly.ker) :
    ∃ e : SupercohomologyModPoint S ≃+ anomaly.ker,
      ∀ a : supercohomologyFour.obj (op (classifyingSuperspace S)),
        (e (QuotientAddGroup.mk a) : R) = q (E.inclClass.app _ a) :=
  ⟨(AddEquiv.ofBijective _ (comparison_bijective h)).trans
    ((QuotientAddGroup.quotientAddEquivOfEq hq).trans
      ((QuotientAddGroup.quotientKerEquivRange q).trans (AddEquiv.addSubgroupCongr hR))),
    fun _ => rfl⟩

end SupercohomologyExtension

end RefinedNotions
