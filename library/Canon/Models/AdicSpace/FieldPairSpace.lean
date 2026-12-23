import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged
import Canon.Lemmas.AdicSpace.FieldPair
import Canon.Models.AdicSpace.PointSpaIso
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Topology.Sheaves.Functors

/-!
# The adic spectrum of a Huber pair on a field as an object of `(V)`

Let `k` be a complete nonarchimedean field and `(k, k⁺)` a Huber pair on it. The space
`X = Spa(k, k⁺)` has the norm as generic point, and with the sheaf that is `k` on every
nonempty open set and, at each point `x`, the valuation `x` of `k`, it is an object of `(V)`.
It is isomorphic in `(V)` to the affinoid adic space `Spa(k, k⁺)`.

## Main results

* `AlgebraicGeometry.ValuedSpaceOver.Test.fieldPairSpace`: the object of `(V)`.
* `AlgebraicGeometry.ValuedSpaceOver.Test.exists_spaIso_fieldPairSpace`: the isomorphism.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.ValuedSpaceOver.Test

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  (P : HuberPair k)

/-- The inclusion of the norm point in `Spa(k, k⁺)`. -/
def genericPointMap : TopCat.of PUnit.{u + 1} ⟶ TopCat.of (Spa P) :=
  TopCat.ofHom ⟨fun _ => Spa.normPoint P, continuous_const⟩

/-- The constant sheaf `k` on `Spa(k, k⁺)`: functions on the norm point, pushed forward. -/
abbrev fieldPairPresheaf : TopCat.Presheaf CommRingCat.{u} (TopCat.of (Spa P)) where
  obj U := CommRingCat.of ((Opens.map (genericPointMap P)).obj U.unop → k)
  map {U V} i := CommRingCat.ofHom
    (RingHom.pi fun x : (Opens.map (genericPointMap P)).obj V.unop =>
      Pi.evalRingHom (fun _ : (Opens.map (genericPointMap P)).obj U.unop => k)
        ⟨x.1, i.unop.le x.2⟩)

omit [CompleteSpace k] in
/-- The constant presheaf `k` on `Spa(k, k⁺)` is a sheaf. -/
theorem fieldPairPresheaf_isSheaf : (fieldPairPresheaf P).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
      (TopCat.Presheaf.pushforward CommRingCat (genericPointMap P)).obj
          (fnPresheaf PUnit.{u + 1} k) ≅ fieldPairPresheaf P)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (fnPresheaf_isSheaf PUnit.{u + 1} k))

/-- The value in `k` of a germ of the constant sheaf. -/
def fieldPairStalkEval (y : Spa P) :
    (fieldPairPresheaf P).stalk (y : TopCat.of (Spa P)) ⟶ CommRingCat.of k :=
  Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (Spa P)) y).op ⋙ fieldPairPresheaf P)
    { pt := CommRingCat.of k
      ι :=
        { app := fun U => CommRingCat.ofHom
            (Pi.evalRingHom
              (fun _ : (Opens.map (genericPointMap P)).obj (unop U).1 => k)
              ⟨PUnit.unit, Spa.FieldPair.normPoint_mem P (unop U).1.isOpen (unop U).2⟩)
          naturality := fun _ _ _ => rfl } }

omit [CompleteSpace k] in
/-- The value of the germ of a section is the value of the section. -/
theorem fieldPairStalkEval_germ (y : Spa P) (U : Opens (TopCat.of (Spa P))) (hy : y ∈ U)
    (s : (Opens.map (genericPointMap P)).obj U → k) :
    fieldPairStalkEval P y ((fieldPairPresheaf P).germ U y hy s) =
      s ⟨PUnit.unit, Spa.FieldPair.normPoint_mem P U.isOpen hy⟩ := by
  have h : (fieldPairPresheaf P).germ U y hy ≫ fieldPairStalkEval P y = CommRingCat.ofHom
      (Pi.evalRingHom (fun _ : (Opens.map (genericPointMap P)).obj U => k)
        ⟨PUnit.unit, Spa.FieldPair.normPoint_mem P U.isOpen hy⟩) := by
    unfold fieldPairStalkEval TopCat.Presheaf.germ
    exact Limits.colimit.ι_desc _ _
  rw [← ConcreteCategory.comp_apply, h]
  rfl

omit [CompleteSpace k] in
/-- Every stalk of the constant sheaf is `k`. -/
theorem fieldPairStalkEval_bijective (y : Spa P) :
    Function.Bijective (fieldPairStalkEval P y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨U, hyU, s, rfl⟩ := (fieldPairPresheaf P).exists_germ_eq t
    rw [fieldPairStalkEval_germ] at ht
    have hs : s = 0 := funext fun z => (congrArg s (Subtype.ext rfl)).trans ht
    rw [hs, map_zero]
  · intro a
    exact ⟨(fieldPairPresheaf P).germ ⊤ y trivial fun _ => a,
      fieldPairStalkEval_germ P y ⊤ trivial _⟩

/-- The locally ringed space `Spa(k, k⁺)` with the constant sheaf `k`. -/
abbrev fieldPairLocallyRingedSpace : LocallyRingedSpace.{u} where
  carrier := TopCat.of (Spa P)
  presheaf := fieldPairPresheaf P
  IsSheaf := fieldPairPresheaf_isSheaf P
  isLocalRing y :=
    (RingEquiv.ofBijective (fieldPairStalkEval P y).hom
      (fieldPairStalkEval_bijective P y)).symm.isLocalRing

/-- The valuation of `k` given by a point of `Spa(k, k⁺)`. -/
def pointValuation (y : Spa P) :
    Valuation k (letI := y.1; ValuativeRel.ValueGroupWithZero k) :=
  letI := y.1
  ValuativeRel.valuation k

omit [IsUltrametricDist k] [CompleteSpace k] in
/-- A point of `Spa(k, k⁺)` compares as its valuation does. -/
theorem pointValuation_le_iff (y : Spa P) (a b : k) :
    pointValuation P y a ≤ pointValuation P y b ↔ y.1.vle a b :=
  letI := y.1
  (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation k) a b).symm

omit [IsUltrametricDist k] [CompleteSpace k] in
/-- The sets `{a | |a(y)| < γ}` are open. -/
theorem isOpen_pointValuation_lt (y : Spa P)
    (γ : (letI := y.1; ValuativeRel.ValueGroupWithZero k)ˣ) :
    IsOpen {a | pointValuation P y a < (γ : letI := y.1; ValuativeRel.ValueGroupWithZero k)} := by
  let _ := y.1
  obtain ⟨a, h⟩ := ValuativeRel.valuation_surjective
    (γ : ValuativeRel.ValueGroupWithZero k)
  have hs : {x | pointValuation P y x < (γ : ValuativeRel.ValueGroupWithZero k)} =
      {x | ¬ y.1.vle a x} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← h, ← pointValuation_le_iff P y, not_le]
    rfl
  exact hs ▸ y.2.1 _

/-- `Spa(k, k⁺)` with the constant sheaf `k` and at each point its own valuation, as an object
of `(V)`. -/
def fieldPairSpace : ValuedSpaceOver.{u, u} k where
  toLocallyRingedSpace := fieldPairLocallyRingedSpace P
  topology U := inferInstanceAs (TopologicalSpace ((Opens.map (genericPointMap P)).obj U → k))
  isTopologicalRing U :=
    inferInstanceAs (IsTopologicalRing ((Opens.map (genericPointMap P)).obj U → k))
  algebra U := inferInstanceAs (Algebra k ((Opens.map (genericPointMap P)).obj U → k))
  continuousSMul U :=
    inferInstanceAs (ContinuousSMul k ((Opens.map (genericPointMap P)).obj U → k))
  t2Space U := inferInstanceAs (T2Space ((Opens.map (genericPointMap P)).obj U → k))
  completeSpace U := completeSpace_pi _ k
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := k)]; infer_instance)
  continuous_map i := continuous_pi fun x => continuous_apply _
  map_algebraMap i c := rfl
  topology_iSup V := by
    refine le_antisymm (le_iInf fun i => Continuous.le_induced
      (continuous_pi fun x => continuous_apply _)) ?_
    refine le_iInf fun z => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 z.2
    refine iInf_le_of_le i ?_
    refine (induced_mono (iInf_le _
      (⟨z.1, hi⟩ : (Opens.map (genericPointMap P)).obj (V i)))).trans ?_
    rw [induced_compose]
    exact le_rfl
  Γ₀ y := letI := (show Spa P from y).1; ValuativeRel.ValueGroupWithZero k
  valuation y := (pointValuation P y).comap (fieldPairStalkEval P y).hom
  isOpen_valuation_lt y U hy γ := by
    have h : {f : (Opens.map (genericPointMap P)).obj U → k |
        (pointValuation P y).comap (fieldPairStalkEval P y).hom
          ((fieldPairPresheaf P).germ U y hy f) < γ} =
        (fun f : (Opens.map (genericPointMap P)).obj U → k =>
          f ⟨PUnit.unit, Spa.FieldPair.normPoint_mem P U.isOpen hy⟩) ⁻¹'
            {a | pointValuation P y a < γ} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valuation.comap_apply]
      rw [← fieldPairStalkEval_germ P y U hy f]
    exact h ▸ (isOpen_pointValuation_lt P y γ).preimage
      (continuous_apply (A := fun _ : (Opens.map (genericPointMap P)).obj U => k)
        ⟨PUnit.unit, Spa.FieldPair.normPoint_mem P U.isOpen hy⟩)

variable (hP : P.IsSheafy)

/-- The map from `fieldPairSpace` to the affinoid adic space: the identity of spaces; a section
over a nonempty open set goes to its element of `k`. -/
def fieldPairHom : (fieldPairSpace P).toTopPresheafedSpace ⟶
    (Spa.valuedSpace P hP).toPresheafedSpace where
  base := TopCat.ofHom ⟨id, continuous_id⟩
  c :=
    { app := fun U =>
        ⟨RingHom.pi fun z => (Spa.FieldPair.exists_inverse P U.unop.isOpen
          (show Spa.normPoint P ∈ U.unop.1 from z.2)).choose,
        continuous_pi fun z => (Spa.FieldPair.exists_inverse P U.unop.isOpen
          (show Spa.normPoint P ∈ U.unop.1 from z.2)).choose_spec.1⟩
      naturality := fun U V i => Subtype.ext (RingHom.ext fun f => funext fun z => by
        have hV := Spa.FieldPair.exists_inverse P V.unop.isOpen
          (show Spa.normPoint P ∈ V.unop.1 from z.2)
        have hU := Spa.FieldPair.exists_inverse P U.unop.isOpen
          (show Spa.normPoint P ∈ U.unop.1 from i.unop.le z.2)
        change hV.choose (Spa.structureSections.restrict P i.unop.le f) = hU.choose f
        conv_lhs => rw [← hU.choose_spec.2.2 f]
        exact hV.choose_spec.2.1 (hU.choose f)) }

/-- The element of `k` of the section that comes from `a`. -/
theorem fieldPairHom_app_toStructureSections (U : Opens (TopCat.of (Spa P))) (a : k)
    (z : (Opens.map (genericPointMap P)).obj U) :
    (fieldPairHom P hP).c.app (op U) (Spa.toStructureSections P U.1 a) z = a :=
  (Spa.FieldPair.exists_inverse P U.isOpen
    (show Spa.normPoint P ∈ U.1 from z.2)).choose_spec.2.1 a

/-- The map from `fieldPairSpace` to the affinoid adic space is an isomorphism of spaces with
sheaves of topological rings. -/
theorem isIso_fieldPairHom : IsIso (fieldPairHom P hP) := by
  have : IsIso (fieldPairHom P hP).base :=
    (TopCat.isoOfHomeo (X := TopCat.of (Spa P)) (Y := TopCat.of (Spa P))
      (Homeomorph.refl _)).isIso_hom
  have : ∀ U, IsIso ((fieldPairHom P hP).c.app U) := fun U => by
    obtain ⟨φ, hφ, h1, h2⟩ : ∃ φ : ((Opens.map (genericPointMap P)).obj U.unop → k) →
        Spa.structureSections P U.unop.1, Continuous φ ∧
        Function.LeftInverse φ ((fieldPairHom P hP).c.app U) ∧
        Function.RightInverse φ ((fieldPairHom P hP).c.app U) := by
      by_cases h : Spa.normPoint P ∈ U.unop.1
      · refine ⟨fun g => Spa.toStructureSections P U.unop.1 (g ⟨PUnit.unit, h⟩),
          (Spa.continuous_toStructureSections P _).comp (continuous_apply _), fun f => ?_,
          fun g => funext fun z => ?_⟩
        · exact (Spa.FieldPair.exists_inverse P U.unop.isOpen h).choose_spec.2.2 f
        · exact (fieldPairHom_app_toStructureSections P hP _ _ z).trans
            (congrArg g (Subtype.ext rfl))
      · have := Spa.FieldPair.subsingleton_structureSections P h
        exact ⟨fun _ => 0, continuous_const, fun f => Subsingleton.elim _ _,
          fun g => funext fun z => (h z.2).elim⟩
    exact TopCommRingCat.isIso_of_bijective_of_isOpenMap _ ⟨h1.injective, h2.surjective⟩
      (IsOpenMap.of_inverse hφ h2 h1)
  have : IsIso (fieldPairHom P hP).c := NatIso.isIso_of_isIso_app _
  exact PresheafedSpace.isIso_of_components _

/-- `fieldPairSpace` is isomorphic in `(V)` to the affinoid adic space `Spa(k, k⁺)`. -/
theorem exists_spaIso_fieldPairSpace :
    ∃ e : (fieldPairSpace P).toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace,
      (∀ (U : Opens (Spa.valuedSpace P hP).carrier) (c : k),
        e.hom.c.app (op U) (Spa.toStructureSections P U.1 (algebraMap k k c)) =
          algebraMap k ((fieldPairSpace P).presheaf.obj
            (op ((Opens.map e.hom.base).obj U))) c) ∧
      ∀ (x : (fieldPairSpace P).carrier) (U : Opens (Spa.valuedSpace P hP).carrier)
        (hx : e.hom.base x ∈ U) (a b : (Spa.valuedSpace P hP).presheaf.obj (op U)),
        (fieldPairSpace P).valuation x ((fieldPairSpace P).presheaf.germ
            ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) a)) ≤
          (fieldPairSpace P).valuation x ((fieldPairSpace P).presheaf.germ
            ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) b)) ↔
        ((Spa.valuedSpace P hP).valuation (e.hom.base x)).vle
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            U (e.hom.base x) hx a)
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            U (e.hom.base x) hx b) := by
  have := isIso_fieldPairHom P hP
  refine ⟨asIso (fieldPairHom P hP), fun U c => funext fun z =>
    fieldPairHom_app_toStructureSections P hP U c z, fun x U hx a b => ?_⟩
  have hη : Spa.normPoint P ∈ U.1 := Spa.FieldPair.normPoint_mem P U.isOpen hx
  obtain ⟨g, -, -, hr⟩ := Spa.FieldPair.exists_inverse P U.isOpen hη
  have hl : ∀ c : k, (fieldPairSpace P).valuation x ((fieldPairSpace P).presheaf.germ
      ((Opens.map (asIso (fieldPairHom P hP)).hom.base).obj U) x hx
      ((asIso (fieldPairHom P hP)).hom.c.app (op U) (Spa.toStructureSections P U.1 c))) =
        pointValuation P x c := fun c =>
    congrArg (pointValuation P x) ((fieldPairStalkEval_germ P x _ hx _).trans
      (fieldPairHom_app_toStructureSections P hP U c ⟨PUnit.unit, hη⟩))
  have hres : ∀ c : k, StalkValuation.germ U (show Spa P from x) hx
      (Spa.toStructureSections P U.1 c) =
      StalkValuation.germ ⊤ (show Spa P from x) trivial (Spa.toStructureSections P _ c) :=
    fun c => TopCat.Presheaf.germ_res_apply
      (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) (homOfLE le_top) _ hx
      (Spa.toStructureSections P ((⊤ : Opens (TopCat.of (Spa P))) : Set (Spa P)) c)
  rw [← hr a, ← hr b]
  refine (iff_of_eq (congrArg₂ (· ≤ ·) (hl (g a)) (hl (g b)))).trans ?_
  refine (pointValuation_le_iff P x (g a) (g b)).trans ?_
  change _ ↔ StalkValuation.stalkRel (show Spa P from x)
    (StalkValuation.germ U (show Spa P from x) hx (Spa.toStructureSections P U.1 (g a)))
    (StalkValuation.germ U (show Spa P from x) hx (Spa.toStructureSections P U.1 (g b)))
  rw [hres, hres, StalkValuation.stalkRel_germ_toStructureSections_iff]

end AlgebraicGeometry.ValuedSpaceOver.Test
