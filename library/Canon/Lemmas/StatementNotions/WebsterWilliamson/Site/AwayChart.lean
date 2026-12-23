import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack

/-!
# Open parts of charts

Let `c` be a semi-invariant function on the space of a quotient stack. The open part of a chart
where `c` is invertible is universal for the morphisms to the chart from charts on which `c` is
invertible. So the direct image of a sheaf from the open substack has the sections of the sheaf on
the open part of a chart.

## Main definitions

* `WebsterWilliamson.QuotientStack.Chart.away`: the open part of a chart.
* `WebsterWilliamson.QuotientStack.awayAdjunction`: the universal property.
* `WebsterWilliamson.QuotientStack.awaySections`: the sections on the open parts.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (c : SemiInvariant S)

namespace Chart

instance (p : Chart S F) : Algebra.Etale p.ring (Localization.Away (c.value p.point)) :=
  .of_isLocalizationAway (c.value p.point)

/-- The open part of a chart where `c` is invertible. -/
abbrev away (p : Chart S F) : Chart S F := p.ofEtale (Localization.Away (c.value p.point))

/-- The inclusion of the open part. -/
def awayMap (p : Chart S F) : p.away c ⟶ p := p.ofEtaleMap (Localization.Away (c.value p.point))

theorem isEtale_awayMap (p : Chart S F) : IsEtale (p.awayMap c) := p.isEtale_ofEtaleMap _

theorem openSubstack_away (p : Chart S F) : openSubstack F c.openPart (p.away c) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (c.value p.point))
    (c.value p.point)
  exact (associated_value c (p.awayMap c)).isUnit_iff.1 h

/-- The open part is universal for morphisms from charts on which `c` is invertible. -/
theorem bijective_comp_awayMap (p : Chart S F) {q : Chart S F} (hq : openSubstack F c.openPart q) :
    Function.Bijective fun f : q ⟶ p.away c ↦ f ≫ p.awayMap c := by
  refine ⟨fun f g (h : f ≫ p.awayMap c = g ≫ p.awayMap c) ↦ ?_, fun f ↦ ?_⟩
  · have h' (f : q ⟶ p.away c) : (f ≫ p.awayMap c).translation = f.translation :=
      (congrArg (· * _) (map_one _)).trans (one_mul _)
    refine Hom.ext ?_ ((add_zero _).symm.trans (congr(($h).power).trans (add_zero _))) ?_
    · exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
        (S := Localization.Away (c.value p.point)) (.powers (c.value p.point))
          (RingHom.ext fun a ↦ congr(($h).algHom a)))
    · rw [← h', ← h', h]
  · have hu := (associated_value c f).isUnit_iff.2 hq
    let φ : Localization.Away (c.value p.point) →+* q.ring :=
      IsLocalization.Away.lift (c.value p.point) (g := f.algHom.toRingHom) hu
    have hφ (a : p.ring) : φ (algebraMap p.ring _ a) = f.algHom a :=
      IsLocalization.Away.lift_eq (c.value p.point) hu a
    let ψ : (p.away c).ring →ₐ[k] q.ring := ⟨φ, fun a ↦ (hφ _).trans (f.algHom.commutes a)⟩
    have hψ : ψ.comp (p.awayMap c).algHom = f.algHom := AlgHom.ext hφ
    refine ⟨.mk ψ f.power (fun a ↦ (hφ _).trans (f.algHom_frobenius a)) f.translation ?_
      f.level_le, Hom.ext hψ (add_zero _) ?_⟩
    · rw [f.translation_smul, ← hψ, mapPoint_comp]
      rfl
    · exact (congrArg (· * _) (map_one _)).trans (one_mul _)

end Chart

variable (S F) in
/-- The universal property of the open parts. -/
def awayEquiv (q : (openSubstack F c.openPart).FullSubcategory) (p : Chart S F) :
    (q.1 ⟶ p) ≃ (q ⟶ ⟨p.away c, p.openSubstack_away c⟩) :=
  (Equiv.ofBijective _ (p.bijective_comp_awayMap c q.2)).symm.trans
    ((openSubstack F c.openPart).fullyFaithfulι.homEquiv
      (Y := ⟨p.away c, p.openSubstack_away c⟩)).symm

variable {c} in
theorem awayEquiv_hom_comp {q : (openSubstack F c.openPart).FullSubcategory} {p : Chart S F}
    (f : q.1 ⟶ p) : (awayEquiv S F c q p f).hom ≫ p.awayMap c = f :=
  Equiv.ofBijective_apply_symm_apply _ (p.bijective_comp_awayMap c q.2) f

variable (S F) in
/-- The functor of the open parts where `c` is invertible. -/
def awayFunctor : Chart S F ⥤ (openSubstack F c.openPart).FullSubcategory :=
  Adjunction.rightAdjointOfEquiv (F := (openSubstack F c.openPart).ι) (awayEquiv S F c)
    fun q' q p f g ↦ by
    refine ObjectProperty.hom_ext _ ((p.bijective_comp_awayMap c q'.2).1 ?_)
    change (awayEquiv S F c q' p _).hom ≫ p.awayMap c =
      (f.hom ≫ (awayEquiv S F c q p g).hom) ≫ p.awayMap c
    rw [awayEquiv_hom_comp, Category.assoc, awayEquiv_hom_comp]
    rfl

/-- The open parts are right adjoint to the inclusion of the charts on which `c` is invertible. -/
def awayAdjunction : (openSubstack F c.openPart).ι ⊣ awayFunctor S F c :=
  Adjunction.adjunctionOfEquivRight _ _

theorem awayEquiv_symm_id (p : Chart S F) :
    (awayEquiv S F c ((awayFunctor S F c).obj p) p).symm (𝟙 _) = p.awayMap c := by
  refine (Equiv.symm_apply_eq _).2 (ObjectProperty.hom_ext _
    ((p.bijective_comp_awayMap c (p.openSubstack_away c)).1 ?_))
  exact (Category.id_comp _).trans
    (awayEquiv_hom_comp (q := (awayFunctor S F c).obj p) (p.awayMap c)).symm

theorem awayFunctor_map_comp {p q : Chart S F} (f : p ⟶ q) :
    ((awayFunctor S F c).map f).hom ≫ q.awayMap c = p.awayMap c ≫ f :=
  (awayEquiv_hom_comp _).trans (congrArg (· ≫ f) (awayEquiv_symm_id c p))

/-- The map of the open parts that a morphism of charts induces. -/
abbrev Chart.mapAway {p q : Chart S F} (f : p ⟶ q) : p.away c ⟶ q.away c :=
  ((awayFunctor S F c).map f).hom

theorem Chart.power_mapAway {p q : Chart S F} (f : p ⟶ q) : (mapAway c f).power = f.power := by
  have h : (mapAway c f ≫ q.awayMap c).power = (p.awayMap c ≫ f).power :=
    congrArg Hom.power (awayFunctor_map_comp c f)
  rwa [power_comp, power_comp, (p.isEtale_awayMap c).power_eq, (q.isEtale_awayMap c).power_eq,
    add_zero, zero_add] at h

instance : (awayFunctor S F c).IsContinuous (etaleTopology S F) (openTopology F c.openPart) :=
  (awayAdjunction c).isContinuous_of_isCocontinuous (openTopology F c.openPart) (etaleTopology S F)

variable (F) (R : Type) [CommRing R]

/-- The sheaves of the sections on the open parts. -/
def awaySections : Sheaf (openTopology F c.openPart) (ModuleCat.{0} R) ⥤ WeilSheaf S F R :=
  (awayFunctor S F c).sheafPushforwardContinuous _ _ _

/-- The restriction to the open substack is left adjoint to the sections on the open parts. -/
def awaySectionsAdjunction : restriction F R c.openPart ⊣ awaySections F c R :=
  (awayAdjunction c).sheafPushforwardContinuous _ _

instance : (awaySections F c R).Additive := (awaySectionsAdjunction F c R).right_adjoint_additive

theorem awaySectionsAdjunction_unit_app (E : WeilSheaf S F R) (p : Chart S F) :
    ((awaySectionsAdjunction F c R).unit.app E).hom.app (.op p) = E.obj.map (p.awayMap c).op := by
  rw [← awayEquiv_symm_id]
  rfl

end WebsterWilliamson.QuotientStack
