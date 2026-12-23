import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenSections

/-!
# The affine line without the origin

The extension by zero of a constant sheaf on the affine line without the origin has no sections on
the affine line, since a constant that vanishes at the origin is zero. The constant sheaf on the
affine line without the origin has sections.

## Main results

* `WebsterWilliamson.OpenLine.eq_zero_of_hom`
* `WebsterWilliamson.OpenLine.nontrivial_hom`
-/

open CategoryTheory StatementNotions.EtaleCohomology Limits Opposite

noncomputable section

namespace WebsterWilliamson.OpenLine

open Charts QuotientStack

variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) (m : ℕ)

section Charts

variable (R) in
/-- The sheaf whose maps to a sheaf are its sections on the affine line. -/
abbrev freeSheaf : WeilSheaf (baseLine k) k R :=
  Sheaf.freeYoneda (etaleTopology (baseLine k) k) (baseLine.chart k m) (ModuleCat.of R R)

/-- The restriction of locally constant functions to the origin. -/
abbrev toOrigin : locallyConstantSheaf (S := baseLine k) k M θ ∅ ⟶
    locallyConstantSheaf k M θ {baseLine.coordinate k} :=
  (locallyConstantFunctor k M θ).map (homOfLE (Set.empty_subset _))

theorem restriction_map_toOrigin :
    (restriction k R (baseLine.coordinate k).openPart).map (toOrigin k θ) = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LocallyConstant.ext fun Q ↦ ?_)))
  exact (Q.1.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (Q.2 _ rfl) q.unop.property)).elim

variable {θ m} {f g : freeSheaf k R m ⟶ locallyConstantSheaf (S := baseLine k) k M θ ∅}

theorem eq_zero_of_comp_toOrigin (hf : f ≫ toOrigin k θ = 0) : f = 0 := by
  refine sectionEquiv.injective (injective_restriction _ _ (baseLine.not_isUnit_value k m) ?_)
  refine (sectionEquiv_comp f (toOrigin k θ)).symm.trans ?_
  rw [hf, map_zero, map_zero]
  exact (map_zero ((toOrigin k θ).hom.app (op (baseLine.chart k m))).hom).symm

/-- A section of a constant sheaf on the affine line is determined by its restriction to the affine
line without the origin. -/
theorem eq_of_restriction_map_eq (h : (restriction k R (baseLine.coordinate k).openPart).map f =
    (restriction k R (baseLine.coordinate k).openPart).map g) : f = g := by
  let c := baseLine.coordinate k
  let p := baseLine.chart k m
  let v : p.away c ⟶ p := p.awayMap c
  have : Nontrivial (p.away c).ring :=
    (Localization.Away.isDomain (baseLine.value_ne_zero k m)).toNontrivial
  have hv (f : freeSheaf k R m ⟶ locallyConstantSheaf (S := baseLine k) k M θ ∅) :
      (locallyConstantSheaf k M θ ∅).obj.map v.op (sectionEquiv f) =
        f.hom.app (op (p.away c)) (sectionEquiv (freeYonedaMap v)) := by
    rw [← sectionEquiv_comp, sectionEquiv_freeYonedaMap_comp]
  have h' : f.hom.app (op (p.away c)) = g.hom.app (op (p.away c)) :=
    congr(($h).hom.app (op ⟨p.away c, p.openSubstack_away c⟩))
  have hL : Function.Injective ((locallyConstantSheaf (S := baseLine k) k M θ ∅).obj.map v.op) :=
    injective_map _ _ (p.isEtale_awayMap c)
  exact sectionEquiv.injective (hL ((hv f).trans (h' ▸ (hv g).symm)))

end Charts

variable (R) in
/-- The Weil sheaf whose maps to a Weil sheaf are its sections on the affine line. -/
abbrev freeSystem : WeilSystem (baseLine k) k R := (toSystem _ _ _).obj (freeSheaf k R m)

variable (R) in
/-- The restriction of Weil sheaves to the affine line without the origin. -/
abbrev restriction :
    WeilSystem (baseLine k) k R ⥤
      WeilSystem (Weil.openSubstack (baseLine.coordinate k).openPart) k R :=
  Weil.restriction k (baseLine.coordinate k).openPart R

theorem restriction_map_toSystem_toOrigin :
    (restriction k R).map ((toSystem _ _ _).map (toOrigin k θ)) = 0 := by
  let i := restrictionIso k R (baseLine.coordinate k).openPart
  have h : i.hom.app _ ≫ (restriction k R).map ((toSystem _ _ _).map (toOrigin k θ)) = 0 := by
    rw [← Functor.comp_map, ← i.hom.naturality, Functor.comp_map, restriction_map_toOrigin,
      Functor.map_zero, zero_comp]
  rw [← cancel_epi (i.hom.app _), h, comp_zero]

variable {k θ m}

/-- The extension by zero of a constant sheaf on the affine line without the origin has no sections
on the affine line. -/
theorem eq_zero_of_hom (f : freeSystem k R m ⟶ (restriction k R).leftAdjoint.obj
    ((restriction k R).obj (Weil.constantSystem (baseLine k) k θ))) : f = 0 := by
  let L := (toSystem (baseLine k) k R).obj (locallyConstantSheaf k M θ ∅)
  let i := (restriction k R ⋙ (restriction k R).leftAdjoint).mapIso (toSystemConstantIso θ).symm
  let ε := (Adjunction.ofIsRightAdjoint (restriction k R)).counit
  obtain ⟨g, hg⟩ := (toSystem _ _ _).map_surjective ((f ≫ i.hom) ≫ ε.app L)
  have h : ε.app L ≫ (toSystem _ _ _).map (toOrigin k θ) = 0 := by
    refine (ε.naturality ((toSystem _ _ _).map (toOrigin k θ))).symm.trans ?_
    rw [Functor.comp_map, restriction_map_toSystem_toOrigin, Functor.map_zero, zero_comp]
  have h' : g = 0 := eq_zero_of_comp_toOrigin k ((toSystem _ _ _).map_injective (by
    rw [Functor.map_comp, hg, Category.assoc, h, comp_zero, Functor.map_zero]))
  rw [← cancel_mono i.hom, ← cancel_mono (ε.app L), ← hg, h', Functor.map_zero, zero_comp,
    zero_comp]

/-- A section of a constant sheaf on the affine line is determined by its restriction to the affine
line without the origin. -/
theorem injective_restriction_map : Function.Injective
    fun f : freeSystem k R m ⟶ Weil.constantSystem (baseLine k) k θ ↦ (restriction k R).map f := by
  intro f g h
  let T := toSystem (baseLine k) k R
  let e := toSystemConstantIso (S := baseLine k) (F := k) θ
  let i := restrictionIso k R (baseLine.coordinate k).openPart
  obtain ⟨f', hf⟩ := T.map_surjective (f ≫ e.inv)
  obtain ⟨g', hg⟩ := T.map_surjective (g ≫ e.inv)
  have h' : (restriction k R).map (T.map f') = (restriction k R).map (T.map g') := by
    rw [hf, hg, Functor.map_comp, Functor.map_comp]
    exact congrArg (· ≫ _) h
  rw [← cancel_mono e.inv, ← hf, ← hg]
  refine congrArg T.map (eq_of_restriction_map_eq k ?_)
  refine (openSheaves k R _ ⋙ toSystem _ _ _).map_injective ((cancel_mono (i.hom.app _)).1 ?_)
  exact (i.hom.naturality f').trans ((congrArg (i.hom.app _ ≫ ·) h').trans
    (i.hom.naturality g').symm)

/-- The constant sheaf on the affine line has sections. -/
theorem nontrivial_constant_hom [Nontrivial (M.obj (op m))] :
    Nontrivial (freeSystem k R m ⟶ Weil.constantSystem (baseLine k) k θ) := by
  let p := baseLine.chart k m
  let L := locallyConstantSheaf (S := baseLine k) k M θ ∅
  obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum p.ring))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (M.obj (op m))
  let s (x : M.obj (op m)) : freeSheaf k R m ⟶ L :=
    sectionEquiv.symm (LocallyConstant.const (p.locus ∅) x)
  have hs : s x ≠ s y := fun h ↦ hxy (congrArg (fun f : LocallyConstant (p.locus ∅) (M.obj (op m)) ↦
    f ⟨P, fun _ h ↦ h.elim⟩) (sectionEquiv.symm.injective h))
  have : Nontrivial (freeSheaf k R m ⟶ L) := ⟨s x, s y, hs⟩
  exact ((toSystemConstantIso (S := baseLine k) (F := k) θ).symm.homToEquiv.trans
    (Functor.FullyFaithful.ofFullyFaithful (toSystem (baseLine k) k R)).homEquiv.symm).nontrivial

/-- The constant sheaf on the affine line without the origin has sections. -/
theorem nontrivial_hom [Nontrivial (M.obj (op m))] : Nontrivial ((restriction k R).obj
    (freeSystem k R m) ⟶ (restriction k R).obj (Weil.constantSystem (baseLine k) k θ)) :=
  have := nontrivial_constant_hom (k := k) (θ := θ) (m := m)
  injective_restriction_map.nontrivial

variable (k) in
/-- The affine line. -/
def line : LisseEtale (baseLine k) k := (baseLine.chart k 0).scheme 0

/-- The maps to a Weil sheaf are its sections on the affine line. -/
theorem nonempty_hom_equiv (V : WeilSystem (baseLine k) k R) :
    Nonempty ((freeSystem k R m ⟶ V) ≃ (Weil.sections (line k) m).obj V) := by
  let T := toSystem (baseLine k) k R
  let N := T.objPreimage V
  let e : T.obj N ≅ V := T.objObjPreimageIso V
  let p := baseLine.chart k m
  let i := asIso (p.toScheme 0 le_rfl)
  exact ⟨e.symm.homToEquiv.trans (((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.symm.trans
    sectionEquiv.toEquiv).trans
      (N.obj.mapIso i.symm.op ≪≫ (Weil.sections (line k) m).mapIso e).toLinearEquiv.toEquiv)⟩

end WebsterWilliamson.OpenLine
