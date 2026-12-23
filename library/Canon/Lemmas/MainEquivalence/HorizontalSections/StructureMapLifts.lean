import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsSpectral.SL.UniversalElement

/-!
# The structure map of a universal element

Let `p : E ⟶ D` be an inner fibration with a section `s` of units, `f : K' ⟶ K` a map over `D`
and `b ⟶ f^* C` an arrow of families of objects over `K'`.  Suppose that `Z` classifies the arrows
from `b` to units, and let `P` be a left fibration over `K` whose base change to `K'` maps to `Z`.
If the arrow is universal over `P`, this gives a map from `P` to the arrows from `C` to units.  It
is bijective on lifts along every map over which the arrow is universal and `P` has the lifts of
`Z`.

## Main results

* `MainEquivalence.exists_structureMap`: the map.
* `MainEquivalence.bijective_postcomp_structureMap`: its effect on lifts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.sectionsAt LanglandsSpectral
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsSpectral.StructureArrows (HasInitialComposites structureUnder)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {E D K K' P P' Z : SSet.{u}} {p : E ⟶ D} {v : K ⟶ D} {v' : K' ⟶ D} {s : D ⟶ E}

/-- The cylinder of an edge with the simplex of the image of another. -/
theorem cylinder_of_edge_eq {T : SSet.{u}} {w : T ⟶ D} {z : T ⟶ K} (hz : z ≫ v = w)
    {x y : (sectionsOver p v) _⦋0⦌} (e : Edge x y) {x' y' : (sectionsOver p w) _⦋0⦌}
    (e' : Edge x' y') (h : e'.edge = (restriction p z hz).app _ e.edge) :
    cylinder e' = z ▷ Δ[1] ≫ cylinder e := by
  rw [← cylinder_map (whiskerLeft_restriction_family z hz) e, cylinder, cylinder, h]
  rfl

/-- **The structure map of a universal element**: an arrow `b ⟶ f^* C` which is universal over
`P` and a lift of the base change of `P` to the classifying family of `b` give a map from `P` to
the arrows from `C` to units. -/
theorem exists_structureMap (hp : InnerFibration p) (hs : s ≫ p = 𝟙 D)
    (hsc : ∀ e, IsCoCartesianEdge p (s.app _ e)) {f : K' ⟶ K} (hfv : f ≫ v = v')
    {q : P ⟶ K} {q' : P' ⟶ K'} {g : P' ⟶ P} {r : Z ⟶ K'} (c : P' ⟶ Z)
    (hc : c ≫ r = q') {C : (sectionsOver p v) _⦋0⦌} {b : (sectionsOver p v') _⦋0⦌}
    (e : Edge b ((restriction p f hfv).app _ C))
    (mB : Z ⟶ sectionArrows p (universalSectionValue b) (v' ≫ s))
    (hmB : mB ≫ sectionArrows.proj p (universalSectionValue b) (v' ≫ s) = r)
    {vP : P ⟶ D} {vP' : P' ⟶ D} (hq : q ≫ v = vP) (hq' : q' ≫ v' = vP') (hg : g ≫ vP = vP')
    (d : Edge ((restriction p q' hq').app _ b)
      ((restriction p g hg).app _ ((restriction p q hq).app _ C)))
    (hd : d.edge = (restriction p q' hq').app _ e.edge)
    (hu : InfinityCat.IsUniversalArrow (restriction p g hg) d) :
    ∃ m : P ⟶ sectionArrows p (universalSectionValue C) (v ≫ s),
      m ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = q ∧
      ∃ Q : P' ⊗ Δ[2] ⟶ E, Q ≫ p = fst _ _ ≫ vP' ∧
        P' ◁ stdSimplex.δ 2 ≫ Q = q' ▷ Δ[1] ≫ cylinder e ∧
        P' ◁ stdSimplex.δ 0 ≫ Q = g ▷ Δ[1] ≫ (β_ P Δ[1]).hom ≫ sectionArrows.arrow m ∧
        P' ◁ stdSimplex.δ 1 ≫ Q = c ▷ Δ[1] ≫ (β_ Z Δ[1]).hom ≫ sectionArrows.arrow mB := by
  have hqc : ∀ {L : SSet.{u}} (w : L ⟶ D), Quasicategory (sectionsOver p w) :=
    MarkedPair.quasicategory_sectionsOver hp
  have := hqc v
  have := hqc v'
  have := hqc vP
  have := hqc vP'
  have hbs : ∀ {L : SSet.{u}} (w : L ⟶ D), (w ≫ s) ≫ p = w := fun w => by
    rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨N, hN⟩ := exists_universalSectionValue_eq (p := p) (vP ≫ s) (hbs _) fun e => by
    rw [NatTrans.comp_app_apply]
    exact hsc _
  obtain ⟨x, hx⟩ := exists_edge_of_cylinder (p := p) (G := fst P' Δ[0] ≫ vP')
    (t := trivialParameter) (a := (restriction p q' hq').app _ b)
    (b := (restriction p g hg).app _ N) (c ▷ Δ[1] ≫ (β_ Z Δ[1]).hom ≫ sectionArrows.arrow mB)
    (by
      rw [Category.assoc, Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hmB,
        braiding_hom_snd_assoc, whiskerRight_fst_assoc, universalSectionValue_comp,
        reassoc_of% hc, base_fst, hq'])
    (by
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, show ι₀ ≫ (β_ Z Δ[1]).hom = endIncl 0 Z from rfl,
        sectionArrows.endIncl_zero_arrow, reassoc_of% hmB, reassoc_of% hc,
        value_app (whiskerLeft_restriction_family q' hq')])
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, show ι₁ ≫ (β_ Z Δ[1]).hom = endIncl 1 Z from rfl,
        sectionArrows.endIncl_one_arrow, reassoc_of% hmB, reassoc_of% hc,
        value_app (whiskerLeft_restriction_family g hg), reassoc_of% hq', ← hg, Category.assoc]
      exact (congrArg (g ≫ ·) hN).symm)
  obtain ⟨φ, hφ⟩ := (hu.bijective_homMk N).2 (HomotopyCategory.homMk x.toTruncated)
  obtain ⟨y, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨Q, hQ, hQ₂, hQ₀, hQ₁⟩ := exists_prism_of_comp_eq d (y.map (restriction p g hg)) x
    ((congrArg (HomotopyCategory.homMk d.toTruncated ≫ ·)
      (SSet.Truncated.mapHomotopyCategory_homMk _ _).symm).trans hφ)
  obtain ⟨m, hm, hma⟩ := sectionArrows.exists_lift (q := p) (a := universalSectionValue C)
    (b := v ≫ s) q ((β_ Δ[1] P).hom ≫ cylinder y)
    (by
      rw [← Category.assoc, sectionsAt.endIncl_braiding]
      exact (ι₀_cylinder y).trans (value_app (whiskerLeft_restriction_family q hq) C))
    (by
      rw [← Category.assoc, sectionsAt.endIncl_braiding]
      exact (ι₁_cylinder y).trans (hN.trans (by rw [← hq, Category.assoc])))
    (by
      rw [Category.assoc, cylinder_comp, braiding_hom_fst_assoc, base_fst,
        universalSectionValue_comp, hq])
  refine ⟨m, hm, Q, ?_, ?_, ?_, ?_⟩
  · rw [hQ, base_fst]
  · rw [hQ₂, cylinder_of_edge_eq hq' e d hd]
  · rw [hQ₀, cylinder_map (whiskerLeft_restriction_family g hg), hma,
      SymmetricCategory.symmetry_assoc]
  · rw [hQ₁, hx]

/-- **The structure map does not change lifts** along `z`, when the universal element is universal
over `z` and the lift does not change lifts along `z`. -/
theorem bijective_postcomp_structureMap [Quasicategory D] (hp : InnerFibration p) (hs : s ≫ p = 𝟙 D)
    (hsc : ∀ e, IsCoCartesianEdge p (s.app _ e)) {f : K' ⟶ K} (hfv : f ≫ v = v')
    (hv' : SSet.leftFibrations v')
    {q : P ⟶ K} {q' : P' ⟶ K'} {g : P' ⟶ P} (sqP : IsPullback g q' q f) {r : Z ⟶ K'}
    (hr : SSet.leftFibrations r) (c : P' ⟶ Z)
    (hc : c ≫ r = q') {C : (sectionsOver p v) _⦋0⦌} {b : (sectionsOver p v') _⦋0⦌}
    (e : Edge b ((restriction p f hfv).app _ C))
    (mB : Z ⟶ sectionArrows p (universalSectionValue b) (v' ≫ s))
    (hmB : mB ≫ sectionArrows.proj p (universalSectionValue b) (v' ≫ s) = r)
    (hyB : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects r y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasInitialComposites (u ≫ structureUnder mB hmB y))
    (m : P ⟶ sectionArrows p (universalSectionValue C) (v ≫ s))
    (hm : m ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = q)
    (Q : P' ⊗ Δ[2] ⟶ E) (hQ : Q ≫ p = fst _ _ ≫ q' ≫ v')
    (hQ₂ : P' ◁ stdSimplex.δ 2 ≫ Q = q' ▷ Δ[1] ≫ cylinder e)
    (hQ₀ : P' ◁ stdSimplex.δ 0 ≫ Q = g ▷ Δ[1] ≫ (β_ P Δ[1]).hom ≫ sectionArrows.arrow m)
    (hQ₁ : P' ◁ stdSimplex.δ 1 ≫ Q = c ▷ Δ[1] ≫ (β_ Z Δ[1]).hom ≫ sectionArrows.arrow mB)
    {T T' : SSet.{u}} {z : T ⟶ K} {z' : T' ⟶ K'} {h : T' ⟶ T} (w : z' ≫ f = h ≫ z)
    {vT : T ⟶ D} {vT' : T' ⟶ D} (hz : z ≫ v = vT) (hz' : z' ≫ v' = vT') (hh : h ≫ vT = vT')
    (d : Edge ((restriction p z' hz').app _ b)
      ((restriction p h hh).app _ ((restriction p z hz).app _ C)))
    (hd : d.edge = (restriction p z' hz').app _ e.edge)
    (hu : InfinityCat.IsUniversalArrow (restriction p h hh) d)
    (hl : Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc w))) :
    Function.Bijective (SSet.mapπ₀ (mapOver.postcomp z m hm)) := by
  have hqc : ∀ {L : SSet.{u}} (w : L ⟶ D), Quasicategory (sectionsOver p w) :=
    MarkedPair.quasicategory_sectionsOver hp
  have := hqc v
  have := hqc v'
  have := hqc vT
  have := hqc vT'
  have hbs : ∀ {L : SSet.{u}} (w : L ⟶ D), (w ≫ s) ≫ p = w := fun w => by
    rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨N, hN⟩ := exists_universalSectionValue_eq (p := p) (vT ≫ s) (hbs _) fun e => by
    rw [NatTrans.comp_app_apply]
    exact hsc _
  obtain ⟨Ψ, hΨ, hΨ'⟩ := StructureArrows.exists_bijective_lifts (p := p) (s := s)
    (G' := fst T Δ[0] ≫ vT) (t := trivialParameter) (j := z)
    (𝟙 (sectionArrows p (universalSectionValue C) (v ≫ s))) (Category.id_comp _)
    (by
      rw [mapOver.postcomp_id _ _ _ rfl]
      exact HigherCat.isWeakEquivalence_of_isIso _)
    (x := (restriction p z hz).app _ C) (y := N)
    (value_app (whiskerLeft_restriction_family z hz) C).symm
    (by rw [reassoc_of% hz]; exact hN.symm)
  obtain ⟨Φ, hΦ, hΦ'⟩ := StructureArrows.exists_bijective_lifts (p := p) (s := s)
    (G' := fst T' Δ[0] ≫ vT') (t := trivialParameter) (j := z') mB hmB
    (StructureArrows.isWeakEquivalence_postcomp_of_underObjects hs (universalSectionValue_comp b)
      hv' (isCoCartesianEdge_value b) hr mB hmB z' fun t => hyB _)
    (x := (restriction p z' hz').app _ b) (y := (restriction p h hh).app _ N)
    (value_app (whiskerLeft_restriction_family z' hz') b).symm
    (by
      rw [reassoc_of% hz', value_app (whiskerLeft_restriction_family h hh), ← hh, Category.assoc]
      exact (congrArg (h ≫ ·) hN).symm)
  have key : ∀ l, Φ (SSet.mapπ₀ (liftsAlong sqP c hc w) l) =
      HomotopyCategory.homMk d.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map (restriction p h hh))).map
          (Ψ (SSet.mapπ₀ (mapOver.postcomp z m hm) l)) := fun l => by
    obtain ⟨l, rfl⟩ := π₀.mk_surjective l
    obtain ⟨x, hx, hx'⟩ := hΨ' ((mapOver.postcomp z m hm).app _ l)
    obtain ⟨y, hy, hy'⟩ := hΦ' ((liftsAlong sqP c hc w).app _ l)
    obtain ⟨l', hl'q, hl'g, hl'c⟩ := exists_mapOverVertex_liftsAlong sqP c hc w l
    have hx₁ : cylinder x = mapOverVertex l ▷ Δ[1] ≫ (β_ P Δ[1]).hom ≫ sectionArrows.arrow m := by
      refine (hx.trans (congrArg (fun k => (β_ T Δ[1]).hom ≫ sectionArrows.arrow k)
        ((Category.comp_id _).trans (Category.assoc _ _ _).symm :
          _ = mapOverVertex l ≫ m))).trans ?_
      rw [sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hx', hy']
    refine (homMk_comp_of_prism d (x.map (restriction p h hh)) y (l' ▷ Δ[2] ≫ Q) ?_ ?_ ?_
      ?_).symm.trans (congrArg (HomotopyCategory.homMk d.toTruncated ≫ ·)
        (SSet.Truncated.mapHomotopyCategory_homMk _ _).symm)
    · rw [Category.assoc, hQ, whiskerRight_fst_assoc, reassoc_of% hl'q, hz', base_fst]
    · rw [whisker_exchange_assoc, hQ₂, cylinder_of_edge_eq hz' e d hd, ← comp_whiskerRight_assoc,
        hl'q]
    · rw [whisker_exchange_assoc, hQ₀, cylinder_map (whiskerLeft_restriction_family h hh), hx₁,
        ← comp_whiskerRight_assoc, hl'g, comp_whiskerRight_assoc]
    · rw [whisker_exchange_assoc, hQ₁, hy, hl'c, ← comp_whiskerRight_assoc,
        sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]
  have h₁ := hΦ.comp hl
  have h₂ := (hu.bijective_homMk N).comp hΨ
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  exact (congrArg Function.Bijective (funext key)).mp h₁

end MainEquivalence

end
