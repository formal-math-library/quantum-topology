import Canon.Lemmas.MainEquivalence.HorizontalSections.StructureMapLifts

/-!
# Families of algebras with the same lifts

Let `p : E ⟶ D` be a coCartesian fibration with a section of units and `q` a left fibration over
`K`.  A structure map from `q` to the arrows from a family `a` over `K` to units is a map from the
restriction of `a` to the units.  If `q` classifies these arrows, and another structure map does not
change lifts along left fibrations, the two families are isomorphic over the two maps.

## Main results

* `MainEquivalence.exists_structureEdge`: the map of families under a structure map.
* `MainEquivalence.exists_isIso_of_bijective_postcomp`: the isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.sectionsAt LanglandsSpectral
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsSpectral.StructureArrows (HasCartesianComposites HasInitialComposites structureUnder)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {E D K P : SSet.{u}} {p : E ⟶ D} {v : K ⟶ D} {s : D ⟶ E}

/-- The map of families under a structure map. -/
theorem exists_structureEdge {q : P ⟶ K} {a : (sectionsOver p v) _⦋0⦌}
    (m : P ⟶ sectionArrows p (universalSectionValue a) (v ≫ s))
    (hm : m ≫ sectionArrows.proj p (universalSectionValue a) (v ≫ s) = q) {vP : P ⟶ D}
    (hqv : q ≫ v = vP) {N : (sectionsOver p vP) _⦋0⦌} (hN : universalSectionValue N = vP ≫ s) :
    ∃ ε : Edge ((restriction p q hqv).app _ a) N,
      cylinder ε = (β_ P Δ[1]).hom ≫ sectionArrows.arrow m := by
  refine exists_edge_of_cylinder ((β_ P Δ[1]).hom ≫ sectionArrows.arrow m) ?_ ?_ ?_
  · rw [Category.assoc, sectionArrows.arrow_comp_proj, braiding_hom_snd_assoc,
      universalSectionValue_comp, reassoc_of% hm, base_fst, hqv]
  · rw [← Category.assoc, show ι₀ ≫ (β_ P Δ[1]).hom = endIncl 0 P from rfl,
      sectionArrows.endIncl_zero_arrow, reassoc_of% hm,
      value_app (whiskerLeft_restriction_family q hqv)]
  · rw [← Category.assoc, show ι₁ ≫ (β_ P Δ[1]).hom = endIncl 1 P from rfl,
      sectionArrows.endIncl_one_arrow, reassoc_of% hm, reassoc_of% hqv]
    exact hN.symm

/-- **Families of algebras with the same lifts are isomorphic**, and the isomorphism carries one
structure map to the other. -/
theorem exists_isIso_of_bijective_postcomp (hp : IsCoCartesianFibration p) [Quasicategory D]
    [Quasicategory K] (hs : s ≫ p = 𝟙 D) (hsc : ∀ e, IsCoCartesianEdge p (s.app _ e))
    (hv : SSet.leftFibrations v) {q : P ⟶ K} (hq : SSet.leftFibrations q)
    {a C : (sectionsOver p v) _⦋0⦌}
    (mA : P ⟶ sectionArrows p (universalSectionValue a) (v ≫ s))
    (hmA : mA ≫ sectionArrows.proj p (universalSectionValue a) (v ≫ s) = q)
    (hyA : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects q y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mA hmA y))
    (hyA' : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects q y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasInitialComposites (u ≫ structureUnder mA hmA y))
    (m : P ⟶ sectionArrows p (universalSectionValue C) (v ≫ s))
    (hm : m ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = q)
    (hyC : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶
      underObjects (sectionArrows.proj p (universalSectionValue C) (v ≫ s)) y,
        IsStronglyInitial (SSet.yonedaEquiv u) ∧
          HasCartesianComposites (u ≫ structureUnder (𝟙 _) (Category.id_comp _) y))
    (H : ∀ {A : SSet.{u}} (z : A ⟶ K), SSet.leftFibrations z →
      Function.Bijective (SSet.mapπ₀ (mapOver.postcomp z m hm)))
    {vP : P ⟶ D} (hqv : q ≫ v = vP) {N : (sectionsOver p vP) _⦋0⦌}
    (hN : universalSectionValue N = vP ≫ s)
    (εA : Edge ((restriction p q hqv).app _ a) N)
    (hεA : cylinder εA = (β_ P Δ[1]).hom ≫ sectionArrows.arrow mA)
    (εC : Edge ((restriction p q hqv).app _ C) N)
    (hεC : cylinder εC = (β_ P Δ[1]).hom ≫ sectionArrows.arrow m) :
    have := MarkedPair.quasicategory_sectionsOver hp.1 v
    have := MarkedPair.quasicategory_sectionsOver hp.1 vP
    ∃ f : HomotopyCategory.mk (V := (truncation 2).obj (sectionsOver p v)) C ⟶
        HomotopyCategory.mk a, IsIso f ∧
      (mapHomotopyCategory ((truncation 2).map (restriction p q hqv))).map f ≫
        HomotopyCategory.homMk εA.toTruncated = HomotopyCategory.homMk εC.toTruncated := by
  intro _ _
  have hqc : ∀ {L : SSet.{u}} (w : L ⟶ D), Quasicategory (sectionsOver p w) :=
    MarkedPair.quasicategory_sectionsOver hp.1
  have := hp.1
  have hbs : ∀ {L : SSet.{u}} (w : L ⟶ D), (w ≫ s) ≫ p = w := fun w => by
    rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨f, hf⟩ := (StructureArrows.bijective_map_comp hp hs (whiskerLeft_restriction_family q hqv)
    C a εA (by
      rw [base_fst, reassoc_of% hqv]
      exact hN.symm) mA hmA hεA hyA).2 (HomotopyCategory.homMk εC.toTruncated)
  obtain ⟨x, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨Q, hQ, hQ₂, hQ₀, hQ₁⟩ := exists_prism_of_comp_eq (x.map (restriction p q hqv)) εA εC
    ((congrArg (· ≫ _) (SSet.Truncated.mapHomotopyCategory_homMk _ _).symm).trans hf)
  have hd {A Z : SSet.{u}} {M : K ⟶ E} (n : Z ⟶ sectionArrows p M (v ≫ s)) (l : A ⟶ Z) :
      (β_ A Δ[1]).hom ≫ sectionArrows.arrow (l ≫ n) =
        l ▷ Δ[1] ≫ (β_ Z Δ[1]).hom ≫ sectionArrows.arrow n := by
    rw [sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]
  have key : ∀ (C' : (sectionsOver p v) _⦋0⦌) {A : SSet.{u}} (z : A ⟶ K) (_ : SSet.leftFibrations z)
      (mC : A ⟶ sectionArrows p (universalSectionValue C') (v ≫ s))
      (hmC : mC ≫ sectionArrows.proj p (universalSectionValue C') (v ≫ s) = z)
      (_ : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects z y,
        IsStronglyInitial (SSet.yonedaEquiv u) ∧
          HasCartesianComposites (u ≫ structureUnder mC hmC y)),
      Function.Bijective fun φ : HomotopyCategory.mk
          (V := (truncation 2).obj (sectionsOver p v)) a ⟶ HomotopyCategory.mk C' =>
        HomotopyCategory.homMk x.toTruncated ≫ φ := by
    intro C' A z hz mC hmC hyC'
    have := hqc (z ≫ v)
    obtain ⟨N', hN'⟩ := exists_universalSectionValue_eq (p := p) ((z ≫ v) ≫ s) (hbs _) fun e => by
      rw [NatTrans.comp_app_apply]
      exact hsc _
    have hN'' : z ≫ v ≫ s = universalSectionValue N' := by
      rw [hN', Category.assoc]
    obtain ⟨ε, hε⟩ := exists_structureEdge mC hmC rfl hN'
    have hbij (B : (sectionsOver p v) _⦋0⦌) :=
      StructureArrows.bijective_map_comp hp hs (whiskerLeft_restriction_family z rfl) B C' ε
        (by rw [base_fst]; exact hN'') mC hmC hε hyC'
    obtain ⟨ΨA, hΨA, hΨA'⟩ := StructureArrows.exists_bijective_lifts (p := p) (s := s)
      (G' := fst A Δ[0] ≫ z ≫ v) (t := trivialParameter) (j := z) mA hmA
      (StructureArrows.isWeakEquivalence_postcomp_of_underObjects hs (universalSectionValue_comp a)
        hv (isCoCartesianEdge_value a) hq mA hmA z fun t => hyA' _)
      (x := (restriction p z rfl).app _ a) (y := N')
      (value_app (whiskerLeft_restriction_family z rfl) a).symm hN''
    obtain ⟨ΨC, hΨC, hΨC'⟩ := StructureArrows.exists_bijective_lifts (p := p) (s := s)
      (G' := fst A Δ[0] ≫ z ≫ v) (t := trivialParameter) (j := z)
      (𝟙 (sectionArrows p (universalSectionValue C) (v ≫ s))) (Category.id_comp _)
      (by
        rw [mapOver.postcomp_id _ _ _ rfl]
        exact HigherCat.isWeakEquivalence_of_isIso _)
      (x := (restriction p z rfl).app _ C) (y := N')
      (value_app (whiskerLeft_restriction_family z rfl) C).symm hN''
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (bijective_comp_map_of_lifts (f := 𝟙 K) (g := 𝟙 A) (q := q) (q' := q) (gP := 𝟙 P)
        (c' := m) (Ff := 𝟙 (sectionsOver p v)) (h := z) (h' := z)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (whiskerLeft_restriction_family z rfl) (whiskerLeft_restriction_family z rfl)
        (by rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]) ε ε
        ((congrArg (· ≫ cylinder ε) (id_whiskerRight A Δ[1])).trans (Category.id_comp _)).symm
        (hbij a) (hbij C) ((β_ P Δ[1]).hom ≫ sectionArrows.arrow mA)
        ((β_ _ Δ[1]).hom ≫ sectionArrows.arrow (𝟙 _)) hΨA
        (fun l => (hΨA' l).imp fun _ h => ⟨h.1.trans (hd mA _), h.2⟩) hΨC
        (fun l => (hΨC' l).imp fun _ h => ⟨h.1.trans (hd (𝟙 _) _), h.2⟩) (mapOver.postcomp z m hm)
        (H z hz) (fun l => ⟨mapOverVertex l, mapOverVertex_comp l,
          (Category.comp_id _).trans (Category.id_comp _).symm, (Category.assoc _ _ _).symm⟩)
        x Q (by rw [hQ, base_fst, base_fst, hqv])
        (hQ₂.trans (cylinder_map (whiskerLeft_restriction_family q hqv) x))
        (hQ₀.trans (hεA.trans (by rw [id_whiskerRight, Category.id_comp])))
        (hQ₁.trans (hεC.trans ((congrArg (fun n => (β_ P Δ[1]).hom ≫ sectionArrows.arrow n)
          (Category.comp_id m).symm).trans (hd (𝟙 _) m)))))
    obtain ⟨y, rfl⟩ := TwoCells.exists_homMk_eq φ
    exact congrArg (_ ≫ ·) (SSet.Truncated.mapHomotopyCategory_homMk _ _)
  obtain ⟨g, hg⟩ := (key C _ (sectionArrows.leftFibrations_proj_of_source
    (by rw [universalSectionValue_comp, hbs]) (isCoCartesianEdge_value C)) (𝟙 _)
    (Category.id_comp _) hyC).2 (𝟙 _)
  refine ⟨_, ⟨g, hg, (key a q hq mA hmA hyA).1 ?_⟩, hf⟩
  dsimp only at hg ⊢
  rw [reassoc_of% hg, Category.comp_id]

end MainEquivalence

end
