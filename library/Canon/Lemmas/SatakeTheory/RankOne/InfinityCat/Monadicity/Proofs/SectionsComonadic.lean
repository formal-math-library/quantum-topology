import Canon.Lemmas.InfinityCat.Monadicity.RestrictionComonadic
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Descent.Coaugmentation

/-!
# Restriction of sections at a parameter along a covering map is comonadic

The coCartesian sections at a vertex of parameters, as the quasi-coherent sheaves on a prestack,
are those over the map to the base at that vertex.  So a map of them that restricts families
along `r : C ⟶ K` is conservative and has preserved totalisations of the cosimplicial objects it
splits as soon as every vertex of `K` receives an edge from the image of `r`.

## Main results

* `InfinityCat.MarkedPair.isConservative_of_restrict`
* `InfinityCat.MarkedPair.hasPreservedTotalization_of_restrict`
* `InfinityCat.MarkedPair.isConservative_of_descends`,
  `InfinityCat.MarkedPair.hasPreservedTotalization_of_descends`: the same for a map that factors
  through a covering map into one along which sections descend.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SatakeTheory.RankOne.InfinityCat.MarkedPair

open _root_.InfinityCat _root_.InfinityCat.MarkedPair

variable {X S T T' C K : SSet.{u}} {q : X ⟶ S} {g : K ⊗ T ⟶ S} {t : T _⦋0⦌} {g' : C ⊗ T' ⟶ S}
  {t' : T' _⦋0⦌} {r : C ⟶ K}
  {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}

/-- A map of sections at parameters that restricts families is, up to isomorphisms, restriction
of the sections without parameters. -/
theorem exists_restrict_square (hg : r ≫ baseAt g t = baseAt g' t')
    (hF : C ◁ F ≫ MarkedPair.sectionFamily q g' t' = r ▷ _ ≫ MarkedPair.sectionFamily q g t) :
    ∃ (Φ : (sectionsAt q g t : SSet.{u}) ⟶
        (coCartesianSections q (fst K Δ[0] ≫ baseAt g t) : SSet.{u}))
      (Ψ : (sectionsAt q g' t' : SSet.{u}) ⟶
        (coCartesianSections q (r ▷ Δ[0] ≫ fst K Δ[0] ≫ baseAt g t) : SSet.{u})),
      IsIso Φ ∧ IsIso Ψ ∧
        Φ ≫ coCartesianSectionsRestrict q (fst K Δ[0] ≫ baseAt g t) r = F ≫ Ψ := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g₀ : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ baseAt g t
  let res := coCartesianSectionsRestrict q g₀ r
  have hres : res ≫ coCartesianSectionsProj q (r ▷ Δ[0] ≫ g₀) = coCartesianSectionsProj q g₀ :=
    coCartesianSectionsRestrict_proj q g₀ r
  have hb : baseAt (r ▷ Δ[0] ≫ g₀) pt = r ≫ baseAt g t := by
    rw [baseAt, ← Category.assoc, lift_whiskerRight, Category.id_comp, lift_fst_assoc]
  obtain ⟨Φ, hΦ⟩ := exists_restrict (q := q) (g := g) (t := t) (g' := g₀) (t' := pt) (𝟙 K)
    (by rw [Category.id_comp, baseAt_fst])
  obtain ⟨Ψ, hΨ⟩ := exists_restrict (q := q) (g := g') (t := t') (g' := r ▷ Δ[0] ≫ g₀) (t' := pt)
    (𝟙 C) (by rw [Category.id_comp, hb, hg])
  have := isIso_of_restrict_id (baseAt_fst (baseAt g t)).symm hΦ
  have := isIso_of_restrict_id (hg.symm.trans hb.symm) hΨ
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g₀) pt
  have := isIso_fibre_ι_point (coCartesianSectionsProj q (r ▷ Δ[0] ≫ g₀)) pt
  have hfib : C ◁ fibreMap res hres pt ≫ MarkedPair.sectionFamily q (r ▷ Δ[0] ≫ g₀) pt =
      r ▷ _ ≫ MarkedPair.sectionFamily q g₀ pt := by
    have e : res ≫ (coCartesianSections q (r ▷ Δ[0] ≫ g₀)).ι =
        (coCartesianSections q g₀).ι ≫ (MonoidalClosed.pre r).app X ▷ Δ[0] :=
      Subcomplex.lift_ι _ _
    refine whiskerLeft_sectionFamily_of_pre ?_
    rw [← Category.assoc, show fibreMap res hres pt ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι =
      (sectionsAt q g₀ pt).ι ≫ res from Subcomplex.lift_ι _ _, Category.assoc, reassoc_of% e,
      whiskerRight_fst]
    simp only [Category.assoc]
  refine ⟨Φ ≫ (sectionsAt q g₀ pt).ι, Ψ ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι, inferInstance,
    inferInstance, ?_⟩
  have e₁ : Φ ≫ fibreMap res hres pt = F ≫ Ψ := by
    refine sectionsAt_hom_ext ?_
    rw [whiskerLeft_comp_sectionFamily hΦ hfib, whiskerLeft_comp_sectionFamily hF hΨ,
      Category.comp_id, Category.id_comp]
  have e₂ : fibreMap res hres pt ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι =
      (sectionsAt q g₀ pt).ι ≫ res := Subcomplex.lift_ι _ _
  calc (Φ ≫ (sectionsAt q g₀ pt).ι) ≫ res
      = Φ ≫ fibreMap res hres pt ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι :=
        (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) e₂.symm)
    _ = (F ≫ Ψ) ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)
    _ = F ≫ Ψ ≫ (sectionsAt q (r ▷ Δ[0] ≫ g₀) pt).ι := Category.assoc _ _ _

variable [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hr : ∀ k, ∃ c, Nonempty (Edge (r.app _ c) k)) (hg : r ≫ baseAt g t = baseAt g' t')
  (hF : C ◁ F ≫ MarkedPair.sectionFamily q g' t' = r ▷ _ ≫ MarkedPair.sectionFamily q g t)

include hq hr hg hF

/-- **A map that restricts families along a covering map is conservative.** -/
theorem isConservative_of_restrict : IsConservative F := by
  have := hq.1
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_coCartesianSections_point q (fst K Δ[0] ≫ baseAt g t)
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_restrict_square hg hF
  have := quasicategory_coCartesianSections_point q (r ▷ Δ[0] ≫ fst K Δ[0] ≫ baseAt g t)
  exact isConservative_of_square (isEquivalence_of_isIso Φ)
    (by rw [h]; exact areNaturallyEquivalent_refl _)
    (isConservative_coCartesianSectionsRestrict hq r hr)

/-- **A map that restricts families along a covering map preserves split totalisations.** -/
theorem hasPreservedTotalization_of_restrict
    (V : CosimplicialObjectIn (sectionsAt q g t : SSet.{u})) (hV : IsFSplit F V) :
    HasPreservedTotalization F V := by
  have := hq.1
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := g') (t := t') hq.1
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_restrict_square hg hF
  have := quasicategory_coCartesianSections_point q (fst K Δ[0] ≫ baseAt g t)
  have := quasicategory_coCartesianSections_point q (r ▷ Δ[0] ≫ fst K Δ[0] ≫ baseAt g t)
  exact hasPreservedTotalization_of_square (isEquivalence_of_isIso Φ) (isEquivalence_of_isIso Ψ)
    (by rw [h]; exact areNaturallyEquivalent_refl _)
    (hasPreservedTotalization_coCartesianSectionsRestrict hq r hr rfl) V hV

omit [Quasicategory S] hr in
/-- A map that restricts families along a composite is, through an equivalence, one along the
first map when sections descend along the second. -/
theorem exists_descends_factor {K' : SSet.{u}} (j : K' ⟶ K) (r₀ : C ⟶ K') (hj : r₀ ≫ j = r)
    (hd : Descends q (baseAt g t) j) :
    ∃ (E : (sectionsAt q g t : SSet.{u}) ⟶ sectionsOver q (j ≫ baseAt g t))
      (F₀ : sectionsOver q (j ≫ baseAt g t) ⟶ (sectionsAt q g' t' : SSet.{u})),
      IsEquivalence E ∧ E ≫ F₀ = F ∧
        r₀ ≫ baseAt (fst K' Δ[0] ≫ j ≫ baseAt g t) (stdSimplex.obj₀Equiv.symm 0) =
          baseAt g' t' ∧
        C ◁ F₀ ≫ MarkedPair.sectionFamily q g' t' = r₀ ▷ _ ≫
          MarkedPair.sectionFamily q (fst K' Δ[0] ≫ j ≫ baseAt g t) (stdSimplex.obj₀Equiv.symm 0) :=
            by
  have hb : r₀ ≫ baseAt (fst K' Δ[0] ≫ j ≫ baseAt g t) (stdSimplex.obj₀Equiv.symm 0) =
      baseAt g' t' := by rw [baseAt_fst, ← Category.assoc, hj, hg]
  obtain ⟨E, hE⟩ := exists_restrict (q := q) (g := g) (t := t)
    (g' := fst K' Δ[0] ≫ j ≫ baseAt g t) (t' := stdSimplex.obj₀Equiv.symm 0) j
    (baseAt_fst _).symm
  obtain ⟨F₀, hF₀⟩ := exists_restrict (q := q) (g := fst K' Δ[0] ≫ j ≫ baseAt g t)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := g') (t' := t') r₀ hb
  refine ⟨E, F₀, (Descends.iff_isEquivalence hq.1 rfl (baseAt_fst _) hE).2 hd, ?_, hb, hF₀⟩
  refine sectionsAt_hom_ext ?_
  rw [whiskerLeft_comp_sectionFamily hE hF₀, hj, hF]

variable {K' : SSet.{u}} (j : K' ⟶ K) (r₀ : C ⟶ K') (hj : r₀ ≫ j = r)
  (hd : Descends q (baseAt g t) j) (hr₀ : ∀ k, ∃ c, Nonempty (Edge (r₀.app _ c) k))

omit hr

include hj hd hr₀

/-- **A map that restricts families along a map that covers a part to which sections descend is
conservative.** -/
theorem isConservative_of_descends : IsConservative F := by
  have := hq.1
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := g') (t := t') hq.1
  obtain ⟨E, F₀, hE, rfl, hb, hF₀⟩ := exists_descends_factor hq hg hF j r₀ hj hd
  have := quasicategory_sectionsOver hq.1 (j ≫ baseAt g t)
  refine isConservative_of_square (b := 𝟙 _) hE ?_ (isConservative_of_restrict hq hr₀ hb hF₀)
  rw [Category.comp_id]
  exact areNaturallyEquivalent_refl _

/-- **A map that restricts families along a map that covers a part to which sections descend
preserves split totalisations.** -/
theorem hasPreservedTotalization_of_descends
    (V : CosimplicialObjectIn (sectionsAt q g t : SSet.{u})) (hV : IsFSplit F V) :
    HasPreservedTotalization F V := by
  have := hq.1
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := g') (t := t') hq.1
  obtain ⟨E, F₀, hE, rfl, hb, hF₀⟩ := exists_descends_factor hq hg hF j r₀ hj hd
  have := quasicategory_sectionsOver hq.1 (j ≫ baseAt g t)
  refine hasPreservedTotalization_of_square hE (isEquivalence_of_isIso (𝟙 _)) ?_
    (hasPreservedTotalization_of_restrict hq hr₀ hb hF₀) V hV
  rw [Category.comp_id]
  exact areNaturallyEquivalent_refl _

end SatakeTheory.RankOne.InfinityCat.MarkedPair
