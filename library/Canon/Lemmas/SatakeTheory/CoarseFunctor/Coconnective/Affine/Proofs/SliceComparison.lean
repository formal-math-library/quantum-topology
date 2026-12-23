import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.VerticalClasses

/-!
# Comparison maps over a base change are composition with pairs

Let `e : x ⟶ F d` be a morphism into a restricted coCartesian section and `c` a map out of pairs
that composes `e` with the restrictions of arrows.  Over a map `j : K₁ ⟶ K` composition with `c`
is the comparison map of the restricted morphism, on the mapping spaces of sections over `K₁`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_mapSpace_iso_over`: mapping spaces over `K₁`.
* `SatakeTheory.CoarseFunctor.exists_isComparisonMap_pairsPush`: the comparison map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat InfinityCat.sectionsAt InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {K K₁ B E T L : SSet.{u}} {q : E ⟶ B}

/-- Sections over `K₁` of the arrows between restrictions are maps over `K` to the arrows. -/
theorem exists_mapOver_iso_of_eq (j : K₁ ⟶ K) {a b : K ⟶ E} {a₁ b₁ : K₁ ⟶ E} (ha : a₁ = j ≫ a)
    (hb : b₁ = j ≫ b) :
    ∃ Ψ : mapOver (𝟙 K₁) (sectionArrows.proj q a₁ b₁) ⟶ mapOver j (sectionArrows.proj q a b),
      IsIso Ψ ∧ sectionArrows.cylinder (K₁ ◁ Ψ ≫ mapOver.ev _ _) =
        sectionArrows.cylinder (mapOver.ev (𝟙 K₁) (sectionArrows.proj q a₁ b₁)) := by
  subst ha hb
  let p := sectionArrows.proj q (j ≫ a) (j ≫ b)
  let p' := sectionArrows.proj q a b
  have h : mapOver.ev (𝟙 K₁) p ≫ p = fst _ _ := (mapOver.ev_comp _ _).trans (Category.comp_id _)
  have h' : mapOver.ev j p' ≫ p' = fst _ _ ≫ j := mapOver.ev_comp _ _
  let n := sectionArrows.reindex (a' := a) (b' := b) (mapOver.ev (𝟙 K₁) p) (fst _ _ ≫ j)
    (by rw [reassoc_of% h, Category.assoc]) (by rw [reassoc_of% h, Category.assoc])
  let n' := sectionArrows.reindex (a' := j ≫ a) (b' := j ≫ b) (mapOver.ev j p') (fst _ _)
    (by rw [reassoc_of% h']) (by rw [reassoc_of% h'])
  let Ψ := mapOver.curry j p' n (sectionArrows.reindex_proj _ _ _ _)
  let Ψ' := mapOver.curry (𝟙 K₁) p n'
    ((sectionArrows.reindex_proj _ _ _ _).trans (Category.comp_id _).symm)
  have hΨ : K₁ ◁ Ψ ≫ mapOver.ev _ _ = n := mapOver.whiskerLeft_curry_ev _ _ _ _
  have hΨ' : K₁ ◁ Ψ' ≫ mapOver.ev _ _ = n' := mapOver.whiskerLeft_curry_ev _ _ _ _
  refine ⟨Ψ, ⟨Ψ', ?_, ?_⟩, by rw [hΨ]; exact sectionArrows.cylinder_reindex _ _ _ _⟩
  all_goals refine mapOver.hom_ext _ _ (sectionArrows.hom_ext_cylinder
    (by simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]) ?_)
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hΨ', sectionArrows.cylinder_comp,
      sectionArrows.cylinder_reindex, ← sectionArrows.cylinder_comp, hΨ,
      sectionArrows.cylinder_reindex, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hΨ, sectionArrows.cylinder_comp,
      sectionArrows.cylinder_reindex, ← sectionArrows.cylinder_comp, hΨ',
      sectionArrows.cylinder_reindex, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {G₁ : K₁ ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- **Mapping spaces of restricted sections.**  If `a₁` and `b₁` are the restrictions of `a` and
`b` along `j`, their mapping space is the space of maps from `K₁` over `K` to the arrows from
values of `a` to values of `b`. -/
theorem exists_mapSpace_iso_over (j : K₁ ⟶ K) {a b : K ⟶ E}
    {a₁ b₁ : (sectionsAt q G₁ t : SSet.{u}) _⦋0⦌} (ha : value q G₁ t a₁ = j ≫ a)
    (hb : value q G₁ t b₁ = j ≫ b) :
    ∃ Φ : SSet.mapSpace (sectionsAt q G₁ t : SSet.{u}) a₁ b₁ ⟶ mapOver j (sectionArrows.proj q a b),
      IsIso Φ ∧ sectionArrows.arrow (K₁ ◁ Φ ≫ mapOver.ev _ _) =
        spread K₁ _ ≫ K₁ ◁ mapSpaceEval _ a₁ b₁ ≫ family q G₁ t := by
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_mapSpace_iso a₁ b₁
  obtain ⟨Ψ, hΨi, hΨ⟩ := exists_mapOver_iso_of_eq (q := q) j ha hb
  refine ⟨Φ ≫ Ψ, inferInstance, ?_⟩
  rw [← MapSpace.family_id, ← hΦ.2, ← cancel_epi (β_ _ Δ[1]).hom]
  change sectionArrows.cylinder _ = sectionArrows.cylinder _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, sectionArrows.cylinder_comp, hΨ,
    ← sectionArrows.cylinder_comp]

variable {Z Z₁ : SSet.{u}} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {G₁' : Z₁ ⊗ T ⟶ B} {z : Z ⟶ K}
  {z₁ : Z₁ ⟶ K₁} {i : Z₁ ⟶ Z} {j : K₁ ⟶ K}
  {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {F₁ : (sectionsAt q G₁ t : SSet.{u}) ⟶ (sectionsAt q G₁' t : SSet.{u})}
  {x : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} {d b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
  {x₁ : (sectionsAt q G₁' t : SSet.{u}) _⦋0⦌} {d₁ b₁ : (sectionsAt q G₁ t : SSet.{u}) _⦋0⦌}

/-- **Composition with pairs is a comparison map.**  Let `c` compose `e` with restrictions of
arrows and let `e₁` be the restriction of `e` along the base change of `j : K₁ ⟶ K`.  A comparison
map of `e₁` is a weak equivalence exactly when composition with `c` on maps out of `K₁` is one. -/
theorem exists_isComparisonMap_pairsPush (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    (hF₁ : Z₁ ◁ F₁ ≫ family q G₁' t = z₁ ▷ _ ≫ family q G₁ t) (sq : IsPullback z₁ i j z)
    (e : Edge x (F.app _ d))
    {c : arrowPoints d b z ⟶ sectionArrows q (value q G' t x) (value q G' t (F.app _ b))}
    {P : arrowPoints d b z ⊗ Δ[2] ⟶ E} (hc : IsPrecomposite (b := b) z e c P)
    (e₁ : Edge x₁ (F₁.app _ d₁)) (hd : value q G₁ t d₁ = j ≫ value q G t d)
    (hb : value q G₁ t b₁ = j ≫ value q G t b)
    (he : sectionsAt.cylinder e₁ = i ▷ Δ[1] ≫ sectionsAt.cylinder e) :
    ∃ φ, IsComparisonMap F₁ e₁ b₁ φ ∧ (HigherCat.IsWeakEquivalence φ ↔
      HigherCat.IsWeakEquivalence (pairsPush c hc.1 (Over.mk j))) := by
  obtain ⟨hc, hPq, hP₂, hP₀, hP₁⟩ := hc
  have hx : value q G₁' t x₁ = i ≫ value q G' t x := by
    rw [← sectionsAt.ι₀_cylinder e₁, he, ι₀_comp_assoc, sectionsAt.ι₀_cylinder]
  have hFb : value q G₁' t (F₁.app _ b₁) = i ≫ value q G' t (F.app _ b) := by
    rw [value_app hF₁, hb, value_app hF]
    exact sq.w_assoc _
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_mapSpace_iso_over j hd hb
  obtain ⟨Φ', hΦi', hΦ'⟩ := exists_mapSpace_iso_over i hx hFb
  let p := sectionArrows.proj q (value q G t d) (value q G t b)
  let p' := sectionArrows.proj q (value q G' t x) (value q G' t (F.app _ b))
  let g : Z₁ ⟶ pullback j z := sq.isoPullback.hom
  have hg : g ≫ pullback.snd j z = i := sq.isoPullback_hom_snd
  let J := mapOver.precomp g hg p'
  have hJ : HigherCat.IsWeakEquivalence J :=
    SSet.ArrowRetraction.isWeakEquivalence_precomp_of_deformation p' g hg sq.isoPullback.inv
      sq.isoPullback_inv_snd sq.isoPullback.hom_inv_id (fst _ _) (SSet.ι₀_fst _)
      ((SSet.ι₁_fst _).trans sq.isoPullback.inv_hom_id.symm) rfl
  let M := SSet.mapSpace (sectionsAt q G₁ t : SSet.{u}) d₁ b₁
  let φ : M ⟶ SSet.mapSpace (sectionsAt q G₁' t : SSet.{u}) x₁ (F₁.app _ b₁) :=
    Φ ≫ pairsPush c hc (Over.mk j) ≫ J ≫ inv Φ'
  refine ⟨φ, ?_, ?_⟩
  · let n : K₁ ⊗ M ⟶ sectionArrows q (value q G t d) (value q G t b) := K₁ ◁ Φ ≫ mapOver.ev _ _
    have hn : n ≫ p = fst _ _ ≫ j := by
      rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
    let w : Z₁ ⊗ M ⟶ arrowPoints d b z := pullback.lift (z₁ ▷ M ≫ n) (fst Z₁ M ≫ i)
      (by rw [Category.assoc, hn, whiskerRight_fst_assoc, sq.w, Category.assoc])
    have hev : pullback j z ◁ pairsPush c hc (Over.mk j) ≫ mapOver.ev (pullback.snd j z) p' =
        cylinderPair j z _ ≫ pairsMap (mapOver.ev j _) (mapOver.ev_comp _ _) z ≫ c :=
      whiskerLeft_pairsPush_ev c hc (Over.mk j)
    have hwc : Z₁ ◁ (φ ≫ Φ') ≫ mapOver.ev _ _ = w ≫ c := by
      have h : φ ≫ Φ' = (Φ ≫ pairsPush c hc (Over.mk j)) ≫ J := by
        simp only [φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev]
      refine (whisker_exchange_assoc g (Φ ≫ pairsPush c hc (Over.mk j)) (mapOver.ev _ p')).trans ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      refine (congrArg (fun f => g ▷ M ≫ _ ◁ Φ ≫ f) hev).trans ?_
      simp only [← Category.assoc]
      refine congrArg (· ≫ c) (pullback.hom_ext ?_ ?_)
      · simp only [w, n, pairsMap, cylinderPair, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc]
        simp only [← Category.assoc]
        refine congrArg (· ≫ mapOver.ev _ _) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
        simp only [Category.assoc, lift_fst, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
          whiskerLeft_fst, whiskerRight_fst]
        exact congrArg (fst _ _ ≫ ·) sq.isoPullback_hom_fst
      · simp only [w, pairsMap, cylinderPair, Category.assoc, pullback.lift_snd,
          whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hg]
    have hwp : (w ≫ c) ≫ p' = fst _ _ ≫ i := by
      rw [Category.assoc, hc, pullback.lift_snd]
    have harrow : sectionArrows.arrow (w ≫ c) =
        spread Z₁ M ≫ Z₁ ◁ (φ ▷ Δ[1]) ≫ Z₁ ◁ mapSpaceEval _ x₁ (F₁.app _ b₁) ≫ family q G₁' t := by
      rw [← hwc, MonoidalCategory.whiskerLeft_comp, Category.assoc, sectionArrows.arrow_comp, hΦ',
        reassoc_of% spread_naturality]
    let l₀ : (Z₁ ⊗ M) ⊗ Δ[2] ⟶ E := w ▷ Δ[2] ≫ P
    have hface₂ : (_ ◁ stdSimplex.δ 2) ≫ l₀ = fst Z₁ M ▷ Δ[1] ≫ sectionsAt.cylinder e₁ := by
      rw [whisker_exchange_assoc, hP₂, ← comp_whiskerRight_assoc, pullback.lift_snd,
        comp_whiskerRight_assoc, he]
    have hface₁ : (_ ◁ stdSimplex.δ 1) ≫ l₀ = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (w ≫ c) := by
      rw [whisker_exchange_assoc, hP₁, sectionArrows.arrow_comp,
        BraidedCategory.braiding_naturality_left_assoc]
    have hend : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, ∃ a : (sectionsAt q G₁' t : SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const v) ≫ l₀ = fst Z₁ M ≫ value q G₁' t a := by
      refine forall_lift_const_two (R := fun g => ∃ a, g = fst Z₁ M ≫ value q G₁' t a) l₀
        ⟨x₁, ?_⟩ ⟨F₁.app _ d₁, ?_⟩ ⟨F₁.app _ b₁, ?_⟩
      · rw [hface₁, SSet.ι₀, ← Category.assoc, lift_braiding_hom,
          sectionArrows.endIncl_zero_arrow, ← Category.assoc (w ≫ c), hwp, Category.assoc, hx]
      · rw [hface₂, ι₁_comp_assoc, sectionsAt.ι₁_cylinder]
      · rw [hface₁, SSet.ι₁, ← Category.assoc, lift_braiding_hom,
          sectionArrows.endIncl_one_arrow, ← Category.assoc (w ≫ c), hwp, Category.assoc, hFb]
    let l : Z₁ ⊗ (M ⊗ Δ[2]) ⟶ E := (α_ Z₁ M Δ[2]).inv ≫ l₀
    obtain ⟨σ, hσ⟩ := exists_lift (q := q) (G := G₁') (t := t) l
      (by
        rw [Category.assoc, Category.assoc, hPq, whiskerRight_fst_assoc, pullback.lift_snd_assoc,
          Category.assoc (fst Z₁ M), associator_inv_fst_fst_assoc, ← value_comp x₁, hx,
          Category.assoc, value_comp])
      (fun v e' ↦ by
        obtain ⟨a, ha⟩ := hend v.2
        have hs : lift (𝟙 Z₁) (SSet.const v) ≫ l = value q G₁' t a := by
          refine Eq.trans ?_ ((congrArg (lift (𝟙 Z₁) (SSet.const v.1) ≫ ·) ha).trans
            ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
          simp only [l, ← Category.assoc]
          refine congrArg (· ≫ l₀) ?_
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [comp_const]; rfl)
          refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)
        rw [hs]
        exact isCoCartesianEdge_value a e')
    have hassoc : ∀ k : Fin 3, Z₁ ◁ (M ◁ stdSimplex.δ k) ≫ l =
        (α_ Z₁ M Δ[1]).inv ≫ ((Z₁ ⊗ M) ◁ stdSimplex.δ k) ≫ l₀ := fun k ↦ by
      simp only [l]
      rw [MonoidalCategory.tensor_whiskerLeft]
      simp
    have hcollect : (α_ Z₁ M Δ[1]).inv ≫ (β_ (Z₁ ⊗ M) Δ[1]).hom = collect Z₁ M := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    refine ⟨σ, sectionsAt.hom_ext ?_, sectionsAt.hom_ext ?_, sectionsAt.hom_ext ?_⟩
    all_goals rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hσ, hassoc]
    · rw [hface₂, sectionsAt.cylinder, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ family q G₁' t) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) (by simp [M])
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hF₁, whisker_exchange_assoc,
        whisker_exchange_assoc, hP₀, BraidedCategory.braiding_naturality_left_assoc,
        ← sectionArrows.arrow_comp, pullback.lift_fst, sectionArrows.arrow_comp, hΦ,
        reassoc_of% hcollect]
      simp only [← Category.assoc]
      refine congrArg (· ≫ family q G₁ t) (congrArg (· ≫ K₁ ◁ mapSpaceEval _ d₁ b₁) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) (by simp [M])
    · rw [hface₁, harrow, reassoc_of% hcollect, ← Category.assoc (collect Z₁ M), collect_spread,
        Category.id_comp, MonoidalCategory.whiskerLeft_comp_assoc]
  · have w₁ := HigherCat.isWeakEquivalence_of_isIso Φ
    have w₂ := hJ.comp (HigherCat.isWeakEquivalence_of_isIso (inv Φ'))
    exact ⟨fun h ↦ w₂.of_comp_right (w₁.of_comp_left h), fun h ↦ w₁.comp (h.comp w₂)⟩

end SatakeTheory.CoarseFunctor
