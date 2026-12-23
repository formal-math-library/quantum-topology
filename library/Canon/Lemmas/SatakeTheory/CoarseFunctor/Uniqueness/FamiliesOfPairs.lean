import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Pairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp

/-!
# Families whose objects are pairs

A family with maps to two further families over the same base that are a product on every fibre is
the family of pairs, so maps to it are pairs of maps.  This applies to objects with colours: they
are pairs of their colours and of the object that is left when these are forgotten.

See more: Lurie, *Higher topos theory*, Proposition 3.3.1.5.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsFamilyOfPairs`: families of pairs.
* `SatakeTheory.CoarseFunctor.IsFamilyOfPairs.exists_map`: maps to them are pairs of maps.
* `SatakeTheory.CoarseFunctor.IsFamilyOfPairs.areNaturallyEquivalentOver`: up to equivalence.
* `SatakeTheory.CoarseFunctor.exists_isTransportOf_of_colours`,
  `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_of_isTransportOf`: objects with colours.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory.CoarseFunctor

section Families

variable {B M M₁ M₂ P K : SSet.{u}} {p : M ⟶ B} {p₁ : M₁ ⟶ B} {p₂ : M₂ ⟶ B} {P₁ : M ⟶ M₁}
  {P₂ : M ⟶ M₂} {a : P ⟶ M₁} {b : P ⟶ M₂}

/-- The members of a pair over an object of the base are any two objects over it. -/
theorem isIso_lift_fibreMap (sq : IsPullback a b p₁ p₂) (s : B _⦋0⦌) :
    IsIso (CartesianMonoidalCategory.lift (fibreMap a rfl s) (fibreMap b sq.w.symm s)) := by
  have hw : (fst (fibre p₁ s : SSet.{u}) (fibre p₂ s) ≫ (fibre p₁ s).ι) ≫ p₁ =
      (snd (fibre p₁ s : SSet.{u}) (fibre p₂ s) ≫ (fibre p₂ s).ι) ≫ p₂ := by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, fibre_ι_comp, comp_const, comp_const]
  refine ⟨Subcomplex.lift (sq.lift _ _ hw) (range_le_fibre _ _ _ ?_), ?_, ?_⟩
  · rw [sq.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
  · rw [← cancel_mono (fibre (a ≫ p₁) s).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, lift_fst_assoc, fibreMap, Subcomplex.lift_ι]
    · rw [Category.assoc, sq.lift_snd, lift_snd_assoc, fibreMap, Subcomplex.lift_ι]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, ← cancel_mono (fibre p₁ s).ι,
        Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp, ← cancel_mono (fibre p₂ s).ι,
        Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.lift_snd]

/-- Pairs with equivalent members are equivalent. -/
theorem areNaturallyEquivalentOver_pairs (hp₁ : IsCoCartesianFibration p₁)
    (hp₂ : IsCoCartesianFibration p₂) (sq : IsPullback a b p₁ p₂) {x y : K ⟶ P}
    (h₁ : AreNaturallyEquivalentOver p₁ (x ≫ a) (y ≫ a))
    (h₂ : AreNaturallyEquivalentOver p₂ (x ≫ b) (y ≫ b)) :
    AreNaturallyEquivalentOver (a ≫ p₁) x y := by
  obtain ⟨H₁, h₁, e₁, f₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp₁).1 h₁
  obtain ⟨H₂, h₂, e₂, f₂⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp₂).1 h₂
  have hw : H₁ ≫ p₁ = H₂ ≫ p₂ := by
    rw [h₁.comp_eq, h₂.comp_eq]
    simp only [Category.assoc, sq.w]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (hp₁.comp_of_isPullback hp₂ sq)).2 ⟨sq.lift H₁ H₂ hw, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [sq.lift_fst_assoc, h₁.comp_eq, Category.assoc]
  · refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
      exact h₁.component k
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd]
      exact h₂.component k
  · exact sq.hom_ext (by rw [Category.assoc, sq.lift_fst, e₁])
      (by rw [Category.assoc, sq.lift_snd, e₂])
  · exact sq.hom_ext (by rw [Category.assoc, sq.lift_fst, f₁])
      (by rw [Category.assoc, sq.lift_snd, f₂])

variable (p p₁ p₂ P₁ P₂) in
/-- By the maps `P₁` and `P₂` the objects of the family `p` over any object of the base are the
pairs of an object of `p₁` and an object of `p₂` over it. -/
structure IsFamilyOfPairs : Prop where
  isCoCartesianFibration : IsCoCartesianFibration p
  isCoCartesianFibration_left : IsCoCartesianFibration p₁
  isCoCartesianFibration_right : IsCoCartesianFibration p₂
  left_comp : P₁ ≫ p₁ = p
  right_comp : P₂ ≫ p₂ = p
  isCoCartesianEdge_left (e) : IsCoCartesianEdge p e → IsCoCartesianEdge p₁ (P₁.app _ e)
  isCoCartesianEdge_right (e) : IsCoCartesianEdge p e → IsCoCartesianEdge p₂ (P₂.app _ e)
  isEquivalence_fibre (s) : IsEquivalence
    (CartesianMonoidalCategory.lift (fibreMap P₁ left_comp s) (fibreMap P₂ right_comp s))

namespace IsFamilyOfPairs

variable [Quasicategory B] (h : IsFamilyOfPairs p p₁ p₂ P₁ P₂)

include h

/-- **A family that is a product on every fibre is the family of pairs.** -/
theorem isEquivalence_lift (sq : IsPullback a b p₁ p₂) :
    IsEquivalence (sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm)) := by
  have hΘ : sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm) ≫ a ≫ p₁ = p := by
    rw [sq.lift_fst_assoc, h.left_comp]
  have hs : ∀ s, IsEquivalence (fibreMap _ hΘ s) := fun s => by
    have := isIso_lift_fibreMap sq s
    have e := (h.isEquivalence_fibre s).iso_comp_iso (Iso.refl _)
      (asIso (CartesianMonoidalCategory.lift (fibreMap a rfl s) (fibreMap b sq.w.symm s))).symm
    convert e using 1
    rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.eq_comp_inv]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, ← cancel_mono (fibre p₁ s).ι]
      simp [fibreMap]
    · rw [Category.assoc, lift_snd, lift_snd, ← cancel_mono (fibre p₂ s).ι]
      simp [fibreMap]
  have hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (a ≫ p₁)
      ((sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm)).app _ e) := fun e he =>
    isCoCartesianEdge_comp_of_isPullback sq
      (by rw [← NatTrans.comp_app_apply, sq.lift_fst]; exact h.isCoCartesianEdge_left e he)
      (by rw [← NatTrans.comp_app_apply, sq.lift_snd]; exact h.isCoCartesianEdge_right e he)
  have hp := h.isCoCartesianFibration
  generalize sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm) = Θ at hΘ hs hc
  subst hΘ
  exact isEquivalence_of_fibrewise
    (h.isCoCartesianFibration_left.comp_of_isPullback h.isCoCartesianFibration_right sq) hp hc hs

/-- The inverse of the map to pairs. -/
theorem exists_inverse (sq : IsPullback a b p₁ p₂) :
    ∃ G : P ⟶ M, G ≫ p = a ≫ p₁ ∧
      (∀ e, IsCoCartesianEdge (a ≫ p₁) e → IsCoCartesianEdge p (G.app _ e)) ∧
      AreNaturallyEquivalentOver p (𝟙 M)
        (sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm) ≫ G) ∧
      AreNaturallyEquivalentOver (a ≫ p₁)
        (G ≫ sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm)) (𝟙 P) := by
  have hP := h.isCoCartesianFibration_left.comp_of_isPullback h.isCoCartesianFibration_right sq
  exact (CatTransfer.exists_inverse_preserving h.isCoCartesianFibration hP
    ((h.isEquivalence_lift sq).isEquivalenceOver h.isCoCartesianFibration hP
      (by rw [sq.lift_fst_assoc, h.left_comp]))).2.2

/-- **Maps to a family of pairs** with given members. -/
theorem exists_map {g₁ : K ⟶ M₁} {g₂ : K ⟶ M₂} (hg : g₁ ≫ p₁ = g₂ ≫ p₂) :
    ∃ g : K ⟶ M, g ≫ p = g₁ ≫ p₁ ∧ AreNaturallyEquivalentOver p₁ (g ≫ P₁) g₁ ∧
      AreNaturallyEquivalentOver p₂ (g ≫ P₂) g₂ ∧
      ∀ e, IsCoCartesianEdge p₁ (g₁.app _ e) → IsCoCartesianEdge p₂ (g₂.app _ e) →
        IsCoCartesianEdge p (g.app _ e) := by
  have := h.isCoCartesianFibration_left.1
  have := h.isCoCartesianFibration_right.1
  let sq := IsPullback.of_hasPullback p₁ p₂
  obtain ⟨G, hG, hGc, -, hGΘ⟩ := h.exists_inverse sq
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (sq.lift g₁ g₂ hg) hGΘ
  have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p₁) (pullback.fst p₁ p₂)
    rfl e
  have e₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p₂) (pullback.snd p₁ p₂)
    sq.w.symm e
  refine ⟨sq.lift g₁ g₂ hg ≫ G, ?_, ?_, ?_, fun e h₁ h₂ =>
    hGc ((sq.lift g₁ g₂ hg).app _ e) ?_⟩
  · rw [Category.assoc, hG, sq.lift_fst_assoc]
  · simpa [sq.lift_fst] using e₁
  · simpa [sq.lift_snd] using e₂
  · refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
    · rwa [← NatTrans.comp_app_apply, sq.lift_fst]
    · rwa [← NatTrans.comp_app_apply, sq.lift_snd]

/-- **Maps to a family of pairs are equivalent if their members are.** -/
theorem areNaturallyEquivalentOver {g g' : K ⟶ M}
    (h₁ : AreNaturallyEquivalentOver p₁ (g ≫ P₁) (g' ≫ P₁))
    (h₂ : AreNaturallyEquivalentOver p₂ (g ≫ P₂) (g' ≫ P₂)) :
    AreNaturallyEquivalentOver p g g' := by
  have hp := h.isCoCartesianFibration
  have := hp.1
  let sq := IsPullback.of_hasPullback p₁ p₂
  obtain ⟨G, hG, -, hΘG, -⟩ := h.exists_inverse sq
  have e := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) G hG
    (areNaturallyEquivalentOver_pairs h.isCoCartesianFibration_left h.isCoCartesianFibration_right
      sq (x := g ≫ sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm))
      (y := g' ≫ sq.lift P₁ P₂ (h.left_comp.trans h.right_comp.symm))
      (by simpa only [Category.assoc, sq.lift_fst] using h₁)
      (by simpa only [Category.assoc, sq.lift_snd] using h₂))
  have i := CatTransfer.areNaturallyEquivalentOver_comp_left g hΘG
  have i' := CatTransfer.areNaturallyEquivalentOver_comp_left g' hΘG
  rw [Category.comp_id, ← Category.assoc] at i i'
  exact CatTransfer.areNaturallyEquivalentOver_trans hp i
    (CatTransfer.areNaturallyEquivalentOver_trans hp e
      (CatTransfer.areNaturallyEquivalentOver_symm hp i'))

end IsFamilyOfPairs

end Families

section Colours

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {σ ρ : D ⥤ O} {δ : σ ⟶ ρ} {E R : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R}
  (hcol : col ≫ r = q ≫ nerveMap A) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ d : D, ∃ F : (fibre q (nerveEquiv.symm (σ.obj d)) : SSet.{u}) ⟶
      fibre q (nerveEquiv.symm (ρ.obj d)), IsAssociatedFunctor q (nerve.edgeMk (δ.app d)) F ∧
    IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))

include hq hr hcc hid

/-- **Objects with colours are pairs** of the colours and of the object that is left when these are
forgotten. -/
theorem isFamilyOfPairs_colours {M M₁ M₂ : SSet.{u}} {i : M ⟶ E} {p : M ⟶ nerve D}
    (sq : IsPullback i p q (nerveMap σ)) {i₁ : M₁ ⟶ R} {p₁ : M₁ ⟶ nerve D}
    (sq₁ : IsPullback i₁ p₁ r (nerveMap (σ ⋙ A))) {i₂ : M₂ ⟶ E} {p₂ : M₂ ⟶ nerve D}
    (sq₂ : IsPullback i₂ p₂ q (nerveMap ρ)) {P₁ : M ⟶ M₁} (h₁ : P₁ ≫ p₁ = p)
    (hP₁ : P₁ ≫ i₁ = i ≫ col) {P₂ : M ⟶ M₂} (h₂ : P₂ ≫ p₂ = p)
    (hP₂ : IsTransportOf q δ p i (P₂ ≫ i₂)) : IsFamilyOfPairs p p₁ p₂ P₁ P₂ := by
  have := hq.1
  have := hr.1
  obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := hP₂
  refine ⟨.of_isPullback sq hq, .of_isPullback sq₁ hr, .of_isPullback sq₂ hq, h₁, h₂,
    fun e he => .of_isPullback sq₁ ?_, fun e he => .of_isPullback sq₂ ?_, fun s => ?_⟩
  · rw [← NatTrans.comp_app_apply, hP₁]
    exact hcc _ (hq.isCoCartesianEdge_app_of_isPullback sq he)
  · have h := isCoCartesianEdge_app_end hq.1 H e
      (by rw [hH₀]; exact hq.isCoCartesianEdge_app_of_isPullback sq he) hHe
    rwa [hH₁] at h
  obtain ⟨d, hd⟩ := nerveEquiv.symm.surjective s
  obtain ⟨F, ⟨g, hg, hg₀, hg₁⟩, hFe⟩ := hid d
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq
    (show (nerveMap σ).app (op ⦋0⦌) s = nerveEquiv.symm (σ.obj d) from
      hd ▸ ComposableArrows.ext₀ rfl)
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq₁
    (show (nerveMap (σ ⋙ A)).app (op ⦋0⦌) s =
      (nerveMap A).app (op ⦋0⦌) (nerveEquiv.symm (σ.obj d)) from hd ▸ ComposableArrows.ext₀ rfl)
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq₂
    (show (nerveMap ρ).app (op ⦋0⦌) s = nerveEquiv.symm (ρ.obj d) from
      hd ▸ ComposableArrows.ext₀ rfl)
  have f₁ : fibreMap P₁ h₁ s ≫ (fibre p₁ s).ι = (fibre p s).ι ≫ P₁ := Subcomplex.lift_ι _ _
  have f₂ : fibreMap P₂ h₂ s ≫ (fibre p₂ s).ι = (fibre p s).ι ≫ P₂ := Subcomplex.lift_ι _ _
  have k₁ : fibreMap P₁ h₁ s ≫ e₁.hom = e.hom ≫ colourMap hcol _ := by
    rw [← cancel_mono (fibre r _).ι, Category.assoc, he₁, reassoc_of% f₁, hP₁, Category.assoc]
    exact ((congrArg (e.hom ≫ ·) (colourMap_ι hcol _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ col) he).trans (Category.assoc _ _ _)))).symm
  have k₂ : AreNaturallyEquivalent (e.hom ≫ F) (fibreMap P₂ h₂ s ≫ e₂.hom) := by
    refine hq.areNaturallyEquivalent_transport (nerve.edgeMk (δ.app d))
      (h := e.hom ▷ Δ[1] ≫ g) (h' := (fibre p s).ι ▷ Δ[1] ≫ H) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩
      ?_ ?_ ?_
    · rw [Category.assoc, hg.1, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg.2 _
    · rw [Category.assoc, hH, ← comp_whiskerRight_assoc, fibre_ι_comp, ← hd]
      exact const_whiskerRight_nerveHomotopy _ _ _
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hHe _
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, hg₀, hH₀, he]
    · rw [ι₁_comp_assoc, hg₁, Category.assoc]
    · rw [ι₁_comp_assoc, hH₁, Category.assoc, he₂, reassoc_of% f₂]
  have h : IsEquivalence (CartesianMonoidalCategory.lift (fibreMap P₁ h₁ s ≫ e₁.hom)
      (fibreMap P₂ h₂ s ≫ e₂.hom)) := by
    refine (hFe.iso_comp_iso e (Iso.refl _)).of_areNaturallyEquivalent ?_
    rw [k₁, Iso.refl_hom, Category.comp_id, comp_lift]
    exact k₂.lift _
  simpa [← tensorHom_comp_tensorHom] using h.iso_comp_iso (Iso.refl _) (e₁ ⊗ᵢ e₂).symm

/-- The objects with colours over the values of `σ`, as pairs. -/
theorem exists_isFamilyOfPairs_colours :
    ∃ (P₁ : pullback q (nerveMap σ) ⟶ pullback r (nerveMap (σ ⋙ A)))
      (P₂ : pullback q (nerveMap σ) ⟶ pullback q (nerveMap ρ)),
      P₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ col ∧
      IsTransportOf q δ (pullback.snd _ _) (pullback.fst _ _) (P₂ ≫ pullback.fst _ _) ∧
      IsFamilyOfPairs (pullback.snd _ _) (pullback.snd _ _) (pullback.snd _ _) P₁ P₂ := by
  obtain ⟨e, he⟩ := exists_isTransportOf hq δ (pullback.fst q (nerveMap σ)) _ pullback.condition
  have w : (pullback.fst q (nerveMap σ) ≫ col) ≫ r =
      pullback.snd q (nerveMap σ) ≫ nerveMap (σ ⋙ A) := by
    rw [Category.assoc, hcol, pullback.condition_assoc]
    rfl
  have he' : IsTransportOf q δ (pullback.snd _ _) (pullback.fst _ _)
      (pullback.lift e (pullback.snd _ _) he.comp_eq ≫ pullback.fst _ _) := by
    rwa [pullback.lift_fst]
  exact ⟨pullback.lift _ _ w, pullback.lift _ _ he.comp_eq, pullback.lift_fst _ _ w, he',
    isFamilyOfPairs_colours hcol hq hr hcc hid (.of_hasPullback _ _) (.of_hasPullback _ _)
      (.of_hasPullback _ _) (pullback.lift_snd _ _ w) (pullback.lift_fst _ _ w)
      (pullback.lift_snd _ _ _) he'⟩

variable {K : SSet.{u}} {t : K ⟶ nerve D}

/-- **Objects with given colours** that leave a given object when these are forgotten. -/
theorem exists_isTransportOf_of_colours {c : K ⟶ R} (hc : c ≫ r = t ≫ nerveMap (σ ⋙ A))
    {m : K ⟶ E} (hm : m ≫ q = t ≫ nerveMap ρ) :
    ∃ x, IsTransportOf q δ t x m ∧ AreNaturallyEquivalentOver r (x ≫ col) c ∧
      ∀ e : K _⦋1⦌, IsCoCartesianEdge r (c.app _ e) → IsCoCartesianEdge q (m.app _ e) →
        IsCoCartesianEdge q (x.app _ e) := by
  have := hq.1
  have := hr.1
  obtain ⟨P₁, P₂, hP₁, hP₂, h⟩ := exists_isFamilyOfPairs_colours hcol hq hr hcc hid (δ := δ)
  obtain ⟨g, hg, hg₁, hg₂, hgc⟩ := h.exists_map (g₁ := pullback.lift c t hc)
    (g₂ := pullback.lift m t hm) ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  have hgt : g ≫ pullback.snd _ _ = t := hg.trans (pullback.lift_snd _ _ _)
  have e₁ := areNaturallyEquivalentOver_comp_base (r := r) (pullback.fst _ _)
    pullback.condition hg₁
  have e₂ := areNaturallyEquivalentOver_comp_base (r := q) (pullback.fst _ _)
    pullback.condition hg₂
  have hT := hP₂.comp_left g
  rw [pullback.lift_fst, Category.assoc] at e₁ e₂
  rw [hgt] at hT
  obtain ⟨v, ⟨hv, hvc⟩, hv₀, hv₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 e₂
  refine ⟨g ≫ pullback.fst _ _, ?_, by rwa [Category.assoc, ← hP₁], fun e h₁ h₂ => ?_⟩
  · have := hT.comp hq.1 (β := 𝟙 ρ) ⟨v, ?_, hv₀, hv₁, hvc⟩
    · rwa [Category.comp_id] at this
    · rw [hv, nerveHomotopy_id, whiskerRight_fst_assoc, hT.comp_eq]
  · refine hq.isCoCartesianEdge_app_of_isPullback (.of_hasPullback q (nerveMap σ)) (hgc e ?_ ?_)
    · refine .of_isPullback (.of_hasPullback r (nerveMap (σ ⋙ A))) ?_
      rwa [← NatTrans.comp_app_apply, pullback.lift_fst]
    · refine .of_isPullback (.of_hasPullback q (nerveMap ρ)) ?_
      rwa [← NatTrans.comp_app_apply, pullback.lift_fst]

/-- **Objects are equivalent if their colours are and if what is left without these is.** -/
theorem areNaturallyEquivalentOver_of_isTransportOf {x x' m m' : K ⟶ E}
    (h : IsTransportOf q δ t x m) (h' : IsTransportOf q δ t x' m')
    (hc : AreNaturallyEquivalentOver r (x ≫ col) (x' ≫ col))
    (hm : AreNaturallyEquivalentOver q m m') : AreNaturallyEquivalentOver q x x' := by
  have := hq.1
  obtain ⟨P₁, P₂, hP₁, hP₂, hP⟩ := exists_isFamilyOfPairs_colours hcol hq hr hcc hid (δ := δ)
  have hx : ∀ {y n : K ⟶ E}, IsTransportOf q δ t y n → y ≫ q = t ≫ nerveMap σ := by
    rintro y n ⟨H, hH, rfl, -⟩
    rw [Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy]
  -- transports of the two objects agree with the given ones
  have key : ∀ {y n : K ⟶ E} (hy : IsTransportOf q δ t y n), AreNaturallyEquivalentOver q
      (pullback.lift y t (hx hy) ≫ P₂ ≫ pullback.fst _ _) n := fun {y n} hy => by
    have hT := hP₂.comp_left (pullback.lift y t (hx hy))
    rw [pullback.lift_fst, pullback.lift_snd] at hT
    exact hT.equivalent hq hy (CatTransfer.areNaturallyEquivalentOver_rfl y)
  have e : AreNaturallyEquivalentOver (pullback.snd q (nerveMap σ)) (pullback.lift x t (hx h))
      (pullback.lift x' t (hx h')) := by
    refine hP.areNaturallyEquivalentOver ?_ ?_
    · refine areNaturallyEquivalentOver_of_isPullback
        (.of_hasPullback r (nerveMap (σ ⋙ A))) hr ?_ ?_
      · simp only [Category.assoc, hP.left_comp, pullback.lift_snd]
      · simpa only [Category.assoc, hP₁, pullback.lift_fst_assoc] using hc
    · refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback q (nerveMap ρ)) hq ?_ ?_
      · simp only [Category.assoc, hP.right_comp, pullback.lift_snd]
      · rw [Category.assoc, Category.assoc]
        exact CatTransfer.areNaturallyEquivalentOver_trans hq (key h)
          (CatTransfer.areNaturallyEquivalentOver_trans hq hm
            (CatTransfer.areNaturallyEquivalentOver_symm hq (key h')))
  have := areNaturallyEquivalentOver_comp_base (r := q) (pullback.fst _ _) pullback.condition e
  rwa [pullback.lift_fst, pullback.lift_fst] at this

end Colours

end SatakeTheory.CoarseFunctor
