import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreValues

/-!
# The sections over an object as sections over its fibre

The family of sections of `p : E ⟶ T` along `t : T ⟶ S` has as fibre over a vertex `s` of `S` the
sections of the base change of `p` to the fibre of `t` at `s`, with the same values.

## Main definitions and results

* `SatakeTheory.SectionFamily.sectionsIso`: the isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory.SectionFamily

variable {S T E E' : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌}

/-- Maps to the sections over a vertex are determined by the values. -/
theorem hom_ext_fibreEval {K : SSet.{u}} {f g : K ⟶ (fibre (proj t p) s : SSet.{u})}
    (h : f ▷ _ ≫ fibreEval t p s = g ▷ _ ≫ fibreEval t p s) : f = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
  have hs (x : (fibre (proj t p) s : SSet.{u}).obj n) : (proj t p).app n x.1 =
      S.map (SimplexCategory.const n.unop ⦋0⦌ 0).op s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (proj t p) s) n) x
  refine ext_eval ((hs _).trans (hs _).symm) fun {k} γ y hy hy' => ?_
  have e (f : K ⟶ (fibre (proj t p) s : SSet.{u})) : (sectionFamily t p).map γ (f.app n z).1 =
      (f.app k (K.map γ z)).1 :=
    (NatTrans.naturality_apply (f ≫ (fibre (proj t p) s).ι) γ z).symm
  have hk : y ∈ (fibre t s).obj k := by
    refine mem_fibre_of_app_eq (SimplexCategory.const k.unop ⦋0⦌ 0) (hy.trans ?_)
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (proj t p) s) k)
      (f.app k (K.map γ z))
  have h₁ := hy
  have h₂ := hy'
  rw [e] at h₁ h₂
  refine (eval_congr (e f) rfl hy h₁).trans (Eq.trans ?_ (eval_congr (e g).symm rfl h₂ hy'))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) ((K.map γ z, ⟨y, hk⟩) :
    (K ⊗ (fibre t s : SSet.{u}) : SSet.{u}).obj k)

variable {e : E' ⟶ E} {p' : E' ⟶ (fibre t s : SSet.{u})} (sq : IsPullback e p' p (fibre t s).ι)

/-- The sections over a vertex, as sections over its fibre. -/
noncomputable def toSections :
    (fibre (proj t p) s : SSet.{u}) ⟶ (sections p' (𝟙 (fibre t s : SSet.{u})) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (sq.lift ((β_ _ _).hom ≫ fibreEval t p s) (fst _ _) (by
      rw [Category.assoc, fibreEval_comp, braiding_hom_snd_assoc])))
    (range_le_fibre _ _ _ (by
      rw [← MonoidalClosed.curry_natural_right, sq.lift_snd, ← Monadicity.curry_fst_eq_const,
        Category.comp_id]))

/-- The map of two variables of these sections. -/
theorem uncurry_toSections :
    MonoidalClosed.uncurry (toSections sq ≫ (sections p' (𝟙 _)).ι) ≫ e =
      (β_ _ _).hom ≫ fibreEval t p s := by
  rw [toSections, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry, sq.lift_fst]

/-- The values of a section over the fibre, as values on the fibre product. -/
noncomputable def sectionPairs (e : E' ⟶ E) (p' : E' ⟶ (fibre t s : SSet.{u})) :
    (matchedPairs (SSet.const s : (sections p' (𝟙 (fibre t s : SSet.{u})) : SSet.{u}) ⟶ S) t :
      SSet.{u}) ⟶ E :=
  CartesianMonoidalCategory.lift (Subcomplex.lift ((matchedPairs _ _).ι ≫ snd _ _)
    (range_le_fibre _ _ _ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.symm)))
      ((matchedPairs _ _).ι ≫ fst _ _) ≫
    MonoidalClosed.uncurry (sections p' (𝟙 (fibre t s : SSet.{u}))).ι ≫ e

include sq in
/-- They lie over their arguments. -/
theorem sectionPairs_comp : sectionPairs e p' ≫ p = (matchedPairs _ _).ι ≫ snd _ _ := by
  have h := uncurry_sections_comp (π := p') (u := 𝟙 _) (𝟙 _)
  rw [Category.id_comp, Category.comp_id] at h
  rw [sectionPairs, Category.assoc, Category.assoc, sq.w, ← Category.assoc (MonoidalClosed.uncurry _),
    h, lift_fst_assoc, Subcomplex.lift_ι]

/-- The sections over the fibre of a vertex, as sections over the vertex. -/
noncomputable def ofSections :
    (sections p' (𝟙 (fibre t s : SSet.{u})) : SSet.{u}) ⟶ (fibre (proj t p) s : SSet.{u}) :=
  Subcomplex.lift (SectionFamily.lift (sectionPairs e p') (sectionPairs_comp sq))
    (range_le_fibre _ _ _ rfl)

/-- Their values. -/
theorem fibreEval_ofSections : ofSections sq ▷ _ ≫ fibreEval t p s =
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (sections p' (𝟙 _)).ι ≫ e := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, k⟩ => ?_
  have hk : t.app n k.1 = (SSet.const s : (fibre t s : SSet.{u}) ⟶ S).app n k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp t s) n) k
  exact eval_lift (sectionPairs e p') (sectionPairs_comp sq) z k.1 hk hk.symm

/-- **The sections over a vertex are the sections over its fibre.** -/
noncomputable def sectionsIso :
    (fibre (proj t p) s : SSet.{u}) ≅ (sections p' (𝟙 (fibre t s : SSet.{u})) : SSet.{u}) where
  hom := toSections sq
  inv := ofSections sq
  hom_inv_id := by
    refine hom_ext_fibreEval ?_
    rw [comp_whiskerRight, Category.assoc, fibreEval_ofSections, ← Category.assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc, ← Category.assoc (_ ◁ _),
      ← MonoidalClosed.uncurry_natural_left, uncurry_toSections, ← Category.assoc,
      SymmetricCategory.symmetry, id_whiskerRight]
  inv_hom_id := by
    rw [← cancel_mono (sections p' (𝟙 _)).ι, Category.assoc, Category.id_comp]
    refine MonoidalClosed.uncurry_injective (sq.hom_ext ?_ ?_)
    · rw [MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_toSections, ← Category.assoc,
        BraidedCategory.braiding_naturality_right, Category.assoc, fibreEval_ofSections,
        ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    · have h {A : SSet.{u}} (f : A ⟶ (sections p' (𝟙 (fibre t s : SSet.{u})) : SSet.{u})) :=
        uncurry_sections_comp f
      rw [← Category.assoc, h, ← Category.id_comp (sections p' (𝟙 _)).ι, h]

/-- **It keeps the values**, up to the isomorphism of the fibres. -/
theorem exists_fibreValue_eq (a : (fibre t s : SSet.{u}) _⦋0⦌) :
    ∃ φ : (fibre p' (NatTrans.app (𝟙 (fibre t s : SSet.{u})) _ a) : SSet.{u}) ≅
        (fibre p ((fibre t s).ι.app _ a) : SSet.{u}),
      fibreValue a = (sectionsIso sq).hom ≫ sectionValue p' (𝟙 _) a ≫ φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_fibre_iso_of_isPullback sq
    (s := NatTrans.app (𝟙 (fibre t s : SSet.{u})) _ a) (v := (fibre t s).ι.app _ a) rfl
  have h : toSections sq ≫ CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ _ ◁ toSections sq := by
    rw [comp_lift, lift_whiskerLeft, Category.comp_id, Category.id_comp, comp_const]
  refine ⟨φ, ?_⟩
  rw [← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, hφ, ← Category.assoc
    (sectionValue _ _ _), sectionValue, Subcomplex.lift_ι, fibreValue, Subcomplex.lift_ι]
  change _ = toSections sq ≫ _
  rw [Category.assoc, ← Category.assoc (toSections sq), h, Category.assoc,
    ← Category.assoc (_ ◁ _), ← MonoidalClosed.uncurry_natural_left, uncurry_toSections,
    ← Category.assoc, lift_braiding_hom]

end SatakeTheory.SectionFamily
