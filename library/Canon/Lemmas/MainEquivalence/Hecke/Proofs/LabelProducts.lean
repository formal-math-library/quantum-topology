import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TransportedLabels

/-!
# Comparisons of labels that have products

Let the comparisons of all labels be in a given class.  They may have products with the comparisons
of a class of labels, for example irreducible ones: then the comparisons of words of such labels are
built from them, one label after another.

## Main definitions and results

* `MainEquivalence.LabelWord.ComparedLabels.HasProducts`
* `MainEquivalence.LabelWord.ComparedLabels.HasProducts.exists_of_iso`: isomorphic sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {𝒱 : Type*} [Category* 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ V₁' : 𝒱ᵒᵖ ⥤ sheafColours B₁} [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] [V₁.Braided] [V₁'.Braided]
  {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂} [V₂.Braided] {J : Discrete ℕ ⥤ sheafColours (point k)}
  [J.Monoidal] {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱} {m : ℕ} {hU : 𝒢 m U}
  -- classes of comparisons
  {𝒥 : ℕ → ∀ {T₁ : 𝒳₁} {T₂ : 𝒳₂}, ColourComparison R₁ R₂ T₁ T₂ → Prop} {I : ℕ → 𝒱 → Prop}

/-- **Comparisons of labels with products**: those of all labels are in the class `𝒥`, and so is one
of each label `V` in the class `I` whose product with that of a label `p` is that of `V ⊗ p`.  Here
`p` is in a class `C` that contains the unit and these products. -/
def ComparedLabels.HasProducts (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU)
    (𝒥 : ℕ → ∀ {T₁ : 𝒳₁} {T₂ : 𝒳₂}, ColourComparison R₁ R₂ T₁ T₂ → Prop) (I : ℕ → 𝒱 → Prop) :
    Prop :=
  (∀ {w p} (h : 𝒢 w p), 𝒥 w (κ.label h)) ∧ ∃ C : ℕ → 𝒱 → Prop, C 0 (𝟙_ 𝒱) ∧
    ∀ {d w V p} (_ : I d V) (h : 𝒢 w p) (_ : C w p), C (w + d) (V ⊗ p) ∧ ∃ (h' : 𝒢 (w + d) (V ⊗ p))
      (x : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op V))
        ((pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))), 𝒥 d x ∧ κ.Multiplies x h h'

/-- **Comparisons of labels with isomorphic sheaves** have products, too. -/
theorem ComparedLabels.HasProducts.exists_of_iso {κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU}
    (h : κ.HasProducts 𝒥 I)
    (h𝒥 : ∀ {w T K A} {f : T ⟶ K} [IsIso f] {C : FactorisationOperad.{u + 1}}
      (hf : P₁.IsHomLift (𝟙 C) f) {c : ColourComparison R₁ R₂ K A}, 𝒥 w c → 𝒥 w (c.precomp f hf))
    (i : V₁' ≅ V₁) [NatTrans.IsMonoidal i.hom] :
    ∃ κ' : ComparedLabels R₁ R₂ K₁ K₂ V₁' V₂ J 𝒢 hU, κ'.HasProducts 𝒥 I := by
  obtain ⟨κ', h₁, h₂⟩ := κ.exists_of_iso i
  have hi (q) : IsIso ((pointColoursMap K₁ i.hom).app q) :=
    ((K₁.colour ⟨0, Fin.elim0⟩).mapIso ((colourPullback (entryValue X B₁
      (⟨0⟩ : Labels.{u} 0))).mapIso (i.app q))).isIso_hom
  obtain ⟨hκ, C, hC, hC'⟩ := h
  refine ⟨κ', fun h => h₁ h ▸ h𝒥 _ (hκ h), C, hC, fun hV h hp => ?_⟩
  obtain ⟨h₃, h', x, hx, hx'⟩ := hC' hV h hp
  exact ⟨h₃, h', _, h𝒥 _ hx, h₂ hx'⟩

end MainEquivalence.LabelWord

end
