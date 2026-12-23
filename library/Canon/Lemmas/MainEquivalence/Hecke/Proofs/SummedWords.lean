import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparableWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels

/-!
# Comparisons of the colours of words in sums of labels

The colours of labels at one point are compared in two families.  If each label is a sum of simpler
ones, comparisons of the colours of all words come from those of the words in simpler labels.

## Main result

* `MainEquivalence.LabelWord.ComparedLabels.exists_word_of_summands`: the comparisons.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat Limits LanglandsStatement.HeckeActionOperad

open DerivedGeometry.Prestack (point)
open LanglandsTheory (IsNodeBijective)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)
open SatakeTheory.ModuleFibre (mapOperation)

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {B₁ B₂ : Prestack k} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁}
  [V₁.Braided] {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂} [V₂.Braided]
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {𝒢 : ℕ → 𝒱 → Prop}
  {U : 𝒱} {m : ℕ} {hU : 𝒢 m U} (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU)
  (𝒥 : ∀ {T₁ : 𝒳₁} {T₂ : 𝒳₂}, ColourComparison R₁ R₂ T₁ T₂ → Prop)

/-- All labels go to one. -/
private def toOneLabel (n : ℕ) : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨0, Fin.elim0⟩ :=
  ⟨fun _ => 0, fun i => ⟨0, Subsingleton.elim (0 : Fin 1) i⟩, fun i => i.elim0⟩

private theorem isComparable_iff {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒢 w a.total.unop) :
    IsComparable (x := x) V₁ V₂ (J.obj ⟨w⟩) a.crystal (K₁ := K₁) (K₂ := K₂)
      (s := toOneLabel a.length) (φ₁ := spreadDiagonal X B₁ fun _ => ⟨0⟩) rfl
      (φ₂ := spreadDiagonal X B₂ fun _ => ⟨0⟩) rfl (v₁ := entryValue X B₁ (⟨0⟩ : Labels.{u} 0))
      (w₁ := fun j => entryValue X B₁ (⟨j⟩ : Labels.{u} a.length))
      (fun _ => spreadDiagonal_entryValue X B₁ _ _) (v₂ := entryValue X B₂ (⟨0⟩ : Labels.{u} 0))
      (w₂ := fun j => entryValue X B₂ (⟨j⟩ : Labels.{u} a.length))
      (fun _ => spreadDiagonal_entryValue X B₂ _ _) 𝒥 a.labels (κ.label h) ↔
    ∃ c : ColourComparison R₁ R₂ ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱)))),
      𝒥 c ∧ c.Commutes (κ.label h) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)) := by
  unfold IsComparable toTotal toTotalWith overSpread
  apply Iff.refl

attribute [local instance] additiveColours

/-- **Comparisons of the colours of words** whose labels are sums of simpler ones. -/
theorem ComparedLabels.exists_word_of_summands [Preadditive 𝒱] [V₁.Additive] [V₂.Additive]
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) {𝒟 ℰ : ℕ → Type*}
    [∀ n, Category* (𝒟 n)] [∀ n, Preadditive (𝒟 n)] [∀ n, Category* (ℰ n)]
    [∀ n, Preadditive (ℰ n)] {Ω : ∀ n, 𝒟 n ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift
      hfac (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory}
    (hΩ : ∀ n, IsKernelFunctor (Ω n))
    {𝒦₁ : ∀ n, sheafColours (spreadPrestack X B₁ (Labels.{u} n)) ⥤ 𝒟 n}
    {𝒦₂ : ∀ n, sheafColours (spreadPrestack X B₂ (Labels.{u} n)) ⥤ 𝒟 n}
    (l₁ : ∀ n, LetterKernels R₁ (K₁.colour ⟨n, Fin.elim0⟩) (𝒦₁ n) (Ω n))
    (l₂ : ∀ n, LetterKernels R₂ (K₂.colour ⟨n, Fin.elim0⟩) (𝒦₂ n) (Ω n))
    (ha₁ : ∀ n, (𝒦₁ n).Additive) (ha₂ : ∀ n, (𝒦₂ n).Additive) {F : ∀ n, 𝒟 n ⥤ ℰ n}
    [∀ n, (F n).Additive]
    (h𝒥 : ∀ {n A B} (c : ColourComparison R₁ R₂ ((K₁.colour ⟨n, Fin.elim0⟩).obj A)
      ((K₂.colour ⟨n, Fin.elim0⟩).obj B)), 𝒥 c ↔
        IsIso ((F n).map ((l₁ n).kernelMap (hΩ n) (l₂ n) c))) {S : 𝒱 → Prop}
    (hS : ∀ V : 𝒱, ∃ (m : ℕ) (T : Fin m → 𝒱) (b : Bicone T), b.pt = V ∧
      ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt ∧ ∀ j, S (T j)) {w : ℕ} {G : LabelWord x 𝒱 → Prop}
    (hG : ∀ {n} {L L' : 𝒱 × (Fin n → 𝒱)} {C} (i : L' ⟶ L) (p : L ⟶ L'), i ≫ p = 𝟙 L' →
      G ⟨n, L, C⟩ → G ⟨n, L', C⟩)
    (hG' : ∀ {a}, G a → 𝒢 w a.total.unop)
    (h : ∀ {a} (h : G a), S a.labels.1 → (∀ j, S (a.labels.2 j)) → ∃ c : ColourComparison R₁ R₂
        ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱)))),
      𝒥 c ∧ c.Commutes (κ.label (hG' h)) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)))
    {a} (ha : G a) : ∃ c : ColourComparison R₁ R₂
        ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱)))),
      𝒥 c ∧ c.Commutes (κ.label (hG' ha)) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)) := by
  rw [← isComparable_iff κ 𝒥 (hG' ha)]
  exact isComparable_of_summands V₁ V₂ (J.obj ⟨w⟩) a.crystal (K₁ := K₁) (K₂ := K₂)
    (s := toOneLabel a.length) (φ₁ := spreadDiagonal X B₁ fun _ => ⟨0⟩) rfl
    (φ₂ := spreadDiagonal X B₂ fun _ => ⟨0⟩) rfl (v₁ := entryValue X B₁ (⟨0⟩ : Labels.{u} 0))
    (w₁ := fun j => entryValue X B₁ (⟨j⟩ : Labels.{u} a.length))
    (fun j => spreadDiagonal_entryValue X B₁ _ _) (v₂ := entryValue X B₂ (⟨0⟩ : Labels.{u} 0))
    (w₂ := fun j => entryValue X B₂ (⟨j⟩ : Labels.{u} a.length))
    (fun j => spreadDiagonal_entryValue X B₂ _ _) (𝒥 := 𝒥) (hΩ a.length) (l₁ a.length) (l₂ a.length)
    (F := F a.length) h𝒥 hE H₁ H₂ hP (fun _ => rfl) (hΩ 0) (l₁ 0) (l₂ 0) (ha₁ _) (ha₂ _) (ha₁ 0) hS
    (G := fun L => G ⟨a.length, L, a.crystal⟩) hG (κ := fun h => κ.label (hG' h))
    (fun {_ _} h h' f {_ _} => κ.commutes (hG' h) (hG' h') (labelTotal (x := x) a.crystal f).unop)
    (fun {L} H h₀ h₁ => (isComparable_iff κ 𝒥 (a := ⟨a.length, L, a.crystal⟩) (hG' H)).2
      (h H h₀ h₁)) ha

end MainEquivalence.LabelWord

end
