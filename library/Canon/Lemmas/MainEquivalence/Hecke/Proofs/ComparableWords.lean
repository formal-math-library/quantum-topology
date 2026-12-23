import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SummedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SummedLabels

/-!
# Words whose colours are comparable

The values of a word have colours in two families, and the product of its labels has one in each
family, too.  We ask for comparisons of the former that lie over given ones of the latter.  If each
label is a sum, it is enough to have them for the words in the summands.  This is also true for the
comparisons that are isomorphisms after a functor of the kernels.

## Main definition

* `MainEquivalence.LabelWord.IsComparable`: words with such comparisons.

## Main result

* `MainEquivalence.LabelWord.isComparable_of_summands`: words in sums of labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal Limits
  LanglandsStatement.HeckeActionOperad

open DerivedGeometry.Prestack (toPoint point)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

namespace MainEquivalence.LabelWord

attribute [local instance] additiveColours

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
  {R₂ : ColourReadings hlift hfac P₂} {B₁ B₂ : Prestack k} (V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁)
  [V₁.Braided] (V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂) [V₂.Braided] (E : sheafColours (point k)) {n : ℕ}
  (C : sheafColours (pointTuples X n)) {Y₁ Y₂ : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ Prestack k}
  {first₁ : NewLabels.union.op ⋙ Y₁ ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y₁}
  {second₁ : NewLabels.union.op ⋙ Y₁ ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y₁}
  {first₂ : NewLabels.union.op ⋙ Y₂ ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y₂}
  {second₂ : NewLabels.union.op ⋙ Y₂ ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y₂}
  {K₁ : SheafColours P₁ (colourPullbacks hm) Y₁ first₁ second₁}
  {K₂ : SheafColours P₂ (colourPullbacks hm) Y₂ first₂ second₂} {M N : NewLabels.{u + 1} 0}
  {s : M ⟶ N} {φ₁ : Y₁.obj (op N) ⟶ Y₁.obj (op M)} (hφ₁ : Y₁.map s.op = φ₁)
  {φ₂ : Y₂.obj (op N) ⟶ Y₂.obj (op M)} (hφ₂ : Y₂.map s.op = φ₂) {v₁ : Y₁.obj (op N) ⟶ B₁}
  {w₁ : Fin (n + 1) → (Y₁.obj (op M) ⟶ B₁)} (h₁ : ∀ j, φ₁ ≫ w₁ j = v₁)
  {v₂ : Y₂.obj (op N) ⟶ B₂} {w₂ : Fin (n + 1) → (Y₂.obj (op M) ⟶ B₂)} (h₂ : ∀ j, φ₂ ≫ w₂ j = v₂)
  (𝒥 : ∀ {T₁ : 𝒳₁} {T₂ : 𝒳₂}, ColourComparison R₁ R₂ T₁ T₂ → Prop)

/-- **The colours of the word with the labels `L` are comparable** over a comparison of the colours
of the product of the labels, by a comparison in the class `𝒥`. -/
def IsComparable (L : 𝒱 × (Fin n → 𝒱)) (κ : ColourComparison R₁ R₂
      ((K₁.colour N).obj ((V₁ ⋙ colourPullback v₁).obj (total (x := x) ⟨n, L, C⟩)))
      ((K₂.colour N).obj (withFactor E ((V₂ ⋙ colourPullback v₂).obj
        (total (x := x) ⟨n, L, C⟩))))) : Prop :=
  ∃ d : ColourComparison R₁ R₂ ((K₁.colour M).obj (valuesAt (x := x) V₁ ⟨n, L, C⟩ w₁))
      ((K₂.colour M).obj (withFactor E (valuesAt (x := x) V₂ ⟨n, L, C⟩ w₂))),
    𝒥 d ∧ d.Commutes κ
      (K₁.arrow s hφ₁ (pullTotal (x := x) V₁ ⟨n, L, C⟩ h₁))
      (K₂.arrow s hφ₂ (mapWithFactor E (pullTotal (x := x) V₂ ⟨n, L, C⟩ h₂)))

variable {𝒥} [Preadditive 𝒱] [V₁.Additive] [V₂.Additive] {𝒟 𝒟' ℰ : Type*} [Category* 𝒟]
  [Preadditive 𝒟] [Category* 𝒟'] [Preadditive 𝒟'] [Category* ℰ] [Preadditive ℰ]
  {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} M.card)).toOperationObj)).HomotopyCategory}
  (hΩ : IsKernelFunctor Ω) {𝒦₁ : sheafColours (Y₁.obj (op M)) ⥤ 𝒟}
  {𝒦₂ : sheafColours (Y₂.obj (op M)) ⥤ 𝒟} (l₁ : LetterKernels R₁ (K₁.colour M) 𝒦₁ Ω)
  (l₂ : LetterKernels R₂ (K₂.colour M) 𝒦₂ Ω) {F : 𝒟 ⥤ ℰ} [F.Additive]
  (h𝒥 : ∀ {A B} (c : ColourComparison R₁ R₂ ((K₁.colour M).obj A) ((K₂.colour M).obj B)),
    𝒥 c ↔ IsIso (F.map (l₁.kernelMap hΩ l₂ c)))
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts)
  (hs : ∀ i, (NewLabels.colour.map s).index i = some (0 : Fin 1))
  {Ω' : 𝒟' ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} N.card)).toOperationObj)).HomotopyCategory}
  (hΩ' : IsKernelFunctor Ω') {𝒦₁' : sheafColours (Y₁.obj (op N)) ⥤ 𝒟'}
  {𝒦₂' : sheafColours (Y₂.obj (op N)) ⥤ 𝒟'} (l₁' : LetterKernels R₁ (K₁.colour N) 𝒦₁' Ω')
  (l₂' : LetterKernels R₂ (K₂.colour N) 𝒦₂' Ω') (ha₁ : 𝒦₁.Additive) (ha₂ : 𝒦₂.Additive)
  (ha₁' : 𝒦₁'.Additive)

section Summands

variable {V₁ V₂ E} {S : Type*} [Fintype S] {I : Fin n → Type*} [∀ j, Fintype (I j)] {U : S → 𝒱}
  {W : ∀ j, I j → 𝒱} {b₀ : Bicone U} {b : ∀ j, Bicone (W j)}
  (hb₀ : ∑ s, b₀.π s ≫ b₀.ι s = 𝟙 b₀.pt) (hb : ∀ j, ∑ s, (b j).π s ≫ (b j).ι s = 𝟙 (b j).pt)
  {κ : ∀ r, ColourComparison R₁ R₂
    ((K₁.colour N).obj ((V₁ ⋙ colourPullback v₁).obj
      (total (x := x) ⟨n, summandLabels U W r, C⟩)))
    ((K₂.colour N).obj (withFactor E ((V₂ ⋙ colourPullback v₂).obj
      (total (x := x) ⟨n, summandLabels U W r, C⟩))))}
  {κ₀ : ColourComparison R₁ R₂
    ((K₁.colour N).obj ((V₁ ⋙ colourPullback v₁).obj
      (total (x := x) ⟨n, (b₀.pt, fun j => (b j).pt), C⟩)))
    ((K₂.colour N).obj (withFactor E ((V₂ ⋙ colourPullback v₂).obj
      (total (x := x) ⟨n, (b₀.pt, fun j => (b j).pt), C⟩))))}
  (hκ : ∀ r, (κ r).Commutes κ₀ ((K₁.colour N).map ((V₁ ⋙ colourPullback v₁).map
      (labelTotal (x := x) C (toSummands b₀ b r))))
    ((K₂.colour N).map ((V₂ ⋙ colourPullback v₂).map (labelTotal (x := x) C (toSummands b₀ b r)) ▷
      (colourPullback (toPoint (Y₂.obj (op N)))).obj E)))

include hb₀ hb hκ hE H₁ H₂ hP hs hΩ' l₁ l₂ l₁' l₂' ha₁'

omit [V₂.Additive] [Preadditive 𝒟] in
/-- Comparisons of a word in sums of labels lie over that of the product of all labels. -/
private theorem commutes_of_summands {c : ∀ r, ColourComparison R₁ R₂
      ((K₁.colour M).obj (valuesAt (x := x) V₁ ⟨n, summandLabels U W r, C⟩ w₁))
      ((K₂.colour M).obj (withFactor E (valuesAt (x := x) V₂ ⟨n, summandLabels U W r, C⟩ w₂)))}
    (hc : ∀ r, (c r).Commutes (κ r)
      (K₁.arrow s hφ₁ (pullTotal (x := x) V₁ ⟨n, summandLabels U W r, C⟩ h₁))
      (K₂.arrow s hφ₂ (mapWithFactor E (pullTotal (x := x) V₂ ⟨n, summandLabels U W r, C⟩ h₂))))
    {d : ColourComparison R₁ R₂
      ((K₁.colour M).obj (valuesAt (x := x) V₁ ⟨n, (b₀.pt, fun j => (b j).pt), C⟩ w₁))
      ((K₂.colour M).obj
        (withFactor E (valuesAt (x := x) V₂ ⟨n, (b₀.pt, fun j => (b j).pt), C⟩ w₂)))}
    (hd : ∀ r, (c r).Commutes d ((K₁.colour M).map (labelValues V₁ C (toSummands b₀ b r) w₁))
      ((K₂.colour M).map (labelValues V₂ C (toSummands b₀ b r) w₂ ▷
        (colourPullback (toPoint (Y₂.obj (op M)))).obj E))) :
    d.Commutes κ₀ (K₁.arrow s hφ₁ (pullTotal (x := x) V₁ ⟨n, (b₀.pt, fun j => (b j).pt), C⟩ h₁))
      (K₂.arrow s hφ₂
        (mapWithFactor E (pullTotal (x := x) V₂ ⟨n, (b₀.pt, fun j => (b j).pt), C⟩ h₂))) := by
  obtain ⟨p, hp⟩ := exists_sum_labelTotal (x := x) V₁ C hb₀ hb v₁
  have e₁ (r) := K₁.map_comp_arrow hφ₁
    (map_labelValues_comp_pullTotal (x := x) V₁ C (toSummands b₀ b r) h₁)
  have e₂ (r) := K₂.map_comp_arrow hφ₂ (map_whiskerRight_comp_mapWithFactor E
    (map_labelValues_comp_pullTotal (x := x) V₂ C (toSummands b₀ b r) h₂))
  exact fun {_ _} => LetterKernels.commutes_of_sum (m := M.card) hE H₁ H₂ hP hΩ' l₁' l₂' hs
    (fun r => l₁.isHomLift _) (fun r => l₂.isHomLift _) hp
    (fun r => K₁.isStronglyCocartesian_arrow hφ₁ (isIso_pullTotal V₁ _ h₁))
    (K₁.isStronglyCocartesian_arrow hφ₁ (isIso_pullTotal V₁ _ h₁))
    (fun r => K₂.isHomLift_arrow _ hφ₂ _) (K₂.isHomLift_arrow _ hφ₂ _) e₁ e₂ hc hd hκ

include ha₁ ha₂ h𝒥 in
/-- **Words in sums of labels** are comparable if those in the summands are. -/
theorem isComparable_of_bicones
    (h : ∀ r, IsComparable V₁ V₂ E C hφ₁ hφ₂ h₁ h₂ 𝒥 (summandLabels U W r) (κ r)) :
    IsComparable V₁ V₂ E C hφ₁ hφ₂ h₁ h₂ 𝒥 (b₀.pt, fun j => (b j).pt) κ₀ := by
  choose c hF hc using h
  have := monoidalPreadditive_colours (Y₂.obj (op M))
  let β₁ := valuesBicone (x := x) V₁ b₀ b C w₁
  let β₂ := (tensorRight ((colourPullback (toPoint (Y₂.obj (op M)))).obj E)).mapBicone
    (valuesBicone (x := x) V₂ b₀ b C w₂)
  obtain ⟨d, hd⟩ := LetterKernels.exists_of_sum hE H₁ H₂ hP hΩ l₁ l₂ (b := β₁) (t := β₂.ι) c
  exact ⟨d, (h𝒥 d).2 (LetterKernels.isIso_map_of_sum hE H₁ H₂ hP hΩ l₁ l₂ F
    (total_valuesBicone V₁ C hb₀ hb w₁) (total_mapBicone _ (total_valuesBicone V₂ C hb₀ hb w₂))
      hd fun r => (h𝒥 _).1 (hF r)), fun {_ _} => commutes_of_summands C hφ₁ hφ₂ h₁ h₂ l₁ l₂ hE H₁ H₂
        hP hs hΩ' l₁' l₂' ha₁' hb₀ hb hκ hc hd⟩

end Summands

include hE H₁ H₂ hP hs hΩ' l₁' l₂' ha₁ ha₂ ha₁' h𝒥 in
/-- **Words are comparable if those in simpler labels are**, where each label is a sum of simpler
ones. -/
theorem isComparable_of_summands {S : 𝒱 → Prop}
    (hS : ∀ V : 𝒱, ∃ (m : ℕ) (T : Fin m → 𝒱) (b : Bicone T), b.pt = V ∧
      ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt ∧ ∀ j, S (T j)) {G : 𝒱 × (Fin n → 𝒱) → Prop}
    (hG : ∀ {L L'} (i : L' ⟶ L) (p : L ⟶ L'), i ≫ p = 𝟙 L' → G L → G L')
    {κ : ∀ {L}, G L → ColourComparison R₁ R₂
      ((K₁.colour N).obj ((V₁ ⋙ colourPullback v₁).obj (total (x := x) ⟨n, L, C⟩)))
      ((K₂.colour N).obj (withFactor E ((V₂ ⋙ colourPullback v₂).obj (total (x := x) ⟨n, L, C⟩))))}
    (hκ : ∀ {L L'} (h : G L) (h' : G L') (f : L ⟶ L'), (κ h').Commutes (κ h)
      ((K₁.colour N).map ((V₁ ⋙ colourPullback v₁).map (labelTotal (x := x) C f)))
      ((K₂.colour N).map ((V₂ ⋙ colourPullback v₂).map (labelTotal (x := x) C f) ▷
        (colourPullback (toPoint (Y₂.obj (op N)))).obj E)))
    (h : ∀ {L} (h : G L), S L.1 → (∀ j, S (L.2 j)) →
      IsComparable V₁ V₂ E C hφ₁ hφ₂ h₁ h₂ 𝒥 L (κ h)) {L} (hL : G L) :
    IsComparable V₁ V₂ E C hφ₁ hφ₂ h₁ h₂ 𝒥 L (κ hL) := by
  obtain ⟨V, W⟩ := L
  obtain ⟨m, T, b₀, rfl, hb₀, hT⟩ := hS V
  choose m' T' b e hb hT' using fun j => hS (W j)
  obtain rfl : (fun j => (b j).pt) = W := funext e
  have hG' (r : Fin m × ∀ j, Fin (m' j)) : G (summandLabels T T' r) := hG
    (Prod.mkHom (b₀.ι r.1) fun j => (b j).ι (r.2 j)) (toSummands b₀ b r)
    (Prod.ext (bicone_ι_π_self _ _) (funext fun j => bicone_ι_π_self _ _)) hL
  exact isComparable_of_bicones C hφ₁ hφ₂ h₁ h₂ hΩ l₁ l₂ h𝒥 hE H₁ H₂ hP hs hΩ' l₁' l₂' ha₁ ha₂ ha₁'
    hb₀ hb (fun r {_ _} => hκ hL (hG' r) _) fun r => h (hG' r) (hT r.1) fun j => hT' j (r.2 j)

end MainEquivalence.LabelWord

end
