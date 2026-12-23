import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AssociatedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterKernels
import Canon.Lemmas.MainEquivalence.Kernels.CancelledUnits
import Canon.Lemmas.MainEquivalence.Kernels.LargestParts

/-!
# Products of maps of kernels

Let the sheaves of colours be given by kernels.  Then the maps of the kernels of sheaves with the
same labels have products, since they are comparisons of the colours.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.exists_valueTensor`: products of the maps between the
  kernels of one family of colours.
* `SatakeTheory.MainEquivalence.ColourComparison.exists_crossTensor`: products of the maps to the
  kernels of another family.
-/

universe v₂ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne LanglandsStatement LanglandsStatement.HeckeActionOperad MonoidalCategory
  Opposite SatakeTheory.CoarseFunctor
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

open LetterKernels

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {X : Over (Spec (CommRingCat.of k))} {W₁ W₂ : Prestack k} {n : ℕ}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂) {𝒟 : Type*} [Category* 𝒟]
  {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (ModuleFibre.mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory}
  (hΩ : IsKernelFunctor Ω)

section Products

variable {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  {𝒦₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  {𝒦₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨n, Fin.elim0⟩) 𝒦₁ Ω)
  (l₂ : LetterKernels R₂ (K₂.colour ⟨n, Fin.elim0⟩) 𝒦₂ Ω)

include hE H₁ H₂ hP hP₁ hP₂ in
/-- **Maps of the kernels of sheaves have products.** -/
theorem exists_kernelTensor : ∃ t : ∀ {A B A' B'} (_ : 𝒦₁.obj A ⟶ 𝒦₂.obj B)
      (_ : 𝒦₁.obj A' ⟶ 𝒦₂.obj B'), 𝒦₁.obj (A ⊗ A') ⟶ 𝒦₂.obj (B ⊗ B'),
    ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B}
      {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'} {d}, IsProduct c c' d →
        t (kernelMap hΩ l₁ l₂ c) (kernelMap hΩ l₁ l₂ c') = kernelMap hΩ l₁ l₂ d := by
  let ε A B := Equiv.ofBijective _ (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ A B)
  choose t _ hu using fun {A B A' B'} (c : SheafComparison R₁ R₂ K₁ K₂ A B)
    (c' : SheafComparison R₁ R₂ K₁ K₂ A' B') => existsUnique_isProduct hE H₁ H₂ hP₁ hP₂ hP c c'
  refine ⟨fun {A B A' B'} f g => ε _ _ (t ((ε A B).symm f) ((ε A' B').symm g)),
    fun {A B A' B' c c' d} h => ?_⟩
  exact congrArg _ ((congrArg₂ t ((ε A B).symm_apply_apply c) ((ε A' B').symm_apply_apply c')).trans
    (hu c c' d h).symm)

end Products

variable (hT₁ : HasTuples P₁) (hT₂ : HasTuples P₂) [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {F : TensorPullback (ColoursQCoh hm)}
  {hF : F = colourPullbacks hm} {𝒞₁ 𝒞₂ : ℕ → Type*} [∀ n, Category* (𝒞₁ n)]
  [∀ n, Category* (𝒞₂ n)] {O₁ : ∀ n, 𝒞₁ n ⥤ FinPtd.{u + 1}} {O₂ : ∀ n, 𝒞₂ n ⥤ FinPtd.{u + 1}}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  {L₁ : SheafReading hm X W₁ P₁ O₁} (hK₁ : K₁ = L₁.sheafColours hF)
  {L₂ : SheafReading hm X W₂ P₂ O₂} (hK₂ : K₂ = L₂.sheafColours hF)
  {𝒦₁ : ColoursQCoh hm ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  {𝒦₂ : ColoursQCoh hm ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨n, Fin.elim0⟩) 𝒦₁ Ω)
  (l₂ : LetterKernels R₂ (K₂.colour ⟨n, Fin.elim0⟩) 𝒦₂ Ω)

include hE H₁ hP hP₁ hT₁ hK₁ in
/-- **Products of the maps between the kernels of sheaves.** -/
theorem exists_valueTensor
    (hl : ∀ {A B} {c d : SheafComparison R₁ R₁ K₁ K₁ (n := n) A B} {e},
      IsProduct (ofMap _ (𝟙 (𝟙_ _))) c e → IsProduct (ofMap _ (𝟙 (𝟙_ _))) d e → c = d)
    (hr : ∀ {A B} {c d : SheafComparison R₁ R₁ K₁ K₁ (n := n) A B} {e},
      IsProduct c (ofMap _ (𝟙 (𝟙_ _))) e → IsProduct d (ofMap _ (𝟙 (𝟙_ _))) e → c = d) :
    ∃ m : ValueTensor 𝒦₁, ∀ {A B A' B'} {c : SheafComparison R₁ R₁ K₁ K₁ A B}
      {c' : SheafComparison R₁ R₁ K₁ K₁ A' B'} {d}, IsProduct c c' d →
        m.tensor (kernelMap hΩ l₁ l₁ c) (kernelMap hΩ l₁ l₁ c') = kernelMap hΩ l₁ l₁ d := by
  subst hK₁
  obtain ⟨t, ht⟩ := exists_kernelTensor hE H₁ H₁ hP hP₁ hP₁ hΩ l₁ l₁
  have hs {A B} := (bijective_kernelMap hE H₁ H₁ hΩ l₁ l₁ A B).2
  have hi {A B} := (bijective_kernelMap hE H₁ H₁ hΩ l₁ l₁ A B).1
  have hm {A B} (f : A ⟶ B) : 𝒦₁.map f = kernelMap hΩ l₁ l₁ (ofMap _ f) :=
    (kernelMap_ofHom hΩ l₁ f).symm
  have he {A B A' B'}
    (c : SheafComparison R₁ R₁ (L₁.sheafColours hF) (L₁.sheafColours hF) (n := n) A B)
    (c' : SheafComparison R₁ R₁ (L₁.sheafColours hF) (L₁.sheafColours hF) A' B') :=
      (existsUnique_isProduct hE H₁ H₁ hP₁ hP₁ hP c c').exists
  have h₁ : 𝟙 (𝒦₁.obj (𝟙_ _)) = kernelMap hΩ l₁ l₁ (ofMap _ (𝟙 (𝟙_ _))) :=
    (𝒦₁.map_id _).symm.trans (hm _)
  refine ⟨ValueTensor.ofCancel t (fun a b => ?_) (fun {A B E A' B' E'} f g f' g' => ?_)
    (fun {A B A' B' A'' B''} f g h => ?_) (fun {A B f g} h => ?_) (fun {A B f g} h => ?_), ht⟩
  · rw [hm, hm, hm]
    exact ht (isProduct_ofMap hE H₁ hP₁ a b)
  · obtain ⟨c, rfl⟩ := hs f
    obtain ⟨c', rfl⟩ := hs g
    obtain ⟨d, rfl⟩ := hs f'
    obtain ⟨d', rfl⟩ := hs g'
    obtain ⟨e, he₁⟩ := he c c'
    obtain ⟨e', he₂⟩ := he d d'
    rw [ht he₁, ht he₂, ← kernelMap_trans, ← kernelMap_trans, ← kernelMap_trans]
    exact (ht (he₁.trans hE H₁ H₁ hP₁ hP₁ H₁ hP₁ he₂)).symm
  · obtain ⟨c, rfl⟩ := hs f
    obtain ⟨c', rfl⟩ := hs g
    obtain ⟨c'', rfl⟩ := hs h
    obtain ⟨d, hd⟩ := he c c'
    obtain ⟨e, he₁⟩ := he d c''
    obtain ⟨d', hd'⟩ := he c' c''
    obtain ⟨e', he₂⟩ := he c d'
    rw [ht hd, ht he₁, ht hd', ht he₂, hm, hm, ← kernelMap_trans, ← kernelMap_trans]
    exact congrArg _ (hd.assoc hE H₁ H₁ hP hP₁ hP₁ hT₁ hT₁ he₁ hd' he₂)
  · obtain ⟨c, rfl⟩ := hs f
    obtain ⟨d, rfl⟩ := hs g
    obtain ⟨e, he₁⟩ := he (ofMap _ (𝟙 (𝟙_ _))) c
    obtain ⟨e', he₂⟩ := he (ofMap _ (𝟙 (𝟙_ _))) d
    rw [h₁, ht he₁, ht he₂] at h
    obtain rfl := hi h
    exact congrArg _ (hl he₁ he₂)
  · obtain ⟨c, rfl⟩ := hs f
    obtain ⟨d, rfl⟩ := hs g
    obtain ⟨e, he₁⟩ := he c (ofMap _ (𝟙 (𝟙_ _)))
    obtain ⟨e', he₂⟩ := he d (ofMap _ (𝟙 (𝟙_ _)))
    rw [h₁, ht he₁, ht he₂] at h
    obtain rfl := hi h
    exact congrArg _ (hr he₁ he₂)

include hE H₁ H₂ hP hP₁ hP₂ hT₁ hT₂ hK₁ hK₂ in
/-- **Products of the maps from the kernels of sheaves** to those of another family. -/
theorem exists_crossTensor {m : ValueTensor 𝒦₁} (hm' : ∀ {A B A' B'}
      {c : SheafComparison R₁ R₁ K₁ K₁ A B} {c' : SheafComparison R₁ R₁ K₁ K₁ A' B'} {d},
      IsProduct c c' d →
        m.tensor (kernelMap hΩ l₁ l₁ c) (kernelMap hΩ l₁ l₁ c') = kernelMap hΩ l₁ l₁ d) :
    ∃ p : m.CrossTensor 𝒦₂, ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B}
      {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'} {d}, IsProduct c c' d →
        p.tensor (kernelMap hΩ l₁ l₂ c) (kernelMap hΩ l₁ l₂ c') = kernelMap hΩ l₁ l₂ d := by
  subst hK₁ hK₂
  obtain ⟨t, ht⟩ := exists_kernelTensor hE H₁ H₂ hP hP₁ hP₂ hΩ l₁ l₂
  have hs {A B} := (bijective_kernelMap hE H₁ H₁ hΩ l₁ l₁ A B).2
  have hs' {A B} := (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ A B).2
  have he {A B A' B'}
    (c : SheafComparison R₁ R₂ (L₁.sheafColours hF) (L₂.sheafColours hF) (n := n) A B)
    (c' : SheafComparison R₁ R₂ (L₁.sheafColours hF) (L₂.sheafColours hF) A' B') :=
      (existsUnique_isProduct hE H₁ H₂ hP₁ hP₂ hP c c').exists
  refine ⟨⟨t, fun {A B A' B' V W} f g f' g' => ?_, fun {A B V W V' W'} f g v w => ?_,
    fun {A B E V W Z} f g h => ?_⟩, ht⟩
  · obtain ⟨c, rfl⟩ := hs f
    obtain ⟨c', rfl⟩ := hs g
    obtain ⟨d, rfl⟩ := hs' f'
    obtain ⟨d', rfl⟩ := hs' g'
    obtain ⟨e, he₁, -⟩ := existsUnique_isProduct hE H₁ H₁ hP₁ hP₁ hP c c'
    obtain ⟨e', he₂⟩ := he d d'
    rw [hm' he₁, ht he₂, ← kernelMap_trans, ← kernelMap_trans, ← kernelMap_trans]
    exact (ht (he₁.trans hE H₁ H₁ hP₁ hP₁ H₂ hP₂ he₂)).symm
  · obtain ⟨c, rfl⟩ := hs' f
    obtain ⟨c', rfl⟩ := hs' g
    obtain ⟨d, hd⟩ := he c c'
    rw [ht hd, ← kernelMap_ofHom hΩ l₂, ← kernelMap_ofHom hΩ l₂, ← kernelMap_ofHom hΩ l₂,
      ← kernelMap_trans, ← kernelMap_trans, ← kernelMap_trans]
    exact (ht (hd.trans hE H₁ H₂ hP₁ hP₂ H₂ hP₂ (isProduct_ofMap hE H₂ hP₂ v w))).symm
  · obtain ⟨c, rfl⟩ := hs' f
    obtain ⟨c', rfl⟩ := hs' g
    obtain ⟨c'', rfl⟩ := hs' h
    obtain ⟨d, hd⟩ := he c c'
    obtain ⟨e, he₁⟩ := he d c''
    obtain ⟨d', hd'⟩ := he c' c''
    obtain ⟨e', he₂⟩ := he c d'
    rw [ht hd, ht he₁, ht hd', ht he₂, ← kernelMap_ofHom hΩ l₂, ← kernelMap_ofHom hΩ l₁,
      ← kernelMap_trans, ← kernelMap_trans]
    exact congrArg _ (hd.assoc hE H₁ H₂ hP hP₁ hP₂ hT₁ hT₂ he₁ hd' he₂)

end SatakeTheory.MainEquivalence.ColourComparison

end
