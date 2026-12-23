import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RelabelledProducts
import Canon.Lemmas.MainEquivalence.Kernels.AdditiveValues
import Canon.Lemmas.MainEquivalence.Kernels.AgreeingValues
import Canon.Lemmas.MainEquivalence.Kernels.PulledValues

/-!
# Comparisons are determined where labels are changed

Comparisons of sheaves are maps of their kernels.  We show that two comparisons are equal if they
agree where the labels are changed.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.map_kernelMap_eq_iff`: maps of kernels agree where
  labels are changed if and only if the comparisons do.
* `SatakeTheory.MainEquivalence.ColourComparison.eq_of_commutes`
-/

universe v₂ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne LanglandsStatement LanglandsStatement.HeckeActionOperad MonoidalCategory
  Opposite SatakeTheory.CoarseFunctor
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

open LetterKernels NewLabels

/-- A functor agrees on maps if and only if it does after composition with isomorphisms. -/
theorem map_conj_eq_iff {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B A' B' : C}
    (i : A ≅ A') (j : B ≅ B') {f g : A ⟶ B} :
    F.map (i.inv ≫ f ≫ j.hom) = F.map (i.inv ≫ g ≫ j.hom) ↔ F.map f = F.map g := by
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, cancel_epi, cancel_mono]

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hC₂ : R₂.ChangesLabels)
  (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂) {n m : ℕ}
  (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩) {𝒟 𝒟' : Type*} [Category* 𝒟]
  [Category* 𝒟'] {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory} (hΩ : IsKernelFunctor Ω)
  {R : 𝒟 ⥤ 𝒟'} (hR : ∀ {M N : 𝒟} {f g : M ⟶ N},
    (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map (Ω.map f) =
      (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map (Ω.map g) ↔
        R.map f = R.map g)

include hE H₁ H₂ hP hC₂ hR in
/-- Maps of kernels agree where labels are changed if and only if the comparisons do. -/
theorem map_kernelMap_eq_iff {𝒜₁ 𝒜₂ : Type*} [Category* 𝒜₁] [Category* 𝒜₂] {c₁ : 𝒜₁ ⥤ 𝒳₁}
    {c₂ : 𝒜₂ ⥤ 𝒳₂} {𝒦₁ : 𝒜₁ ⥤ 𝒟} {𝒦₂ : 𝒜₂ ⥤ 𝒟} (l₁ : LetterKernels R₁ c₁ 𝒦₁ Ω)
    (l₂ : LetterKernels R₂ c₂ 𝒦₂ Ω) {A : 𝒜₁} {B : 𝒜₂}
    {c d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)} {S₁ S₂} {t₁ : _ ⟶ S₁} {t₂ : _ ⟶ S₂}
    (ht₁ : P₁.IsStronglyCocartesian (colour.map s) t₁)
    (ht₂ : P₂.IsStronglyCocartesian (colour.map s) t₂) {e e' : ColourComparison R₁ R₂ S₁ S₂}
    (hc : c.Commutes e t₁ t₂) (hd : d.Commutes e' t₁ t₂) :
    R.map (kernelMap hΩ l₁ l₂ c) = R.map (kernelMap hΩ l₁ l₂ d) ↔ e = e' := by
  rw [← hR, ← map_letter_eq_iff hE H₁ H₂ (hP.changesLabels hE) hC₂ s ht₁ ht₂ hc hd (l₁.obj_eq A)
    (l₂.obj_eq B), map_kernelMap, map_kernelMap]
  exact map_conj_eq_iff _ (l₁.letterIso A) (l₂.letterIso B)

variable {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}
  {K : SheafColours P₁ F (labelledSpreads X W) (firstLabels X W) (secondLabels X W)}
  {𝒦 : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  (l : LetterKernels R₁ (K.colour ⟨n, Fin.elim0⟩) 𝒦 Ω) {m : ValueTensor 𝒦}
  (hm : ∀ {A B A' B'} {c : SheafComparison R₁ R₁ K K A B}
    {c' : SheafComparison R₁ R₁ K K A' B'} {d}, IsProduct c c' d →
      m.tensor (kernelMap hΩ l l c) (kernelMap hΩ l l c') = kernelMap hΩ l l d)

include hE H₁ hP hP₁ hR hm in
/-- Products of maps of kernels with identities agree where labels are changed if the maps do. -/
theorem map_tensor_eq {A B : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))}
    {f g : 𝒦.obj A ⟶ 𝒦.obj B} (h : R.map f = R.map g)
    (E : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))) :
    R.map (m.tensor f (𝟙 (𝒦.obj E))) = R.map (m.tensor g (𝟙 (𝒦.obj E))) := by
  have hC := hP.changesLabels hE
  have hs (i) : (colour.map s).index i = some (0 : Fin 1) := match i with
    | (0 : Fin 1) => rfl
  have hs₁ (A) := K.isStronglyCocartesian_restrict s A
  have hr {A B} (c : SheafComparison R₁ R₁ K K A B) := (existsUnique_product hE H₁ H₁ hP hs c
    (hs₁ A) (hs₁ B).toIsHomLift).exists
  obtain ⟨c, rfl⟩ := (bijective_kernelMap hE H₁ H₁ hΩ l l A B).2 f
  obtain ⟨d, rfl⟩ := (bijective_kernelMap hE H₁ H₁ hΩ l l A B).2 g
  obtain ⟨i, hi⟩ := (bijective_kernelMap hE H₁ H₁ hΩ l l E E).2 (𝟙 (𝒦.obj E))
  obtain ⟨e, he⟩ := hr c
  obtain ⟨e', he'⟩ := hr d
  obtain ⟨j, hj⟩ := hr i
  obtain rfl := (map_kernelMap_eq_iff hE H₁ H₁ hP hC s hΩ hR l l (hs₁ A) (hs₁ B) he he').1 h
  obtain ⟨c', hc, -⟩ := existsUnique_isProduct hE H₁ H₁ hP₁ hP₁ hP c i
  obtain ⟨d', hd, -⟩ := existsUnique_isProduct hE H₁ H₁ hP₁ hP₁ hP d i
  obtain ⟨e', he₁, -⟩ := existsUnique_isProduct hE H₁ H₁ hP₁ hP₁ hP e j
  rw [← hi, hm hc, hm hd]
  exact (map_kernelMap_eq_iff hE H₁ H₁ hP hC s hΩ hR l l (hs₁ _) (hs₁ _)
    (hc.commutes_restrict hE H₁ H₁ hP hP₁ hP₁ s he₁ he hj)
      (hd.commutes_restrict hE H₁ H₁ hP hP₁ hP₁ s he₁ he' hj)).2 rfl

variable {W₂ : Prestack k}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  {𝒦₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩)) ⥤ 𝒟}
  (l₂ : LetterKernels R₂ (K₂.colour ⟨n, Fin.elim0⟩) 𝒦₂ Ω) {C : Type*} [Category* C] [Preadditive C]
  [Limits.HasBinaryBiproducts C] [TensorCat.IsSemisimple C] [MonoidalCategory C]
  [MonoidalPreadditive C] (V : C ⥤ 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))) [V.Monoidal]
  [Preadditive 𝒟] [Preadditive 𝒟'] [R.Additive] [(V ⋙ 𝒦).Additive]

include hE H₁ H₂ hP hP₁ hC₂ hR hm l₂ in
/-- **Comparisons are determined where labels are changed**, if the kernel of the second colour has
a map `t` from that of an object `B`, with an inverse `τ` on the maps in question. -/
theorem eq_of_commutes
    (h : ∀ (U : C) [Simple U], IsEmpty (U ≅ 𝟙_ C) →
      ∀ g : 𝒦.obj (V.obj (𝟙_ C)) ⟶ 𝒦.obj (V.obj U), g = 0)
    (h₁ : ∀ r : 𝒦.obj (V.obj (𝟙_ C)) ⟶ 𝒦.obj (V.obj (𝟙_ C)), R.map r = 0 → r = 0) {A B : C}
    [HasRightDual A] {A' : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} (i : A' ≅ V.obj A)
    {T : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))} {t : 𝒦.obj (V.obj B) ⟶ 𝒦₂.obj T}
    {τ : 𝒦₂.obj T ⟶ 𝒦.obj (V.obj B)} (hτ : t ≫ τ = 𝟙 _)
    (hτ' : ∀ g : 𝒦.obj (V.obj A) ⟶ 𝒦₂.obj T, g ≫ τ ≫ t = g)
    {c d : SheafComparison R₁ R₂ K K₂ A' T} {S₁ S₂} {t₁ : _ ⟶ S₁} {t₂ : _ ⟶ S₂}
    (ht₁ : P₁.IsStronglyCocartesian (colour.map s) t₁)
    (ht₂ : P₂.IsStronglyCocartesian (colour.map s) t₂) {e : ColourComparison R₁ R₂ S₁ S₂}
    (hc : c.Commutes e t₁ t₂) (hd : d.Commutes e t₁ t₂) : c = d := by
  have := (m.comap V).monoidalPreadditive_of_additive
  have h₀ {A B E : C} (g : 𝒦.obj (V.obj E) ⟶ 𝒦.obj (V.obj E)) :
      (m.comap V).tensor (0 : 𝒦.obj (V.obj A) ⟶ 𝒦.obj (V.obj B)) g = 0 :=
    MonoidalPreadditive.zero_tensor (C := (m.comap V).Values) (W := ⟨A⟩) (X := ⟨B⟩) (Y := ⟨E⟩)
      (Z := ⟨E⟩) g
  refine (bijective_kernelMap hE H₁ H₂ hΩ l l₂ A' T).1 ((cancel_epi (𝒦.map i.inv)).1 ?_)
  refine (m.comap V).eq_of_map_eq (K := V ⋙ 𝒦) (R := R) h (fun {A B} f E hf => ?_) h₁ (A := A)
    (B := B) (fun g => ⟨g ≫ τ, (Category.assoc _ _ _).trans (hτ' g)⟩) (fun x hx => ?_) ?_
  · have e := map_tensor_eq hE H₁ hP hP₁ s hΩ hR l hm (f := f) (g := 0)
      (hf.trans (R.map_zero _ _).symm) (V.obj E)
    refine (congrArg R.map (m.comap_tensor V f (𝟙 (𝒦.obj (V.obj E))))).trans ?_
    rw [R.map_comp, R.map_comp, e, ← R.map_comp, ← R.map_comp, ← m.comap_tensor V, h₀, R.map_zero]
  · have e : x = (x ≫ t) ≫ τ := (Category.comp_id x).symm.trans
      ((congrArg (x ≫ ·) hτ.symm).trans (Category.assoc x t τ).symm)
    exact (congrArg R.map e).trans ((R.map_comp _ _).trans
      ((congrArg (· ≫ R.map τ) hx).trans Limits.zero_comp))
  · exact (R.map_comp _ _).trans ((congrArg (R.map (𝒦.map i.inv) ≫ ·)
      ((map_kernelMap_eq_iff hE H₁ H₂ hP hC₂ s hΩ hR l l₂ ht₁ ht₂ hc hd).2 rfl)).trans
        (R.map_comp _ _).symm)

end SatakeTheory.MainEquivalence.ColourComparison

end
