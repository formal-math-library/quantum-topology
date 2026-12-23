import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DeterminedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FollowedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelProducts

/-!
# Comparisons of labels and maps of their kernels

Comparisons of the colours of sheaves are maps of their kernels.  So comparisons of the values of
labels have products if these maps do.

## Main results

* `MainEquivalence.LabelWord.commutes_of_kernelMap`: comparisons that commute with maps of sheaves.
* `MainEquivalence.LabelWord.commutes_join_of_kernelMap`: comparisons of products of labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal
  SatakeTheory.MainEquivalence.ColourComparison SatakeTheory.MainEquivalence.LetterKernels
  LanglandsStatement.HeckeActionOperad InfinityCat.Operators LanglandsSpectral.RankOne

open LanglandsTheory (IsNodeBijective)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre (mapOperation)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Q : Type (u + 1)} [Category.{u} Q]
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
    (secondLabels X B₂)} (V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁) [V₁.Monoidal] (V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂)
  [V₂.Monoidal]
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂) {𝒟 : Type*} [Category* 𝒟]
  {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} 0)).toOperationObj)).HomotopyCategory}
  (hΩ : IsKernelFunctor Ω)
  {𝒦₁ : sheafColours (spreadPrestack X B₁ (Labels.{u} 0)) ⥤ 𝒟}
  {𝒦₂ : sheafColours (spreadPrestack X B₂ (Labels.{u} 0)) ⥤ 𝒟}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨0, Fin.elim0⟩) 𝒦₁ Ω)
  (l₂ : LetterKernels R₂ (K₂.colour ⟨0, Fin.elim0⟩) 𝒦₂ Ω) {v : ValueTensor 𝒦₁}
  {t : v.CrossTensor 𝒦₂}
  (ht : ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B} {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'}
    {d}, IsProduct c c' d →
      t.tensor (kernelMap hΩ l₁ l₂ c) (kernelMap hΩ l₁ l₂ c') = kernelMap hΩ l₁ l₂ d)

include hE H₁ H₂ in
/-- Comparisons commute with maps of sheaves if their kernels do. -/
theorem commutes_of_kernelMap {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ (n := 0) A B}
    {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (h : CommSq (kernelMap hΩ l₁ l₂ c) (𝒦₁.map f) (𝒦₂.map g) (kernelMap hΩ l₁ l₂ c')) :
    c.Commutes c' ((K₁.colour ⟨0, Fin.elim0⟩).map f) ((K₂.colour ⟨0, Fin.elim0⟩).map g) := by
  have h₁ : (ofMap K₁ f).trans c' = c.trans (ofMap K₂ g) :=
    (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ A B').1 <|
      (kernelMap_trans hΩ l₁ l₁ l₂ _ c').trans <|
        (congrArg (· ≫ _) (kernelMap_ofHom hΩ l₁ f)).trans <| h.w.symm.trans <|
          (congrArg (_ ≫ ·) (kernelMap_ofHom hΩ l₂ g)).symm.trans
            (kernelMap_trans hΩ l₁ l₂ l₂ c _).symm
  have h₂ : c.Commutes (c.trans (ofMap K₂ g)) (𝟙 _) (𝟙 _ ≫ (K₂.colour ⟨0, Fin.elim0⟩).map g) :=
    fun {_ _} => Commutes.trans_ofHom (fun {_ _} => commutes_id c) (K₂.isHomLift_map g)
  rw [← h₁] at h₂
  have h₃ : c.Commutes c' (𝟙 _ ≫ (K₁.colour ⟨0, Fin.elim0⟩).map f)
      (𝟙 _ ≫ (K₂.colour ⟨0, Fin.elim0⟩).map g) :=
    fun {_ _} => (commutes_precomp_iff (K₁.isHomLift_map f)).1 h₂
  rwa [Category.id_comp, Category.id_comp] at h₃

include hE H₁ H₂ hP hP₁ hP₂ ht in
/-- **Comparisons of labels have products** if their kernels do. -/
theorem commutes_join_of_kernelMap {U p : 𝒱} {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ≅ E'')
    {x : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ U) (withFactor E (pointValue V₂ U))}
    {y : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ p) (withFactor E' (pointValue V₂ p))}
    {z : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ (U ⊗ p))
      (withFactor E'' (pointValue V₂ (U ⊗ p)))}
    (h : CommSq (t.tensor (kernelMap hΩ l₁ l₂ x) (kernelMap hΩ l₁ l₂ y))
      (𝒦₁.map (pointProduct V₁ U p).hom) (𝒦₂.map (factoredProduct V₂ m.hom U p))
      (kernelMap hΩ l₁ l₂ z)) {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {T₂ a₂ b₂}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂} (hx : c.Commutes x a₁ a₂) (hy : c.Commutes y b₁ b₂) :
    c.Commutes z (K₁.join (joinedPoint V₁ U p) ha₁ hb₁)
      (K₂.join (joinedPointWith V₂ U p m) ha₂ hb₂) := by
  obtain ⟨d, hd, -⟩ := existsUnique_isProduct hE H₁ H₂ hP₁ hP₂ hP x y
  rw [ht hd] at h
  rw [join_joinedPoint, join_joinedPointWith]
  exact Commutes.comp (fun {_ _} => hd ha₁ hb₁ ha₂ hb₂ hx hy)
    (fun {_ _} => commutes_of_kernelMap hE H₁ H₂ hΩ l₁ l₂ h)
    (K₁.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
    (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift (K₁.isHomLift_map _) (K₂.isHomLift_map _)
    fun _ => rfl


end MainEquivalence.LabelWord

end
