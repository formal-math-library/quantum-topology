import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ModuleComparisons
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SheavesAlong
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsUnderFunctors

/-!
# Comparisons of words as maps of sheaves

Comparisons of modules may be read as maps of sheaves on spaces with points.  Then comparisons of
the values of words are comparisons of their sheaves.

## Main results

* `SatakeTheory.MainEquivalence.ComparisonMaps.exists_along`: comparisons of the values of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor InfinityCat DerivedGeometry
open MainEquivalence (LabelWord)
open MainEquivalence.LabelWord (atWord ActingWords ComparedWords ComparedValues)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ 𝒵₁ 𝒵₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒵₁] [Category* 𝒵₂]
  {P₁ : 𝒴₁ ⥤ PlainOperator.{u + 1}} {P₂ : 𝒴₂ ⥤ PlainOperator.{u + 1}}
  {Q₁ : 𝒵₁ ⥤ HeckeActionOperad.{u + 1}} {Q₂ : 𝒵₂ ⥤ HeckeActionOperad.{u + 1}}
  {S₁ S₂ : PointedSpaces X} {ℰ₁ ℳ₁ ℰ₂ ℳ₂ : ℕ → Type*} [∀ n, Category* (ℰ₁ n)]
  [∀ n, Category* (ℰ₂ n)] {Z₁ : ∀ n, ℰ₁ n ⥤ FinPtd.{u + 1}} {Z₂ : ∀ n, ℰ₂ n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ₁ n)] [∀ n, Category* (ℳ₂ n)] {I₁ : ∀ n, ℳ₁ n ⥤ sheafColours (S₁.space n)}
  {I₂ : ∀ n, ℳ₂ n ⥤ sheafColours (S₂.space n)}

namespace ComparisonMaps

variable {R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)} {f₁ : 𝒴₁ ⥤ 𝒵₁} {f₂ : 𝒴₂ ⥤ 𝒵₂}
  {T₁ : BundleRead S₁ Q₁ Z₁ I₁} {T₂ : BundleRead S₂ Q₂ Z₂ I₂} {F : ∀ n, S₁.space n ⟶ S₂.space n}
  (l : ComparisonMaps R₁ R₂ f₁ f₂ T₁ T₂ F)
  -- words that act
  {x : point k ⟶ schemeDeRham X} {𝒱 𝒞₁ 𝒞₂ 𝒳₁ 𝒳₂ : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] [Category* 𝒞₁] [Category* 𝒞₂] [Category* 𝒳₁] [Category* 𝒳₂]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U : 𝒱}
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {m : ℕ}
  {C₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {C₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {c₂ : 𝒴₂ ⥤ 𝒳₂} {z₁ : ColoursAlone C₁ P₁ c₁} {z₂ : ColoursAlone C₂ P₂ c₂} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours C₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours C₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} [V₁.Braided] {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
  [V₂.Braided] {𝒟 : ℕ → LabelWord x 𝒱 → Prop}
  {κ : ComparedWords (z₁.readings R₁) (z₂.readings R₂) K₁ K₂ V₁ V₂ J 𝒟 U m}
  {M₁ : 𝒞₁ ⥤ 𝒴₁} {W₁ : 𝒞₁ ⥤ 𝒞₁} {M₂ : 𝒞₂ ⥤ 𝒴₂} {W₂ : 𝒞₂ ⥤ 𝒞₂}
  {A₁ : ActingWords P₁ c₁ K₁ x V₁ U M₁ W₁} {A₂ : ActingWords P₂ c₂ K₂ x V₂ U M₂ W₂}
  {L : ℕ → 𝒞₂ ⥤ 𝒴₂} {B : A₂.ValuesWith J m L} {G : ℕ → 𝒞₂ ⥤ 𝒞₁}
  {ε : ∀ w T, Comparison R₁ R₂ moduleOutputs (M₁.obj ((G w).obj T)) ((L w).obj T)}
  {τ : ∀ w, G (w + m) ⋙ W₁ ⟶ W₂ ⋙ G w} (c : ComparedValues κ A₁ B ε τ)
  -- their values as sheaves
  {D₁ : T₁.WordModules x U W₁} {D₂ : T₂.WordModules x U W₂}
  (i₁ : D₁.ReadsValues f₁ (fun i => Functor.whiskerRight (BundleRead.atWordMap 𝒞₁ i) A₁.value)
    fun a => (A₁.step a).inv)
  (i₂ : D₂.ReadsValues f₂ (fun i => Functor.whiskerRight (BundleRead.atWordMap 𝒞₂ i) A₂.value)
    fun a => (A₂.step a).inv)
  {Y₁ Y₂ : Prestack k} (s₁ : S₁.Splitting Y₁) (s₂ : S₂.Splitting Y₂) {r : Y₁ ⟶ Y₂}
  (hF : ∀ n, F n ≫ s₂.base n = s₁.base n ≫ r) (hF' : ∀ n, F n ≫ S₂.tuple n = S₁.tuple n)
  {E : ℕ → LabelWord x 𝒱 → Prop} (hE : ∀ {d a}, E d a → 𝒟 (m * d) a)

/-- **Comparisons of the values of words are comparisons of their sheaves.** -/
theorem exists_along : ∃ w : BundleRead.WordModules.Along D₂ D₁ s₂ s₁ hF hF' (fun d => G (m * d))
      (fun d => τ (m * d)) E, ∀ {d a} (h : E d a) (A : 𝒞₂), w.app h A = l.hom (c.app (hE h) A)
        ⟨(i₁.iso a).app _, i₁.isHomLift_iso a _⟩ ⟨(i₂.iso a).app _, i₂.isHomLift_iso a _⟩ := by
  refine ⟨{
    app h A := l.hom (c.app (hE h) A) ⟨(i₁.iso _).app _, i₁.isHomLift_iso _ _⟩
      ⟨(i₂.iso _).app _, i₂.isHomLift_iso _ _⟩
    naturality h _ _ f := l.map_comp_hom _ _ _ _ (s₂.pull_relabel s₁ hF hF' id)
      (c.naturality (hE h) f) ((i₁.iso _).hom.naturality _).symm ((i₂.iso _).hom.naturality f).symm
    map_app h h' i A := l.comp_hom (s₂.pull_relabel s₁ hF hF' i.labelMap)
      (c.map_app (hE h) (hE h') i A) _ _ _ _ _ _ (i₁.iso_map i _) (i₂.iso_map i A)
    step_app {d a} h h' A := l.map_comp_hom _ _ _ _ (s₂.pull_relabel s₁ hF hF' id)
      (c.step_app (hE h) (hE h') A) ?_ (i₂.iso_step a A) }, fun _ _ => rfl⟩
  have h := (CommSq.mk (i₁.iso_step a ((G (m * (d + 1))).obj A)).symm).horiz_comp
    (CommSq.mk ((i₁.iso a).hom.naturality ((τ (m * d)).app A)))
  exact ((congrArg (_ ≫ ·) ((T₁.module _).map_comp _ _)).trans h.w.symm).trans
    (congrArg (· ≫ _) (f₁.map_comp _ _).symm)

end ComparisonMaps

end SatakeTheory.MainEquivalence
