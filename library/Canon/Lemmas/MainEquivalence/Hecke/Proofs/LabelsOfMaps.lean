import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredMaps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelKernels

/-!
# Comparisons of labels from maps at their representatives

Let labels have representatives with degrees.  Natural maps between kernels of the values at these
representatives, with factors from the point, give comparisons of the colours of all labels.

## Main results

* `MainEquivalence.LabelWord.exists_comparedLabels_of_maps`
* `MainEquivalence.LabelWord.exists_multiplies`: comparisons whose products with these are of this
  form.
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
open SatakeTheory.Tori (entryValue)
open SatakeTheory.ModuleFibre (mapOperation)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {𝒱 : Type*} [Category* 𝒱]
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
    (secondLabels X B₂)} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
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


section Labels

variable {𝒬 : Type*} [Category* 𝒬] {E : 𝒬 ⥤ 𝒱} {d : 𝒬 ⥤ Discrete ℕ}
  {J : Discrete ℕ ⥤ sheafColours (point k)} {𝒢 : ℕ → 𝒱 → Prop}
  (hG : ∀ {w p}, 𝒢 w p → ∃ (q : 𝒬) (_ : E.obj q ≅ p), Nonempty (⟨w⟩ ⟶ d.obj q))
  (hf : ∀ {q q'} (f : E.obj q ⟶ E.obj q') (_ : d.obj q ⟶ d.obj q'), ∃ g, E.map g = f)
  (κ : E.op ⋙ (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁ ⟶
    factoredValues X E d V₂ J ⋙ 𝒦₂)

include hE H₁ H₂ hG hf in
/-- The comparison of one label. -/
private theorem exists_labelComparison {w : ℕ} {p : 𝒱} (h : 𝒢 w p) :
    ∃ c : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ p)
      (withFactor (J.obj ⟨w⟩) (pointValue V₂ p)), ∀ {q} (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q),
        kernelMap hΩ l₁ l₂ c ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
          𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.op) ≫
            κ.app (op q) := by
  obtain ⟨l, hl⟩ := exists_labelMap hG hf κ h
  obtain ⟨c, rfl⟩ := (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ _ _).2 l
  exact ⟨c, hl⟩

variable [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [V₁.Braided] [V₂.Braided] [MonoidalCategory 𝒬]
  [E.Monoidal] [d.Monoidal] [J.Monoidal] {U : 𝒱} {m : ℕ} (hU : 𝒢 m U) {q₀ : 𝒬} (i₀ : E.obj q₀ ≅ U)
  (e₀ : ⟨m⟩ ⟶ d.obj q₀)
  (h₀ : ∀ q, t.tensor (κ.app (op q₀)) (κ.app (op q)) ≫
      𝒦₂.map (μ (factoredValues X E d V₂ J) (op q₀) (op q)) =
    𝒦₁.map ((pointProduct V₁ (E.obj q₀) (E.obj q)).hom ≫
      (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map (δ E q₀ q).op) ≫
        κ.app (op (q₀ ⊗ q)))

include hE H₁ H₂ hP hP₁ hP₂ ht hG hf i₀ e₀ h₀ in
/-- **Comparisons of labels** from maps at their representatives. -/
theorem exists_comparedLabels_of_maps : ∃ c : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU,
    ∀ {w p} (h : 𝒢 w p) {q} (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q),
      kernelMap hΩ l₁ l₂ (c.label h) ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
        𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.op) ≫
          κ.app (op q) := by
  choose c hc using
    fun {w p} (h : 𝒢 w p) => exists_labelComparison hE H₁ H₂ hΩ l₁ l₂ hG hf κ h
  refine ⟨⟨fun h => c h, fun {w p p'} h h' f => ?_, fun {w p} h h' {T₁ a₁ b₁} ha₁ hb₁ {T₂ a₂ b₂}
    ha₂ hb₂ {s} hs hs' => ?_⟩, fun h => hc h⟩
  · obtain ⟨q, i, ⟨e⟩⟩ := hG h
    exact fun {_ _} => commutes_of_kernelMap hE H₁ H₂ hΩ l₁ l₂
      (commSq_labelMap κ i.hom e f (hc h i.hom e) (hc h' (i.hom ≫ f) e))
  · obtain ⟨q, i, ⟨e⟩⟩ := hG h
    let e' : (⟨w + m⟩ : Discrete ℕ) ⟶ d.obj (q₀ ⊗ q) :=
      Discrete.eqToHom (add_comm w m) ≫ (e₀ ⊗ₘ e) ≫ μ d q₀ q
    have h₁ := commSq_tensor_labelMap t i₀.hom i.hom e₀ e e'
        (hc hU i₀.hom e₀) (hc h i.hom e) (hc h' (δ E q₀ q ≫ (i₀.hom ⊗ₘ i.hom)) e') (h₀ q)
    exact fun {_ _} => commutes_join_of_kernelMap V₁ V₂ hE H₁ H₂ hP hP₁ hP₂ hΩ l₁ l₂ ht
      (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩) h₁ ha₁ hb₁ ha₂ hb₂ hs hs'

variable {hU} {c : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU}
  (hc : ∀ {w p} (h : 𝒢 w p) {q} (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q),
    kernelMap hΩ l₁ l₂ (c.label h) ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
      𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.op) ≫
        κ.app (op q))
  {n w : ℕ} {V p : 𝒱} {q q' : 𝒬} (i : E.obj q ≅ V) (e : ⟨n⟩ ⟶ d.obj q) (i' : E.obj q' ≅ p)
  (e' : ⟨w⟩ ⟶ d.obj q') (h : 𝒢 w p) (h' : 𝒢 (w + n) (V ⊗ p))
  {y : 𝒦₁.obj (pointValue V₁ (E.obj q)) ⟶ 𝒦₂.obj ((factoredValues X E d V₂ J).obj (op q))}
  (hy : t.tensor y (κ.app (op q')) ≫ 𝒦₂.map (μ (factoredValues X E d V₂ J) (op q) (op q')) =
    𝒦₁.map ((pointProduct V₁ (E.obj q) (E.obj q')).hom ≫
      (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map (δ E q q').op) ≫
        κ.app (op (q ⊗ q')))

include hE H₁ H₂ hP hP₁ hP₂ ht hc i' e' hy in
/-- **Comparisons of one label** whose products with those of another one are of this form. -/
theorem exists_multiplies : ∃ x : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ V)
      (withFactor (J.obj ⟨n⟩) (pointValue V₂ V)), c.Multiplies x h h' ∧
    kernelMap hΩ l₁ l₂ x ≫ 𝒦₂.map (toFactored X V₂ d J i.hom e) =
      𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.hom.op) ≫ y := by
  have := isIso_toFactored (X := X) (V := V₂) (J := J) i.hom e
  let f := 𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.hom.op) ≫ y
  obtain ⟨x, hx⟩ := (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ _ _).2
    (f ≫ inv (𝒦₂.map (toFactored X V₂ d J i.hom e)))
  have hx' : kernelMap hΩ l₁ l₂ x ≫ 𝒦₂.map (toFactored X V₂ d J i.hom e) = f :=
    (IsIso.eq_comp_inv _).1 hx
  let e'' : (⟨w + n⟩ : Discrete ℕ) ⟶ d.obj (q ⊗ q') :=
    Discrete.eqToHom (add_comm w n) ≫ (e ⊗ₘ e') ≫ μ d q q'
  have h₁ := commSq_tensor_labelMap t i.hom i'.hom e e' e'' hx' (hc h i'.hom e')
    (hc h' (δ E q q' ≫ (i.hom ⊗ₘ i'.hom)) e'') hy
  exact ⟨x, fun {_ _ _} ha₁ hb₁ {_ _ _} ha₂ hb₂ {_} hs hs' {_ _} =>
    commutes_join_of_kernelMap V₁ V₂ hE H₁ H₂ hP hP₁ hP₂ hΩ l₁ l₂ ht
      (Functor.Monoidal.μIso J ⟨w⟩ ⟨n⟩) h₁ ha₁ hb₁ ha₂ hb₂ hs hs', hx'⟩

end Labels

end MainEquivalence.LabelWord

end
