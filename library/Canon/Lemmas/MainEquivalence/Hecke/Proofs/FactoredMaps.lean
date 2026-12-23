import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredProducts
import Canon.Lemmas.MainEquivalence.Kernels.RepresentedMaps

/-!
# Maps between values of labels with factors

Let labels have representatives with degrees.  Then natural maps between values at the
representatives, with factors from the point, are maps between values at all labels.

## Main result

* `MainEquivalence.LabelWord.exists_labelMap`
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
  {B₁ B₂ : Prestack k}
  {𝒱 𝒬 : Type*} [Category* 𝒱] [Category* 𝒬] {E : 𝒬 ⥤ 𝒱} {d : 𝒬 ⥤ Discrete ℕ}
  {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
  {J : Discrete ℕ ⥤ sheafColours (point k)} {𝒟 : Type*} [Category* 𝒟]
  {𝒦₁ : sheafColours (spreadPrestack X B₁ (Labels.{u} 0)) ⥤ 𝒟}
  {𝒦₂ : sheafColours (spreadPrestack X B₂ (Labels.{u} 0)) ⥤ 𝒟}

section

variable {w : ℕ} {p p' : 𝒱} {q q' : 𝒬} (g : q' ⟶ q) (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q)
  (e' : ⟨w⟩ ⟶ d.obj q')

private theorem map_toFactored_comp : 𝒦₂.map (toFactored X V₂ d J (E.map g ≫ i) e') =
    𝒦₂.map (toFactored X V₂ d J i e) ≫ (factoredValues X E d V₂ J ⋙ 𝒦₂).map g.op :=
  (congrArg 𝒦₂.map (toFactored_comp g i e e')).trans (𝒦₂.map_comp _ _)

end

variable {𝒢 : ℕ → 𝒱 → Prop}
  (hG : ∀ {w p}, 𝒢 w p → ∃ (q : 𝒬) (_ : E.obj q ≅ p), Nonempty (⟨w⟩ ⟶ d.obj q))
  (hf : ∀ {q q'} (f : E.obj q ⟶ E.obj q') (_ : d.obj q ⟶ d.obj q'), ∃ g, E.map g = f)
  (κ : E.op ⋙ (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁ ⟶
    factoredValues X E d V₂ J ⋙ 𝒦₂)

include hG hf in
/-- **Maps between values of labels** from maps at their representatives. -/
theorem exists_labelMap {w : ℕ} {p : 𝒱} (h : 𝒢 w p) :
    ∃ l : 𝒦₁.obj (pointValue V₁ p) ⟶ 𝒦₂.obj (withFactor (J.obj ⟨w⟩) (pointValue V₂ p)),
      ∀ {q} (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q),
        l ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
          ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map i.op ≫
            κ.app (op q) := by
  obtain ⟨q, i, ⟨e⟩⟩ := hG h
  have : IsIso (toFactored X V₂ d J i.hom e) := isIso_toFactored _ _
  exact exists_map_of_representatives κ (S := fun q => ⟨w⟩ ⟶ d.obj q)
    (τ := fun i e => 𝒦₂.map (toFactored X V₂ d J i e)) map_toFactored_comp i e inferInstance
      fun e' f => hf f (inv e' ≫ e)

section

variable {w : ℕ} {p p' : 𝒱} {q : 𝒬} (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q) (f : p ⟶ p')
  {l : 𝒦₁.obj (pointValue V₁ p) ⟶ 𝒦₂.obj (withFactor (J.obj ⟨w⟩) (pointValue V₂ p))}
  {l' : 𝒦₁.obj (pointValue V₁ p') ⟶ 𝒦₂.obj (withFactor (J.obj ⟨w⟩) (pointValue V₂ p'))}
  (h : l ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
    ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map i.op ≫ κ.app (op q))
  (h' : l' ≫ 𝒦₂.map (toFactored X V₂ d J (i ≫ f) e) =
    ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map (i ≫ f).op ≫
      κ.app (op q))

include h h' in
/-- These maps are natural. -/
theorem commSq_labelMap [IsIso i] :
    CommSq l' (((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map f.op)
      (𝒦₂.map ((colourPullback (entryValue X B₂ (⟨0⟩ : Labels.{u} 0))).map (V₂.map f.op) ▷ _ :
        withFactor (J.obj ⟨w⟩) (pointValue (X := X) V₂ p') ⟶
          withFactor (J.obj ⟨w⟩) (pointValue V₂ p))) l := by
  have : IsIso (toFactored X V₂ d J i e) := isIso_toFactored _ _
  have h₁ := congrArg 𝒦₂.map (map_comp_toFactored (V := V₂) (J := J) (X := X) i e f)
  exact commSq_of_representative
    (A := (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁)
    ((𝒦₂.map_comp _ _).symm.trans h₁) h h'

end

section Products

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒬] [V₁.Monoidal] [V₂.Monoidal] [E.Monoidal]
  [d.Monoidal] [J.Monoidal] {v : ValueTensor 𝒦₁} (t : v.CrossTensor 𝒦₂) {m w : ℕ} {U p : 𝒱}
  {q q' : 𝒬} (i : E.obj q ⟶ U) (i' : E.obj q' ⟶ p) (e : ⟨m⟩ ⟶ d.obj q) (e' : ⟨w⟩ ⟶ d.obj q')
  (e'' : ⟨w + m⟩ ⟶ d.obj (q ⊗ q'))
  {l : 𝒦₁.obj (pointValue V₁ U) ⟶ 𝒦₂.obj (withFactor (J.obj ⟨m⟩) (pointValue V₂ U))}
  {l' : 𝒦₁.obj (pointValue V₁ p) ⟶ 𝒦₂.obj (withFactor (J.obj ⟨w⟩) (pointValue V₂ p))}
  {l'' : 𝒦₁.obj (pointValue V₁ (U ⊗ p)) ⟶
    𝒦₂.obj (withFactor (J.obj ⟨w + m⟩) (pointValue V₂ (U ⊗ p)))}
  {y : 𝒦₁.obj (pointValue V₁ (E.obj q)) ⟶ 𝒦₂.obj ((factoredValues X E d V₂ J).obj (op q))}
  {y' : 𝒦₁.obj (pointValue V₁ (E.obj q')) ⟶ 𝒦₂.obj ((factoredValues X E d V₂ J).obj (op q'))}
  {y'' : 𝒦₁.obj (pointValue V₁ (E.obj (q ⊗ q'))) ⟶
    𝒦₂.obj ((factoredValues X E d V₂ J).obj (op (q ⊗ q')))}
  (h : l ≫ 𝒦₂.map (toFactored X V₂ d J i e) =
    𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i.op) ≫ y)
  (h' : l' ≫ 𝒦₂.map (toFactored X V₂ d J i' e') =
    𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map i'.op) ≫ y')
  (h'' : l'' ≫ 𝒦₂.map (toFactored X V₂ d J (δ E q q' ≫ (i ⊗ₘ i')) e'') =
    𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map
      (δ E q q' ≫ (i ⊗ₘ i')).op) ≫ y'')
  (hy : t.tensor y y' ≫ 𝒦₂.map (μ (factoredValues X E d V₂ J) (op q) (op q')) =
    𝒦₁.map ((pointProduct V₁ (E.obj q) (E.obj q')).hom ≫
      (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map (δ E q q').op) ≫ y'')

include h h' h'' hy in
/-- **Products of these maps**, from those at their representatives. -/
theorem commSq_tensor_labelMap [IsIso i] [IsIso i'] :
    CommSq (t.tensor l l') (𝒦₁.map (pointProduct V₁ U p).hom)
      (𝒦₂.map (factoredProduct V₂ (μ J ⟨w⟩ ⟨m⟩) U p)) l'' := by
  have : IsIso (toFactored X V₂ d J (δ E q q' ≫ (i ⊗ₘ i')) e'') := isIso_toFactored _ _
  exact t.commSq_of_representatives
    (F := V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))
    (G := factoredValues X E d V₂ J) (commSq_toFactored (X := X) V₂ i i' e e' e'') h h' h'' hy

end Products

end MainEquivalence.LabelWord

end
