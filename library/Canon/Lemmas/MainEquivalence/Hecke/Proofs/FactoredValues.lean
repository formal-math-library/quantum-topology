import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels
import Canon.Lemmas.MainEquivalence.Kernels.OppositeFunctors

/-!
# Values of labels with factors from the point

Let labels have degrees, and let there be a factor from the point for each degree.  The values of
labels with these factors have products.

## Main definitions

* `MainEquivalence.reverseFactors`: factors for all degrees, multiplied in the other order.
* `MainEquivalence.LabelWord.factoredValues`: the values with their factors, as a monoidal functor.
* `MainEquivalence.LabelWord.factoredProduct`: the product of two values with factors.
* `MainEquivalence.LabelWord.toFactored`: maps of labels give maps of their values with factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence

section Factors

variable {C 𝒜 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒜] [MonoidalCategory 𝒜]

/-- A monoidal functor is monoidal for the products in the other order. -/
abbrev monoidalMop (J : C ⥤ 𝒜) [J.Monoidal] : (unmopFunctor C ⋙ J ⋙ mopFunctor 𝒜).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso J).mop
      μIso := fun a b => (Functor.Monoidal.μIso J b.unmop a.unmop).mop
      μIso_hom_natural_left := fun _ _ => Quiver.Hom.unmop_inj (μ_natural_right J _ _)
      μIso_hom_natural_right := fun _ _ => Quiver.Hom.unmop_inj (μ_natural_left J _ _)
      associativity := fun _ _ _ => Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.associativity_inv J _ _ _)
      left_unitality := fun _ => Quiver.Hom.unmop_inj (Functor.LaxMonoidal.right_unitality J _)
      right_unitality := fun _ => Quiver.Hom.unmop_inj (Functor.LaxMonoidal.left_unitality J _) }

/-- Degrees may be added in the other order. -/
abbrev monoidalDegrees : ((Discrete.opposite ℕ).functor ⋙ mopFunctor (Discrete ℕ)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => (Discrete.eqToIso (add_comm _ _)).mop
      μIso_hom_natural_left := fun _ _ => Quiver.Hom.unmop_inj (Subsingleton.elim _ _)
      μIso_hom_natural_right := fun _ _ => Quiver.Hom.unmop_inj (Subsingleton.elim _ _)
      associativity := fun _ _ _ => Quiver.Hom.unmop_inj (Subsingleton.elim _ _)
      left_unitality := fun _ => Quiver.Hom.unmop_inj (Subsingleton.elim _ _)
      right_unitality := fun _ => Quiver.Hom.unmop_inj (Subsingleton.elim _ _) }

omit [MonoidalCategory 𝒜] in
/-- Factors for all degrees, which are multiplied in the other order. -/
def reverseFactors (J : Discrete ℕ ⥤ 𝒜) : (Discrete ℕ)ᵒᵖ ⥤ 𝒜 := (Discrete.opposite ℕ).functor ⋙ J

instance [BraidedCategory 𝒜] (J : Discrete ℕ ⥤ 𝒜) [J.Monoidal] : (reverseFactors J).Monoidal :=
  letI := monoidalMop J
  letI := monoidalDegrees
  inferInstanceAs (((Discrete.opposite ℕ).functor ⋙ mopFunctor (Discrete ℕ)) ⋙
    (unmopFunctor (Discrete ℕ) ⋙ J ⋙ mopFunctor 𝒜) ⋙ unmopFunctor 𝒜).Monoidal

theorem μ_reverseFactors [BraidedCategory 𝒜] (J : Discrete ℕ ⥤ 𝒜) [J.Monoidal] (m w : ℕ) :
    μ (reverseFactors J) (op ⟨m⟩) (op ⟨w⟩) = (β_ (J.obj ⟨m⟩) (J.obj ⟨w⟩)).hom ≫ μ J ⟨w⟩ ⟨m⟩ ≫
      J.map (Discrete.eqToHom (add_comm w m)) :=
  Category.assoc _ _ _

section Tensor

variable {𝒱 : Type*} [Category* 𝒱] (A : 𝒱ᵒᵖ ⥤ 𝒜) (B : Discrete ℕ ⥤ 𝒜) {p p' q q' : 𝒱} {i : q ⟶ p}
  {g : q' ⟶ q} {w w₁ w' : Discrete ℕ} (e : w ⟶ w₁) (e₁ : w₁ ⟶ w') (e' : w ⟶ w')

/-- Composites of products of maps of values with maps of factors. -/
private theorem tensorHom_comp : A.map (g ≫ i).op ⊗ₘ B.map e' =
    (A.map i.op ⊗ₘ B.map e) ≫ (A.map g.op ⊗ₘ B.map e₁) := by
  obtain rfl : e ≫ e₁ = e' := Subsingleton.elim _ _
  rw [tensorHom_comp_tensorHom, ← A.map_comp, ← B.map_comp, op_comp]

private theorem whiskerRight_comp {f : p ⟶ p'} : (A.map f.op ▷ B.obj w) ≫ (A.map i.op ⊗ₘ B.map e) =
    A.map (i ≫ f).op ⊗ₘ B.map e := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, op_comp, A.map_comp]

end Tensor

end Factors

namespace LabelWord

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k}

section Values

variable (X : Over (Spec (CommRingCat.of k))) {𝒱 𝒬 : Type*} [Category* 𝒱] [Category* 𝒬]

/-- **The values of labels with degrees**, with factors from the point. -/
def factoredValues (E : 𝒬 ⥤ 𝒱) (d : 𝒬 ⥤ Discrete ℕ) (V : 𝒱ᵒᵖ ⥤ sheafColours B)
    (J : Discrete ℕ ⥤ sheafColours (point k)) :
    𝒬ᵒᵖ ⥤ sheafColours (spreadPrestack X B (Labels.{u} 0)) :=
  (E.op ⋙ V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).prod'
    (d.op ⋙ reverseFactors J ⋙ colourPullback (toPoint _)) ⋙ tensor _

variable {E : 𝒬 ⥤ 𝒱} (V : 𝒱ᵒᵖ ⥤ sheafColours B) (d : 𝒬 ⥤ Discrete ℕ)
  (J : Discrete ℕ ⥤ sheafColours (point k)) {w : ℕ} {p p' : 𝒱} {q q' : 𝒬}

/-- Maps of labels give maps of their values with factors. -/
def toFactored (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q) :
    withFactor (J.obj ⟨w⟩) (pointValue V p) ⟶ (factoredValues X E d V J).obj (op q) :=
  (colourPullback _).map (V.map i.op) ⊗ₘ (colourPullback _).map (J.map e)

variable {X V d J}

/-- Isomorphisms of labels give isomorphisms of their values with factors. -/
theorem isIso_toFactored (i : E.obj q ⟶ p) [IsIso i] (e : ⟨w⟩ ⟶ d.obj q) :
    IsIso (toFactored X V d J i e) := by
  have h₁ : IsIso ((colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).map (V.map i.op)) :=
    inferInstance
  have h₂ : IsIso ((colourPullback (toPoint (spreadPrestack X B (Labels.{u} 0)))).map (J.map e)) :=
    Functor.map_isIso _ _
  exact @tensor_isIso _ _ _ _ _ _ _ _ h₁ _ h₂

variable (g : q' ⟶ q) (i : E.obj q ⟶ p) (e : ⟨w⟩ ⟶ d.obj q) (e' : ⟨w⟩ ⟶ d.obj q')

theorem toFactored_comp : toFactored X V d J (E.map g ≫ i) e' =
    toFactored X V d J i e ≫ (factoredValues X E d V J).map g.op :=
  tensorHom_comp (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0)))
    (J ⋙ colourPullback (toPoint (spreadPrestack X B (Labels.{u} 0)))) (g := E.map g)
      (w₁ := d.obj q) (w' := d.obj q') e ((Discrete.opposite ℕ).functor.map (d.map g).op) e'

variable (f : p ⟶ p')

/-- These maps are natural. -/
theorem map_comp_toFactored : ((colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).map
      (V.map f.op) ▷ _ : withFactor (J.obj ⟨w⟩) (pointValue (X := X) V p') ⟶
        withFactor (J.obj ⟨w⟩) (pointValue V p)) ≫ toFactored X V d J i e =
    toFactored X V d J (i ≫ f) e :=
  whiskerRight_comp (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0)))
    (J ⋙ colourPullback (toPoint (spreadPrestack X B (Labels.{u} 0)))) e

end Values

variable {X : Over (Spec (CommRingCat.of k))} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]

/-- **The product of the values of two labels**, with factors from the point. -/
def factoredProduct {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') (U p : 𝒱) :
    withFactor E (pointValue (X := X) V U) ⊗ withFactor E' (pointValue V p) ⟶
      withFactor E'' (pointValue V (U ⊗ p)) :=
  tensorμ _ _ _ _ ≫ ((pointProduct V U p).hom ⊗ₘ
    μ (colourPullback (toPoint _)) E E' ≫ (colourPullback (toPoint _)).map ((β_ E E').hom ≫ m))

variable {𝒬 : Type*} [Category* 𝒬] [MonoidalCategory 𝒬] {E : 𝒬 ⥤ 𝒱} [E.Monoidal]
  {d : 𝒬 ⥤ Discrete ℕ} [d.Monoidal] {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]

instance : (factoredValues X E d V J).Monoidal :=
  letI := Functor.monoidalOp E
  letI := Functor.monoidalOp d
  inferInstanceAs ((E.op ⋙ V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).prod'
    (d.op ⋙ reverseFactors J ⋙ colourPullback (toPoint _)) ⋙ tensor _).Monoidal

end LabelWord

end MainEquivalence

end
