/-
The pairings and the value at a tree with some of its edges cut in two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeSubdivision
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.NegConvRotation

/-!
# Bundled strands across a cut tree edge

Two parallel strands of one sign are bundled into one strand coloured by the tensor product of
their colours.  The pairing of two bundles is the two pairings of the strands, nested.

## Main definitions

* `bundleLegs`: the bundle of two legs.

## Main results

* `bundleLegs_comp_pairing`: the pairing of two bundles.
* `TreeShape.value_subdivide_closed`: the value of a whole subdivided word.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

section Bundle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two legs of one sign as one leg. -/
def bundleLegs : ∀ (b : Bool) (A B : C),
    signed b A ⊗ signed b B ⟶ signed b (cond b (A ⊗ B) (B ⊗ A))
  | true, _, _ => 𝟙 _
  | false, A, B => (rightDualTensorIso B A).inv

variable [PivotalCategoryB C]

/-- **The pairing of two bundles** is the pairings of the strands, nested. -/
theorem bundleLegs_comp_signedPairing : ∀ (b : Bool) (A B : C)
    (h : cond (!b) (B ⊗ A) (A ⊗ B) = cond b (A ⊗ B) (B ⊗ A)),
    (bundleLegs (!b) B A ⊗ₘ bundleLegs b A B) ≫
        eqToHom (congrArg (fun W => signed (!b) W ⊗ signed b (cond b (A ⊗ B) (B ⊗ A))) h) ≫
          signedPairing b (cond b (A ⊗ B) (B ⊗ A)) =
      nestEval (signedPairing b B) (signedPairing b A) := by
  intro b A B h
  cases b with
  | true =>
    show ((rightDualTensorIso A B).inv ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ ε_ (A ⊗ B) ((A ⊗ B)ᘁ : C) = _
    rw [tensorHom_id, Category.id_comp]
    exact rightDualTensorIso_inv_comp_evaluation A B
  | false =>
    show (𝟙 _ ⊗ₘ (rightDualTensorIso B A).inv) ≫ 𝟙 _ ≫ pivotalEvaluation (B ⊗ A) = _
    rw [id_tensorHom, Category.id_comp]
    exact rightDualTensorIso_inv_comp_pivotalEvaluation B A

/-- The pairing of two bundles, with the signs and the colours given by equal names. -/
theorem bundleLegs_comp_pairing {b b' b₁ b₂ : Bool} (hb : b' = !b) (hb₁ : b₁ = b) (hb₂ : b₂ = b)
    {A B A' B' W U₁ U₂ : C} (hA : A' = B) (hB : B' = A)
    (hW : W = cond b (A ⊗ B) (B ⊗ A)) (hU₁ : U₁ = B) (hU₂ : U₂ = A)
    {P₂ P₁ Q₁ Q₂ L L' : C} (hP₂ : P₂ = signed b' A') (hP₁ : P₁ = signed b' B')
    (hQ₁ : Q₁ = signed b A) (hQ₂ : Q₂ = signed b B)
    (hL' : signed b' (cond b' (A' ⊗ B') (B' ⊗ A')) = L')
    (hL : signed b (cond b (A ⊗ B) (B ⊗ A)) = L)
    (e : L' ⊗ L = signed (!b) W ⊗ signed b W)
    (e₁ : P₂ ⊗ Q₂ = signed (!b₁) U₁ ⊗ signed b₁ U₁)
    (e₂ : P₁ ⊗ Q₁ = signed (!b₂) U₂ ⊗ signed b₂ U₂) :
    ((eqToHom (congrArg₂ (· ⊗ ·) hP₂ hP₁) ≫ bundleLegs b' A' B' ≫ eqToHom hL') ⊗ₘ
        (eqToHom (congrArg₂ (· ⊗ ·) hQ₁ hQ₂) ≫ bundleLegs b A B ≫ eqToHom hL)) ≫
        eqToHom e ≫ signedPairing b W =
      nestEval (eqToHom e₁ ≫ signedPairing b₁ U₁) (eqToHom e₂ ≫ signedPairing b₂ U₂) := by
  subst hb hb₁ hb₂ hA hB hW hU₁ hU₂ hP₂ hP₁ hQ₁ hQ₂ hL' hL
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact bundleLegs_comp_signedPairing _ _ _ (by cases b₂ <;> rfl)

/-- The pairing of two renamed legs. -/
theorem eqToHom_tensor_comp_signedPairing {b b' : Bool} (hb : b = b') {Z Z' : C} (hZ : Z = Z')
    {P Q P' Q' : C} (p : P = P') (q : Q = Q') (e' : P' ⊗ Q' = signed (!b) Z ⊗ signed b Z)
    (e : P ⊗ Q = signed (!b') Z' ⊗ signed b' Z') :
    (eqToHom p ⊗ₘ eqToHom q) ≫ eqToHom e' ≫ signedPairing b Z =
      eqToHom e ≫ signedPairing b' Z' := by
  subst hb hZ p q
  simp

end Bundle

namespace TreeShape

variable {ι' ι : Type t} {s' : ι' → ι'} {b : ι' → Bool} {s : ι → ι} {j : ι' → ι}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {z : ι → Center C} {A : ι → C} {B : ι' → C}
  {g : ∀ y, listObj A (darts b s j y) ⟶ B y} {v : ∀ i, A i ⟶ (z i).1}
  {e : ∀ i k, A i ⊗ A k ⟶ 𝟙_ C} {e' : ∀ y l, B y ⊗ B l ⟶ 𝟙_ C} {fl : ι' → ι'}
  (h₀ : ∀ y, b y = false → s (j y) = j (s' y))
  (h₁ : ∀ y, b y = true → s (s (j y)) = j (s' y))

include h₀ h₁ in
/-- **The value of a whole subdivided word**, as a morphism out of the word. -/
theorem value_subdivide_closed {z' : ι' → Center C} (hz : z' = z ∘ j)
    {v' : ∀ y, B y ⟶ (z' y).1}
    (he₀ : ∀ y (hy : b y = false) (hl : b (fl y) = false),
      (oneMap g y hy ⊗ₘ oneMap g (fl y) hl) ≫ e' y (fl y) = e (j y) (j (fl y)))
    (he₁ : ∀ y (hy : b y = true) (hl : b (fl y) = true),
      (twoMap g y hy ⊗ₘ twoMap g (fl y) hl) ≫ e' y (fl y) =
        nestEval (e (j y) (s (j (fl y)))) (e (s (j y)) (j (fl y))))
    (T : TreeShape) (i : ι') (hm : Marked (s' := s') (b := b) T i) (hp : T.Paired s' fl i)
    (hv : ∀ y ∈ T.leaves s' i, ∀ hy : b y = false,
      oneMap g y hy ≫ v' y ≫ (eqToHom (congrFun hz y)).f = v (j y))
    {L' : List ι'} {L : List ι} {p : ι} (hL' : L' = List.iterate s' i (T.len 0))
    (hL : L = L'.flatMap (darts b s j)) (hp' : p = j i)
    (hw : L = List.iterate s p ((T.subdivide s' b i).len 0)) :
    (castIso A hL).hom ≫ Autonomous.blockMap (darts b s j) g L' ≫
        eqToHom (congrArg (listObj B) hL') ≫ T.value s' z' v' e' 0 i (G := 𝟙_ C) (𝟙 _) ≫
          (ρ_ _).hom =
      eqToHom (congrArg (listObj A) hw) ≫
        (T.subdivide s' b i).value s z v e 0 p (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom ≫
          (eqToIso (congrArg ((T.subdivide s' b i).block s z) hp') ≪≫
            subdivideBlockIso h₀ h₁ T i hm ≪≫
              eqToIso (congrArg (fun w => T.block s' w i) hz.symm)).hom.f := by
  subst hz hp' hL' hw
  simp only [eqToHom_refl, Category.id_comp, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  simp only [eqToHom_refl, Center.id_f, Category.comp_id] at hv
  have key := value_subdivide h₀ h₁ g (v' := v') he₀ he₁ T 0 0 i hm hp hv hL rfl
    (G := 𝟙_ C) (𝟙 _)
  refine ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ (ρ_ _).hom) ((Category.assoc _ _ _).trans key)).trans ?_
  simp only [Category.assoc]
  exact congrArg₂ (· ≫ ·) (congrArg (TreeShape.value s z v e _ 0 (j i))
    ((Category.id_comp _).trans (Category.id_comp _))) (rightUnitor_naturality _)

end TreeShape

end ShortProofs.TuraevViroExtended
