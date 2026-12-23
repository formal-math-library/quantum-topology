/-
The ends of a coupon under a change of the field.
-/
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.Restriction

/-!
# The ends of a coupon and the antisymmetriser under a change of the field

The words of `n` upward points built over two fields are identified by a tangle, and the value
of the antisymmetriser in a category linear over both fields does not depend on the field.

## Main definitions and results

* `SkeinStructure.GraphBasis.wordPowIso`: the identification of the words.
* `SkeinStructure.GraphBasis.lift_map_antisymmetriser`: the independence.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal
open TangleB (FT)

universe w w' v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable (K₁ : Type w) [Field K₁] (K₂ : Type w') [Field K₂]

/-- The row of `n` upward points over one field and over another. -/
def wordPowIso : (n : ℕ) →
    ((BraidRep.tensorPow (wordObj K₁ [false]) n).obj ≅
      (BraidRep.tensorPow (wordObj K₂ [false]) n).obj)
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (FT.of [false]) (wordPowIso n)

variable {K₁ K₂} (φ : K₁ →+* K₂) {D : Type u} [Category.{v} D] [Preadditive D] [Linear K₁ D]
  [Linear K₂ D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  [MonoidalLinear K₁ D] [MonoidalLinear K₂ D] (F : FT ⥤ D) [F.Braided]

omit [Preadditive D] [Linear K₁ D] [Linear K₂ D] [MonoidalPreadditive D]
  [MonoidalLinear K₁ D] [MonoidalLinear K₂ D] in
/-- A comparison of the values of two words extends to one more point on their left. -/
theorem whiskerLeft_comp_map (u : FT) {A B : FT} (w : A ⟶ B) {P : D}
    {T₁ : P ⟶ F.obj A} {T₂ : P ⟶ F.obj B} (h : T₁ ≫ F.map w = T₂) :
    (F.obj u ◁ T₁ ≫ μ F u A) ≫ F.map (u ◁ w) = F.obj u ◁ T₂ ≫ μ F u B := by
  rw [Category.assoc, ← μ_natural_right, ← h, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The comparison of the powers of the upward point is compatible with the identification of
the words. -/
theorem tensorPowIso_hom_comp_map_wordPowIso : ∀ n : ℕ,
    (BraidRep.tensorPowIso (FreeLinear.lift K₁ F) (wordObj K₁ [false]) n).hom ≫
        F.map (wordPowIso K₁ K₂ n).hom =
      (BraidRep.tensorPowIso (FreeLinear.lift K₂ F) (wordObj K₂ [false]) n).hom
  | 0 => (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  | _ + 1 =>
    whiskerLeft_comp_map F (FT.of [false]) _ (tensorPowIso_hom_comp_map_wordPowIso _)

omit [Preadditive D] [Linear K₁ D] [Linear K₂ D] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear K₁ D] [MonoidalLinear K₂ D] in
/-- A transition between two comparisons carries one of them to the other. -/
theorem map_comp_powImageIso {A₁ A₂ T T' : D} (P : A₁ ≅ A₂) (T₁ : T ≅ A₁) (T₂ : T ≅ A₂)
    (h : T₁.hom ≫ P.hom = T₂.hom) (c : T ≅ T') :
    P.hom ≫ (T₂.symm ≪≫ c).hom = (T₁.symm ≪≫ c).hom := by
  rw [← cancel_epi T₁.hom, reassoc_of% h]
  simp

omit [Preadditive D] [Linear K₁ D] [Linear K₂ D] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear K₁ D] [MonoidalLinear K₂ D] in
/-- Endomorphisms with one transport to a common object are conjugate. -/
theorem eq_conj_of_comp_eq {A₁ A₂ T : D} (P : A₁ ≅ A₂) (E₁ : A₁ ≅ T) (E₂ : A₂ ≅ T)
    (hE : P.hom ≫ E₂.hom = E₁.hom) {M₁ : A₁ ⟶ A₁} {M₂ : A₂ ⟶ A₂} {M : T ⟶ T}
    (h₁ : M₁ ≫ E₁.hom = E₁.hom ≫ M) (h₂ : M₂ ≫ E₂.hom = E₂.hom ≫ M) :
    M₁ = P.hom ≫ M₂ ≫ P.inv := by
  rw [← cancel_mono E₁.hom, h₁, ← hE]
  simp [h₂]

variable (hφ : ∀ (X Y : D) (r : K₁) (f : X ⟶ Y), r • f = φ r • f)

include hφ in
/-- **The value of the antisymmetriser does not depend on the field.** -/
theorem lift_map_antisymmetriser (x s : K₁ˣ) (n : ℕ) :
    (FreeLinear.lift K₁ F).map (antisymmetriser x s (wordObj K₁ [false]) n) =
      F.map (wordPowIso K₁ K₂ n).hom ≫
        (FreeLinear.lift K₂ F).map (antisymmetriser (Units.map (φ : K₁ →* K₂) x)
          (Units.map (φ : K₁ →* K₂) s) (wordObj K₂ [false]) n) ≫
        F.map (wordPowIso K₁ K₂ n).inv := by
  let e : F.obj (FT.of [false]) ≅ F.obj (FT.of [false]) := Iso.refl _
  let E₁ := powImageIso (FreeLinear.lift K₁ F) (W := wordObj K₁ [false]) e n
  let E₂ := powImageIso (FreeLinear.lift K₂ F) (W := wordObj K₂ [false]) e n
  have hE : F.map (wordPowIso K₁ K₂ n).hom ≫ E₂.hom = E₁.hom :=
    map_comp_powImageIso (F.mapIso (wordPowIso K₁ K₂ n)) _ _
      (tensorPowIso_hom_comp_map_wordPowIso F n) _
  have h1 := map_antisymmetriser (FreeLinear.lift K₁ F) (W := wordObj K₁ [false]) e x s n
  have h2 := map_antisymmetriser (FreeLinear.lift K₂ F) (W := wordObj K₂ [false]) e
    (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) n
  rw [antisymmetriser_map φ hφ] at h1
  exact eq_conj_of_comp_eq (F.mapIso (wordPowIso K₁ K₂ n)) E₁ E₂ hE h1 h2

end SkeinStructure.GraphBasis

end
