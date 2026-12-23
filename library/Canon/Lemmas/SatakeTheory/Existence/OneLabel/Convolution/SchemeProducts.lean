import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of values on schemes that compose

Let schemes `Y a b` for pairs of levels compose, and let some objects of a monoidal category have
values in the monoidal categories of their de Rham prestacks.  Maps `s i ⊗ s j ⟶ s l` may have
products of the values over the composites.

## Main definitions

* `SatakeTheory.SchemeProducts`: such products, associative up to constants.
-/

noncomputable section

universe u v₂ u₂

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
open DerivedGeometry.Prestack (schemeDeRham)

namespace SatakeTheory

/-- The image of a composite under a functor. -/
theorem map_comp_map {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (D : 𝒜 ⥤ ℬ) {X Y Z : 𝒜} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) : D.map f ≫ D.map g = D.map h :=
  (D.map_comp f g).symm.trans (congrArg D.map e)

variable {k : Type u} [Field k] {𝒞 : Prestack k → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
  {pull : ∀ {X Y : Prestack k}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {Y : ℕ → ℕ → Over (Spec (.of k))}
  (comp : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → (Y b c ⨯ Y a b ⟶ Y a c))
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  (s : I → 𝒮) {n : I → ℕ} {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 ((schemeDeRham k).obj (Y a b))}
  (z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h))

/-- **Products of values on schemes that compose.** -/
structure SchemeProducts where
  /-- The product that belongs to a map. -/
  toHom (i j l : I) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hi : b + n i ≤ c) (hj : a + n j ≤ b)
    (hl : a + n l ≤ c) : (s i ⊗ s j ⟶ s l) →+
      ((pull ((schemeDeRham k).map (prod.fst : Y b c ⨯ Y a b ⟶ _))).obj (K i hi) ⊗
        (pull ((schemeDeRham k).map (prod.snd : Y b c ⨯ Y a b ⟶ _))).obj (K j hj) ⟶
          (pull ((schemeDeRham k).map (comp hab hbc))).obj (K l hl))
  toHom_smul {i j l : I} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hi : b + n i ≤ c)
    (hj : a + n j ≤ b) (hl : a + n l ≤ c) (r : k) (p : s i ⊗ s j ⟶ s l) :
    toHom i j l hab hbc hi hj hl (r • p) =
      toHom i j l hab hbc hi hj hl p ≫ (pull _).map (z l hl r)
  injective (i j l : I) : ∃ N, ∀ {a b c : ℕ} (hab : a + N ≤ b) (hbc : b + N ≤ c) (hi : b + n i ≤ c)
    (hj : a + n j ≤ b) (hl : a + n l ≤ c), Function.Injective
      (toHom i j l (by omega : a ≤ b) (by omega : b ≤ c) hi hj hl)
  /-- The constants. -/
  unit : ℕ → ℕ → ℕ → ℕ → kˣ
  assoc {i j g l : I} {J J' : Type} [Fintype J] [Fintype J'] (m : J → I)
    (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s l) (m' : J' → I)
    (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s l)
    (_ : ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x) :
    ∃ N, ∀ {a b c e : ℕ} (hab : a + N ≤ b) (hbc : b + N ≤ c) (hce : c + N ≤ e) (hi : c + n i ≤ e)
      (hj : b + n j ≤ c) (hg : a + n g ≤ b) (hl : a + n l ≤ e) (hm : ∀ x, b + n (m x) ≤ e)
      (hm' : ∀ x, a + n (m' x) ≤ c) {q₁₂ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y b e}
      {q₂₃ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y a c} {q₁₃ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y a e}
      {d₀ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y b c ⨯ Y a b} {d₁ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y b e ⨯ Y a b}
      {d₂ : (Y c e ⨯ Y b c) ⨯ Y a b ⟶ Y c e ⨯ Y a c}
      (s₃ : prod.fst ≫ comp (by omega) (by omega) = q₁₂) (t₁ : d₁ ≫ prod.fst = q₁₂)
      (t₂ : d₁ ≫ prod.snd = prod.snd) (t₃ : d₁ ≫ comp (by omega) (by omega) = q₁₃)
      (u₁ : d₀ ≫ prod.fst = prod.fst ≫ prod.snd) (u₂ : d₀ ≫ prod.snd = prod.snd)
      (u₃ : d₀ ≫ comp (by omega) (by omega) = q₂₃) (v₁ : d₂ ≫ prod.fst = prod.fst ≫ prod.fst)
      (v₂ : d₂ ≫ prod.snd = q₂₃) (v₃ : d₂ ≫ comp (by omega) (by omega) = q₁₃),
      ∑ x, κ.pullMul (map_comp_map _ rfl) (map_comp_map _ rfl) (map_comp_map _ s₃)
            (toHom i j (m x) _ _ hi hj (hm x) (p x)) ▷ _ ≫
          κ.pullMul (map_comp_map _ t₁) (map_comp_map _ t₂) (map_comp_map _ t₃)
            (toHom (m x) g l _ _ (hm x) hg hl ((unit a b c e : k) • q x)) =
        ∑ x, (α_ _ _ _).hom ≫
          _ ◁ κ.pullMul (map_comp_map _ u₁) (map_comp_map _ u₂) (map_comp_map _ u₃)
            (toHom j g (m' x) _ _ hj hg (hm' x) (p' x)) ≫
          κ.pullMul (map_comp_map _ v₁) (map_comp_map _ v₂) (map_comp_map _ v₃)
            (toHom i (m' x) l _ _ hi (hm' x) hl (q' x))

end SatakeTheory

end
