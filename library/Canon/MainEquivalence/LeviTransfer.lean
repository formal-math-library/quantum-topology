import Canon.Lemmas.MainEquivalence.Reducible.DualPairs
import Mathlib.Combinatorics.Quiver.Prefunctor

/-!
# Transfers of the values of words

Let `e` and `e'` be functors on sheaves, with sheaves `G a` and `G' a` of words `a`, and functors
`W` and `Λ` that add a label to a word.  A *transfer* turns the maps from `e (G a)` to objects `T`
into maps from a restriction of `e' (G' a)` to that of `T`, for all maps of words, and respects a
further label.  In degree `d` it is bijective for the objects of a class `𝒪 d` and the words of a
class `E d`.

## Main definitions

* `SatakeTheory.MainEquivalence.endoPow`: the powers of an endofunctor.
* `SatakeTheory.MainEquivalence.LeviTransfer`: transfers.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

/-- The powers of an endofunctor. -/
def endoPow {𝒩 : Type*} [Category* 𝒩] (Λ : 𝒩 ⥤ 𝒩) : ℕ → (𝒩 ⥤ 𝒩)
  | 0 => 𝟭 𝒩
  | n + 1 => endoPow Λ n ⋙ Λ

instance {𝒩 : Type*} [Category* 𝒩] [Preadditive 𝒩] (Λ : 𝒩 ⥤ 𝒩) [Λ.Additive] :
    ∀ n, (endoPow Λ n).Additive
  | 0 => inferInstanceAs (𝟭 𝒩).Additive
  | n + 1 => have := instAdditiveEndoPow Λ n; inferInstanceAs (endoPow Λ n ⋙ Λ).Additive

/-- **Transfers** of the maps from `e (G a)` to objects of `𝒞` into maps from `e' (G' a)`. -/
structure LeviTransfer {𝔚 𝒞 𝒮 𝒩 𝒮' : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒮] [Category* 𝒩]
    [Category* 𝒮'] (e : 𝒮 ⥤ 𝒞) (G : 𝔚 ⥤q 𝒮) (e' : 𝒮' ⥤ 𝒩) (G' : 𝔚 ⥤q 𝒮') {v : 𝔚 → 𝔚}
    {W W' : 𝒞 ⥤ 𝒞} (adjW : W ⊣ W') (μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a)))
    {Λ : 𝒩 ⥤ 𝒩} (μ' : ∀ a, Λ.obj (e'.obj (G'.obj a)) ⟶ e'.obj (G'.obj (v a)))
    (𝒪 : ℕ → ObjectProperty 𝒞) {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)] (P : ∀ d, 𝒞 ⥤ ℰ d)
    (E : ℕ → 𝔚 → Prop) where
  /-- The restriction in degree `d`. -/
  functor (d : ℕ) : 𝒩 ⥤ ℰ d
  /-- A further label. -/
  step (d : ℕ) {Y : 𝒩} {T : 𝒞} : ((functor (d + 1)).obj (Λ.obj Y) ⟶ (P (d + 1)).obj T) →
    ((functor d).obj Y ⟶ (P d).obj (W'.obj T))
  step_comp (d : ℕ) {Y Y' : 𝒩} {T : 𝒞} (hT : 𝒪 (d + 1) T) (f : Y ⟶ Y')
    (r : (functor (d + 1)).obj (Λ.obj Y') ⟶ (P (d + 1)).obj T) :
    step d ((functor (d + 1)).map (Λ.map f) ≫ r) = (functor d).map f ≫ step d r
  /-- The transfer in degree `d`. -/
  value (d : ℕ) (a : 𝔚) {T : 𝒞} :
    (e.obj (G.obj a) ⟶ T) → ((functor d).obj (e'.obj (G'.obj a)) ⟶ (P d).obj T)
  isDualPair {d : ℕ} {a : 𝔚} (h : E d a) : IsDualPair (𝒪 d) (P d) (value d a)
  value_map {d : ℕ} {a b : 𝔚} (h : E d a) (h' : E d b) (i : a ⟶ b) {T : 𝒞} (hT : 𝒪 d T)
    (r : e.obj (G.obj b) ⟶ T) :
    value d a (e.map (G.map i) ≫ r) = (functor d).map (e'.map (G'.map i)) ≫ value d b r
  value_step {d : ℕ} {a : 𝔚} (h : E d a) (h' : E (d + 1) (v a)) {T : 𝒞} (hT : 𝒪 (d + 1) T)
    (r : e.obj (G.obj (v a)) ⟶ T) : value d a (adjW.homEquiv _ _ (μ a ≫ r)) =
      step d ((functor (d + 1)).map (μ' a) ≫ value (d + 1) (v a) r)

end SatakeTheory.MainEquivalence
