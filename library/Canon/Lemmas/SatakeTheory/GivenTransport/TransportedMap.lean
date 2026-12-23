import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransport

/-!
# Maps of the spaces of parts that agree after transport

## Main definitions

* `SatakeTheory.IsTransportedMap`: a map from the space of a part is transport to another part
  followed by a map from the space of the latter, up to homotopy over the base.
* `SatakeTheory.inputPart`: an input of an operator, as a part.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsSpectral

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B W X : SSet.{w}} {ω : W ⟶ nerve (Operation π)} (β : W ⟶ B) {x y : SubOperation π σ}

/-- Up to homotopy over the base, the map `g` from the space of `x` is transport along `f` followed
by the map `j` from the space of `y`. -/
def IsTransportedMap (f : x ⟶ y) (a : X ⟶ B) (g : partSpace ω x ⟶ X) (j : partSpace ω y ⟶ X) :
    Prop :=
  ∃ (t : PartTransport ω β f) (h : partSpace ω x ⊗ Δ[1] ⟶ X),
    h ≫ a = fst _ _ ≫ partSpace.base ω β x ∧ ι₀ ≫ h = g ∧ ι₁ ≫ h = t.target ≫ j

variable {β}

/-- A map over the base keeps this. -/
theorem IsTransportedMap.comp {f : x ⟶ y} {a : X ⟶ B} {g : partSpace ω x ⟶ X}
    {j : partSpace ω y ⟶ X} (h : IsTransportedMap β f a g j) {X' : SSet.{w}} {a' : X' ⟶ B}
    (r : X ⟶ X') (hr : r ≫ a' = a) : IsTransportedMap β f a' (g ≫ r) (j ≫ r) := by
  obtain ⟨t, h, hb, h₀, h₁⟩ := h
  exact ⟨t, h ≫ r, by rw [Category.assoc, hr, hb], by rw [reassoc_of% h₀], by rw [reassoc_of% h₁]⟩

/-- An input of an operator, as a part. -/
abbrev inputPart {σ : ComposableArrows O 1} (r : Fin (π.obj (σ.obj 0)).card) : SubOperation π σ :=
  ⟨0, 0, 0, le_rfl, le_rfl, r⟩

end SatakeTheory
