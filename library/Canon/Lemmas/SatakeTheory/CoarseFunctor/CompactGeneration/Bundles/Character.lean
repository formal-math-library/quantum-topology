import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Shift

/-!
# The characters of a line on derivations of families

A generator of a line at a family `a` of torsors compares two maps `F`, `G` out of `a` by a unit:
the images of the generator differ by it. Moving a map by a derivation `x` along it changes the
image by `1 + ε χ x`. The character `χ` is linear and natural, on the Atiyah algebra of `a` it is a
closed form, and a multiple `v` of the generator changes it by the logarithmic derivative of `v`.

## Main definitions

* `SatakeTheory.CoarseFunctor.UnitCocycle`: the units comparing the maps out of a family.
* `SatakeTheory.CoarseFunctor.UnitCocycle.character`: the character.

## Main results

* `SatakeTheory.CoarseFunctor.UnitCocycle.ratio_eq`: the unit of a map moved by a derivation.
* `SatakeTheory.CoarseFunctor.UnitCocycle.character_postcomp`,
  `SatakeTheory.CoarseFunctor.UnitCocycle.character_push`: the character is natural.
* `SatakeTheory.CoarseFunctor.UnitCocycle.character_lie`: it is closed.
* `SatakeTheory.CoarseFunctor.UnitCocycle.character_eq_add`: multiples of the generator.
-/

noncomputable section

open CategoryTheory
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {a b c d : ChartFamily H C}

/-- Units comparing the images of a generator of a line under the maps out of a family. -/
@[ext]
structure UnitCocycle (a : ChartFamily H C) where
  /-- The unit for two maps. -/
  ratio {d : ChartFamily H C} (F G : a ⟶ d) : d.base
  ratio_self {d : ChartFamily H C} (F : a ⟶ d) : ratio F F = 1
  ratio_mul {d : ChartFamily H C} (F G F' : a ⟶ d) : ratio F G * ratio G F' = ratio F F'
  map_ratio {d d' : ChartFamily H C} (t : d ⟶ d') (F G : a ⟶ d) :
    t.base.hom (ratio F G) = ratio (F ≫ t) (G ≫ t)

namespace UnitCocycle

variable (ρ : UnitCocycle a)

open FamilyDerivation in
/-- The unit of a map moved by a derivation is linear in the derivation. -/
theorem exists_character (φ : a ⟶ c) :
    ∃ χ : FamilyDerivation φ.map →ₗ[c.base] c.base, ∀ {d : ChartFamily H C} (j : c ⟶ d)
      {ε : d.base} (_ : ε * ε = 0) (x : FamilyDerivation φ.map) (F : a ⟶ d),
      IsShift (ε • x.postcomp j.map) F.map →
        ρ.ratio F (φ ≫ j) = 1 + ε * j.base.hom (χ x) := by
  obtain ⟨e, s, ε, η, h₁, h₂, h₃, hbij, hlift⟩ := exists_pairFamily c
  have hF : ∀ x y : FamilyDerivation φ.map, ∃ F : a ⟶ e,
      IsShift (ε • x.postcomp s.map + η • y.postcomp s.map) F.map := fun x y => by
    have hI : Ideal.span {ε, η} * Ideal.span {ε, η} = ⊥ := by
      rw [Ideal.span_pair_mul_span_pair, h₁, h₂, h₃, mul_comm η ε, h₂]
      simp
    obtain ⟨g, F, hF⟩ := exists_isShift hI
      (x := ε • x.postcomp s.map + η • y.postcomp s.map)
      (add_mem (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
        (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top))
    exact ⟨⟨CommAlgCat.ofHom g, F⟩, hF⟩
  choose F hF using hF
  choose u hu using fun x y => hbij.surjective (ρ.ratio (F x y) (φ ≫ s))
  -- the universal moved map gives every moved map
  have push : ∀ {d : ChartFamily H C} (j : c ⟶ d) {ε' η' : d.base} (_ : ε' * ε' = 0)
      (_ : ε' * η' = 0) (_ : η' * η' = 0) (x y : FamilyDerivation φ.map) (G : a ⟶ d),
      IsShift (ε' • x.postcomp j.map + η' • y.postcomp j.map) G.map →
        ρ.ratio G (φ ≫ j) = j.base.hom (u x y).1 + j.base.hom (u x y).2.1 * ε' +
          j.base.hom (u x y).2.2 * η' := by
    intro d j ε' η' h₁ h₂ h₃ x y G hG
    obtain ⟨t, rfl, rfl, rfl⟩ := hlift j h₁ h₂ h₃
    have hG' : F x y ≫ t = G := by
      refine IsShift.eq (φ := φ ≫ s ≫ t) ?_ hG
      have := (hF x y).postcomp t.map
      rw [postcomp_add, postcomp_smul, postcomp_smul] at this
      exact this
    have := ρ.map_ratio t (F x y) (φ ≫ s)
    rw [← hu, hG', Category.assoc] at this
    rw [← this]
    simp only [map_add, map_mul]
    rfl
  have hF' : ∀ x, IsShift (ε • x.postcomp s.map) (F x 0).map := fun x => by
    have := hF x 0
    rwa [postcomp_zero, smul_zero, add_zero] at this
  have hone : ∀ x y, (u x y).1 = 1 := fun x y => by
    have := push s (mul_zero 0) (mul_zero 0) (mul_zero 0) x y (φ ≫ s) (by
      rw [zero_smul, zero_smul, add_zero]
      exact ⟨fun _ => (add_zero _).symm, fun _ => (add_zero _).symm, fun _ => (add_zero _).symm,
        fun _ => (add_zero _).symm⟩)
    exact congrArg Prod.fst (hbij.injective (a₁ := ((u x y).1, 0, 0)) (a₂ := (1, 0, 0))
      (by simpa [ρ.ratio_self] using this.symm))
  have hadd : ∀ x y, (u (x + y) 0).2.1 = (u x 0).2.1 + (u y 0).2.1 := fun x y => by
    have e₁ := push s h₁ (mul_zero ε) (mul_zero 0) x y (F x 0) (by
      rw [zero_smul, add_zero]
      exact hF' x)
    have e₂ := push s (mul_zero 0) (zero_mul ε) h₁ x y (F y 0) (by
      rw [zero_smul, zero_add]
      exact hF' y)
    have e₃ := push s h₁ h₁ h₁ x y (F (x + y) 0) (by
      rw [← smul_add, ← postcomp_add]
      exact hF' (x + y))
    rw [← hu] at e₁ e₂ e₃
    rw [hbij.injective (a₂ := ((u x y).1, (u x y).2.1, 0)) (e₁.trans (by simp)),
      hbij.injective (a₂ := ((u x y).1, (u x y).2.2, 0)) (e₂.trans (by simp)),
      hbij.injective (a₂ := ((u x y).1, (u x y).2.1 + (u x y).2.2, 0))
        (e₃.trans (by simp [add_mul, add_assoc]))]
  have hsmul : ∀ (r : c.base) x, (u (r • x) 0).2.1 = r * (u x 0).2.1 := fun r x => by
    have e₁ := push s (ε' := s.base.hom r * ε) (η' := 0)
      (by linear_combination s.base.hom r ^ 2 * h₁) (mul_zero _) (mul_zero _) x 0 (F (r • x) 0) (by
      rw [zero_smul, add_zero, mul_comm, mul_smul, ← postcomp_smul]
      exact hF' (r • x))
    rw [← hu] at e₁
    rw [hbij.injective (a₂ := ((u x 0).1, r * (u x 0).2.1, 0))
      (e₁.trans (by simp only [map_mul, map_zero]; ring))]
  refine ⟨⟨⟨fun x => (u x 0).2.1, hadd⟩, hsmul⟩, fun {d} j ε' hε' x G hG => ?_⟩
  refine (push j hε' (mul_zero _) (mul_zero _) x 0 G (by rwa [zero_smul, add_zero])).trans ?_
  rw [hone, map_one, mul_zero, add_zero, mul_comm]
  rfl

/-- The character of the line on the derivations along a map. -/
def character (φ : a ⟶ c) : FamilyDerivation φ.map →ₗ[c.base] c.base :=
  (ρ.exists_character φ).choose

/-- **The unit of a map moved by a derivation.** -/
theorem ratio_eq {φ : a ⟶ c} (j : c ⟶ d) {ε : d.base} (hε : ε * ε = 0)
    {x : FamilyDerivation φ.map} {F : a ⟶ d} (hF : IsShift (ε • x.postcomp j.map) F.map) :
    ρ.ratio F (φ ≫ j) = 1 + ε * j.base.hom (ρ.character φ x) :=
  (ρ.exists_character φ).choose_spec j hε x F hF

/-- The character of a derivation followed by a map. -/
theorem character_postcomp (φ : a ⟶ c) (j : c ⟶ d) (x : FamilyDerivation φ.map) :
    ρ.character (φ ≫ j) (x.postcomp j.map) = j.base.hom (ρ.character φ x) := by
  obtain ⟨e, s, ε, hε, hs⟩ := exists_parameter d
  obtain ⟨F, hF⟩ := FamilyDerivation.exists_smul_isShift (φ := φ ≫ j) (x.postcomp j.map) s hε
  have hF' : IsShift (h := (φ ≫ j ≫ s).map) (ε • x.postcomp (j ≫ s).map) F.map :=
    ⟨fun a => hF.apply_eq a, fun a => hF.map₀_eq a, fun a => hF.map₁_eq a, fun a => hF.map_eq a⟩
  refine hs _ _ (add_left_cancel ((ρ.ratio_eq (φ := φ ≫ j) s hε hF).symm.trans ?_))
  exact (congrArg (ρ.ratio F) (Category.assoc φ j s)).trans (ρ.ratio_eq (j ≫ s) hε hF')

/-- The units for the image of the generator under a map. -/
def push (ψ : a ⟶ b) : UnitCocycle b where
  ratio F G := ρ.ratio (ψ ≫ F) (ψ ≫ G)
  ratio_self F := ρ.ratio_self _
  ratio_mul F G F' := ρ.ratio_mul _ _ _
  map_ratio t F G := by rw [ρ.map_ratio, Category.assoc, Category.assoc]

/-- The character of a derivation preceded by a map. -/
theorem character_push (ψ : a ⟶ b) (φ : b ⟶ c) (x : FamilyDerivation φ.map) :
    (ρ.push ψ).character φ x = ρ.character (ψ ≫ φ) (x.precomp ψ.map) := by
  obtain ⟨e, s, ε, hε, hs⟩ := exists_parameter c
  obtain ⟨F, hF⟩ := x.exists_smul_isShift s hε
  have hF' : IsShift (h := (ψ ≫ φ ≫ s).map) (ε • (x.precomp ψ.map).postcomp s.map) (ψ ≫ F).map :=
    ⟨fun a => hF.apply_eq _, fun a => hF.map₀_eq _, fun a => hF.map₁_eq _, fun a => hF.map_eq _⟩
  refine hs _ _ (add_left_cancel (((ρ.push ψ).ratio_eq s hε hF).symm.trans ?_))
  exact (congrArg (ρ.ratio (ψ ≫ F)) (Category.assoc ψ φ s).symm).trans (ρ.ratio_eq s hε hF')

/-- **The characters of a generator and of its multiple by `v`.** -/
theorem character_eq_add {ρ ρ' : UnitCocycle a} {v : a.base}
    (h : ∀ {d : ChartFamily H C} (F G : a ⟶ d),
      G.base.hom v * ρ'.ratio F G = F.base.hom v * ρ.ratio F G) (φ : a ⟶ c)
    (x : FamilyDerivation φ.map) :
    φ.base.hom v * ρ'.character φ x = φ.base.hom v * ρ.character φ x + x.base v := by
  obtain ⟨e, s, ε, hε, hs⟩ := exists_parameter c
  obtain ⟨F, hF⟩ := x.exists_smul_isShift s hε
  have h₁ := h F (φ ≫ s)
  rw [ρ.ratio_eq s hε hF, ρ'.ratio_eq s hε hF] at h₁
  have h₂ : F.base.hom v = s.base.hom (φ.base.hom v) + ε * s.base.hom (x.base v) := hF.apply_eq v
  have h₃ : (φ ≫ s).base.hom v = s.base.hom (φ.base.hom v) := rfl
  rw [h₂, h₃] at h₁
  refine hs _ _ ?_
  simp only [map_add, map_mul]
  linear_combination h₁ + (s.base.hom (x.base v) * s.base.hom (ρ.character φ x)) * hε

/-- Moving a map by two derivations in either order differs by the commutator. -/
theorem move_comm {P Q F : Type*} [CommRing P] [CommRing Q] [FunLike F P Q]
    [AddMonoidHomClass F P Q] {s A B A' B' : F} {x y : P → P} {γ β : Q} (hγ : γ * γ = 0)
    (hβ : β * β = 0) (hA : ∀ p, A p = s p + γ * s (x p)) (hB : ∀ p, B p = A p + β * A (y p))
    (hA' : ∀ p, A' p = s p + β * s (y p)) (hB' : ∀ p, B' p = A' p + γ * A' (x p)) (p : P) :
    B p = B' p + β * γ * B' (x (y p) - y (x p)) := by
  simp only [hB, hB', hA, hA', map_sub]
  linear_combination -(γ * s (y (x (y p) - y (x p))) +
    γ * γ * s (y (x (x (y p) - y (x p))))) * hβ - β * s (x (x (y p) - y (x p))) * hγ

/-- **The character is a closed form on the Atiyah algebra.** -/
theorem character_lie (x y : Atiyah a.family) :
    ρ.character (𝟙 a) ⁅x, y⁆ =
      x.base (ρ.character (𝟙 a) y) - y.base (ρ.character (𝟙 a) x) := by
  obtain ⟨e₁, s₁, α, hα, h₁⟩ := exists_parameter a
  obtain ⟨e, s₂, β, hβ, h₂⟩ := exists_parameter e₁
  let s := s₁ ≫ s₂
  let γ : e.base := s₂.base.hom α
  have hγ : γ * γ = 0 := by rw [← map_mul, hα, map_zero]
  have hz : ∀ r r', β * (γ * s.base.hom r) = β * (γ * s.base.hom r') → r = r' := fun r r' h =>
    h₁ r r' (h₂ _ _ (by rw [map_mul, map_mul]; exact h))
  -- the identity moved by `x` and `y` in both orders
  obtain ⟨A, hA⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 a) x s hγ
  obtain ⟨B, hB⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 a) y A hβ
  obtain ⟨A', hA'⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 a) y s hβ
  obtain ⟨B', hB'⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 a) x A' hγ
  have hγβ : (β * γ) * (β * γ) = 0 := by linear_combination γ * γ * hβ
  have hq : ∀ {P : Type u} [CommRing P] (q : e.base →+* P), q γ * q γ = 0 ∧ q β * q β = 0 :=
    fun q => ⟨by rw [← map_mul, hγ, map_zero], by rw [← map_mul, hβ, map_zero]⟩
  have hBB' : IsShift (h := (𝟙 a ≫ B').map) ((β * γ) • FamilyDerivation.postcomp B'.map
      (h := (𝟙 a : a ⟶ a).map) ⁅x, y⁆) B.map := by
    refine ⟨move_comm (s := s.base.hom) (A := A.base.hom) (A' := A'.base.hom) (B := B.base.hom)
      (B' := B'.base.hom) hγ hβ hA.apply_eq hB.apply_eq hA'.apply_eq hB'.apply_eq,
      fun p => ?_, fun p => ?_, fun p => ?_⟩
    · refine (move_comm (s := s.map.map₀) (A := A.map.map₀) (A' := A'.map.map₀) (B := B.map.map₀)
        (B' := B'.map.map₀) (hq _).1 (hq _).2 hA.map₀_eq hB.map₀_eq hA'.map₀_eq hB'.map₀_eq
        p).trans ?_
      rw [← map_mul]
      rfl
    · refine (move_comm (s := s.map.map₁) (A := A.map.map₁) (A' := A'.map.map₁) (B := B.map.map₁)
        (B' := B'.map.map₁) (hq _).1 (hq _).2 hA.map₁_eq hB.map₁_eq hA'.map₁_eq hB'.map₁_eq
        p).trans ?_
      rw [← map_mul]
      rfl
    · refine (move_comm (s := s.map.map) (A := A.map.map) (A' := A'.map.map) (B := B.map.map)
        (B' := B'.map.map) (hq _).1 (hq _).2 hA.map_eq hB.map_eq hA'.map_eq hB'.map_eq
        p).trans ?_
      rw [← map_mul]
      rfl
  -- compare the units
  have e₁ := ρ.ratio_eq (φ := 𝟙 a) s hγ hA
  have e₂ := ρ.ratio_eq (φ := 𝟙 a) A hβ hB
  have e₃ := ρ.ratio_eq (φ := 𝟙 a) s hβ hA'
  have e₄ := ρ.ratio_eq (φ := 𝟙 a) A' hγ hB'
  have e₅ := ρ.ratio_eq (φ := 𝟙 a) B' hγβ hBB'
  rw [Category.id_comp] at e₁ e₂ e₃ e₄ e₅
  have e₆ := (ρ.ratio_mul B A s).trans (ρ.ratio_mul B A' s).symm
  rw [← ρ.ratio_mul B B' A', e₁, e₂, e₃, e₄, e₅] at e₆
  refine hz _ _ ?_
  generalize ρ.character (𝟙 a) x = p at e₆ ⊢
  generalize ρ.character (𝟙 a) y = q at e₆ ⊢
  generalize ρ.character (𝟙 a) ⁅x, y⁆ = r at e₆ ⊢
  have f₁ : A.base.hom q = s.base.hom q + γ * s.base.hom (x.base q) := hA.apply_eq q
  have f₂ : A'.base.hom p = s.base.hom p + β * s.base.hom (y.base p) := hA'.apply_eq p
  have f₃ : B'.base.hom r = s.base.hom r + β * s.base.hom (y.base r) +
      γ * A'.base.hom (x.base r) := (hB'.apply_eq r).trans (congrArg (· + _) (hA'.apply_eq r))
  rw [f₁, f₂, f₃] at e₆
  rw [map_sub]
  generalize s.base.hom p = X at e₆ ⊢
  generalize s.base.hom q = Y at e₆ ⊢
  generalize s.base.hom r = Z at e₆ ⊢
  generalize s.base.hom (x.base q) = P at e₆ ⊢
  generalize s.base.hom (y.base p) = Q at e₆ ⊢
  generalize s.base.hom (y.base r) = D at e₆ ⊢
  generalize A'.base.hom (x.base r) = E at e₆ ⊢
  linear_combination -e₆ + (-γ * Q * Y - Z * γ * (Y + γ * X * Y + γ * Q + γ * β * Q * Y) -
    γ * D * ((1 + γ * (X + β * Q)) * (1 + β * Y))) * hβ + (β * P * X - Z * β * X -
    β * E * ((1 + γ * (X + β * Q)) * (1 + β * Y))) * hγ

end UnitCocycle

end SatakeTheory.CoarseFunctor

end
