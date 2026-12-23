import Canon.Lemmas.MainEquivalence.Koszul.Levels

/-!
# Symbols of filtered operators

A filtration of a module has a graded module. Operators that lower the levels by a fixed integer
have symbols, which are operators on the graded module.

## Main definitions

* `Koszul.IsGraded`: the graded module of a filtration.
* `Koszul.IsSymbolOf`: the symbol of an operator.
-/

namespace Koszul

variable {A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G] [Module A G]

/-- **The graded module of a filtration.** The symbol `σ m` maps the level `m` of an exhaustive
filtration `F` onto the part of degree `m` of a graded module, with the projection `p m`. -/
structure IsGraded (F : ℤ → Submodule A M) (p : ℤ → Module.End A G) (σ : ∀ m, F m →ₗ[A] G) :
    Prop where
  monotone : Monotone F
  exists_mem (x : M) : ∃ m, x ∈ F m
  proj_proj (i j : ℤ) (g : G) : p i (p j g) = if i = j then p j g else 0
  exists_sum_proj (g : G) : ∃ s : Finset ℤ, ∑ m ∈ s, p m g = g
  range_symbol (m : ℤ) : LinearMap.range (σ m) = LinearMap.range (p m)
  symbol_eq_zero_iff (m : ℤ) (x : F m) : σ m x = 0 ↔ (x : M) ∈ F (m - 1)

/-- The operator `u` lowers the levels by `e`, and `φ` is its symbol. -/
structure IsSymbolOf (F : ℤ → Submodule A M) (p : ℤ → Module.End A G) (σ : ∀ m, F m →ₗ[A] G)
    (e : ℤ) (u : Module.End A M) (φ : Module.End A G) : Prop where
  apply_mem (m : ℤ) (x : M) : x ∈ F (m + e) → u x ∈ F m
  proj_apply (m : ℤ) (g : G) : p m (φ g) = φ (p (m + e) g)
  symbol_apply (m : ℤ) (x : F (m + e)) : σ m ⟨u x, apply_mem m x x.2⟩ = φ (σ (m + e) x)

variable {F : ℤ → Submodule A M} {p : ℤ → Module.End A G} {σ : ∀ m, F m →ₗ[A] G}

theorem symbol_congr (σ : ∀ m, F m →ₗ[A] G) {m m' : ℤ} (h : m = m') {x : F m} {x' : F m'}
    (hx : (x : M) = x') : σ m x = σ m' x' := by
  subst h
  rw [Subtype.ext hx]

/-- Filtered operators with their symbols. -/
theorem IsGraded.hasSymbols (h : IsGraded F p σ) {n : ℕ} {e : Fin n → ℤ}
    {f : Fin n → Module.End A M} {φ : Fin n → Module.End A G}
    (hf : ∀ i, IsSymbolOf F p σ (e i) (f i) (φ i)) : HasSymbols F e f p φ σ where
  __ := h
  apply_mem m i := (hf i).apply_mem m
  proj_apply m i := (hf i).proj_apply m
  symbol_apply m i := (hf i).symbol_apply m

namespace IsSymbolOf

variable {e e' : ℤ} {u u' : Module.End A M} {φ φ' : Module.End A G}

theorem zero : IsSymbolOf F p σ e 0 0 where
  apply_mem m _ _ := (F m).zero_mem
  proj_apply m _ := map_zero (p m)
  symbol_apply m _ := map_zero (σ m)

theorem one : IsSymbolOf F p σ 0 1 1 where
  apply_mem m x hx := by rwa [add_zero] at hx
  proj_apply m g := by rw [add_zero]; rfl
  symbol_apply m x := symbol_congr σ (add_zero m).symm rfl

theorem mul (h : IsSymbolOf F p σ e u φ) (h' : IsSymbolOf F p σ e' u' φ') :
    IsSymbolOf F p σ (e + e') (u * u') (φ * φ') where
  apply_mem m x hx := h.apply_mem m _ (h'.apply_mem _ x (by rwa [add_assoc]))
  proj_apply m g := by
    rw [Module.End.mul_apply, h.proj_apply, h'.proj_apply, add_assoc, Module.End.mul_apply]
  symbol_apply m x := by
    have hx : (x : M) ∈ F (m + e + e') := by
      rw [add_assoc]
      exact x.2
    refine (h.symbol_apply m ⟨u' x, h'.apply_mem _ x hx⟩).trans ?_
    rw [h'.symbol_apply _ ⟨x, hx⟩]
    exact congrArg (φ * φ') (symbol_congr σ (add_assoc m e e') rfl)

theorem pow (h : IsSymbolOf F p σ e u φ) (k : ℕ) : IsSymbolOf F p σ (k * e) (u ^ k) (φ ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem add (h : IsSymbolOf F p σ e u φ) (h' : IsSymbolOf F p σ e u' φ') :
    IsSymbolOf F p σ e (u + u') (φ + φ') where
  apply_mem m x hx := add_mem (h.apply_mem m x hx) (h'.apply_mem m x hx)
  proj_apply m g := by
    rw [LinearMap.add_apply, map_add, h.proj_apply, h'.proj_apply, LinearMap.add_apply]
  symbol_apply m x := by
    refine Eq.trans ?_ (LinearMap.add_apply φ φ' _).symm
    rw [← h.symbol_apply, ← h'.symbol_apply, ← map_add]
    rfl

/-- Operators of lower order do not change the symbol. -/
theorem add_of_mem (hF : IsGraded F p σ) (h : IsSymbolOf F p σ e u φ)
    (h' : ∀ m, ∀ x ∈ F (m + e), u' x ∈ F (m - 1)) : IsSymbolOf F p σ e (u + u') φ where
  apply_mem m x hx := add_mem (h.apply_mem m x hx) (hF.monotone (by omega) (h' m x hx))
  proj_apply := h.proj_apply
  symbol_apply m x := by
    rw [← h.symbol_apply, ← sub_eq_zero, ← map_sub, hF.symbol_eq_zero_iff]
    simpa using h' m x x.2

end IsSymbolOf

end Koszul
