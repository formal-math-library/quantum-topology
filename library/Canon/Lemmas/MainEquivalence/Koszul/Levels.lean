import Canon.Lemmas.MainEquivalence.Koszul.Cochains

/-!
# Filtered operators and their symbols

Operators that lower the levels of a filtration by fixed integers give a filtration of their Koszul
cochains. They have symbols, which are operators on a graded module.

## Main definitions

* `Koszul.level`: the cochains of one level.
* `Koszul.IsLowAcyclic`: in low levels cocycles are coboundaries of cochains of the same level.
* `Koszul.HasSymbols`: filtered operators with their symbols.
-/

namespace Koszul

variable {n : ℕ} {A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G]
  [Module A G]

/-- The cochains of level `m` for operators that lower the levels of `F` by the numbers `e i`. -/
def level (F : ℤ → Submodule A M) (e : Fin n → ℤ) (m : ℤ) : Submodule A (Finset (Fin n) → M) :=
  Submodule.pi Set.univ fun t => F (m + ∑ i ∈ tᶜ, e i)

variable {F : ℤ → Submodule A M} {e : Fin n → ℤ} {f : Fin n → Module.End A M}

theorem mem_level {m : ℤ} {a : Finset (Fin n) → M} :
    a ∈ level F e m ↔ ∀ t, a t ∈ F (m + ∑ i ∈ tᶜ, e i) := by
  simp [level]

theorem add_sum_compl_erase (e : Fin n → ℤ) (m : ℤ) {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) :
    m + ∑ j ∈ (t.erase i)ᶜ, e j = m + ∑ j ∈ tᶜ, e j + e i := by
  rw [Finset.compl_erase, Finset.sum_insert (Finset.notMem_compl.2 hi)]
  ring

theorem deriv_mem_level (hf : ∀ m i, ∀ x ∈ F (m + e i), f i x ∈ F m) {m : ℤ}
    {a : Finset (Fin n) → M} (ha : a ∈ level F e m) : deriv f a ∈ level F e m := by
  rw [mem_level] at ha ⊢
  intro t
  rw [deriv_apply]
  exact sum_mem fun i hi => zsmul_mem (hf _ i _ (add_sum_compl_erase e m hi ▸ ha _)) _

/-- In low levels cocycles are coboundaries of cochains of the same level. -/
def IsLowAcyclic (F : ℤ → Submodule A M) (e : Fin n → ℤ) (f : Fin n → Module.End A M) : Prop :=
  ∃ q, ∀ m ≤ q, ∀ a ∈ level F e m, deriv f a = 0 → ∃ c ∈ level F e m, deriv f c = a

/-- **Filtered operators with symbols.** The operators `f i` lower the levels of an exhaustive
filtration `F` by `e i`. The symbol `σ m` maps the level `m` onto the part of degree `m` of a graded
module, with the projection `p m`. On the symbols the operators act as `φ i`. -/
structure HasSymbols (F : ℤ → Submodule A M) (e : Fin n → ℤ) (f : Fin n → Module.End A M)
    (p : ℤ → Module.End A G) (φ : Fin n → Module.End A G) (σ : ∀ m, F m →ₗ[A] G) : Prop where
  monotone : Monotone F
  exists_mem (x : M) : ∃ m, x ∈ F m
  apply_mem (m : ℤ) (i : Fin n) (x : M) : x ∈ F (m + e i) → f i x ∈ F m
  proj_proj (i j : ℤ) (g : G) : p i (p j g) = if i = j then p j g else 0
  exists_sum_proj (g : G) : ∃ s : Finset ℤ, ∑ m ∈ s, p m g = g
  range_symbol (m : ℤ) : LinearMap.range (σ m) = LinearMap.range (p m)
  symbol_eq_zero_iff (m : ℤ) (x : F m) : σ m x = 0 ↔ (x : M) ∈ F (m - 1)
  proj_apply (m : ℤ) (i : Fin n) (g : G) : p m (φ i g) = φ i (p (m + e i) g)
  symbol_apply (m : ℤ) (i : Fin n) (x : F (m + e i)) :
    σ m ⟨f i x, apply_mem m i x x.2⟩ = φ i (σ (m + e i) x)

end Koszul
