/-
The polar part of a connection that keeps one of two lattices.
-/
import Canon.Lemmas.RingTheory.Valuation.NilpotentReduction
import Mathlib.RingTheory.Derivation.Basic

/-!
# The polar part of a connection

Let `D` be a connection over a field with a valuation, that is, an additive map that satisfies the
product rule for a derivation of the field.  If `D` keeps a lattice, and `D = D₀ + A` where `D₀`
keeps another lattice and `A` has a pole there, then the polar part of `A` is nilpotent, since the
powers of `D` have bounded poles.

## Main result

* `ValuationSubring.exists_valuation_pow_lt_one_of_derivation`: the polar part is nilpotent modulo
  the maximal ideal.
-/

open Module Set Submodule

namespace ValuationSubring

variable {F : Type*} [Field F] {𝒱 : ValuationSubring F} {M : Type*} [AddCommGroup M] [Module F M]
  {n m : ℕ} {b e₀ e : Basis (Fin n) F M} {δ : Derivation ℤ F F} {D D₀ : M →+ M}

/-- A connection that carries a basis into its lattice keeps the lattice. -/
theorem apply_mem_span_of_derivation (hδ : ∀ f ∈ 𝒱, δ f ∈ 𝒱)
    (hD : ∀ (f : F) x, D (f • x) = δ f • x + f • D x) (hb : ∀ i j, b.repr (D (b i)) j ∈ 𝒱) {x : M}
    (hx : x ∈ span 𝒱 (range b)) : D x ∈ span 𝒱 (range b) := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact mem_span_range_iff.2 (hb i)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul f x hx hDx =>
    exact (hD f x).symm ▸ Submodule.add_mem _ (smul_mem_of_mem (hδ f f.2) hx) (smul_mem _ f hDx)

/-- **The polar part of a connection** that keeps a lattice is nilpotent on another one, modulo the
maximal ideal. -/
theorem exists_valuation_pow_lt_one_of_derivation (hδ : ∀ f ∈ 𝒱, δ f ∈ 𝒱)
    (hD : ∀ (f : F) x, D (f • x) = δ f • x + f • D x)
    (hD₀ : ∀ (f : F) x, D₀ (f • x) = δ f • x + f • D₀ x) (hDe : ∀ i j, e.repr (D (e i)) j ∈ 𝒱)
    (hDe₀ : ∀ i j, e₀.repr (D₀ (e₀ i)) j ∈ 𝒱) {A : End F M} (hA : ∀ x, D x = D₀ x + A x) {z : F}
    (hz : 𝒱.valuation z < 1) (hδz : δ z = 0) (h₀ : ∀ i j, z ^ m * e₀.repr (e i) j ∈ 𝒱)
    (h : ∀ i j, z ^ m * e.repr (e₀ i) j ∈ 𝒱) (hzA : ∀ i j, z * e₀.repr (A (e₀ i)) j ∈ 𝒱) :
    ∃ N : ℕ, ∀ i j, 𝒱.valuation (e₀.repr (((z • A) ^ N) (e₀ i)) j) < 1 := by
  have hz' : z ∈ 𝒱 := (𝒱.valuation_le_one_iff z).1 hz.le
  have hDΛ : MapsTo D (span 𝒱 (range e)) (span 𝒱 (range e)) := fun x hx =>
    apply_mem_span_of_derivation hδ hD hDe hx
  have hT : MapsTo (z • A) (span 𝒱 (range e₀)) (span 𝒱 (range e₀)) := fun x hx =>
    apply_mem_span _ (fun i => mem_span_range_iff.2 fun j => by simpa using hzA i j) hx
  have hDz (N k : ℕ) (x : M) : D^[N] (z ^ k • x) = z ^ k • D^[N] x :=
    (Function.Commute.iterate_left (g := (z ^ k • ·)) (fun x => by
      simp [hD, Derivation.leibniz_pow, hδz]) N) x
  -- on the second lattice the powers of `z D` and `z A` agree up to multiples of `z`
  have h1 (N : ℕ) : ∀ x ∈ span 𝒱 (range e₀), ∃ y ∈ span 𝒱 (range e₀),
      (z • A)^[N] x = z ^ N • D^[N] x + z • y := by
    induction N with
    | zero => exact fun x _ => ⟨0, Submodule.zero_mem _, by simp⟩
    | succ N ih =>
      intro x hx
      have hx₀ := apply_mem_span_of_derivation hδ hD₀ hDe₀ hx
      obtain ⟨y, hy, h1⟩ := ih _ (hT hx)
      obtain ⟨y', hy', h2⟩ := ih _ hx₀
      refine ⟨y - ((z • A)^[N] (D₀ x) - z • y'), Submodule.sub_mem _ hy (Submodule.sub_mem _
        (hT.iterate N hx₀) (smul_mem_of_mem hz' hy')), ?_⟩
      have h3 : (z • A) x = z ^ 1 • (D x - D₀ x) := by rw [hA, add_sub_cancel_left, pow_one]; rfl
      rw [Function.iterate_succ_apply, h1, h2, h3, hDz, iterate_map_sub,
        Function.iterate_succ_apply]
      module
  refine ⟨2 * m + 1, fun i => ?_⟩
  obtain ⟨y, hy, h2⟩ := h1 (2 * m + 1) _ (subset_span (mem_range_self i))
  have h3 : z ^ m • e₀ i ∈ span 𝒱 (range e) := mem_span_range_iff.2 fun j => by simpa using h i j
  have h4 : z ^ m • D^[2 * m + 1] (z ^ m • e₀ i) ∈ span 𝒱 (range e₀) :=
    apply_mem_span (z ^ m • 1) (fun i => mem_span_range_iff.2 fun j => by simpa using h₀ i j)
      (hDΛ.iterate (2 * m + 1) h3)
  have h5 : ((z • A) ^ (2 * m + 1)) (e₀ i) = z • (z ^ m • D^[2 * m + 1] (z ^ m • e₀ i) + y) := by
    rw [End.pow_apply, h2, hDz]
    module
  rw [h5]
  exact valuation_repr_smul_lt_one hz (Submodule.add_mem _ h4 hy)

end ValuationSubring
