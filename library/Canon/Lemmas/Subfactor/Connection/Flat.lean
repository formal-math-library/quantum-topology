import Canon.Lemmas.Subfactor.Connection.Ops

/-!
# Flat fields between biunitary connections

A flat field from a connection `γ` to a connection `γ'` between the same two string graphs is a
complex matrix `c`, with rows the vertical edges of `γ'` and columns those of `γ`, which is
supported on the pairs of parallel edges (same upper end, same lower end) and commutes with the
cells: `c * W = W' * c`. The adjoint of a flat field is flat, and the cup is a flat field from
the identity connection to the product of a connection with its conjugate.

## Main definitions

* `Subfactor.Connection.Flat γ γ'`: the space of the flat fields from `γ` to `γ'`.

## Main results

* `Subfactor.Connection.Flat.conjTranspose_mem`.
* `Subfactor.Connection.cup_mem`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph}

/-- The flat fields from `γ` to `γ'`: the matrices on the vertical edges, supported on the pairs
of parallel edges, that commute with the cells.  (The source's gauge transformations between two
connections are the unitary ones.) -/
def Flat (γ γ' : Connection K L) : Submodule ℂ (Matrix γ'.E γ.E ℂ) where
  carrier := {c | (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) ∧
    c * Matrix.of γ.W = Matrix.of γ'.W * c}
  add_mem' := by
    rintro c c' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun f e h => ?_, ?_⟩
    · rw [Matrix.add_apply, h1 f e h, h1' f e h, add_zero]
    · rw [Matrix.add_mul, Matrix.mul_add, h2, h2']
  zero_mem' := ⟨fun _ _ _ => rfl, by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  smul_mem' := by
    rintro a c ⟨h1, h2⟩
    refine ⟨fun f e h => ?_, ?_⟩
    · rw [Matrix.smul_apply, h1 f e h, smul_zero]
    · rw [Matrix.smul_mul, Matrix.mul_smul, h2]

variable {γ γ' : Connection K L}

/-- A flat field commutes with the cells, entry by entry. -/
theorem Flat.sum_mul_W {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') (f : γ'.E) (e' : γ.E) :
    ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c f' e' := by
  have h := congrFun (congrFun hc.2 f) e'
  rwa [Matrix.mul_apply, Matrix.mul_apply] at h

/-- The adjoint of a flat field is flat (the flat fields form a finite-dimensional `C*`-category).
Uses `flip`. -/
theorem Flat.conjTranspose_mem {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') :
    c.conjTranspose ∈ Flat γ' γ := by
  have h3 := Flat.sum_mul_W hc
  obtain ⟨h1, -⟩ := hc
  refine ⟨fun e f h => ?_, ?_⟩
  · rw [Matrix.conjTranspose_apply, h1 f e fun hh => h ⟨hh.1.symm, hh.2.symm⟩, star_zero]
  · ext e' f
    have hL : ∀ e, γ.W e' e * star (c f e) =
        (Real.sqrt (K.μ (γ'.s f) * L.μ (γ.t e') / (K.μ (γ.s e') * L.μ (γ'.t f))) : ℂ) *
          star (c f e * γ.W e e') := by
      intro e
      by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
      · rw [γ.flip e e', hp.1, hp.2, star_mul', starRingEnd_apply]
        ring
      · rw [h1 f e hp, star_zero, mul_zero, zero_mul, star_zero, mul_zero]
    have hR : ∀ f', star (c f' e') * γ'.W f' f =
        (Real.sqrt (K.μ (γ'.s f) * L.μ (γ.t e') / (K.μ (γ.s e') * L.μ (γ'.t f))) : ℂ) *
          star (γ'.W f f' * c f' e') := by
      intro f'
      by_cases hp : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
      · rw [γ'.flip f f', hp.1, hp.2, star_mul', starRingEnd_apply]
        ring
      · rw [h1 f' e' hp, star_zero, zero_mul, mul_zero, star_zero, mul_zero]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun f' _ => hR f', Finset.sum_congr rfl fun e _ => hL e,
      ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum, ← star_sum, h3]

/-- The cup: the unit of the product of a connection with its conjugate. Uses `flip`. -/
theorem cup_mem (α : Connection K L) :
    (Matrix.of fun (p : (α.comp α.dual).E) (v : K.V) =>
      if (p.1.1 : α.E) = (p.1.2 : α.E) ∧ α.s p.1.1 = v then
        (Real.sqrt (L.μ (α.t p.1.1) / K.μ (α.s p.1.1)) : ℂ) else 0) ∈
      Flat (one K) (α.comp α.dual) := by
  refine ⟨fun p v h => ?_, ?_⟩
  · rw [Matrix.of_apply]
    refine if_neg fun hh => h ⟨hh.2, ?_⟩
    change α.s p.1.2 = v
    rw [← hh.1]
    exact hh.2
  · ext p v'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    obtain ⟨⟨e₁, e₂⟩, hp⟩ := p
    change α.t e₁ = α.t e₂ at hp
    have hLHS : ∑ v, (if e₁ = e₂ ∧ α.s e₁ = v then
          (Real.sqrt (L.μ (α.t e₁) / K.μ (α.s e₁)) : ℂ) else 0) *
          (if K.adj v v' then (1 : ℂ) else 0) =
        (if e₁ = e₂ then (Real.sqrt (L.μ (α.t e₁) / K.μ (α.s e₁)) : ℂ) else 0) *
          (if K.adj (α.s e₁) v' then 1 else 0) := by
      rw [Finset.sum_eq_single (α.s e₁)]
      · congr 1
        exact if_congr ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩ rfl rfl
      · intro v _ hv
        rw [if_neg fun h => hv h.2.symm, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hRHS : ∑ p' : (α.comp α.dual).E, α.W e₁ p'.1.1 * α.W p'.1.2 e₂ *
          (if (p'.1.1 : α.E) = (p'.1.2 : α.E) ∧ α.s p'.1.1 = v' then
            (Real.sqrt (L.μ (α.t p'.1.1) / K.μ (α.s p'.1.1)) : ℂ) else 0) =
        (Real.sqrt (L.μ (α.t e₁) / K.μ (α.s e₁)) : ℂ) *
          ∑ e', if α.s e' = v' then conj (α.W e' e₁) * α.W e' e₂ else 0 := by
      refine (sum_composable α α.dual fun e' e₂' => α.W e₁ e' * α.W e₂' e₂ *
        (if e' = e₂' ∧ α.s e' = v' then
          (Real.sqrt (L.μ (α.t e') / K.μ (α.s e')) : ℂ) else 0)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_eq_single e']
      · rw [if_pos rfl]
        by_cases hs : α.s e' = v'
        · have hsq : (Real.sqrt (K.μ (α.s e') * L.μ (α.t e₁) /
                (K.μ (α.s e₁) * L.μ (α.t e'))) : ℂ) *
              (Real.sqrt (L.μ (α.t e') / K.μ (α.s e')) : ℂ) =
              (Real.sqrt (L.μ (α.t e₁) / K.μ (α.s e₁)) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg
              (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
              (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le))]
            congr 2
            have h1 := (K.μ_pos (α.s e')).ne'
            have h2 := (K.μ_pos (α.s e₁)).ne'
            have h3 := (L.μ_pos (α.t e')).ne'
            field_simp
          rw [if_pos ⟨rfl, hs⟩, if_pos hs, α.flip e' e₁, ← hsq]
          ring
        · rw [if_neg fun h => hs h.2, if_neg hs, mul_zero, mul_zero]
      · intro e₂' _ hne
        by_cases h1 : α.t e' = α.dual.s e₂'
        · rw [if_pos h1, if_neg fun h => hne h.1.symm, mul_zero]
        · rw [if_neg h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    by_cases hadj : K.adj v' (α.s e₁) ∧ K.adj v' (α.s e₂)
    · rw [α.unitary_right e₁ e₂ v' hp hadj.1 hadj.2, if_pos (K.adj_symm hadj.1), mul_one,
        mul_ite, mul_one, mul_zero]
    · have h0 : ∑ e', (if α.s e' = v' then conj (α.W e' e₁) * α.W e' e₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hs : α.s e' = v'
        · rw [if_pos hs]
          by_cases h1 : K.adj v' (α.s e₁)
          · rw [α.W_eq_zero e' e₂ fun hh => hadj ⟨h1, hs ▸ hh.1⟩, mul_zero]
          · rw [α.W_eq_zero e' e₁ fun hh => h1 (hs ▸ hh.1), map_zero, zero_mul]
        · rw [if_neg hs]
      rw [h0, mul_zero]
      by_cases he : e₁ = e₂
      · subst he
        rw [if_neg fun h => hadj ⟨K.adj_symm h, K.adj_symm h⟩, mul_zero]
      · rw [if_neg he, zero_mul]

end Connection

end Subfactor
