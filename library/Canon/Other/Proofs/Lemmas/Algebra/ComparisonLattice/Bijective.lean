import Canon.Other.Proofs.Lemmas.Algebra.ComparisonLattice.Coupled
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bijectivity of coupled comparisons

The comparison of index `n` as one linear map on tuples. For finite-dimensional spaces the coupled
comparison of two comparisons with coprime annihilators and commuting frames is bijective.

## Main statements

* `Canon.ComparisonLattice.bijective_coupledMap`: the coupled comparison is bijective.
-/

noncomputable section

namespace Canon.ComparisonLattice

open Polynomial PolynomialModule Module

variable {k P Q M : Type*} [Field k] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup M] [Module k M]

variable (k M) in
/-- The polynomial with the given coefficients in degrees below `d`. -/
def tuple (d : ℕ) : (Fin d → M) →ₗ[k] PolynomialModule k M :=
  ∑ l : Fin d, lsingle k (l : ℕ) ∘ₗ LinearMap.proj l

lemma tuple_apply (d : ℕ) (t : Fin d → M) :
    tuple k M d t = ∑ l : Fin d, single k (l : ℕ) (t l) := by
  rw [tuple, LinearMap.sum_apply]
  rfl

lemma coeff_tuple (d : ℕ) (t : Fin d → M) (j : ℕ) :
    (tuple k M d t).coeff j = if h : j < d then t ⟨j, h⟩ else 0 := by
  simp only [tuple_apply, PolynomialModule.coeff_sum, Finsupp.finsetSum_apply, coeff_single,
    Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e))
      (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)

lemma tuple_mem_degreeLT (d : ℕ) (t : Fin d → M) : tuple k M d t ∈ degreeLT k M d := fun j hj => by
  rw [coeff_tuple, dif_neg (Nat.not_lt.2 hj)]

lemma tuple_coeff {d : ℕ} {p : PolynomialModule k M} (hp : p ∈ degreeLT k M d) :
    tuple k M d (fun l => p.coeff l) = p :=
  PolynomialModule.ext (Finsupp.ext fun j => by
    rw [coeff_tuple]
    split_ifs with h
    · rfl
    · exact (hp j (Nat.not_lt.1 h)).symm)

lemma tuple_injective (d : ℕ) : Function.Injective (tuple k M d) := fun s t h => funext fun l => by
  simpa [coeff_tuple] using congrArg (fun p : PolynomialModule k M => p.coeff l) h

namespace Datum

variable (D : Datum k P Q M) (n : ℤ)

/-- The comparison of index `n` as one linear map. -/
def comparisonMap : P × (Fin (-n).toNat → M) →ₗ[k] Q × (Fin n.toNat → M) :=
  (D.sigma ∘ₗ LinearMap.fst k _ _ + D.delta ∘ₗ tuple k M _ ∘ₗ LinearMap.snd k _ _).prod
    (LinearMap.pi fun l : Fin n.toNat =>
      D.counit ∘ₗ (D.x ^ (l : ℕ) : Module.End k P) ∘ₗ LinearMap.fst k _ _)

lemma comparisonMap_apply (a : P) (t : Fin (-n).toNat → M) :
    D.comparisonMap n (a, t) =
      (D.sigma a + D.delta (tuple k M _ t),
        fun l : Fin n.toNat => D.counit ((D.x ^ (l : ℕ)) a)) :=
  rfl

variable {D n} {Z : k[X]}

/-- A bijective comparison map gives a comparison. -/
lemma IsComparison.of_bijective (hZ : Z.Monic) (hx : aeval D.x Z = 0) (hy : aeval D.y Z = 0)
    (hn : n.natAbs ≤ Z.natDegree) (h : Function.Bijective (D.comparisonMap n)) :
    D.IsComparison Z n where
  monic := hZ
  x_annihilated := hx
  y_annihilated := hy
  natAbs_le := hn
  eq_zero a p hp hs ht := by
    have h0 : D.comparisonMap n (a, fun l => p.coeff l) = D.comparisonMap n 0 := by
      rw [comparisonMap_apply, tuple_coeff hp, hs, map_zero]
      exact Prod.ext rfl (funext fun l => ht l l.2)
    have h1 := Prod.ext_iff.1 (h.injective h0)
    exact ⟨h1.1, by rw [← tuple_coeff hp, show (fun l : Fin _ => p.coeff l) = 0 from h1.2,
      map_zero]⟩
  exists_eq q t := by
    obtain ⟨⟨a, s⟩, hs⟩ := h.surjective (q, fun l => t l)
    rw [comparisonMap_apply, Prod.ext_iff] at hs
    exact ⟨a, _, tuple_mem_degreeLT _ s, hs.1, fun l hl => congrFun hs.2 ⟨l, hl⟩⟩

/-- A comparison has a bijective comparison map. -/
lemma IsComparison.bijective (h : D.IsComparison Z n) :
    Function.Bijective (D.comparisonMap n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨a, s⟩ hs => ?_, fun ⟨q, t⟩ => ?_⟩
  · rw [comparisonMap_apply, Prod.ext_iff] at hs
    obtain ⟨ha, hp⟩ := h.eq_zero a _ (tuple_mem_degreeLT _ s) hs.1
      fun l hl => congrFun hs.2 ⟨l, hl⟩
    exact Prod.ext ha (tuple_injective (k := k) _ (hp.trans (map_zero (tuple k M _)).symm))
  · obtain ⟨a, p, hp, hs, ht⟩ := h.exists_eq q fun l => if hl : l < n.toNat then t ⟨l, hl⟩ else 0
    refine ⟨(a, fun l => p.coeff l), ?_⟩
    rw [comparisonMap_apply, tuple_coeff hp, hs]
    exact Prod.ext rfl (funext fun l => (ht l l.2).trans (dif_pos l.2))

end Datum

variable {P₁ Q₁ P₂ Q₂ : Type*} [AddCommGroup P₁] [Module k P₁] [AddCommGroup Q₁] [Module k Q₁]
  [AddCommGroup P₂] [Module k P₂] [AddCommGroup Q₂] [Module k Q₂]

/-- Two comparisons coupled by `c₁₂` and `c₂₁`, of index `n`. -/
def coupledMap (D₁ : Datum k P₁ Q₁ M) (D₂ : Datum k P₂ Q₂ M) (c₁₂ : P₁ →ₗ[k] Q₂)
    (c₂₁ : P₂ →ₗ[k] Q₁) (n : ℤ) :
    P₁ × P₂ × (Fin (-n).toNat → M) →ₗ[k] Q₁ × Q₂ × (Fin n.toNat → M) :=
  let a := LinearMap.fst k P₁ (P₂ × (Fin (-n).toNat → M))
  let b := LinearMap.fst k P₂ (Fin (-n).toNat → M) ∘ₗ LinearMap.snd k P₁ _
  let t := tuple k M (-n).toNat ∘ₗ LinearMap.snd k P₂ _ ∘ₗ LinearMap.snd k P₁ _
  (D₁.sigma ∘ₗ a + c₂₁ ∘ₗ b + D₁.delta ∘ₗ t).prod
    ((c₁₂ ∘ₗ a + D₂.sigma ∘ₗ b + D₂.delta ∘ₗ t).prod
      (LinearMap.pi fun l : Fin n.toNat =>
        D₁.counit ∘ₗ (D₁.x ^ (l : ℕ) : Module.End k P₁) ∘ₗ a +
          D₂.counit ∘ₗ (D₂.x ^ (l : ℕ) : Module.End k P₂) ∘ₗ b))

/-- The coupled comparison of two comparisons with coprime annihilators is bijective. -/
theorem bijective_coupledMap [FiniteDimensional k P₁] [FiniteDimensional k P₂]
    [FiniteDimensional k Q₁] [FiniteDimensional k Q₂] [FiniteDimensional k M]
    {D₁ : Datum k P₁ Q₁ M} {D₂ : Datum k P₂ Q₂ M} {Z₁ Z₂ U₁ U₂ : k[X]} {n₁ n₂ : ℤ}
    (h₁ : D₁.IsComparison Z₁ n₁) (h₂ : D₂.IsComparison Z₂ n₂) (hcop : IsCoprime Z₁ Z₂)
    (hc : ∀ f, Datum.frame h₁ (Datum.frame h₂ f) = Datum.frame h₂ (Datum.frame h₁ f))
    (hU₁ : Z₁ ∣ U₁ * Z₂ - 1) (hU₂ : Z₂ ∣ U₂ * Z₁ - 1)
    (c₁₂ : P₁ →ₗ[k] Q₂) (c₂₁ : P₂ →ₗ[k] Q₁)
    (hc₁₂ : ∀ a, c₁₂ a = D₂.delta (U₂ • D₁.numerator Z₁ a))
    (hc₂₁ : ∀ b, c₂₁ b = D₁.delta (U₁ • D₂.numerator Z₂ b)) :
    Function.Bijective (coupledMap D₁ D₂ c₁₂ c₂₁ (n₁ + n₂)) := by
  have inj : Function.Injective (coupledMap D₁ D₂ c₁₂ c₂₁ (n₁ + n₂)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b, s⟩ hs => ?_
    obtain ⟨ha, hb, hr⟩ : _ ∧ _ ∧ _ :=
      ⟨(Prod.ext_iff.1 hs).1, (Prod.ext_iff.1 (Prod.ext_iff.1 hs).2).1,
        (Prod.ext_iff.1 (Prod.ext_iff.1 hs).2).2⟩
    change D₁.sigma a + c₂₁ b + D₁.delta (tuple k M _ s) = 0 at ha
    change c₁₂ a + D₂.sigma b + D₂.delta (tuple k M _ s) = 0 at hb
    obtain ⟨rfl, rfl, hp⟩ := eq_zero_of_coupled h₁ h₂ hcop hc hU₁ hU₂ a b (tuple k M _ s)
      (tuple_mem_degreeLT _ s) (by rw [map_add, ← hc₂₁, ← ha]; abel)
      (by rw [map_add, ← hc₁₂, ← hb]; abel) fun l hl => congrFun hr ⟨l, hl⟩
    exact Prod.ext rfl (Prod.ext rfl (tuple_injective _ (hp.trans (map_zero _).symm)))
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj⟩
  have e₁ := (LinearEquiv.ofBijective _ h₁.bijective).finrank_eq
  have e₂ := (LinearEquiv.ofBijective _ h₂.bijective).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at e₁ e₂ ⊢
  have key : ∀ n : ℤ, ((n.toNat * finrank k M : ℕ) : ℤ) - ((-n).toNat * finrank k M : ℕ) =
      n * finrank k M := fun n => by
    push_cast
    rw [← sub_mul, Int.toNat_sub_toNat_neg]
  zify at e₁ e₂ ⊢
  push_cast at key
  linear_combination e₁ + e₂ + key n₁ + key n₂ - key (n₁ + n₂)

end Canon.ComparisonLattice
