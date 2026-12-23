import Canon.Lemmas.Algebra.RootOfUnityOrder
import Canon.Lemmas.Algebra.RootOfUnitySquare
import Canon.Lemmas.LowRank.BorderedHankel
import Canon.Lemmas.LowRank.GaloisFixed

/-!
# Modular data of rank five: the unit has four Galois images

Let `N, S, d, θ` be modular data with Galois symmetry on five labels, and suppose that the
images of the unit under the Galois permutations are four labels.  The fifth label `j` is then
fixed by every Galois permutation, all labels are self-dual, and the Galois permutations act on
the four images of the unit as a group with four elements acts on itself: as a cyclic group or
as the Klein four-group.  After the change of the signs of the rows and columns of `S / D` by
the signs `S x j / d j`, this matrix is a group-Hankel matrix on the four labels, bordered by a
constant column, so that `ModularData.IsBorderedHankel` holds.  The squares of the field
automorphisms permute the four twists as the group does, which leaves few possibilities for the
twists, and the relations of the modular group exclude every one of them:
`ModularData.IsCongruenceData.false_of_card_orbit_one_eq_four`.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

section Labels

variable {x : Fin 4 → I} {j : I}

omit [DecidableEq I] in
/-- Four distinct labels and a fifth one exhaust five labels. -/
private theorem bijective_snoc (hcard : Fintype.card I = 5) (hx : Function.Injective x)
    (hxj : ∀ a, x a ≠ j) : Function.Bijective (Fin.snoc x j : Fin 5 → I) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, by simp [hcard]⟩
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hxj b)
  | cast a =>
    induction b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (hxj a)
    | cast b =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
      rw [hx hab]

omit [DecidableEq I] in
/-- Every label is one of the four labels or the fifth one. -/
private theorem exists_eq_or_eq (hcard : Fintype.card I = 5) (hx : Function.Injective x)
    (hxj : ∀ a, x a ≠ j) (y : I) : (∃ a, y = x a) ∨ y = j := by
  obtain ⟨i, rfl⟩ := (bijective_snoc hcard hx hxj).2 y
  induction i using Fin.lastCases with
  | last => exact Or.inr (Fin.snoc_last _ _)
  | cast a => exact Or.inl ⟨a, Fin.snoc_castSucc _ _ _⟩

omit [DecidableEq I] in
/-- A sum over five labels, split into the four labels and the fifth one. -/
private theorem sum_eq_sum_add (hcard : Fintype.card I = 5) (hx : Function.Injective x)
    (hxj : ∀ a, x a ≠ j) (f : I → ℂ) : ∑ v, f v = ∑ a, f (x a) + f j := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (bijective_snoc hcard hx hxj)) f,
    Fin.sum_univ_castSucc]
  simp only [Equiv.ofBijective_apply, Fin.snoc_castSucc, Fin.snoc_last]

end Labels

/-- The images of the unit under the Galois permutations are the four labels `x a`, on which
the field automorphisms `τ a` act by the group law `op`, and the fifth label `j` is fixed by
every Galois permutation. -/
private structure IsFourOrbit (h : IsCongruenceData N dual one S d θ D γ)
    (op : Fin 4 → Fin 4 → Fin 4) (x : Fin 4 → I) (j : I) (τ : Fin 4 → ℂ ≃+* ℂ) : Prop where
  card : Fintype.card I = 5
  inj : Function.Injective x
  zero : x 0 = one
  ne : ∀ a, x a ≠ j
  fix : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j
  act : ∀ a b, h.perm (τ a) (x b) = x (op a b)
  op_zero : ∀ a, op a 0 = a

namespace IsFourOrbit

variable {h : IsCongruenceData N dual one S d θ D γ} {op : Fin 4 → Fin 4 → Fin 4}
  {x : Fin 4 → I} {j : I} {τ : Fin 4 → ℂ ≃+* ℂ}

/-- The permutation of the labels by the automorphism `τ a` carries the unit label to `x a`. -/
private theorem act_one (P : IsFourOrbit h op x j τ) (a : Fin 4) : h.perm (τ a) one = x a := by
  have h1 := P.act a 0
  rwa [P.zero, P.op_zero] at h1

/-- All labels are self-dual. -/
private theorem dual_eq (P : IsFourOrbit h op x j τ) (y : I) : dual y = y := by
  have h1 : ∀ y, dual y = h.perm starRingAut y := fun y => by rw [h.perm_starRingAut]; rfl
  rcases exists_eq_or_eq P.card P.inj P.ne y with ⟨a, rfl⟩ | rfl
  · have h2 := DFunLike.congr_fun (h.perm_comm starRingAut (τ a)) one
    simp only [Equiv.Perm.mul_apply] at h2
    rw [h1, ← P.act_one a, h2, ← h1, h.dual_one]
  · rw [h1, P.fix]

/-- The value at `x a` of the character of the fixed label is a sign. -/
private theorem div_dim_mul_self (P : IsFourOrbit h op x j τ) (a : Fin 4) :
    S (x a) j / d j * (S (x a) j / d j) = 1 := by
  have h1 := h.div_dim_perm_one_mul_self (τ a) (P.fix (τ a))
  rwa [P.act_one] at h1

/-- After the change of signs, the entry of `S / D` at `x a` and `x b` depends on `op a b`
only. -/
private theorem div_dim_mul_div_dim_mul (P : IsFourOrbit h op x j τ) (a b : Fin 4) :
    S (x a) j / d j * (S (x b) j / d j) * (S (x a) (x b) / D)
      = S (x (op a b)) j / d j * (d (x (op a b)) / D) := by
  have h1 := h.div_dim_mul_div_dim_mul_perm (τ a) (P.fix (τ a)) (x b)
  rwa [P.act_one, P.act] at h1

/-- After the change of signs, the matrix `S / D` and the twists satisfy the relations of the
modular group in the form of a bordered group-Hankel matrix. -/
private theorem isBorderedHankel (P : IsFourOrbit h op x j τ) :
    IsBorderedHankel op (fun a => S (x a) j / d j * (d (x a) / D)) (fun a => θ (x a) / γ)
      (d j / D) (S j j / D) (θ j / γ) := by
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hdj := h.pre.hd j
  have hθ := h.pre.hθ0
  have hsum := sum_eq_sum_add P.card P.inj P.ne
  have he := P.div_dim_mul_self
  have he0 : ∀ a, S (x a) j / d j ≠ 0 := fun a e => by
    have h1 := he a
    rw [e, mul_zero] at h1
    exact zero_ne_one h1
  have hφ : d j / D ≠ 0 := div_ne_zero hdj hD
  have hS : ∀ a c, S (x a) (x c) / D = S (x a) j / d j * (S (x c) j / d j)
      * (S (x (op a c)) j / d j * (d (x (op a c)) / D)) := fun a c => by
    rw [← P.div_dim_mul_div_dim_mul a c]
    linear_combination (-(S (x a) (x c) / D)) * he a
      - (S (x a) (x c) / D) * (S (x a) j / d j * (S (x a) j / d j)) * he c
  have hSj : ∀ a, S (x a) j / D = S (x a) j / d j * (d j / D) := fun a => by field_simp
  have hjS : ∀ a, S j (x a) / D = S (x a) j / d j * (d j / D) := fun a => by
    rw [h.pre.hsymm j (x a)]
    field_simp
  refine ⟨fun a b => ?_, fun a => ?_, ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · have key := h.sum_s_mul_t_mul_s (x a) (x b)
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSj, hjS] at key
    have hsumeq : ∑ c, S (x a) j / d j * (S (x c) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D)) * (θ (x c) / γ)
          * (S (x c) j / d j * (S (x b) j / d j)
            * (S (x (op c b)) j / d j * (d (x (op c b)) / D)))
        = S (x a) j / d j * (S (x b) j / d j) * ∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D) * (θ (x c) / γ)
          * (S (x (op c b)) j / d j * (d (x (op c b)) / D)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        linear_combination (S (x a) j / d j * (S (x b) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D)) * (θ (x c) / γ)
          * (S (x (op c b)) j / d j * (d (x (op c b)) / D))) * he c
    rw [hsumeq] at key
    have key2 := mul_left_cancel₀ (mul_ne_zero (he0 a) (he0 b))
      (show S (x a) j / d j * (S (x b) j / d j) * (∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D) * (θ (x c) / γ)
          * (S (x (op c b)) j / d j * (d (x (op c b)) / D)) + (d j / D) ^ 2 * (θ j / γ))
        = S (x a) j / d j * (S (x b) j / d j) * ((θ (x a) / γ)⁻¹ * (θ (x b) / γ)⁻¹
          * (S (x (op a b)) j / d j * (d (x (op a b)) / D))) by linear_combination key)
    rw [key2]
    have h1 := hθ (x a)
    have h2 := hθ (x b)
    field_simp
  · have key := h.sum_s_mul_t_mul_s (x a) j
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSj] at key
    have hsumeq : ∑ c, S (x a) j / d j * (S (x c) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D)) * (θ (x c) / γ)
          * (S (x c) j / d j * (d j / D))
        = S (x a) j / d j * (d j / D) * ∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D) * (θ (x c) / γ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        linear_combination (S (x a) j / d j * (d j / D)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D)) * (θ (x c) / γ)) * he c
    rw [hsumeq] at key
    have key2 := mul_left_cancel₀ (mul_ne_zero (he0 a) hφ)
      (show S (x a) j / d j * (d j / D) * (∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D) * (θ (x c) / γ) + S j j / D * (θ j / γ))
        = S (x a) j / d j * (d j / D) * ((θ (x a) / γ)⁻¹ * (θ j / γ)⁻¹)
        by linear_combination key)
    rw [key2]
    have h1 := hθ (x a)
    have h2 := hθ j
    field_simp
  · have key := h.sum_s_mul_t_mul_s j j
    rw [hsum, P.dual_eq] at key
    simp only [hjS, hSj] at key
    have hsumeq : ∑ c, S (x c) j / d j * (d j / D) * (θ (x c) / γ)
          * (S (x c) j / d j * (d j / D))
        = (d j / D) ^ 2 * ∑ c, θ (x c) / γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        linear_combination ((d j / D) ^ 2 * (θ (x c) / γ)) * he c
    rw [hsumeq] at key
    have h2 := hθ j
    have key2 : (d j / D) ^ 2 * ∑ c, θ (x c) / γ + (S j j / D) ^ 2 * (θ j / γ)
        = (θ j / γ)⁻¹ * (θ j / γ)⁻¹ * (S j j / D) := by linear_combination key
    rw [key2]
    field_simp
  · have key := h.sum_s_mul_s (x a) (x b)
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSj, hjS] at key
    have hsumeq : ∑ c, S (x a) j / d j * (S (x c) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D))
          * (S (x c) j / d j * (S (x b) j / d j)
            * (S (x (op c b)) j / d j * (d (x (op c b)) / D)))
        = S (x a) j / d j * (S (x b) j / d j) * ∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D)
          * (S (x (op c b)) j / d j * (d (x (op c b)) / D)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        linear_combination (S (x a) j / d j * (S (x b) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D))
          * (S (x (op c b)) j / d j * (d (x (op c b)) / D))) * he c
    rw [hsumeq] at key
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl] at key ⊢
      linear_combination key - (∑ c, S (x (op a c)) j / d j * (d (x (op a c)) / D)
          * (S (x (op c a)) j / d j * (d (x (op c a)) / D)) + (d j / D) ^ 2) * he a
    · rw [if_neg fun e => hab (P.inj e)] at key
      rw [if_neg hab]
      exact (mul_eq_zero.mp (show S (x a) j / d j * (S (x b) j / d j)
          * (∑ c, S (x (op a c)) j / d j * (d (x (op a c)) / D)
            * (S (x (op c b)) j / d j * (d (x (op c b)) / D)) + (d j / D) ^ 2) = 0
          by linear_combination key)).resolve_left (mul_ne_zero (he0 a) (he0 b))
  · have key := h.sum_s_mul_s (x a) j
    rw [hsum, P.dual_eq, if_neg (P.ne a)] at key
    simp only [hS, hSj] at key
    have hsumeq : ∑ c, S (x a) j / d j * (S (x c) j / d j)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D))
          * (S (x c) j / d j * (d j / D))
        = S (x a) j / d j * (d j / D) * ∑ c, S (x (op a c)) j / d j
          * (d (x (op a c)) / D) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        linear_combination (S (x a) j / d j * (d j / D)
          * (S (x (op a c)) j / d j * (d (x (op a c)) / D))) * he c
    rw [hsumeq] at key
    exact (mul_eq_zero.mp (show S (x a) j / d j * (d j / D)
        * (∑ c, S (x (op a c)) j / d j * (d (x (op a c)) / D) + S j j / D) = 0
        by linear_combination key)).resolve_left (mul_ne_zero (he0 a) hφ)
  · have key := h.sum_s_mul_s j j
    rw [hsum, P.dual_eq, if_pos rfl] at key
    simp only [hjS, hSj] at key
    have hsumeq : ∑ c, S (x c) j / d j * (d j / D) * (S (x c) j / d j * (d j / D))
        = 4 * (d j / D) ^ 2 := by
      rw [Finset.sum_congr rfl fun c _ => show S (x c) j / d j * (d j / D)
          * (S (x c) j / d j * (d j / D)) = (d j / D) ^ 2 by
        linear_combination ((d j / D) ^ 2) * he c]
      simp
    rw [hsumeq] at key
    linear_combination key

/-- The entries of the group-Hankel matrix are real. -/
private theorem conj_hankel (P : IsFourOrbit h op x j τ) (a : Fin 4) :
    conj (S (x a) j / d j * (d (x a) / D)) = S (x a) j / d j * (d (x a) / D) := by
  rw [map_mul, map_div₀, map_div₀, h.conj_S, P.dual_eq, h.conj_dim, h.conj_dim, h.conj_D]

/-- The corner of the bordered matrix is real. -/
private theorem conj_corner (P : IsFourOrbit h op x j τ) : conj (S j j / D) = S j j / D := by
  rw [map_div₀, h.conj_S, P.dual_eq, h.conj_D]

/-- The entries of the group-Hankel matrix are not zero. -/
private theorem hankel_ne_zero (P : IsFourOrbit h op x j τ) (a : Fin 4) :
    S (x a) j / d j * (d (x a) / D) ≠ 0 := by
  refine mul_ne_zero (fun e => ?_) (div_ne_zero (h.pre.hd _) h.D_ne_zero)
  have h1 := P.div_dim_mul_self a
  rw [e, mul_zero] at h1
  exact zero_ne_one h1

/-- The automorphism `τ a` translates the entries of the group-Hankel matrix, divided by the
entry at the unit, by `a`. -/
private theorem map_hankel_div (P : IsFourOrbit h op x j τ) (a b : Fin 4) :
    τ a (S (x b) j / d j * (d (x b) / D) / (S (x 0) j / d j * (d (x 0) / D)))
      = S (x (op a b)) j / d j * (d (x (op a b)) / D) / (S (x a) j / d j * (d (x a) / D)) := by
  have hD := h.D_ne_zero
  have hdj := h.pre.hd j
  have hda := h.pre.hd (x a)
  have hw0 : S (x 0) j / d j * (d (x 0) / D) = 1 / D := by
    rw [P.zero, h.pre.hsymm one j, h.pre.hone, h.pre.hd1, div_self hdj, one_mul]
  have hσd := h.galois_dim_eq_div (h.galois_perm (τ a)) (x b)
  rw [P.act_one] at hσd
  have hσe : τ a (S (x b) j / d j) = S (x b) j / d j := by
    rcases mul_self_eq_one_iff.mp (P.div_dim_mul_self b) with e | e <;> rw [e] <;> simp
  have he0 : S (x a) j / d j ≠ 0 := fun e => by
    have h1 := P.div_dim_mul_self a
    rw [e, mul_zero] at h1
    exact zero_ne_one h1
  have h1 : S (x b) j / d j * (d (x b) / D) / (1 / D) = S (x b) j / d j * d (x b) := by
    field_simp
  have hSaj : S (x a) j ≠ 0 := fun e => he0 (by rw [e, zero_div])
  rw [hw0, ← P.div_dim_mul_div_dim_mul a b, h1, map_mul, hσe, hσd, h.pre.hsymm (x b) (x a)]
  field_simp

/-- The square of a field automorphism translates the four twists. -/
private theorem exists_map_map_twist (P : IsFourOrbit h op x j τ) (σ : ℂ ≃+* ℂ) :
    ∃ c, ∀ b, σ (σ (θ (x b) / γ)) = θ (x (op b c)) / γ := by
  rcases exists_eq_or_eq P.card P.inj P.ne (h.perm σ one) with ⟨c, hc⟩ | e
  · refine ⟨c, fun b => ?_⟩
    have h2 := DFunLike.congr_fun (h.perm_comm σ (τ b)) one
    simp only [Equiv.Perm.mul_apply] at h2
    rw [h.galois_perm_twist σ (x b), ← P.act_one b, h2, hc, P.act]
  · exact absurd ((h.perm σ).injective (e.trans (P.fix σ).symm)) (P.zero ▸ P.ne 0)

/-- The square of the automorphism `τ a` translates the four twists by `a`. -/
private theorem map_map_twist (P : IsFourOrbit h op x j τ) (a b : Fin 4) :
    τ a (τ a (θ (x b) / γ)) = θ (x (op a b)) / γ := by
  rw [h.galois_perm_twist, P.act]

/-- The Galois permutations do not act on the four images of the unit as a cyclic group. -/
private theorem false_of_add (P : IsFourOrbit h (· + ·) x j τ) : False := by
  have H := P.isBorderedHankel
  have T := P.map_map_twist
  have hφ : d j / D ≠ 0 := div_ne_zero (h.pre.hd j) h.D_ne_zero
  have e10 : τ 1 (τ 1 (θ (x 0) / γ)) = θ (x 1) / γ := T 1 0
  have e11 : τ 1 (τ 1 (θ (x 1) / γ)) = θ (x 2) / γ := T 1 1
  have e12 : τ 1 (τ 1 (θ (x 2) / γ)) = θ (x 3) / γ := T 1 2
  by_cases h1 : θ (x 1) / γ = θ (x 0) / γ
  · have h2 : θ (x 2) / γ = θ (x 0) / γ := by rw [← e11, h1, e10, h1]
    have h3 : θ (x 3) / γ = θ (x 0) / γ := by rw [← e12, h2, e10, h1]
    exact H.false_of_const h1 h2 h3
  by_cases h2 : θ (x 2) / γ = θ (x 0) / γ
  · have h3 : θ (x 3) / γ = θ (x 1) / γ := by rw [← e12, h2, e10]
    by_cases h1' : θ (x 1) / γ = -(θ (x 0) / γ)
    · have h6 : (θ (x 0) / γ) ^ 6 = 1 := H.pow_six_of_alternating h1' h2 (h3.trans h1')
      have h24 : (θ (x 0) / γ) ^ 24 = 1 := by
        rw [show 24 = 6 * 4 from rfl, pow_mul, h6, one_pow]
      exact h1 (e10.symm.trans (Complex.apply_apply_eq_of_pow_twentyFour_eq_one h24 (τ 1)))
    · exact H.false_of_pair P.conj_hankel P.conj_corner (fun a => h.conj_twist_div (x a)) h2 h3
        h1 h1'
  · have h8 : ∀ φ : ℂ ≃+* ℂ, (φ ^ 8) (θ (x 0) / γ) = θ (x 0) / γ := fun φ => by
      obtain ⟨c, hc⟩ := P.exists_map_map_twist φ
      have e : (φ ^ 8) (θ (x 0) / γ) = φ (φ (φ (φ (φ (φ (φ (φ (θ (x 0) / γ)))))))) := rfl
      have hc4 : ∀ c : Fin 4, 0 + c + c + c + c = 0 := by decide
      rw [e, hc, hc, hc, hc, hc4]
    obtain ⟨m, hm, hpow⟩ := h.exists_twist_div_pow_eq_one (x 0)
    have h480 := Complex.pow_eq_one_of_forall_ringEquiv_pow_eight hm hpow h8
    have e4 : (τ 1 ^ 4) (θ (x 0) / γ) = θ (x 2) / γ := by
      have e : (τ 1 ^ 4) (θ (x 0) / γ) = τ 1 (τ 1 (τ 1 (τ 1 (θ (x 0) / γ)))) := rfl
      rw [e, e10, e11]
    rcases Complex.ringAut_pow_four_apply_eq_or_eq_neg (τ 1) h480 with e | e
    · exact h2 (e4.symm.trans e)
    · have h2' : θ (x 2) / γ = -(θ (x 0) / γ) := e4.symm.trans e
      have h3' : θ (x 3) / γ = -(θ (x 1) / γ) := by rw [← e12, h2', map_neg, map_neg, e10]
      exact H.false_of_neg hφ h2' h3'

/-- The Galois permutations do not act on the four images of the unit as a Klein four-group
when the twist of `x 1` is the twist of the unit or its negative. -/
private theorem false_of_kleinAdd_aux (P : IsFourOrbit h kleinAdd x j τ)
    (hcase : θ (x 1) / γ = θ (x 0) / γ ∨ θ (x 1) / γ = -(θ (x 0) / γ)) : False := by
  have H := P.isBorderedHankel
  have T := P.map_map_twist
  have hφ : d j / D ≠ 0 := div_ne_zero (h.pre.hd j) h.D_ne_zero
  have ht0 : θ (x 0) / γ ≠ 0 := div_ne_zero (h.pre.hθ0 _) h.gamma_ne_zero
  have ht2 : θ (x 2) / γ ≠ 0 := div_ne_zero (h.pre.hθ0 _) h.gamma_ne_zero
  have e20 : τ 2 (τ 2 (θ (x 0) / γ)) = θ (x 2) / γ := T 2 0
  have e21 : τ 2 (τ 2 (θ (x 1) / γ)) = θ (x 3) / γ := T 2 1
  have e22 : τ 2 (τ 2 (θ (x 2) / γ)) = θ (x 0) / γ := T 2 2
  rcases hcase with h1 | h1
  · have h3 : θ (x 3) / γ = θ (x 2) / γ := by rw [← e21, h1, e20]
    by_cases h2 : θ (x 2) / γ = θ (x 0) / γ
    · obtain ⟨hw13, hw02⟩ := H.klein_of_const h1 h2 (h3.trans h2)
      have key : τ 1 (S (x 2) j / d j * (d (x 2) / D) / (S (x 0) j / d j * (d (x 0) / D)))
          = S (x 3) j / d j * (d (x 3) / D) / (S (x 1) j / d j * (d (x 1) / D)) :=
        P.map_hankel_div 1 2
      rw [← hw13, div_self (P.hankel_ne_zero 1), map_eq_one_iff _ (τ 1).injective,
        div_eq_one_iff_eq (P.hankel_ne_zero 0)] at key
      exact hw02 key.symm
    by_cases h2' : θ (x 2) / γ = -(θ (x 0) / γ)
    · exact H.klein_false_of_neg_pair h1 h2' (h3.trans h2')
    · have hq : (θ (x 2) / γ) ^ 2 + θ (x 2) / γ * (θ (x 0) / γ) + (θ (x 0) / γ) ^ 2 = 0 :=
        H.klein_of_pair h1 h3 h2 h2'
      have hz3 : (θ (x 2) / γ / (θ (x 0) / γ)) ^ 3 = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ht0)]
        linear_combination (θ (x 2) / γ - θ (x 0) / γ) * hq
      have hz24 : (θ (x 2) / γ / (θ (x 0) / γ)) ^ 24 = 1 := by
        rw [show 24 = 3 * 8 from rfl, pow_mul, hz3, one_pow]
      have hz := Complex.apply_apply_eq_of_pow_twentyFour_eq_one hz24 (τ 2)
      rw [map_div₀, map_div₀, e22, e20, div_eq_div_iff ht2 ht0] at hz
      rcases mul_eq_zero.mp (show (θ (x 2) / γ - θ (x 0) / γ) * (θ (x 2) / γ + θ (x 0) / γ) = 0
        by linear_combination -hz) with e | e
      · exact h2 (sub_eq_zero.mp e)
      · exact h2' (eq_neg_of_add_eq_zero_left e)
  · have h3 : θ (x 3) / γ = -(θ (x 2) / γ) := by rw [← e21, h1, map_neg, map_neg, e20]
    exact H.klein_false_of_neg hφ h1 h3

/-- The nonzero elements of the Klein four-group can be renamed. -/
private theorem swap (P : IsFourOrbit h kleinAdd x j τ) {c : Fin 4} (hc : c ≠ 0) :
    IsFourOrbit h kleinAdd (x ∘ Equiv.swap 1 c) j (τ ∘ Equiv.swap 1 c) := by
  have hk : ∀ c a b : Fin 4, c ≠ 0 →
      kleinAdd (Equiv.swap 1 c a) (Equiv.swap 1 c b) = Equiv.swap 1 c (kleinAdd a b) := by
    decide
  have h0 : ∀ c : Fin 4, c ≠ 0 → Equiv.swap 1 c 0 = 0 := by decide
  have hz : ∀ a : Fin 4, kleinAdd a 0 = a := by decide
  refine ⟨P.card, P.inj.comp (Equiv.swap 1 c).injective, ?_, fun a => P.ne _, P.fix,
    fun a b => ?_, hz⟩
  · rw [Function.comp_apply, h0 c hc, P.zero]
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, P.act, hk c a b hc]

/-- The Galois permutations do not act on the four images of the unit as a Klein
four-group. -/
private theorem false_of_kleinAdd (P : IsFourOrbit h kleinAdd x j τ) : False := by
  by_cases hex : ∃ c : Fin 4, c ≠ 0
      ∧ (θ (x c) / γ = θ (x 0) / γ ∨ θ (x c) / γ = -(θ (x 0) / γ))
  · obtain ⟨c, hc, hcase⟩ := hex
    have h0 : ∀ c : Fin 4, c ≠ 0 → Equiv.swap 1 c 0 = 0 := by decide
    refine (P.swap hc).false_of_kleinAdd_aux ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, h0 c hc]
    exact hcase
  · have T := P.map_map_twist
    have ht0 : θ (x 0) / γ ≠ 0 := div_ne_zero (h.pre.hθ0 _) h.gamma_ne_zero
    have hne : ∀ c : Fin 4, c ≠ 0 → θ (x c) / γ ≠ θ (x 0) / γ ∧ θ (x c) / γ ≠ -(θ (x 0) / γ) :=
      fun c hc => ⟨fun e => hex ⟨c, hc, Or.inl e⟩, fun e => hex ⟨c, hc, Or.inr e⟩⟩
    have h4 : ∀ φ : ℂ ≃+* ℂ, (φ ^ 4) (θ (x 0) / γ) = θ (x 0) / γ := fun φ => by
      obtain ⟨c, hc⟩ := P.exists_map_map_twist φ
      have e : (φ ^ 4) (θ (x 0) / γ) = φ (φ (φ (φ (θ (x 0) / γ)))) := rfl
      have hc2 : ∀ c : Fin 4, kleinAdd (kleinAdd 0 c) c = 0 := by decide
      rw [e, hc, hc, hc2]
    obtain ⟨m, hm, hpow⟩ := h.exists_twist_div_pow_eq_one (x 0)
    have h240 := Complex.pow_eq_one_of_forall_ringEquiv_pow_four hm hpow h4
    have e10 : τ 1 (τ 1 (θ (x 0) / γ)) = θ (x 1) / γ := T 1 0
    have e11 : τ 1 (τ 1 (θ (x 1) / γ)) = θ (x 0) / γ := T 1 1
    have e12 : τ 1 (τ 1 (θ (x 2) / γ)) = θ (x 3) / γ := T 1 2
    have e20 : τ 2 (τ 2 (θ (x 0) / γ)) = θ (x 2) / γ := T 2 0
    rcases Complex.forall_map_map_eq_or_exists_map_map_eq_neg h240 with hall | ⟨σ, hσ⟩
    · have e1 : θ (x 1) / γ = (θ (x 0) / γ) ^ 49 := by
        rcases hall (τ 1) with e | e
        · exact absurd (e10.symm.trans e) (hne 1 (by decide)).1
        · exact e10.symm.trans e
      have e2 : θ (x 2) / γ = (θ (x 0) / γ) ^ 49 := by
        rcases hall (τ 2) with e | e
        · exact absurd (e20.symm.trans e) (hne 2 (by decide)).1
        · exact e20.symm.trans e
      rw [e2, ← e1, e11] at e12
      exact (hne 3 (by decide)).1 e12.symm
    · obtain ⟨c, hc⟩ := P.exists_map_map_twist σ
      have hk : ∀ c : Fin 4, kleinAdd 0 c = c := by decide
      have e := (hc 0).symm.trans hσ
      rw [hk] at e
      by_cases hc0 : c = 0
      · subst hc0
        exact ht0 (by linear_combination e / 2)
      · exact (hne c hc0).2 e

end IsFourOrbit

section Orbit

omit [Fintype I] [DecidableEq I] in
/-- Four labels, no two of them equal, as an injective family. -/
private theorem injective_of_ne {a b c e : I} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) : Function.Injective ![a, b, c, e] := by
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp_all

omit [DecidableEq I] in
/-- Five labels, no two of them equal, exhaust five labels. -/
private theorem eq_or_of_card_eq_five (hcard : Fintype.card I = 5) {a b c e f : I} (hab : a ≠ b)
    (hac : a ≠ c) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hef : e ≠ f) (y : I) :
    y = a ∨ y = b ∨ y = c ∨ y = e ∨ y = f := by
  rcases exists_eq_or_eq hcard (injective_of_ne hab hac hae hbc hbe hce) (j := f)
    (fun i => by fin_cases i <;> simpa) y with ⟨i, hi⟩ | hy
  · fin_cases i <;> simp_all
  · exact Or.inr (Or.inr (Or.inr (Or.inr hy)))

omit [DecidableEq I] in
/-- Four labels do not exhaust five labels. -/
private theorem exists_notMem (hcard : Fintype.card I = 5) (s : Finset I) (hs : s.card ≤ 4) :
    ∃ y, y ∉ s := by
  have h1 : s.card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ, hcard]
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  exact ⟨y, hy⟩

variable (h : IsCongruenceData N dual one S d θ D γ)

/-- A Galois permutation does not permute the unit and three further labels cyclically when
the fifth label is fixed by every Galois permutation. -/
private theorem false_of_cycle (hcard : Fintype.card I = 5) {j a b c : I} {ρ : ℂ ≃+* ℂ}
    (hfix : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j) (h1 : h.perm ρ one = a) (h2 : h.perm ρ a = b)
    (h3 : h.perm ρ b = c) (h4 : h.perm ρ c = one) (hab : one ≠ a) (hac : one ≠ b)
    (hae : one ≠ c) (hbc : a ≠ b) (hbe : a ≠ c) (hce : b ≠ c) (hj0 : one ≠ j) (hj1 : a ≠ j)
    (hj2 : b ≠ j) (hj3 : c ≠ j) : False := by
  have P : IsFourOrbit h (· + ·) ![one, a, b, c] j ![1, ρ, ρ * ρ, ρ * ρ * ρ] := by
    refine ⟨hcard, injective_of_ne hab hac hae hbc hbe hce, rfl, fun i => ?_, hfix,
      fun i k => ?_, fun i => add_zero i⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases k <;> simp [map_mul, Equiv.Perm.mul_apply, h1, h2, h3, h4]
  exact P.false_of_add

/-- Two Galois permutations do not permute the unit and three further labels as the Klein
four-group does when the fifth label is fixed by every Galois permutation. -/
private theorem false_of_klein (hcard : Fintype.card I = 5) {j a b c : I} {ρ₁ ρ₂ : ℂ ≃+* ℂ}
    (hfix : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j) (h10 : h.perm ρ₁ one = a) (h11 : h.perm ρ₁ a = one)
    (h12 : h.perm ρ₁ b = c) (h13 : h.perm ρ₁ c = b) (h20 : h.perm ρ₂ one = b)
    (h21 : h.perm ρ₂ a = c) (h22 : h.perm ρ₂ b = one) (h23 : h.perm ρ₂ c = a) (hab : one ≠ a)
    (hac : one ≠ b) (hae : one ≠ c) (hbc : a ≠ b) (hbe : a ≠ c) (hce : b ≠ c) (hj0 : one ≠ j)
    (hj1 : a ≠ j) (hj2 : b ≠ j) (hj3 : c ≠ j) : False := by
  have hz : ∀ a : Fin 4, kleinAdd a 0 = a := by decide
  have P : IsFourOrbit h kleinAdd ![one, a, b, c] j ![1, ρ₁, ρ₂, ρ₁ * ρ₂] := by
    refine ⟨hcard, injective_of_ne hab hac hae hbc hbe hce, rfl, fun i => ?_, hfix,
      fun i k => ?_, hz⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases k <;>
        simp [kleinAdd, map_mul, Equiv.Perm.mul_apply, h10, h11, h12, h13, h20, h21, h22, h23]
  exact P.false_of_kleinAdd

/-- The images of the unit under the Galois permutations are not all the labels but one. -/
private theorem false_of_orbit (hcard : Fintype.card I = 5) {j : I}
    (horbit : ∀ y, y ≠ j → ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y)
    (hjn : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ j) : False := by
  have hone : one ≠ j := fun e => hjn 1 (by rw [map_one, Equiv.Perm.one_apply, e])
  have hcomm : ∀ (σ τ : ℂ ≃+* ℂ) (y : I), h.perm σ (h.perm τ y) = h.perm τ (h.perm σ y) :=
    fun σ τ y => by
      have h1 := DFunLike.congr_fun (h.perm_comm σ τ) y
      simpa only [Equiv.Perm.mul_apply] using h1
  -- the Galois permutations preserve the images of the unit and fix the fifth label
  have hstab : ∀ (σ : ℂ ≃+* ℂ) (y : I), y ≠ j → h.perm σ y ≠ j := fun σ y hy e => by
    obtain ⟨τ, rfl⟩ := horbit y hy
    exact hjn (σ * τ) (by rw [map_mul, Equiv.Perm.mul_apply, e])
  have hfix : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j := fun σ => by
    by_contra hne
    refine hstab σ⁻¹ _ hne ?_
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  -- a Galois permutation that fixes an image of the unit fixes the unit
  have hfree : ∀ (σ : ℂ ≃+* ℂ) (y : I), y ≠ j → h.perm σ y = y → h.perm σ one = one :=
    fun σ y hy e => by
      obtain ⟨τ, rfl⟩ := horbit y hy
      exact (h.perm τ).injective ((hcomm τ σ one).trans e)
  by_cases hZ : ∃ ρ : ℂ ≃+* ℂ, h.perm ρ (h.perm ρ one) ≠ one
  · -- some Galois permutation permutes the four images of the unit cyclically
    obtain ⟨ρ, hρ⟩ := hZ
    have hinj := (h.perm ρ).injective
    have h01 : one ≠ h.perm ρ one := fun e => hρ (by rw [← e, ← e])
    have h02 : one ≠ h.perm ρ (h.perm ρ one) := fun e => hρ e.symm
    have h12 : h.perm ρ one ≠ h.perm ρ (h.perm ρ one) := fun e => h01 (hinj e)
    have h13 : h.perm ρ one ≠ h.perm ρ (h.perm ρ (h.perm ρ one)) := fun e => h02 (hinj e)
    have h23 : h.perm ρ (h.perm ρ one) ≠ h.perm ρ (h.perm ρ (h.perm ρ one)) :=
      fun e => h12 (hinj e)
    have hj1 : h.perm ρ one ≠ j := hstab ρ _ hone
    have hj2 : h.perm ρ (h.perm ρ one) ≠ j := hstab ρ _ hj1
    have hj3 : h.perm ρ (h.perm ρ (h.perm ρ one)) ≠ j := hstab ρ _ hj2
    have h03 : one ≠ h.perm ρ (h.perm ρ (h.perm ρ one)) := fun e => by
      obtain ⟨y, hy⟩ := exists_notMem hcard {one, h.perm ρ one, h.perm ρ (h.perm ρ one), j}
        Finset.card_le_four
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      obtain ⟨hy0, hy1, hy2, hyj⟩ := hy
      refine h01 (hfree ρ y hyj ?_).symm
      rcases eq_or_of_card_eq_five hcard h01 h02 (Ne.symm hy0) hone h12 (Ne.symm hy1) hj1
        (Ne.symm hy2) hj2 hyj (h.perm ρ y) with e' | e' | e' | e' | e'
      · exact absurd (hinj (e'.trans e)) hy2
      · exact absurd (hinj e') hy0
      · exact absurd (hinj e') hy1
      · exact e'
      · exact absurd e' (hstab ρ y hyj)
    have h40 : h.perm ρ (h.perm ρ (h.perm ρ (h.perm ρ one))) = one := by
      rcases eq_or_of_card_eq_five hcard h01 h02 h03 hone h12 h13 hj1 h23 hj2 hj3
        (h.perm ρ (h.perm ρ (h.perm ρ (h.perm ρ one)))) with e' | e' | e' | e' | e'
      · exact e'
      · exact absurd (hinj e').symm h03
      · exact absurd (hinj (hinj e')).symm h02
      · exact absurd (hinj (hinj (hinj e'))).symm h01
      · exact absurd e' (hstab ρ _ hj3)
    exact h.false_of_cycle hcard hfix rfl rfl rfl h40 h01 h02 h03 h12 h13 h23 hone hj1 hj2 hj3
  · -- every Galois permutation exchanges the unit with its image
    have hK : ∀ ρ : ℂ ≃+* ℂ, h.perm ρ (h.perm ρ one) = one := fun ρ =>
      not_not.mp fun hn => hZ ⟨ρ, hn⟩
    obtain ⟨a, ha⟩ := exists_notMem hcard {one, j} (Finset.card_le_two.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨ha0, haj⟩ := ha
    obtain ⟨b, hb⟩ := exists_notMem hcard {one, a, j} (Finset.card_le_three.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨hb0, hba, hbj⟩ := hb
    obtain ⟨ρ₁, h10⟩ := horbit a haj
    obtain ⟨ρ₂, h20⟩ := horbit b hbj
    have hinj := (h.perm ρ₁).injective
    have h11 : h.perm ρ₁ a = one := by rw [← h10, hK]
    have h22 : h.perm ρ₂ b = one := by rw [← h20, hK]
    have h21 : h.perm ρ₂ a = h.perm ρ₁ b := by rw [← h10, ← h20, hcomm]
    have h13 : h.perm ρ₁ (h.perm ρ₁ b) = b := by rw [← h20, hcomm ρ₁ ρ₂, hcomm ρ₁ ρ₂, hK]
    have h23 : h.perm ρ₂ (h.perm ρ₁ b) = a := by rw [hcomm, h22, h10]
    have h0c : one ≠ h.perm ρ₁ b := fun e => hba (hinj (h11.trans e)).symm
    have hac : a ≠ h.perm ρ₁ b := fun e => hb0 (hinj (h10.trans e)).symm
    have hbc : b ≠ h.perm ρ₁ b := fun e => ha0 (h10.symm.trans (hfree ρ₁ b hbj e.symm))
    exact h.false_of_klein hcard hfix h10 h11 rfl h13 h20 h21 h22 h23 (Ne.symm ha0) (Ne.symm hb0)
      h0c (Ne.symm hba) hac hbc hone haj hbj (hstab ρ₁ b hbj)

end Orbit

open Classical in
/-- The images of the unit of modular data with Galois symmetry on five labels under the Galois
permutations are not four labels. -/
theorem false_of_card_orbit_one_eq_four (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5)
    (horb : (Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y).card = 4) : False := by
  have hc : ((Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y)ᶜ).card = 1 := by
    rw [Finset.card_compl, hcard, horb]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hmem : ∀ y, y ∈ (Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y)ᶜ ↔ y = j :=
    fun y => by rw [hj, Finset.mem_singleton]
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact h.false_of_orbit hcard (fun y hy => not_not.mp fun hn => hy ((hmem y).mp hn))
    fun τ e => (hmem j).mpr rfl ⟨τ, e⟩

end ModularData.IsCongruenceData
