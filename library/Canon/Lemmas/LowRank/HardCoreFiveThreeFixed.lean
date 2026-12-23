import Canon.Lemmas.Algebra.RootOfUnityOrder
import Canon.Lemmas.LowRank.DoublyBorderedHankel
import Canon.Lemmas.LowRank.GaloisFixed

/-!
# Modular data of rank five: a Galois three-cycle and two fixed labels

Let `N, S, d, θ` be modular data with Galois symmetry on five labels, let a Galois permutation
permute the unit and two further labels cyclically, and let every Galois permutation fix the
two remaining labels `u` and `v`.  Then all labels are self-dual, and after the change of the
signs of the rows and columns of `S / D` by the signs `S x u / d u` this matrix is a
group-Hankel matrix on the three images of the unit, bordered by two constant columns, so that
`ModularData.IsDoublyBorderedHankel` holds.  The relations of the modular group make the twists
of `u` and `v` equal and sixth roots of unity, and the sum of the three other twists an integer
multiple `n` of them with `2 * n = 3 - y ^ 2 - z ^ 2` for two integers `y`, `z`.  The squares
of the field automorphisms permute these three twists, so their sum is zero or of square norm
two, or they are equal, and each case is contradictory:
`ModularData.IsCongruenceData.false_of_three_cycle_of_forall_perm_eq`.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The sum of two squares of integers is not three. -/
private theorem sq_add_sq_ne_three (y z : ℤ) : y ^ 2 + z ^ 2 ≠ 3 := by
  intro e
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg z]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg z]
  have hz1 : -1 ≤ z := by nlinarith [sq_nonneg y]
  have hz2 : z ≤ 1 := by nlinarith [sq_nonneg y]
  interval_cases y <;> interval_cases z <;> omega

/-- The square of an integer is not two. -/
private theorem sq_ne_two (n : ℤ) : n ^ 2 ≠ 2 := by
  intro e
  have h1 : -1 ≤ n := by nlinarith
  have h2 : n ≤ 1 := by nlinarith
  interval_cases n <;> omega

/-- The images of the unit under the Galois permutations are the three labels `x a`, on which
the field automorphisms `τ a` act by the addition of `Fin 3`, and the two remaining labels `u`
and `v` are fixed by every Galois permutation. -/
private structure IsThreeOrbit (h : IsCongruenceData N dual one S d θ D γ) (x : Fin 3 → I)
    (u v : I) (τ : Fin 3 → ℂ ≃+* ℂ) : Prop where
  card : Fintype.card I = 5
  inj : Function.Injective x
  zero : x 0 = one
  ne_left : ∀ a, x a ≠ u
  ne_right : ∀ a, x a ≠ v
  ne : u ≠ v
  fix_left : ∀ σ : ℂ ≃+* ℂ, h.perm σ u = u
  fix_right : ∀ σ : ℂ ≃+* ℂ, h.perm σ v = v
  act : ∀ a b, h.perm (τ a) (x b) = x (a + b)

namespace IsThreeOrbit

variable {h : IsCongruenceData N dual one S d θ D γ} {x : Fin 3 → I} {u v : I}
  {τ : Fin 3 → ℂ ≃+* ℂ}

/-- The three labels and the two further ones exhaust the five labels. -/
private theorem bijective_snoc (P : IsThreeOrbit h x u v τ) :
    Function.Bijective (Fin.snoc (Fin.snoc x u : Fin 4 → I) v : Fin 5 → I) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [P.card]⟩
  refine Fin.snoc_injective_iff.mpr ⟨Fin.snoc_injective_iff.mpr ⟨P.inj, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    exact P.ne_left a ha
  · rintro ⟨a, ha⟩
    induction a using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at ha
      exact P.ne ha
    | cast a =>
      rw [Fin.snoc_castSucc] at ha
      exact P.ne_right a ha

/-- Every label is one of the three labels or one of the two further ones. -/
private theorem exists_eq_or (P : IsThreeOrbit h x u v τ) (y : I) :
    (∃ a, y = x a) ∨ y = u ∨ y = v := by
  obtain ⟨i, rfl⟩ := P.bijective_snoc.2 y
  induction i using Fin.lastCases with
  | last => exact Or.inr (Or.inr (Fin.snoc_last _ _))
  | cast i =>
    rw [Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl (Fin.snoc_last _ _))
    | cast a => exact Or.inl ⟨a, Fin.snoc_castSucc _ _ _⟩

/-- A sum over the five labels, split into the three labels and the two further ones. -/
private theorem sum_eq (P : IsThreeOrbit h x u v τ) (f : I → ℂ) :
    ∑ i, f i = ∑ a, f (x a) + f u + f v := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ P.bijective_snoc) f, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [Equiv.ofBijective_apply, Fin.snoc_castSucc, Fin.snoc_last]

/-- The permutation of the labels by the automorphism `τ a` carries the unit label to `x a`. -/
private theorem act_one (P : IsThreeOrbit h x u v τ) (a : Fin 3) : h.perm (τ a) one = x a := by
  have h1 := P.act a 0
  rwa [P.zero, add_zero] at h1

/-- All labels are self-dual. -/
private theorem dual_eq (P : IsThreeOrbit h x u v τ) (y : I) : dual y = y := by
  have h1 : ∀ y, dual y = h.perm starRingAut y := fun y => by rw [h.perm_starRingAut]; rfl
  rcases P.exists_eq_or y with ⟨a, rfl⟩ | rfl | rfl
  · have h2 : h.perm starRingAut (h.perm starRingAut one) = one := by
      rw [← h1, ← h1, h.pre.hdual]
    obtain ⟨c, hc⟩ : ∃ c, h.perm starRingAut one = x c := by
      rcases P.exists_eq_or (h.perm starRingAut one) with hc | e | e
      · exact hc
      · exact absurd ((h.perm starRingAut).injective (e.trans (P.fix_left _).symm))
          (P.zero ▸ P.ne_left 0)
      · exact absurd ((h.perm starRingAut).injective (e.trans (P.fix_right _).symm))
          (P.zero ▸ P.ne_right 0)
    have h3 := DFunLike.congr_fun (h.perm_comm starRingAut (τ c)) one
    simp only [Equiv.Perm.mul_apply] at h3
    rw [P.act_one, hc, P.act, ← hc, h2, ← P.zero] at h3
    have key : ∀ c : Fin 3, 0 = c + c → c = 0 := by decide
    have hc0 : c = 0 := key c (P.inj h3)
    have h5 := DFunLike.congr_fun (h.perm_comm starRingAut (τ a)) one
    simp only [Equiv.Perm.mul_apply] at h5
    rw [h1, ← P.act_one a, h5, hc, hc0, P.zero]
  · rw [h1, P.fix_left]
  · rw [h1, P.fix_right]

/-- The value at `x a` of the character of a fixed label is a sign. -/
private theorem div_dim_mul_self (P : IsThreeOrbit h x u v τ) {j : I}
    (hj : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j) (a : Fin 3) :
    S (x a) j / d j * (S (x a) j / d j) = 1 := by
  have h1 := h.div_dim_perm_one_mul_self (τ a) (hj (τ a))
  rwa [P.act_one] at h1

/-- After the change of signs by the character of a fixed label, the entry of `S / D` at `x a`
and `x b` depends on `a + b` only. -/
private theorem div_dim_mul_div_dim_mul (P : IsThreeOrbit h x u v τ) {j : I}
    (hj : ∀ σ : ℂ ≃+* ℂ, h.perm σ j = j) (a b : Fin 3) :
    S (x a) j / d j * (S (x b) j / d j) * (S (x a) (x b) / D)
      = S (x (a + b)) j / d j * (d (x (a + b)) / D) := by
  have h1 := h.div_dim_mul_div_dim_mul_perm (τ a) (hj (τ a)) (x b)
  rwa [P.act_one, P.act] at h1

/-- The characters of the two fixed labels agree at the three labels. -/
private theorem div_dim_right (P : IsThreeOrbit h x u v τ) (a : Fin 3) :
    S (x a) v / d v = S (x a) u / d u := by
  have hu := P.div_dim_mul_self P.fix_left
  have hv := P.div_dim_mul_self P.fix_right
  have hu0 : S (x 0) u / d u = 1 := by
    rw [P.zero, h.pre.hsymm one u, h.pre.hone, div_self (h.pre.hd u)]
  have hv0 : S (x 0) v / d v = 1 := by
    rw [P.zero, h.pre.hsymm one v, h.pre.hone, div_self (h.pre.hd v)]
  have hd2 : d (x 2) / D ≠ 0 := div_ne_zero (h.pre.hd _) h.D_ne_zero
  have hd0 : d (x 0) / D ≠ 0 := div_ne_zero (h.pre.hd _) h.D_ne_zero
  have u11 := P.div_dim_mul_div_dim_mul P.fix_left 1 1
  have v11 := P.div_dim_mul_div_dim_mul P.fix_right 1 1
  have u12 := P.div_dim_mul_div_dim_mul P.fix_left 1 2
  have v12 := P.div_dim_mul_div_dim_mul P.fix_right 1 2
  rw [show (1 : Fin 3) + 1 = 2 from rfl] at u11 v11
  rw [show (1 : Fin 3) + 2 = 0 from rfl, hu0] at u12
  rw [show (1 : Fin 3) + 2 = 0 from rfl, hv0] at v12
  have hu1 := hu 1
  have hu2 := hu 2
  have hv1 := hv 1
  have hv2 := hv 2
  have e2 : S (x 2) v / d v = S (x 2) u / d u := by grind
  have e1 : S (x 1) v / d v = S (x 1) u / d u := by grind
  fin_cases a
  · exact hv0.trans hu0.symm
  · exact e1
  · exact e2

/-- After the change of signs, the matrix `S / D` and the twists satisfy the relations of the
modular group in the form of a doubly bordered group-Hankel matrix. -/
private theorem isDoublyBorderedHankel (P : IsThreeOrbit h x u v τ) :
    IsDoublyBorderedHankel (fun a => S (x a) u / d u * (d (x a) / D)) (fun a => θ (x a) / γ)
      (d u / D) (d v / D) (S u u / D) (S u v / D) (S v v / D) (θ u / γ) (θ v / γ) := by
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hdu := h.pre.hd u
  have hdv := h.pre.hd v
  have hθ := h.pre.hθ0
  have he := P.div_dim_mul_self P.fix_left
  -- the signs
  obtain ⟨ε, hεx, hεu, hεv⟩ :
      ∃ ε : I → ℂ, (∀ a, ε (x a) = S (x a) u / d u) ∧ ε u = 1 ∧ ε v = 1 := by
    refine ⟨fun i => if i = u ∨ i = v then 1 else S i u / d u, fun a => ?_, ?_, ?_⟩
    · exact if_neg (not_or.mpr ⟨P.ne_left a, P.ne_right a⟩)
    · exact if_pos (Or.inl rfl)
    · exact if_pos (Or.inr rfl)
  have hε : ∀ i, ε i * ε i = 1 := fun i => by
    rcases P.exists_eq_or i with ⟨a, rfl⟩ | rfl | rfl
    · rw [hεx, he]
    · rw [hεu, mul_one]
    · rw [hεv, mul_one]
  -- the entries after the change of signs
  have hS : ∀ a c, ε (x a) * ε (x c) * (S (x a) (x c) / D)
      = S (x (a + c)) u / d u * (d (x (a + c)) / D) := fun a c => by
    rw [hεx, hεx, P.div_dim_mul_div_dim_mul P.fix_left]
  have hSu : ∀ a, ε (x a) * ε u * (S (x a) u / D) = d u / D := fun a => by
    have h1 : S (x a) u / D = S (x a) u / d u * (d u / D) := by field_simp
    rw [hεx, hεu, mul_one, h1, ← mul_assoc, he, one_mul]
  have huS : ∀ a, ε u * ε (x a) * (S u (x a) / D) = d u / D := fun a => by
    rw [h.pre.hsymm u (x a), mul_comm (ε u), hSu]
  have hSv : ∀ a, ε (x a) * ε v * (S (x a) v / D) = d v / D := fun a => by
    have h1 : S (x a) v / D = S (x a) v / d v * (d v / D) := by field_simp
    rw [hεx, hεv, mul_one, h1, P.div_dim_right, ← mul_assoc, he, one_mul]
  have hvS : ∀ a, ε v * ε (x a) * (S v (x a) / D) = d v / D := fun a => by
    rw [h.pre.hsymm v (x a), mul_comm (ε v), hSv]
  have hvu : S v u = S u v := h.pre.hsymm v u
  have hsum := P.sum_eq
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_, ?_, ?_, fun a b => ?_, ?_, ?_, ?_⟩
  · have key := h.sum_sign_mul_s_mul_t_mul_s hε (x a) (x b)
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSu, huS, hSv, hvS] at key
    have h1 := hθ (x a)
    have h2 := hθ (x b)
    rw [show ∑ c, S (x (a + c)) u / d u * (d (x (a + c)) / D) * (θ (x c) / γ)
          * (S (x (c + b)) u / d u * (d (x (c + b)) / D)) + (d u / D) ^ 2 * (θ u / γ)
          + (d v / D) ^ 2 * (θ v / γ)
        = (θ (x a) / γ)⁻¹ * (θ (x b) / γ)⁻¹ * (S (x (a + b)) u / d u * (d (x (a + b)) / D))
        by linear_combination key]
    field_simp
  · have key := h.sum_sign_mul_s_mul_t_mul_s hε (x a) u
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSu, hSv] at key
    rw [hεu, hεv, ← sum_mul, hvu] at key
    have h1 := hθ (x a)
    have h2 := hθ u
    rw [show d u / D * ∑ c, S (x (a + c)) u / d u * (d (x (a + c)) / D) * (θ (x c) / γ)
          + d u / D * (θ u / γ) * (S u u / D) + d v / D * (θ v / γ) * (S u v / D)
        = (θ (x a) / γ)⁻¹ * (θ u / γ)⁻¹ * (d u / D) by linear_combination key]
    field_simp
  · have key := h.sum_sign_mul_s_mul_t_mul_s hε (x a) v
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSu, hSv] at key
    rw [hεu, hεv, ← sum_mul] at key
    have h1 := hθ (x a)
    have h2 := hθ v
    rw [show d v / D * ∑ c, S (x (a + c)) u / d u * (d (x (a + c)) / D) * (θ (x c) / γ)
          + d u / D * (θ u / γ) * (S u v / D) + d v / D * (θ v / γ) * (S v v / D)
        = (θ (x a) / γ)⁻¹ * (θ v / γ)⁻¹ * (d v / D) by linear_combination key]
    field_simp
  · have key := h.sum_sign_mul_s_mul_t_mul_s hε u u
    rw [hsum, P.dual_eq] at key
    simp only [hSu, huS] at key
    rw [hεu, hεv, ← sum_mul, ← mul_sum, hvu] at key
    have h2 := hθ u
    rw [show (d u / D) ^ 2 * ∑ c, θ (x c) / γ + (S u u / D) ^ 2 * (θ u / γ)
          + (S u v / D) ^ 2 * (θ v / γ)
        = (θ u / γ)⁻¹ * (θ u / γ)⁻¹ * (S u u / D) by linear_combination key]
    field_simp
  · have key := h.sum_sign_mul_s_mul_t_mul_s hε u v
    rw [hsum, P.dual_eq] at key
    simp only [huS, hSv] at key
    rw [hεu, hεv, ← sum_mul, ← mul_sum] at key
    have h1 := hθ u
    have h2 := hθ v
    rw [show d u / D * (d v / D) * ∑ c, θ (x c) / γ + S u u / D * (S u v / D) * (θ u / γ)
          + S u v / D * (S v v / D) * (θ v / γ)
        = (θ u / γ)⁻¹ * (θ v / γ)⁻¹ * (S u v / D) by linear_combination key]
    field_simp
  · have key := h.sum_sign_mul_s_mul_s hε (x a) (x b)
    rw [hsum, P.dual_eq] at key
    simp only [hS, hSu, huS, hSv, hvS] at key
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hεx, he] at key
      rw [if_pos rfl]
      linear_combination key
    · rw [if_neg fun e => hab (P.inj e), mul_zero] at key
      rw [if_neg hab]
      linear_combination key
  · have key := h.sum_sign_mul_s_mul_s hε u u
    rw [hsum, P.dual_eq, if_pos rfl] at key
    simp only [hSu, huS] at key
    rw [hεu, hεv, hvu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
    push_cast at key
    linear_combination key
  · have key := h.sum_sign_mul_s_mul_s hε u v
    rw [hsum, P.dual_eq, if_neg P.ne, mul_zero] at key
    simp only [huS, hSv] at key
    rw [hεu, hεv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
    push_cast at key
    linear_combination key
  · have key := h.sum_sign_mul_s_mul_s hε v v
    rw [hsum, P.dual_eq, if_pos rfl] at key
    simp only [hSv, hvS] at key
    rw [hεu, hεv, hvu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
    push_cast at key
    linear_combination key

/-- The square of a field automorphism translates the three twists. -/
private theorem exists_map_map_twist (P : IsThreeOrbit h x u v τ) (σ : ℂ ≃+* ℂ) :
    ∃ c, ∀ b, σ (σ (θ (x b) / γ)) = θ (x (b + c)) / γ := by
  obtain ⟨c, hc⟩ : ∃ c, h.perm σ one = x c := by
    rcases P.exists_eq_or (h.perm σ one) with hc | e | e
    · exact hc
    · exact absurd ((h.perm σ).injective (e.trans (P.fix_left σ).symm)) (P.zero ▸ P.ne_left 0)
    · exact absurd ((h.perm σ).injective (e.trans (P.fix_right σ).symm)) (P.zero ▸ P.ne_right 0)
  refine ⟨c, fun b => ?_⟩
  have h2 := DFunLike.congr_fun (h.perm_comm σ (τ b)) one
  simp only [Equiv.Perm.mul_apply] at h2
  rw [h.galois_perm_twist σ (x b), ← P.act_one b, h2, hc, P.act]

/-- The square of the automorphism `τ a` translates the three twists by `a`. -/
private theorem map_map_twist (P : IsThreeOrbit h x u v τ) (a b : Fin 3) :
    τ a (τ a (θ (x b) / γ)) = θ (x (a + b)) / γ := by
  rw [h.galois_perm_twist, P.act]

/-- The Galois permutations do not act in this way. -/
private theorem false (P : IsThreeOrbit h x u v τ) : False := by
  have H := P.isDoublyBorderedHankel
  have hD := h.D_ne_zero
  have hdu := h.pre.hd u
  have hdv := h.pre.hd v
  have hφ : d u / D ≠ 0 := div_ne_zero hdu hD
  have hψ : d v / D ≠ 0 := div_ne_zero hdv hD
  have htu : θ u / γ ≠ 0 := div_ne_zero (h.pre.hθ0 u) h.gamma_ne_zero
  -- the integers of the corner
  obtain ⟨X, hX⟩ := h.exists_int_eq_div_dim P.fix_left u
  obtain ⟨Y, hY⟩ := h.exists_int_eq_div_dim P.fix_left v
  obtain ⟨Z, hZ⟩ := h.exists_int_eq_div_dim P.fix_right u
  have hp : S u u / D = X * (d u / D) := by
    rw [← hX]
    field_simp
  have hq : S u v / D = Y * (d u / D) := by
    rw [← hY, h.pre.hsymm v u]
    field_simp
  have hq' : S u v / D = Z * (d v / D) := by
    rw [← hZ]
    field_simp
  -- the twist of `u` is a sixth root of unity
  have h3 := H.twist_cube_eq hφ hψ hp hq'
  have h6 : (θ u / γ) ^ 6 = 1 := by
    have hc : conj ((θ u / γ) ^ 3) = (θ u / γ) ^ 3 := by
      rw [h3, map_mul, map_sub, map_intCast, map_intCast, map_div₀, h.conj_dim, h.conj_D]
    rw [map_pow, h.conj_twist_div, inv_pow] at hc
    rw [show 6 = 3 + 3 from rfl, pow_add]
    nth_rewrite 1 [← hc]
    exact inv_mul_cancel₀ (pow_ne_zero 3 htu)
  have hT := H.sum_twist_eq hφ hψ hp hq' h6
  have hc : (2 : ℂ) * X * Z = Z ^ 2 - Y ^ 2 - 3 := H.corner_eq hφ hψ hp hq hq'
  have hcZ : 2 * X * Z = Z ^ 2 - Y ^ 2 - 3 := by exact_mod_cast hc
  -- the squares of the field automorphisms on the three twists
  have e10 : τ 1 (τ 1 (θ (x 0) / γ)) = θ (x 1) / γ := P.map_map_twist 1 0
  have e11 : τ 1 (τ 1 (θ (x 1) / γ)) = θ (x 2) / γ := P.map_map_twist 1 1
  have h6' : ∀ σ : ℂ ≃+* ℂ, σ (σ (σ (σ (σ (σ (θ (x 0) / γ)))))) = θ (x 0) / γ := fun σ => by
    obtain ⟨c, hc⟩ := P.exists_map_map_twist σ
    have hc3 : ∀ c : Fin 3, 0 + c + c + c = 0 := by decide
    rw [hc, hc, hc, hc3]
  have hτ : ∀ σ : ℂ ≃+* ℂ, σ (σ (θ (x 0) / γ)) = θ (x 0) / γ
      ∨ σ (σ (θ (x 0) / γ)) = θ (x 1) / γ ∨ σ (σ (θ (x 0) / γ)) = θ (x 2) / γ := fun σ => by
    obtain ⟨c, hc⟩ := P.exists_map_map_twist σ
    rw [hc, zero_add]
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases Complex.add_add_eq_zero_or_mul_eq_two_of_orbit (h.exists_twist_div_pow_eq_one (x 0))
    e10 e11 h6' hτ with e | e | e
  · -- the three twists are equal
    have e2 : θ (x 2) / γ = θ (x 0) / γ := by rw [← e11, e, e10, e]
    exact H.false_of_const hφ e e2
  · -- the sum of the three twists is zero
    rw [hT] at e
    have hn : (3 : ℂ) + Z * (X - Z) = 0 := (mul_eq_zero.mp e).resolve_right htu
    have hnZ : 3 + Z * (X - Z) = 0 := by exact_mod_cast hn
    exact sq_add_sq_ne_three Y Z (by linear_combination hcZ - 2 * hnZ)
  · -- the sum of the three twists has square norm two
    have hT' := congrArg conj hT
    simp only [map_add, map_mul, map_sub, map_intCast, map_ofNat, h.conj_twist_div] at hT'
    rw [hT, hT'] at e
    have h1 := mul_inv_cancel₀ htu
    have hn : ((3 : ℂ) + Z * (X - Z)) ^ 2 = 2 := by
      linear_combination e - (3 + Z * (X - Z)) ^ 2 * h1
    exact sq_ne_two (3 + Z * (X - Z)) (by exact_mod_cast hn)

end IsThreeOrbit

/-- On five labels, no Galois permutation permutes the unit and two further labels cyclically
when every Galois permutation fixes the two remaining labels. -/
theorem false_of_three_cycle_of_forall_perm_eq (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) {σ : ℂ ≃+* ℂ} {x y u v : I} (hx : x ≠ one) (hy : y ≠ one)
    (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y) (hv1 : v ≠ one) (hvx : v ≠ x)
    (hvy : v ≠ y) (huv : u ≠ v) (h1 : h.perm σ one = x) (h2 : h.perm σ x = y)
    (h3 : h.perm σ y = one) (hu : ∀ τ : ℂ ≃+* ℂ, h.perm τ u = u)
    (hv : ∀ τ : ℂ ≃+* ℂ, h.perm τ v = v) : False := by
  have P : IsThreeOrbit h ![one, x, y] u v ![1, σ, σ * σ] := by
    refine ⟨hcard, fun i k hik => ?_, rfl, fun a => ?_, fun a => ?_, huv, hu, hv, fun a b => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp_all
    · fin_cases a <;> simp [Ne.symm hu1, Ne.symm hux, Ne.symm huy]
    · fin_cases a <;> simp [Ne.symm hv1, Ne.symm hvx, Ne.symm hvy]
    · fin_cases a <;> fin_cases b <;> simp [map_mul, Equiv.Perm.mul_apply, h1, h2, h3]
  exact P.false

end ModularData.IsCongruenceData
