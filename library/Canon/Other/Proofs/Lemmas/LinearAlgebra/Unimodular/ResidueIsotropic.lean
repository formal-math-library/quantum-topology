import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.DiagonalRepresentation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The residue form of a representative of a unimodular form is isotropic

If a unimodular integral form is stably congruent over `ℚ` to a diagonal form with entries `a` and
`p a`, `a` prime to `p`, then the form with the coefficients `a` of the entries `p a` has an
isotropic vector modulo `p`. The lattice of the unimodular form meets the dual of the diagonal
lattice outside the lattice localised at `p`; such a point gives the vector.

## Main results

* `Canon.StablyRepresents.exists_isotropic_residue`
-/

namespace Canon

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A rational matrix has a non-zero multiple with integral entries. -/
theorem exists_smul_eq_map_intCast (Q : Matrix κ κ ℚ) :
    ∃ (N : ℤ) (Q₀ : Matrix κ κ ℤ), N ≠ 0 ∧ Q₀.map (Int.castRingHom ℚ) = (N : ℚ) • Q := by
  let N : ℤ := ∏ x : κ × κ, ((Q x.1 x.2).den : ℤ)
  let Q₀ : Matrix κ κ ℤ :=
    of fun i k => (Q i k).num * ∏ x ∈ Finset.univ.erase (i, k), ((Q x.1 x.2).den : ℤ)
  refine ⟨N, Q₀, Finset.prod_ne_zero_iff.2 fun x _ => by exact_mod_cast (Q x.1 x.2).den_ne_zero, ?_⟩
  ext i k
  simp only [N, Q₀, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Int.cast_mul,
    Int.cast_prod, Int.cast_natCast]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, k)), ← Rat.mul_den_eq_num (Q i k)]
  ring

/-- Over a lattice `ℤ^κ` with a unimodular form, diagonal in the rational basis `P` with entries
`d`, some vector has integral products with the basis and a coordinate that `m` does not make
integral, unless every `d j` divides `m ^ 2`. -/
theorem exists_pole_vector {G : Matrix κ κ ℤ} (hu : IsUnit G.det) {P Q : Matrix κ κ ℚ}
    (hPQ : P * Q = 1) {d : κ → ℤ} (hd : ∀ i, d i ≠ 0)
    (hc : Pᵀ * G.map (Int.castRingHom ℚ) * P = diagonal fun i => (d i : ℚ)) (m : ℤ) (j : κ)
    (hm : ¬d j ∣ m ^ 2) :
    ∃ x : κ → ℚ, (∃ y : κ → ℤ, P *ᵥ x = fun i => (y i : ℚ)) ∧
      (∀ i, ∃ y : ℤ, (d i : ℚ) * x i = y) ∧ ∃ i, ∀ y : ℤ, (m : ℚ) * x i ≠ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, Q₀, hN, hQ₀⟩ := exists_smul_eq_map_intCast Q
  have hN' : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN
  -- the lattice spanned by the columns of `Q` and the unit vectors, scaled by `N`
  let f : ((κ → ℤ) × (κ → ℤ)) →ₗ[ℤ] (κ → ℤ) :=
    Q₀.mulVecLin.coprod (N • LinearMap.id)
  let W := LinearMap.range f
  have hNW : ∀ u : κ → ℤ, N • u ∈ W := fun u => ⟨(0, u), by simp [f]⟩
  have hrank : Module.finrank ℤ W = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le W).trans_eq (Module.finrank_fintype_fun_eq_card ℤ)) ?_
    refine (Module.finrank_fintype_fun_eq_card ℤ).symm.trans_le
      (LinearMap.finrank_le_finrank_of_injective
        (f := LinearMap.codRestrict W (N • LinearMap.id) hNW) ?_)
    intro u v h
    exact smul_right_injective (κ → ℤ) hN (congrArg Subtype.val h)
  let b : Module.Basis κ ℤ W :=
    (Module.finBasisOfFinrankEq ℤ W hrank).reindex (Fintype.equivFin κ).symm
  let C : Matrix κ κ ℤ := of fun i k => (b k : κ → ℤ) i
  have hC : ∀ w : W, (w : κ → ℤ) = C *ᵥ (fun k => b.repr w k) := fun w => by
    conv_lhs => rw [← b.sum_repr w]
    ext i
    simp only [C, mulVec, dotProduct, of_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the unit vectors and the columns of `Q₀` in this basis
  let R : Matrix κ κ ℤ := of fun k i => b.repr ⟨N • Pi.single i 1, hNW _⟩ k
  let S : Matrix κ κ ℤ := of fun k i =>
    b.repr ⟨Q₀ *ᵥ Pi.single i 1, (Pi.single i 1, 0), by simp [f]⟩ k
  have hCR : C * R = N • (1 : Matrix κ κ ℤ) := by
    ext i k
    have := congrFun (hC ⟨N • Pi.single k 1, hNW _⟩) i
    simp only [Pi.smul_apply, Pi.single_apply] at this
    rw [Matrix.smul_apply, one_apply]
    exact this.symm
  have hCS : C * S = Q₀ := by
    ext i k
    have := congrFun (hC ⟨Q₀ *ᵥ Pi.single k 1, (Pi.single k 1, 0), by simp [f]⟩) i
    exact this.symm.trans (congrFun (mulVec_single_one Q₀ k) i)
  let c : Matrix κ κ ℤ → Matrix κ κ ℚ := fun M => M.map (Int.castRingHom ℚ)
  have hcR : c C * c R = (N : ℚ) • (1 : Matrix κ κ ℚ) := by
    rw [← Matrix.map_mul, hCR]
    ext i k
    rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  have hRC : c R * c C = (N : ℚ) • (1 : Matrix κ κ ℚ) := by
    have h1 : c C * ((N : ℚ)⁻¹ • c R) = 1 := by
      rw [Matrix.mul_smul, hcR, smul_smul, inv_mul_cancel₀ hN', one_smul]
    rw [mul_eq_one_comm, Matrix.smul_mul] at h1
    simpa [smul_smul, hN'] using congrArg ((N : ℚ) • ·) h1
  have hRQ : c R * Q = c S := by
    have : c R * c Q₀ = (N : ℚ) • c S := by
      rw [← hCS, show c (C * S) = c C * c S from Matrix.map_mul, ← Matrix.mul_assoc, hRC,
        Matrix.smul_mul, Matrix.one_mul]
    rw [show c Q₀ = (N : ℚ) • Q from hQ₀, Matrix.mul_smul] at this
    simpa [smul_smul, hN'] using congrArg ((N : ℚ)⁻¹ • ·) this
  -- the dual vectors have integral products, so `m` makes them integral
  have hdiv : ∀ i k, d k ∣ m * R i k := by
    intro i k
    have hPx : ∃ y : κ → ℤ, P *ᵥ (fun k => (R i k : ℚ) / d k) = fun l => (y l : ℚ) := by
      refine ⟨G⁻¹ *ᵥ fun l => S i l, ?_⟩
      set x : κ → ℚ := fun k => (R i k : ℚ) / d k with hx
      have h1 : Qᵀ * (diagonal fun l => (d l : ℚ)) = G.map (Int.castRingHom ℚ) * P := by
        rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hPQ, transpose_one,
          Matrix.one_mul]
      have h2 : (G.map (Int.castRingHom ℚ)) *ᵥ (P *ᵥ x) = fun l => (S i l : ℚ) := by
        rw [mulVec_mulVec, ← h1, ← mulVec_mulVec, mulVec_transpose]
        funext l
        rw [show (S i l : ℚ) = (c R * Q) i l by rw [hRQ]; rfl]
        simp only [vecMul, dotProduct, mulVec_diagonal, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [hx, c, map_apply, eq_intCast]
        rw [mul_div_cancel₀ _ (Int.cast_ne_zero.2 (hd r))]
      have h3 := congrArg ((G⁻¹).map (Int.castRingHom ℚ) *ᵥ ·) h2
      rw [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul G hu, Matrix.map_one _ (map_zero _)
        (map_one _), one_mulVec] at h3
      rw [h3]
      funext l
      simp [mulVec, dotProduct]
    obtain ⟨y, hy⟩ := hcon (fun k => (R i k : ℚ) / d k) hPx (fun k => ⟨R i k, by
      rw [mul_div_cancel₀ _ (Int.cast_ne_zero.2 (hd k))]⟩) k
    rw [mul_div_assoc', div_eq_iff (Int.cast_ne_zero.2 (hd k))] at hy
    refine ⟨y, ?_⟩
    rw [mul_comm (d k)]
    exact_mod_cast hy
  -- the lattice therefore holds `m e_j / d j`
  choose z hz using fun k => hdiv k j
  obtain ⟨⟨y, u⟩, hyu⟩ : ∃ w, f w = C *ᵥ z := by
    have : (C *ᵥ z : κ → ℤ) = ((∑ k, z k • b k : W) : κ → ℤ) := by
      ext i; simp [C, mulVec, dotProduct, mul_comm]
    rw [this]
    exact LinearMap.mem_range.1 (∑ k, z k • b k : W).2
  have hl : ∀ i, (Q *ᵥ fun k => (y k : ℚ)) i =
      (if i = j then (m : ℚ) / d j else 0) - u i := by
    intro i
    have h1 : (C *ᵥ z) i * d j = if i = j then m * N else 0 := by
      have : C *ᵥ (fun k => d j * z k) = fun l => m * (C * R) l j := by
        funext l
        simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← hz k]; ring
      have h := congrFun this i
      rw [hCR, Matrix.smul_apply, one_apply] at h
      rw [show (C *ᵥ z) i * d j = (C *ᵥ fun k => d j * z k) i by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring, h]
      split_ifs <;> simp
    have h2 : (C *ᵥ z) i = (Q₀ *ᵥ y) i + N * u i := by rw [← hyu]; simp [f]
    have h3 : ((Q₀ *ᵥ y) i : ℚ) = N * (Q *ᵥ fun k => (y k : ℚ)) i := by
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hQ₀ i) k
      simp only [map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    have h4 : ((N : ℚ) * ((Q *ᵥ fun k => (y k : ℚ)) i + u i)) * d j =
        if i = j then (m : ℚ) * N else 0 := by
      rw [mul_add, ← h3, show ((Q₀ *ᵥ y) i : ℚ) + N * u i = ((C *ᵥ z) i : ℤ) by
        rw [h2]; push_cast; ring]
      exact_mod_cast h1
    have hdj : (d j : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hd j)
    split_ifs at h4 ⊢ with hij
    · field_simp
      exact mul_left_cancel₀ hN' (by linear_combination h4)
    · rw [mul_assoc, mul_eq_zero, mul_eq_zero] at h4
      simp only [hN', hdj, or_false, false_or] at h4
      linarith
  obtain ⟨w, hw⟩ := hcon (Q *ᵥ fun k => (y k : ℚ)) ⟨y, by rw [mulVec_mulVec, hPQ, one_mulVec]⟩
    (fun i => ⟨(if i = j then m else 0) - d i * u i, by
      rw [hl i]
      by_cases hij : i = j
      · subst hij
        simp [mul_sub, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (hd i) : (d i : ℚ) ≠ 0)]
      · simp [hij]⟩) j
  rw [hl j, if_pos rfl, mul_sub, mul_div_assoc', sub_eq_iff_eq_add,
    div_eq_iff (Int.cast_ne_zero.2 (hd j))] at hw
  refine hm ⟨w + m * u j, ?_⟩
  have : (m : ℚ) ^ 2 = (d j : ℚ) * (w + m * u j) := by linear_combination hw
  exact_mod_cast this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the entries divisible by `p`, in a representative of a unimodular form,
have an isotropic vector modulo `p`. -/
theorem StablyRepresents.exists_isotropic_residue {A : Matrix ι ι ℤ} (hu : IsUnit A.det)
    {s : Multiset ℤ} (h : StablyRepresents A s) {p : ℕ} (hp : p.Prime)
    (hs : ∀ x ∈ s, IsSmoothBelow p x ∨ ∃ a, IsSmoothBelow p a ∧ x = p * a)
    (hbig : ∃ x ∈ s, (p : ℤ) ∣ x) :
    ∃ (B : Multiset (ℤ × ZMod p)) (S : Multiset ℤ), (∀ x ∈ B, IsSmoothBelow p x.1) ∧
      (∀ x ∈ S, IsSmoothBelow p x) ∧ s = B.map (fun x => (p : ℤ) * x.1) + S ∧
      (∃ x ∈ B, x.2 ≠ 0) ∧ (B.map fun x => (x.1 : ZMod p) * x.2 ^ 2).sum = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, e, he, d, hd, P, Q, hPQ, -, hc⟩ := h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsm : ∀ {x : ℤ}, IsSmoothBelow p x → ¬(p : ℤ) ∣ x := fun hx hd =>
    absurd (Nat.mem_smoothNumbers'.1 hx p hp (Int.natCast_dvd.1 hd)) (lt_irrefl p)
  have hmem : ∀ i, d i ∈ s := fun i => hd ▸ Multiset.mem_map_of_mem d (Finset.mem_univ i)
  let a : ι ⊕ Fin k → ℤ := fun i => if (p : ℤ) ∣ d i then d i / p else d i
  have ha : ∀ i, IsSmoothBelow p (a i) ∧ d i = (if (p : ℤ) ∣ d i then (p : ℤ) else 1) * a i := by
    intro i
    rcases hs _ (hmem i) with h | ⟨b, hb, hdb⟩
    · simp [a, hsm h, h]
    · simp [a, hdb, Int.mul_ediv_cancel_left _ hp0, hb]
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    rw [(ha i).2]
    exact mul_ne_zero (by split_ifs <;> first | exact hp0 | exact one_ne_zero) (ha i).1.ne_zero
  let M : ℤ := ∏ i, a i
  have hM : ¬(p : ℤ) ∣ M := by
    rw [Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp)]
    exact fun ⟨i, _, hi⟩ => hsm (ha i).1 hi
  obtain ⟨x₀, hx₀, hpx₀⟩ := hbig
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (hd.symm ▸ hx₀)
  have hG : IsUnit (fromBlocks A 0 0 (diagonal e)).det := by
    rw [det_fromBlocks_zero₂₁, det_diagonal]
    exact hu.mul (IsUnit.prod_iff.2 fun i _ => he i)
  obtain ⟨x, ⟨v, hv⟩, hy, i₀, hi₀⟩ := exists_pole_vector hG hPQ hd0 hc M j fun hdiv =>
    hM (((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (hpx₀.trans hdiv)))
  choose y hy using hy
  -- the pole is at a multiple of `p`
  have hMa : ∀ i, a i ∣ M := fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have hi : (p : ℤ) ∣ d i₀ ∧ ¬(p : ℤ) ∣ y i₀ := by
    obtain ⟨t, ht⟩ := hMa i₀
    have hd' := (ha i₀).2
    have hx' : x i₀ = y i₀ / d i₀ := by
      rw [← hy i₀, mul_div_cancel_left₀ _ (by exact_mod_cast hd0 i₀)]
    have ha' : (a i₀ : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha i₀).1.ne_zero
    by_cases hpd : (p : ℤ) ∣ d i₀
    · refine ⟨hpd, fun ⟨w, hw⟩ => hi₀ (t * w) ?_⟩
      rw [if_pos hpd] at hd'
      rw [hx', hd', hw, ht]
      push_cast
      have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    · exfalso
      refine hi₀ (t * y i₀) ?_
      rw [if_neg hpd, one_mul] at hd'
      rw [hx', hd', ht]
      push_cast
      field_simp
  -- the square of the vector is integral
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, ∑ i, (y i : ℚ) ^ 2 / d i = Z := by
    refine ⟨v ⬝ᵥ (fromBlocks A 0 0 (diagonal e)) *ᵥ v, ?_⟩
    have h1 := congrArg (fun M => x ⬝ᵥ M *ᵥ x) hc
    simp only [← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, hv] at h1
    have h2 : x ⬝ᵥ (diagonal fun i => (d i : ℚ)) *ᵥ x = ∑ i, (y i : ℚ) ^ 2 / d i := by
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hy i]
      field_simp [hd0 i]
    rw [← h2, ← h1]
    simp [dotProduct, mulVec]
  let c : ι ⊕ Fin k → ZMod p := fun i => (y i : ZMod p) / (a i : ZMod p)
  have ha0 : ∀ i, (a i : ZMod p) ≠ 0 := fun i => by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hsm (ha i).1
  let big := Finset.univ.filter fun i => (p : ℤ) ∣ d i
  refine ⟨big.val.map fun i => (a i, c i),
    (Finset.univ.filter fun i => ¬(p : ℤ) ∣ d i).val.map a, ?_, ?_, ?_, ⟨(a i₀, c i₀), ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (ha i).1
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (ha i).1
  · rw [← hd, Multiset.map_map, Finset.filter_val, Finset.filter_val]
    conv_lhs => rw [← Multiset.filter_add_not (fun i => (p : ℤ) ∣ d i) Finset.univ.val,
      Multiset.map_add]
    congr 1
    · refine Multiset.map_congr rfl fun i hi => ?_
      rw [(ha i).2, if_pos (Multiset.mem_filter.1 hi).2]; rfl
    · refine Multiset.map_congr rfl fun i hi => ?_
      rw [(ha i).2, if_neg (Multiset.mem_filter.1 hi).2, one_mul]
  · exact Multiset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.1⟩)
  · exact div_ne_zero (by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hi.2) (ha0 i₀)
  · rw [Multiset.map_map]
    show ∑ i ∈ big, (a i : ZMod p) * c i ^ 2 = 0
    choose t ht using hMa
    have key : ∑ i, (if (p : ℤ) ∣ d i then 1 else (p : ℤ)) * (t i * y i ^ 2) = p * M * Z := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_sum, Int.cast_mul, Int.cast_mul, ← hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd' := (ha i).2
      have ha' : (a i : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha i).1.ne_zero
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hpd : (p : ℤ) ∣ d i
      · rw [if_pos hpd] at hd' ⊢
        rw [hd', ht i]; push_cast; field_simp
      · rw [if_neg hpd, one_mul] at hd'
        rw [if_neg hpd, hd', ht i]; push_cast; field_simp
    have key' := congrArg (Int.cast : ℤ → ZMod p) key
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      Int.cast_pow] at key'
    refine (mul_eq_zero.1 (?_ : (M : ZMod p) * _ = 0)).resolve_left
      (by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hM)
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Eq.trans ?_ key'
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpd : (p : ℤ) ∣ d i
    · rw [if_pos hpd, if_pos hpd, Int.cast_one, one_mul, ht i, Int.cast_mul]
      simp only [c, div_pow]
      field_simp [ha0 i]
    · simp [hpd]

end Canon
