/-
Standard coordinates for the Cartan data of the symplectic and the orthogonal Lie algebras.
-/
import Canon.Lemmas.Hopf.FRT.VectorRep.Roots
import Canon.Lemmas.Tilting.Vector.Coordinates

/-!
# Standard coordinates in the types `B`, `C` and `D`

* `ClassicalSeries.apply_eq_of_simpleRoot_dotProduct`: the short vectors that have nonnegative dot
  products with the simple roots.
* `StandardCoordinates.ofSeries`: the standard coordinates of a Cartan datum with the Cartan matrix
  of type `B_n`, `C_n` or `D_n`.
* `StandardCoordinates.ofSeries_weight_injective`: a vector is determined by its weight.
* `StandardCoordinates.eq_single_of_isDominant`: the first basis vector `ε_0` is the only unit
  vector with a dominant weight.
-/

open Matrix

/-- A short vector with decreasing nonnegative coordinates has its first coordinates `1` and the
others `0`. -/
theorem apply_eq_of_antitone_of_dotProduct_lt_four {n : ℕ} {v : Fin n → ℤ} (ha : Antitone v)
    (h0 : ∀ l, 0 ≤ v l) (h4 : v ⬝ᵥ v < 4) (l : Fin n) :
    v l = if (l : ℤ) < v ⬝ᵥ v then 1 else 0 := by
  have h1 : ∀ l, v l = 0 ∨ v l = 1 := fun l => by
    have h := Finset.single_le_sum (f := fun l => v l * v l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ l)
    have h2 : v l * v l < 4 := lt_of_le_of_lt h h4
    have h3 := h0 l
    have h5 : v l < 2 := by nlinarith
    omega
  have hcard : v ⬝ᵥ v = (Finset.univ.filter fun l => v l = 1).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h1 l with h | h <;> simp [h]
  rw [hcard]
  rcases h1 l with h | h
  · rw [h, if_neg]
    have hsub : (Finset.univ.filter fun l => v l = 1) ⊆ Finset.Iio l := fun m hm => by
      rw [Finset.mem_Iio]
      by_contra! hlm
      have := ha hlm
      have := (Finset.mem_filter.1 hm).2
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · rw [h, if_pos]
    have hsub : Finset.Iic l ⊆ (Finset.univ.filter fun l => v l = 1) := fun m hm => by
      have := ha (Finset.mem_Iic.1 hm)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h1 m).resolve_left (by omega)⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

namespace ClassicalSeries

variable {S : ClassicalSeries} {n : ℕ}

/-- A vector has decreasing coordinates when its dot products with the simple roots are
nonnegative. -/
theorem antitone_of_simpleRoot_dotProduct (hS : S ≠ A) {v : Fin n → ℤ}
    (hv : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ v) : Antitone v := by
  rcases n with _ | n
  · exact fun l => l.elim0
  · refine Fin.antitone_iff_succ_le.2 fun k => ?_
    have h := hv ⟨k, by rw [rank_eq hS]; omega⟩
    rw [simpleRoot_dotProduct_of_lt (by simp)] at h
    exact sub_nonneg.1 h

/-- A vector has nonnegative coordinates when its dot products with the simple roots are
nonnegative, and in type `D` its square length is less than its dimension. -/
theorem nonneg_of_simpleRoot_dotProduct (hS : S ≠ A) {v : Fin n → ℤ}
    (hv : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ v) (hD : S = D → 2 ≤ n ∧ v ⬝ᵥ v < n) (l : Fin n) :
    0 ≤ v l := by
  have ha := antitone_of_simpleRoot_dotProduct hS hv
  have hl := l.isLt
  have hn : n - 1 < n := by omega
  have hi : n - 1 + 1 = n := by omega
  refine le_trans ?_ (ha (show l ≤ ⟨n - 1, hn⟩ from Fin.le_def.2 (by simp; omega)))
  have h := hv ⟨n - 1, by rwa [rank_eq hS]⟩
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
  · rw [simpleRoot_dotProduct_last (Or.inl rfl) hi] at h
    simpa using h
  · rw [simpleRoot_dotProduct_last (Or.inr rfl) hi] at h
    simpa using h
  · obtain ⟨hn2, hlt⟩ := hD rfl
    rw [simpleRoot_dotProduct_fork rfl hi hn2] at h
    by_contra! hneg
    refine absurd hlt (not_lt.2 ?_)
    have h1 : ∀ m, 1 ≤ v m * v m := fun m => by
      rcases eq_or_ne m ⟨n - 1, hn⟩ with rfl | hm
      · nlinarith
      · have hm' : (m : ℕ) ≠ n - 1 := fun h => hm (Fin.ext h)
        have h2 := ha (show m ≤ ⟨n - 1 - 1, by omega⟩ from Fin.le_def.2 (by simp; omega))
        have h3 : 1 ≤ v m := by simp only at h; omega
        nlinarith
    have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h1 m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    exact h2

/-- The coordinates of a vector of square length at most `3` that has nonnegative dot products with
the simple roots. -/
theorem apply_eq_of_simpleRoot_dotProduct (hS : S ≠ A) {v : Fin n → ℤ}
    (hv : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ v) (hD : S = D → 2 ≤ n ∧ v ⬝ᵥ v < n) (h4 : v ⬝ᵥ v < 4)
    (l : Fin n) : v l = if (l : ℤ) < v ⬝ᵥ v then 1 else 0 :=
  apply_eq_of_antitone_of_dotProduct_lt_four (antitone_of_simpleRoot_dotProduct hS hv)
    (nonneg_of_simpleRoot_dotProduct hS hv hD) h4 l

/-- The square lengths of the simple roots along the chain. -/
theorem simpleRoot_dotProduct_self_of_lt {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n) :
    S.simpleRoot n i ⬝ᵥ S.simpleRoot n i = 2 := by
  rw [simpleRoot_dotProduct_of_lt hi, simpleRoot_of_lt hi, simpleRoot_of_lt hi]
  simp

/-- The square length of the last simple root. -/
theorem simpleRoot_dotProduct_self_last (hS : S ≠ A) (hn : S.minParam ≤ n) {i : Fin (S.rank n)}
    (hi : (i : ℕ) + 1 = n) :
    S.simpleRoot n i ⬝ᵥ S.simpleRoot n i = if S = B then 1 else if S = .C then 4 else 2 := by
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
  · rw [simpleRoot_dotProduct_last (Or.inl rfl) hi, simpleRoot_last hS hi]
    simp [hi]
  · rw [simpleRoot_dotProduct_last (Or.inr rfl) hi, simpleRoot_last hS hi]
    simp [hi]
  · rw [simpleRoot_dotProduct_fork rfl hi hn, simpleRoot_last hS hi, simpleRoot_last hS hi]
    have hn2 : 2 ≤ n := hn
    simp (disch := omega) [if_pos]

/-- The square lengths of the simple roots. -/
theorem simpleRoot_dotProduct_self (hS : S ≠ A) (hn : S.minParam ≤ n) (i : Fin (S.rank n)) :
    S.simpleRoot n i ⬝ᵥ S.simpleRoot n i =
      if (i : ℕ) + 1 = n then (if S = B then 1 else if S = .C then 4 else 2) else 2 := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (lt_of_rankIndex hS i)) with hi | hi
  · rw [if_neg hi.ne, simpleRoot_dotProduct_self_of_lt hi]
  · rw [if_pos hi, simpleRoot_dotProduct_self_last hS hn hi]

end ClassicalSeries

namespace QuantumGroup.CartanDatum.StandardCoordinates

open ClassicalSeries (B D eq_B_or_C_or_D)

variable {S : ClassicalSeries} {n : ℕ}

/-- The symmetrizers divide the scaled dot products with the simple roots. -/
theorem d_dvd_scale_mul_dotProduct (hS : S ≠ .A) (hn : S.minParam ≤ n) (i : Fin (S.rank n))
    (v : Fin n → ℤ) :
    ((S.cartanDatum n).d i : ℤ) ∣ S.scale * (S.simpleRoot n i ⬝ᵥ v) := by
  have hil := ClassicalSeries.lt_of_rankIndex hS i
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
    · refine Dvd.dvd.mul_right ?_ _
      simp only [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        if_neg (show ¬ (i : ℕ) + 1 = n by omega)]
      rfl
    · simp [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        show (i : ℕ) + 1 = n from hi]
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
    · simp [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        show ¬ (i : ℕ) + 1 = n by omega]
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi]
      simp [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer, show (i : ℕ) + 1 = n from hi,
        ClassicalSeries.scale]
  · exact one_dvd _

variable {C : CartanDatum (Fin (S.rank n))}

/-- Standard coordinates for a Cartan datum with the Cartan matrix of type `B_n`, `C_n` or `D_n`. -/
def ofSeries (hS : S ≠ .A) (hn : S.minParam ≤ n) (hC : C.cartan = S.cartanMatrix n) :
    C.StandardCoordinates n where
  root := S.simpleRoot n
  weight :=
    { toFun := fun v i => S.scale * (S.simpleRoot n i ⬝ᵥ v) / (S.cartanDatum n).d i
      map_zero' := funext fun i => by simp
      map_add' := fun v w => funext fun i => by
        rw [dotProduct_add, mul_add,
          Int.add_ediv_of_dvd_left (d_dvd_scale_mul_dotProduct hS hn i v)]
        rfl }
  weight_root i := funext fun j => by
    have hd : ((S.cartanDatum n).d j : ℤ) ≠ 0 := by
      exact_mod_cast ((S.cartanDatum n).d_pos j).ne'
    change S.scale * (S.simpleRoot n j ⬝ᵥ S.simpleRoot n i) / ((S.cartanDatum n).d j : ℤ) = _
    rw [← ClassicalSeries.form_eq hS hn, Int.mul_ediv_cancel_left _ hd, simpleRoot, hC]
    rfl
  weight_apply_mul v i := by
    change S.scale * (S.simpleRoot n i ⬝ᵥ v) / ((S.cartanDatum n).d i : ℤ) * _ = _
    obtain ⟨m, hm⟩ := d_dvd_scale_mul_dotProduct hS hn i v
    have hd : ((S.cartanDatum n).d i : ℤ) ≠ 0 := by
      exact_mod_cast ((S.cartanDatum n).d_pos i).ne'
    have h1 := ClassicalSeries.form_eq hS hn i i
    rw [(S.cartanDatum n).cartan_diag] at h1
    have hs : (S.scale : ℤ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h1
      exact hd (by omega)
    rw [hm, Int.mul_ediv_cancel_left _ hd]
    refine mul_left_cancel₀ hs ?_
    linear_combination 2 * hm.symm - m * h1

variable (hS : S ≠ .A) (hn : S.minParam ≤ n) (hC : C.cartan = S.cartanMatrix n)

/-- The vectors of the simple roots are those of the series. -/
theorem ofSeries_root (i : Fin (S.rank n)) :
    (ofSeries hS hn hC).root i = S.simpleRoot n i :=
  rfl

include hS hn in
/-- A vector that is orthogonal to all simple roots is zero. -/
theorem eq_zero_of_simpleRoot_dotProduct {v : Fin n → ℤ}
    (hv : ∀ i, S.simpleRoot n i ⬝ᵥ v = 0) : v = 0 := by
  have hchain : ∀ k (hk : k + 1 < n), v ⟨k, by omega⟩ = v ⟨k + 1, hk⟩ := fun k hk => by
    have h := hv ⟨k, by rw [ClassicalSeries.rank_eq hS]; omega⟩
    rw [ClassicalSeries.simpleRoot_dotProduct_of_lt hk] at h
    exact sub_eq_zero.1 h
  have hn1 : 1 ≤ n := by
    rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · exact hn
    · exact hn
    · exact le_trans (by decide) hn
  have hlast : v ⟨n - 1, by omega⟩ = 0 := by
    have h := hv ⟨n - 1, by rw [ClassicalSeries.rank_eq hS]; omega⟩
    have hi : (n - 1) + 1 = n := by omega
    rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inl rfl) hi] at h
      simpa using h
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi] at h
      simpa using h
    · have hn2 : 2 ≤ n := hn
      rw [ClassicalSeries.simpleRoot_dotProduct_fork rfl hi hn2] at h
      have h2 := hchain (n - 1 - 1) (by omega)
      have h3 : (⟨n - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [h3] at h2
      simp only at h
      omega
  have hall : ∀ k (hk : k < n), v ⟨n - 1 - k, by omega⟩ = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => hlast
    | succ k ih =>
      intro hk
      have h1 := hchain (n - 1 - (k + 1)) (by omega)
      have h3 : (⟨n - 1 - (k + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h3, ih (by omega)]
  funext l
  have h := hall (n - 1 - l) (by omega)
  rwa [show (⟨n - 1 - (n - 1 - l), by omega⟩ : Fin n) = l from Fin.ext (by simp; omega)] at h

/-- A vector is determined by its weight. -/
theorem ofSeries_weight_injective : Function.Injective (ofSeries hS hn hC).weight := by
  refine (injective_iff_map_eq_zero _).2 fun v hv =>
    eq_zero_of_simpleRoot_dotProduct hS hn fun i => ?_
  have h := (ofSeries hS hn hC).weight_apply_mul v i
  rw [hv, Pi.zero_apply, zero_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- The weight of a vector at the simple roots along the chain. -/
theorem ofSeries_weight_apply_of_lt {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n) (v : Fin n → ℤ) :
    (ofSeries hS hn hC).weight v i = v ⟨i, by omega⟩ - v ⟨i + 1, hi⟩ := by
  have h := (ofSeries hS hn hC).weight_apply_mul v i
  rw [ofSeries_root, ClassicalSeries.simpleRoot_dotProduct_self_of_lt hi,
    ClassicalSeries.simpleRoot_dotProduct_of_lt hi] at h
  omega

/-- The first basis vector is the only unit vector with a dominant weight. -/
theorem eq_single_of_isDominant {v : Fin n → ℤ} (hv : v ⬝ᵥ v = 1)
    (hd : C.IsDominant ((ofSeries hS hn hC).weight v)) (h0 : 0 < n) :
    v = Pi.single ⟨0, h0⟩ 1 := by
  funext l
  rw [ClassicalSeries.apply_eq_of_simpleRoot_dotProduct hS
    ((ofSeries hS hn hC).isDominant_weight_iff.1 hd) (fun h => by
      subst h
      exact ⟨hn, hv ▸ by exact_mod_cast (show 1 < n from hn)⟩) (hv ▸ by decide), hv,
    Pi.single_apply]
  exact if_congr (by rw [Fin.ext_iff]; simp only; omega) rfl rfl

end QuantumGroup.CartanDatum.StandardCoordinates
