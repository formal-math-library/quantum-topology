import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.CoeffLists
import Mathlib.Algebra.Polynomial.Inductions

/-!
# A certificate of irreducibility modulo a prime

A monic integer polynomial is irreducible if for each degree up to half its own there is a prime
modulo which no monic polynomial of this degree divides it. The check runs through these
finitely many divisors and divides by each.

## Main definitions

* `FarTopology.Subf.modRem p g l`: the remainder of the division of `l` by monic `g` modulo `p`.
* `FarTopology.Subf.monicLists p k`: the monic lists of degree `k` with entries below `p`.
* `FarTopology.Subf.irreducibleModCheck f ps`: the check of a certificate `ps` for the list `f`.

## Main results

* `FarTopology.Subf.irreducible_coeffPoly_of_irreducibleModCheck`.
-/

open Polynomial SmallIndexSubfactors

namespace FarTopology.Subf

/-- The remainder of the division by the monic list `g`, with entries reduced modulo `p`. -/
def modRem (p : ℕ) (g : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l =>
    let r := c :: modRem p g l
    ((addCoeffs r (g.map (-r.getD (g.length - 1) 0 * ·))).take (g.length - 1)).map (· % (p : ℤ))

/-- The monic lists of degree `k` with entries below `p`. -/
def monicLists (p : ℕ) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k + 1 => (monicLists p k).flatMap fun g => (List.range p).map fun c : ℕ => (c : ℤ) :: g

/-- The check of a certificate `ps` for `f`: `f` is monic of positive degree and, for each degree
up to half its own, leaves a remainder modulo one of the primes `ps` on division by each monic
list of this degree. -/
def irreducibleModCheck (f : List ℤ) (ps : List ℕ) : Bool :=
  f.getLast? == some 1 && decide (2 ≤ f.length) &&
    (List.range ((f.length - 1) / 2)).all fun i => ps.any fun p => primeCheck p &&
      (monicLists p (i + 1)).all fun g => (modRem p g f).any fun c => c % (p : ℤ) != 0

variable {p : ℕ}

/-- The remainder is shorter than the divisor. -/
theorem length_modRem_le (g : List ℤ) : ∀ l, (modRem p g l).length ≤ g.length - 1
  | [] => Nat.zero_le _
  | c :: l => by simp [modRem]

/-- The entries of a sum of lists are the sums of the entries. -/
private theorem addCoeffs_getD : ∀ (l m : List ℤ) (i : ℕ),
    (addCoeffs l m).getD i 0 = l.getD i 0 + m.getD i 0 := fun l m i => by
  rw [← coeff_coeffPoly, coeffPoly_addCoeffs, coeff_add, coeff_coeffPoly, coeff_coeffPoly]

/-- The remainder differs from the polynomial by a multiple of the divisor modulo `p`. -/
theorem dvd_sub_modRem {g : List ℤ} {k : ℕ} (hg : g.length = k + 1) (hlast : g.getD k 0 = 1) :
    ∀ l, (coeffPoly g).map (Int.castRingHom (ZMod p)) ∣
      (coeffPoly l).map (Int.castRingHom (ZMod p)) -
        (coeffPoly (modRem p g l)).map (Int.castRingHom (ZMod p))
  | [] => by simp [modRem, coeffPoly]
  | c :: l => by
    obtain ⟨q, hq⟩ := dvd_sub_modRem hg hlast l
    set φ := Int.castRingHom (ZMod p)
    have hk : g.length - 1 = k := by omega
    set r := c :: modRem p g l with hr
    set t := -r.getD k 0 with ht
    have hlen : r.length ≤ k + 1 := by
      have := length_modRem_le (p := p) g l
      simp only [hr, List.length_cons]
      omega
    have hnew : (coeffPoly (modRem p g (c :: l))).map φ =
        (coeffPoly r).map φ + C (φ t) * (coeffPoly g).map φ := by
      refine Polynomial.ext fun i => ?_
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_map, coeff_coeffPoly,
        coeff_coeffPoly, coeff_coeffPoly, ← map_mul, ← map_add,
        show modRem p g (c :: l) = ((addCoeffs r (g.map (t * ·))).take k).map (· % (p : ℤ)) by
          rw [modRem, hk]]
      have hsum : (addCoeffs r (g.map (t * ·))).getD i 0 = r.getD i 0 + t * g.getD i 0 := by
        rw [addCoeffs_getD, ← coeff_coeffPoly (g.map _), coeffPoly_map_mul, coeff_C_mul,
          coeff_coeffPoly]
      have hmap : ∀ L : List ℤ, (L.map (· % (p : ℤ))).getD i 0 = L.getD i 0 % (p : ℤ) := fun L => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases L[i]? <;> simp
      rw [hmap, ← hsum]
      rcases lt_trichotomy i k with hi | rfl | hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
          ← List.getD_eq_getElem?_getD]
        simp [φ, ZMod.intCast_mod]
      · rw [hsum, hlast, List.getD_eq_default _ _ (by simp)]
        simp [ht]
      · rw [hsum, List.getD_eq_default g _ (by omega), List.getD_eq_default r _ (by omega),
          List.getD_eq_default _ _ (by simp; omega)]
        simp
    refine ⟨X * q - C (φ t), ?_⟩
    rw [hnew, hr, coeffPoly, coeffPoly, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, map_C, map_X]
    linear_combination X * hq

/-- Every monic polynomial over `ZMod p` is the reduction of one of the lists. -/
theorem exists_mem_monicLists [NeZero p] : ∀ (k : ℕ) (q : (ZMod p)[X]), q.Monic →
    q.natDegree = k → ∃ g ∈ monicLists p k, g.length = k + 1 ∧ g.getD k 0 = 1 ∧
      (coeffPoly g).map (Int.castRingHom (ZMod p)) = q
  | 0, q, hm, hd => ⟨[1], by simp [monicLists], rfl, rfl, by
      simp [coeffPoly, hm.natDegree_eq_zero.1 hd]⟩
  | k + 1, q, hm, hd => by
    have hdd : q.divX.natDegree = k := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hmd : q.divX.Monic := by
      rw [Monic, leadingCoeff, hdd, coeff_divX, ← hd]
      exact hm
    obtain ⟨g, hg, hlen, hlast, hgq⟩ := exists_mem_monicLists k q.divX hmd hdd
    refine ⟨((q.coeff 0).val : ℤ) :: g, List.mem_flatMap.2 ⟨g, hg, List.mem_map.2
      ⟨_, List.mem_range.2 (ZMod.val_lt _), rfl⟩⟩, by simp [hlen], by simpa using hlast, ?_⟩
    rw [coeffPoly, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, hgq]
    simp [add_comm, X_mul_divX_add]

/-- **A checked certificate gives irreducibility.** -/
theorem irreducible_coeffPoly_of_irreducibleModCheck {f : List ℤ} {ps : List ℕ}
    (h : irreducibleModCheck f ps = true) : Irreducible (coeffPoly f) := by
  simp only [irreducibleModCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hlast, hlen⟩, hall⟩ := h
  obtain ⟨hmon, hdeg⟩ := monic_coeffPoly f hlast
  have h1 : coeffPoly f ≠ 1 := fun h1 => by
    rw [h1, natDegree_one] at hdeg
    omega
  refine (hmon.irreducible_iff_lt_natDegree_lt h1).2 fun q hqm hq hdvd => ?_
  rw [Finset.mem_Ioc, show (coeffPoly f).natDegree = f.length - 1 by omega] at hq
  obtain ⟨p, -, hp, hrems⟩ := hall (q.natDegree - 1) (by omega)
  have : Fact p.Prime := ⟨prime_of_primeCheck hp⟩
  set φ := Int.castRingHom (ZMod p)
  obtain ⟨g, hg, hgl, hgt, hgq⟩ := exists_mem_monicLists q.natDegree (q.map φ) (hqm.map φ)
    (hqm.natDegree_map φ)
  obtain ⟨c, hc, hcp⟩ := hrems g (by rwa [Nat.sub_add_cancel (by omega)])
  have hrem : (coeffPoly (modRem p g f)).map φ = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((dvd_sub_right (Polynomial.map_dvd φ hdvd)).1
      (hgq ▸ dvd_sub_modRem hgl hgt f)) ?_
    rw [degree_eq_natDegree (hqm.map φ).ne_zero, hqm.natDegree_map, degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_map, coeff_coeffPoly, List.getD_eq_default _ _
      (le_trans (length_modRem_le g f) (by omega)), map_zero]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  apply hcp
  have := congrArg (fun P => coeff P i) hrem
  rwa [coeff_map, coeff_coeffPoly, coeff_zero, List.getD_eq_getElem _ _ hi, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] at this

end FarTopology.Subf
