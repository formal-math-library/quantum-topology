import Canon.Lemmas.Plumbing.ZhatSeries
import Mathlib.Algebra.BigOperators.Fin

/-!
# The q-series under blow-ups

Let the linking matrix of a plumbing graph on `s + 1` vertices be that of `Γ` blown up along an
integer vector `χ`: the last vertex has weight `-1` and meets the old vertices by `χ`, and the old
entries drop by `χ i * χ j`.  Then negative definiteness passes to the new graph, and the series
of a label is that of the label `x + y χ` of `Γ`, where `y` is its last entry, when `χ` is the
indicator of a vertex (a new leaf, `y` odd) or of the ends of an edge (a subdivision, `y` even).

## Main statements

* `Plumbing.Graph.isNegativeDefinite_of_blowUp`: negative definiteness is kept.
* `Plumbing.Graph.zhatCoeff_eq_of_blowUp_leaf`: the series under a new leaf.
* `Plumbing.Graph.zhatCoeff_eq_of_blowUp_edge`: the series under a subdivided edge.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)} {χ : Fin s → ℤ}

/-- The blown up linking matrix applied to a vector. -/
theorem mulVec_snoc_of_blowUp {R : Type*} [CommRing R]
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (n : Fin s → R) (k : R) :
    Γ'.linkingMatrix.map (Int.cast : ℤ → R) *ᵥ Fin.snoc n k =
      Fin.snoc (Γ.linkingMatrix.map (Int.cast : ℤ → R) *ᵥ n +
          (k - (fun i => (χ i : R)) ⬝ᵥ n) • fun i => (χ i : R))
        ((fun i => (χ i : R)) ⬝ᵥ n - k) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, hrow, hnew, Int.cast_neg, Int.cast_one]
    ring
  · simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, hold, hcol, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- The weights of a blown up graph. -/
theorem sum_weight_of_blowUp
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) :
    ∑ i, Γ'.weight i = ∑ i, Γ.weight i - ∑ i, χ i ^ 2 - 1 := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin s, Γ'.weight i.castSucc = Γ.weight i - χ i ^ 2 := fun i => by
    simpa [linkingMatrix, sq] using hold i i
  have h2 : Γ'.weight (Fin.last s) = -1 := by simpa [linkingMatrix] using hnew
  simp only [h1, h2, Finset.sum_sub_distrib]
  ring

/-- A blow-up of a negative definite graph is negative definite. -/
theorem isNegativeDefinite_of_blowUp (h : Γ.IsNegativeDefinite)
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) : Γ'.IsNegativeDefinite := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg,
      transpose_map_linkingMatrix]
  · obtain ⟨n, k, rfl⟩ : ∃ (n : Fin s → ℚ) (k : ℚ), z = Fin.snoc n k :=
      ⟨Fin.init z, z (Fin.last s), (Fin.snoc_init_self z).symm⟩
    set X : Fin s → ℚ := fun i => (χ i : ℚ) with hX
    have hq : star (Fin.snoc n k : Fin (s + 1) → ℚ) ⬝ᵥ
        -Γ'.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ Fin.snoc n k =
        n ⬝ᵥ -Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ n + (X ⬝ᵥ n - k) ^ 2 := by
      rw [star_trivial, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg,
        mulVec_snoc_of_blowUp hold hcol hrow hnew]
      simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← hX]
      have e : ∑ i, n i * ((k - ∑ j, X j * n j) * X i) =
          (k - ∑ j, X j * n j) * ∑ j, X j * n j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      ring
    rw [hq]
    rcases eq_or_ne n 0 with rfl | hn
    · have hk : k ≠ 0 := fun hk => hz (by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk])
      simp
      positivity
    · have h0 := h.dotProduct_mulVec_pos hn
      rw [star_trivial] at h0
      nlinarith [sq_nonneg (X ⬝ᵥ n - k)]

/-- The exponent of a blown up graph at `(x, y)` from that of `Γ` at `x + y χ`. -/
theorem zhatExponent_of_blowUp (h : Γ.IsNegativeDefinite)
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (x : Fin s → ℤ) (y : ℤ) :
    Γ'.zhatExponent (Fin.snoc x y) =
      Γ.zhatExponent (x + y • χ) + ((∑ i, (χ i : ℚ) ^ 2) - 2 + (y : ℚ) ^ 2) / 4 := by
  have h' := isNegativeDefinite_of_blowUp h hold hcol hrow hnew
  set M : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM
  set M' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := Γ'.linkingMatrix.map (Int.cast : ℤ → ℚ)
    with hM'
  set X : Fin s → ℚ := fun i => (χ i : ℚ) with hX
  set L : Fin s → ℚ := fun i => ((x + y • χ) i : ℚ) with hL
  set a : Fin s → ℚ := M⁻¹ *ᵥ L with ha
  have hMa : M *ᵥ a = L := by rw [ha, mulVec_mulVec, mul_nonsing_inv _ h.isUnit_det, one_mulVec]
  have hL' : (fun i => ((Fin.snoc x y : Fin (s + 1) → ℤ) i : ℚ)) =
      M' *ᵥ Fin.snoc a (X ⬝ᵥ a - y) := by
    rw [hM', mulVec_snoc_of_blowUp hold hcol hrow hnew, ← hM, hMa, ← hX]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [hL, hX]
  have hinv : M'⁻¹ *ᵥ (fun i => ((Fin.snoc x y : Fin (s + 1) → ℤ) i : ℚ)) =
      Fin.snoc a (X ⬝ᵥ a - y) := by
    rw [hL', mulVec_mulVec, nonsing_inv_mul _ h'.isUnit_det, one_mulVec]
  have hdot : (fun i => ((Fin.snoc x y : Fin (s + 1) → ℤ) i : ℚ)) ⬝ᵥ Fin.snoc a (X ⬝ᵥ a - y) =
      L ⬝ᵥ a - (y : ℚ) ^ 2 := by
    have e : ∑ i, (L i) * a i = ∑ i, (x i : ℚ) * a i + (y : ℚ) * ∑ i, X i * a i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hL, hX]
      ring
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, e]
    ring
  rw [zhatExponent_eq h', zhatExponent_eq h, hinv, hdot, ← hM, ← hL, ← ha]
  have hw : ∑ i, (Γ'.weight i : ℚ) = ∑ i, (Γ.weight i : ℚ) - ∑ i, (χ i : ℚ) ^ 2 - 1 := by
    exact_mod_cast sum_weight_of_blowUp hold hnew
  rw [hw]
  push_cast
  ring

/-- The series of a blown up graph, summed first over the last entry. -/
theorem zhatCoeff_of_blowUp (h : Γ.IsNegativeDefinite)
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (x : Fin s → ℤ) (y : ℤ) (e : ℚ) :
    Γ'.zhatCoeff (Fin.snoc x y) e = ∑ᶠ (n : Fin s → ℤ), ∑ᶠ (j : ℤ),
      if Γ.zhatExponent (x + y • χ + 2 • Γ.linkingMatrix *ᵥ n) +
          ((∑ i, (χ i : ℚ) ^ 2) - 2 + ((y + 2 * j : ℤ) : ℚ) ^ 2) / 4 = e then
        (∏ i, vertexCoeff (Γ'.degree i.castSucc)
            ((x + y • χ + 2 • Γ.linkingMatrix *ᵥ n) i - (y + 2 * j) * χ i)) *
          vertexCoeff (Γ'.degree (Fin.last s)) (y + 2 * j)
      else 0 := by
  have h' := isNegativeDefinite_of_blowUp h hold hcol hrow hnew
  set g : (Fin s → ℤ) × ℤ → (Fin (s + 1) → ℤ) := fun p => Fin.snoc p.1 (χ ⬝ᵥ p.1 - p.2) with hg
  have hbij : Function.Bijective g := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun z => (Fin.init z, χ ⬝ᵥ Fin.init z - z (Fin.last s)), fun p => ?_, fun z => ?_⟩
    · simp [hg]
    · simp [hg]
  have hvec : ∀ p : (Fin s → ℤ) × ℤ, Fin.snoc x y + 2 • Γ'.linkingMatrix *ᵥ g p =
      Fin.snoc (fun i => (x + y • χ + 2 • Γ.linkingMatrix *ᵥ p.1) i - (y + 2 * p.2) * χ i)
        (y + 2 * p.2) := by
    intro p
    have hmv := mulVec_snoc_of_blowUp (R := ℤ) hold hcol hrow hnew p.1 (χ ⬝ᵥ p.1 - p.2)
    have hid : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), A.map (Int.cast : ℤ → ℤ) = A :=
      fun A => rfl
    rw [hid, hid] at hmv
    simp only [Int.cast_id] at hmv
    rw [hg, hmv]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp
      ring
  rw [zhatCoeff_eq h', ← finsum_eq_of_bijective g hbij fun p => rfl,
    finsum_curry _ ((finite_support_zhatSummand h' _ e).preimage hbij.injective.injOn)]
  refine finsum_congr fun n => finsum_congr fun j => ?_
  simp only [hvec]
  refine if_congr ?_ ?_ rfl
  · rw [zhatExponent_of_blowUp h hold hcol hrow hnew]
    refine Eq.congr ?_ rfl
    congr 2
    funext i
    simp
  · simp [Fin.prod_univ_castSucc]

/-- A label may be moved along the blown up vertex. -/
theorem sameSpinCLabel_of_blowUp
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (x : Fin s → ℤ) (y k : ℤ) :
    Γ'.SameSpinCLabel (Fin.snoc (x + (2 * k) • χ) (y - 2 * k)) (Fin.snoc x y) := by
  refine ⟨Fin.snoc 0 (-k), ?_⟩
  have hmv := mulVec_snoc_of_blowUp (R := ℤ) hold hcol hrow hnew 0 (-k)
  have hid : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), A.map (Int.cast : ℤ → ℤ) = A :=
      fun A => rfl
  rw [hid, hid] at hmv
  simp only [Int.cast_id] at hmv
  rw [hmv]
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp
    ring

/-- **The series under a new leaf.**  The label `(x, y)`, `y` odd, has the series of `x + y χ`,
`χ` the indicator of the vertex that carries the leaf. -/
theorem zhatCoeff_eq_of_blowUp_leaf (h : Γ.IsNegativeDefinite) {v : Fin s}
    (hold : ∀ i j : Fin s, Γ'.linkingMatrix i.castSucc j.castSucc =
      Γ.linkingMatrix i j - (Pi.single v 1 : Fin s → ℤ) i * (Pi.single v 1 : Fin s → ℤ) j)
    (hcol : ∀ i : Fin s,
      Γ'.linkingMatrix i.castSucc (Fin.last s) = (Pi.single v 1 : Fin s → ℤ) i)
    (hrow : ∀ i : Fin s,
      Γ'.linkingMatrix (Fin.last s) i.castSucc = (Pi.single v 1 : Fin s → ℤ) i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1)
    (hdeg : ∀ i : Fin s, i ≠ v → Γ'.degree i.castSucc = Γ.degree i)
    (hdegv : Γ'.degree v.castSucc = Γ.degree v + 1) (hdege : Γ'.degree (Fin.last s) = 1)
    (x : Fin s → ℤ) {y : ℤ} (hy : Odd y) (e : ℚ) :
    Γ'.zhatCoeff (Fin.snoc x y) e =
      Γ.zhatCoeff (x + y • (Pi.single v 1 : Fin s → ℤ)) e := by
  set χ : Fin s → ℤ := Pi.single v 1 with hχ
  obtain ⟨k, hk⟩ := hy
  rw [zhatCoeff_congr (sameSpinCLabel_of_blowUp hold hcol hrow hnew x y k),
    show y - 2 * k = 1 by omega, zhatCoeff_of_blowUp h hold hcol hrow hnew, zhatCoeff_eq h,
    show x + (2 * k) • χ + (1 : ℤ) • χ = x + y • χ by rw [hk, add_assoc, ← add_smul]]
  refine finsum_congr fun n => ?_
  set l : Fin s → ℤ := x + y • χ + 2 • Γ.linkingMatrix *ᵥ n with hl
  have hsq : ∑ i, (χ i : ℚ) ^ 2 = 1 := by
    rw [Finset.sum_eq_single v (fun i _ hi => by simp [hχ, hi])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [hχ]
  rw [finsum_eq_sum_of_support_subset (s := ({0, -1} : Finset ℤ)), Finset.sum_pair (by decide),
    hsq, hdege]
  · simp only [mul_zero, add_zero, show (1 : ℤ) + 2 * -1 = -1 by norm_num, vertexCoeff_one]
    norm_num
    have hprod : ∀ t : ℤ, ∏ i, vertexCoeff (Γ'.degree i.castSucc) (l i - t * χ i) =
        vertexCoeff (Γ.degree v + 1) (l v - t) *
          ∏ i ∈ Finset.univ.erase v, vertexCoeff (Γ.degree i) (l i) := by
      intro t
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), hdegv]
      congr 1
      · simp [hχ]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [hdeg i (Finset.ne_of_mem_erase hi)]
        simp [hχ, Finset.ne_of_mem_erase hi]
    have h1 := hprod 1
    have h2 := hprod (-1)
    simp only [one_mul, neg_mul, sub_neg_eq_add] at h1 h2
    rw [h1, h2, ← Finset.mul_prod_erase _ (fun i => vertexCoeff (Γ.degree i) (l i))
      (Finset.mem_univ v), vertexCoeff_succ (Γ.degree v) (l v)]
    split_ifs <;> ring
  · intro j hj
    obtain ⟨-, hj'⟩ := ite_ne_right_iff.1 (Function.mem_support.1 hj)
    have h1 := right_ne_zero_of_mul hj'
    rw [hdege, vertexCoeff_one] at h1
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hc
    rw [not_or] at hc
    rw [if_neg (by omega), if_neg (by omega), sub_zero] at h1
    exact h1 rfl

/-- **The series under a subdivided edge.**  The label `(x, y)`, `y` even, has the series of
`x + y χ`, `χ` the indicator of the two ends of the edge. -/
theorem zhatCoeff_eq_of_blowUp_edge (h : Γ.IsNegativeDefinite) {u v : Fin s} (huv : u ≠ v)
    (hold : ∀ i j : Fin s, Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j -
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i * (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1)
    (hdeg : ∀ i : Fin s, Γ'.degree i.castSucc = Γ.degree i)
    (hdege : Γ'.degree (Fin.last s) = 2)
    (x : Fin s → ℤ) {y : ℤ} (hy : Even y) (e : ℚ) :
    Γ'.zhatCoeff (Fin.snoc x y) e =
      Γ.zhatCoeff (x + y • (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ)) e := by
  set χ : Fin s → ℤ := Pi.single u 1 + Pi.single v 1 with hχ
  obtain ⟨k, hk⟩ := hy
  rw [zhatCoeff_congr (sameSpinCLabel_of_blowUp hold hcol hrow hnew x y k),
    show y - 2 * k = 0 by omega, zhatCoeff_of_blowUp h hold hcol hrow hnew, zhatCoeff_eq h,
    show x + (2 * k) • χ + (0 : ℤ) • χ = x + y • χ by rw [zero_smul, add_zero, hk, two_mul]]
  refine finsum_congr fun n => ?_
  have hsq : ∑ i, (χ i : ℚ) ^ 2 = 2 := by
    have hz : ∀ i, (χ i : ℚ) ^ 2 = (χ i : ℚ) := fun i => by
      rcases eq_or_ne i u with rfl | hu
      · simp [hχ, huv]
      · rcases eq_or_ne i v with rfl | hv
        · simp [hχ, hu]
        · simp [hχ, hu, hv]
    simp only [hz]
    rw [← Int.cast_sum]
    simp [hχ, Finset.sum_add_distrib]
  rw [finsum_eq_single _ 0, hsq, hdege]
  · simp [vertexCoeff_two, hdeg]
  · intro j hj
    rw [ite_eq_right_iff]
    intro _
    rw [hdege, vertexCoeff_two, if_neg (by omega), mul_zero]

end Graph

end Plumbing
