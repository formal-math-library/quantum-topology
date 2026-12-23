import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights

/-!
# The alcove of a finite-type datum through the orbit coordinates

For a datum of finite type the alcove next to the origin consists of the strictly dominant weights
all of whose Weyl conjugates have `i`-th coordinate smaller than `l'_i` in absolute value. Such a
weight pairs with a root conjugate to `α_j` below `l'_j d_j`, so the smaller dominant weights are
in the alcove too and, with symmetrisers of gcd one, its Weyl product is not zero.

## Main results

* `Canon.CartanDatum.forall_abs_apply_lt_iff`
* `Canon.CartanDatum.IsFiniteType.abs_apply_lt_of_le`
* `Canon.CartanDatum.IsFiniteType.weylProduct_ne_zero_of_abs_lt`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The reflections of a word act compatibly on weights and on the root lattice. -/
lemma weightPairing_weightWord_wordProd (μ : I → ℤ) (x : I →₀ ℤ) : ∀ w : List I,
    D.weightPairing (D.weightWord w μ) (D.wordProd w x) = D.weightPairing μ x
  | [] => rfl
  | i :: w => by
    rw [weightWord_cons, wordProd_cons, LinearEquiv.mul_apply,
      weightPairing_reflection_simpleReflection, weightPairing_weightWord_wordProd μ x w]

variable [Fintype I] {l : ℕ} {x : I → ℤ}

/-- The coordinates of the orbit of `x` are below the translation multiples exactly when `x` pairs
with every root conjugate to `α_j` below `l'_j d_j`. -/
theorem forall_abs_apply_lt_iff :
    (∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w x i| < D.translationMultiple l i) ↔
      ∀ g ∈ D.weylGroup, ∀ j,
        D.weightPairing x (g (single j 1)) < D.translationMultiple l j * D.d j := by
  refine ⟨fun hb g hg j => ?_, fun hb w hw i => ?_⟩
  · obtain ⟨u, -, rfl⟩ := exists_isReducedWord hg
    set w := (D.weightWord u)⁻¹
    have hw : w ∈ D.weightLattice.weylGroup := inv_mem (D.weightWord_mem_weylGroup u)
    have e := weightPairing_weightWord_wordProd (D := D) (w x) (single j 1) u
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq,
      weightPairing_single, one_mul] at e
    rw [e, mul_comm]
    exact mul_lt_mul_of_pos_right (abs_lt.1 (hb w hw j)).2 (by exact_mod_cast D.d_pos j)
  · obtain ⟨g, hg, -, hp⟩ := exists_pairing_companion hw
    have e : D.weightPairing x (g⁻¹ (single i 1)) = D.d i * w x i := by
      rw [← hp, ← LinearEquiv.mul_apply, mul_inv_cancel]
      simp
    have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
    have h1 := hb _ (inv_mem hg) i
    have h2 := hb _ (mul_mem (inv_mem hg) (D.simpleReflection_mem_weylGroup i)) i
    rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg, map_neg, e] at h2
    rw [e] at h1
    rw [abs_lt]
    constructor <;> nlinarith

/-- The strictly dominant weights below one inside the walls are inside them. -/
theorem IsFiniteType.abs_apply_lt_of_le (h : D.IsFiniteType) {y : I →₀ ℤ} {x' : I → ℤ}
    (hx' : ∀ i, 0 ≤ x' i) (hy : 0 ≤ y) (e : x = x' + D.weightLattice.rootHom y)
    (hb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w x i| < D.translationMultiple l i) :
    ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w x' i| < D.translationMultiple l i := by
  rw [forall_abs_apply_lt_iff] at hb ⊢
  intro g hg j
  rcases h.nonneg_or_nonpos hg j with hp | hp
  · obtain ⟨γ, ⟨⟨g', hg', j', rfl⟩, -⟩, hle, hlen, hdom⟩ :=
      h.exists_dominant_ge (β := g (single j 1)) ⟨⟨g, hg, j, rfl⟩, hp⟩
    rw [D.form_of_mem_weylGroup hg, D.form_of_mem_weylGroup hg'] at hlen
    simp only [form_single, dot_self, one_mul] at hlen
    have hd : D.d j' = D.d j := by omega
    have hT : D.translationMultiple l j' = D.translationMultiple l j := by
      rw [translationMultiple, translationMultiple, hd]
    have h1 := hb g' hg' j'
    rw [hd, hT, e, weightPairing_add_left, D.weightPairing_rootHom, D.form_comm] at h1
    have h2 := weightPairing_mono (D := D) hx' hle
    have h3 := form_nonneg_of_dominant (D := D) hy hdom
    linarith
  · refine lt_of_le_of_lt (b := 0) ?_ ?_
    · have h2 := weightPairing_mono (D := D) hx' hp
      rwa [map_zero] at h2
    · have h1 := hb _ hg j
      have h2 := hb _ (mul_mem hg (D.simpleReflection_mem_weylGroup j)) j
      rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg, map_neg] at h2
      linarith

/-- Only finitely many dominant weights are inside the walls. -/
theorem finite_setOf_natCast_add_weylVector_abs_lt :
    {n : I → ℕ | ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w ((fun i => (n i : ℤ)) + D.weylVector) i| < D.translationMultiple l i}.Finite := by
  classical
  refine (Set.Finite.pi fun i => Set.finite_Iio (D.translationMultiple l i)).subset
    fun n hn => Set.mem_univ_pi.2 fun i => Set.mem_Iio.2 ?_
  have := (abs_lt.1 (hn 1 (one_mem _) i)).2
  simp only [LinearEquiv.coe_one, id_eq, Pi.add_apply, weylVector] at this
  omega

variable {k : Type*} [Field k] {ζ : kˣ}

/-- With symmetrisers of gcd one the Weyl product of a strictly dominant weight inside the walls is
not zero. -/
theorem IsFiniteType.weylProduct_ne_zero_of_abs_lt (h : D.IsFiniteType)
    (hd : D.symmetriserGcd = 1) (hx : ∀ i, 0 < x i)
    (hb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w x i| < D.translationMultiple (orderOf ζ) i) :
    D.weylProduct ζ x ≠ 0 := by
  rw [Ne, h.weylProduct_eq_zero_iff, show orderOf (ζ ^ 2) = reducedOrder (orderOf ζ) from
    orderOf_pow' ζ two_ne_zero]
  rintro ⟨β, ⟨⟨g, hg, j, rfl⟩, hpos⟩, hdvd⟩
  have h1 := weightPairing_pos (D := D) hx hpos (ne_zero_of_mem_positiveRoots
    ⟨⟨g, hg, j, rfl⟩, hpos⟩)
  have h2 := forall_abs_apply_lt_iff.1 hb g hg j
  obtain ⟨t, ht⟩ := D.d_dvd_weightPairing hg j x
  rw [ht] at hdvd h1 h2
  have hd0 : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have := Int.le_of_dvd (pos_of_mul_pos_right h1 hd0.le) (D.translationMultiple_dvd (l := orderOf ζ)
    (i := j) (m := t) (by rwa [hd, Nat.div_one, mul_comm]))
  nlinarith

end Canon.CartanDatum

end
