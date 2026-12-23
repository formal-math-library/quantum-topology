/-
The total self-linking of a cable modulo 4 depends only on the parities of the multiplicities.
-/
import Canon.Lemmas.Skein.CableFraming
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Bracket.LinkingValue

/-!
# Cables of framed links of `ℝ³` at twelfth roots of unity

The linking matrix of a family of bands of Euclidean 3-space is symmetric, so the total
self-linking number modulo `4` of a parallel cable, the value `∑ i j, k i * k j * lam i j` of
its quadratic form, depends only on the parities of the multiplicities `k i`.

When `A ^ 12 = 1`, the class of a framed link of `ℝ³` in the Kauffman bracket skein module is
`δ ^ c * κ ^ σ` times the class of the empty link, where `c` is the number of components and
`σ` the total self-linking number modulo `4` (`Skein.SkeinModule.mk_eq_linkingValue_smul`).  If
moreover `δ ^ 2 = 1`, as at the primitive twelfth roots of unity, two cables of one family of
bands whose multiplicities have the same parities have the same class.

## Main results

* `Skein.IsBandFamily.exists_linkingMatrix_symm`: the linking matrix is symmetric.
* `Skein.IsBandFamily.selfLinking_cableBands_eq_of_parity`: the total self-linking number
  modulo `4` of a cable depends only on the parities of the multiplicities.
* `Skein.SkeinModule.mk_eq_of_cableBands_of_parity`: at `A ^ 12 = 1` and `δ ^ 2 = 1`, cables
  with multiplicities of the same parities have the same class.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsBandFamily

/-- **The linking matrix of a family of bands is symmetric.**  There are integers `lam i j`
with `lam i j = lam j i` such that the Gauss linking integral of the edge `t = 1` of the `i`-th
band and the edge `t = -1` of the `j`-th band is `4π * lam i j`. -/
theorem exists_linkingMatrix_symm (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ lam : Fin n → Fin n → ℤ,
      (∀ i j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) = 4 * Real.pi * lam i j) ∧
        ∀ i j, lam i j = lam j i := by
  obtain ⟨lam, hlam⟩ := hb.exists_linkingMatrix
  refine ⟨lam, hlam, fun i j => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h2 : |(-1 : ℝ)| ≤ 1 := by simp
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have key : gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) =
      gaussLinking 1 (edgeCurve b j 1) (edgeCurve b i (-1)) := by
    rw [hb.gaussLinking_edgeCurve_eq hij h1 h2, hb.gaussLinking_edgeCurve_eq (Ne.symm hij) h1 h2]
    exact gaussLinking_symm zero_le_one (hb.contDiff_edgeCurve_apply i 0 ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply j 0 ENat.LEInfty.out)
      (fun s s' => hb.edgeCurve_ne h0 h0 (Or.inl hij) s s')
  rw [hlam, hlam] at key
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hpi key

/-- The total self-linking number modulo `4` of a framed link swept out by the parallel
sub-bands of a family of bands is the value of the quadratic form of any linking matrix of the
family at the multiplicities. -/
theorem selfLinking_cableBands_of_linkingMatrix
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {lam : Fin n → Fin n → ℤ}
    (hlam : ∀ i j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) = 4 * Real.pi * lam i j)
    (k : Fin n → ℕ)
    {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k)) :
    L.selfLinking = ((∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) : ℤ) : ZMod 4) := by
  have hlt : ∀ (i : Fin n), ∀ j < k i,
      stripCentre (k i) j - stripWidth (k i) < stripCentre (k i) j + stripWidth (k i) :=
    fun i j hj => by
      have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
      linarith
  refine L.selfLinking_eq (hb.cableBands k) hL ?_
  unfold Skein.cableBands
  rw [totalLinkingIntegral_subBandFamily hb k _ _ hlt
    (fun i j hj => neg_one_le_stripCentre_sub hj) (fun i j hj => stripCentre_add_le_one hj)
    (fun i j hj j' hj' hne => by
      have hk : 0 < k i := lt_of_le_of_lt (Nat.zero_le _) hj
      rcases lt_or_gt_of_ne hne with h | h
      · exact disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)
      · exact (disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)).symm)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hlam]
  ring

/-- The quadratic form of a symmetric integer matrix, modulo `4`, depends only on the parities
of its arguments. -/
theorem _root_.Skein.quadraticForm_eq_of_parity {lam : Fin n → Fin n → ℤ}
    (hsymm : ∀ i j, lam i j = lam j i) {k k' : Fin n → ℕ} (hk : ∀ i, k i % 2 = k' i % 2) :
    ((∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) : ℤ) : ZMod 4) =
      ((∑ i, ∑ j, (k' i : ℤ) * ((k' j : ℤ) * lam i j) : ℤ) : ZMod 4) := by
  have hd : ∀ i, ∃ d : ℤ, (k i : ℤ) = k' i + 2 * d := fun i => by
    have h : (k i : ℤ) % 2 = (k' i : ℤ) % 2 := by exact_mod_cast hk i
    exact ⟨((k i : ℤ) - k' i) / 2, by omega⟩
  choose d hd using hd
  have hswap : ∑ i, ∑ j, (k' i : ℤ) * (d j * lam i j) = ∑ i, ∑ j, d i * ((k' j : ℤ) * lam i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
    ring
  have key : ∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) =
      ∑ i, ∑ j, (k' i : ℤ) * ((k' j : ℤ) * lam i j) +
        4 * (∑ i, ∑ j, d i * ((k' j : ℤ) * lam i j) + ∑ i, ∑ j, d i * (d j * lam i j)) := by
    have e : ∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) =
        ∑ i, ∑ j, (k' i : ℤ) * ((k' j : ℤ) * lam i j) +
          2 * ∑ i, ∑ j, (k' i : ℤ) * (d j * lam i j) +
          2 * ∑ i, ∑ j, d i * ((k' j : ℤ) * lam i j) +
          4 * ∑ i, ∑ j, d i * (d j * lam i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hd i, hd j]
      ring
    rw [e, hswap]
    ring
  rw [key]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

/-- **The total self-linking of a cable modulo `4` depends only on parities.**  Two framed
links swept out by parallel sub-bands of one family of bands of Euclidean 3-space, with
multiplicities of the same parities, have the same total self-linking number modulo `4`. -/
theorem selfLinking_cableBands_eq_of_parity (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {k k' : Fin n → ℕ} (hk : ∀ i, k i % 2 = k' i % 2)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k))
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k')) :
    L.selfLinking = L'.selfLinking := by
  obtain ⟨lam, hlam, hsymm⟩ := hb.exists_linkingMatrix_symm
  rw [hb.selfLinking_cableBands_of_linkingMatrix hlam k hL,
    hb.selfLinking_cableBands_of_linkingMatrix hlam k' hL']
  exact quadraticForm_eq_of_parity hsymm hk

end IsBandFamily

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **Cables with multiplicities of the same parities have the same class.**  Let `A ^ 12 = 1`
and `(-A² - A⁻²) ^ 2 = 1`.  Two framed links of `ℝ³` swept out by parallel sub-bands of one
family of bands, with multiplicities of the same parities, have the same class in the Kauffman
bracket skein module. -/
theorem mk_eq_of_cableBands_of_parity (hA : A ^ 12 = 1)
    (hδ : (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 = 1)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {k k' : Fin n → ℕ} (hk : ∀ i, k i % 2 = k' i % 2)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k))
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k')) :
    mk (Manifold.Orientation.euclidean 3) R A L = mk (Manifold.Orientation.euclidean 3) R A L' := by
  rw [mk_eq_linkingValue_smul hA L, mk_eq_linkingValue_smul hA L']
  congr 1
  unfold linkingValue
  rw [hb.selfLinking_cableBands_eq_of_parity hk hL hL',
    FramedLink.numComponents_eq (hb.cableBands k) hL,
    FramedLink.numComponents_eq (hb.cableBands k') hL']
  congr 1
  -- the sums of the multiplicities have the same parity
  have hsum : (∑ i, k i) % 2 = (∑ i, k' i) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := k')]
    simp only [hk]
  have hpow : ∀ m : ℕ, (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (m % 2) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hδ, one_pow, one_mul]
  rw [hpow (∑ i, k i), hpow (∑ i, k' i), hsum]

end SkeinModule

end Skein
