import Canon.Cluster.QuantumIntertwiner
import Canon.Lemmas.FareySet.AdjacencyMutation
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.QuantumTeichmuller.MappingClassOperator

/-!
# The monomial part of a flip as a change of coordinates

On the functions of the logarithms `a` of the `A`-coordinates of a triangulation the generators
act by `x_p = π i ħ ∂/∂a_p - ∑ σ_pq a_q`.  The monomial part of the flip at `k` is there the
operator induced by the linear map of the `A`-coordinates, which sends `a_k` to
`∑ [-σ_kq]₊ a_q - a_k` and leaves the other coordinates as they are.

## Main results

* `FareySet.IdealTriangulation.isMonomialIntertwiner_of_coordinates`: this operator is a monomial
  intertwiner of the flip.
-/

open MeasureTheory

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T T' : IdealTriangulation G p cusp ι}

/-- The linear map of the logarithms of the `A`-coordinates, written with the adjacency matrix. -/
theorem IsNondegenerate.logMutationPrime_apply (hT : T.IsNondegenerate) (k : ι) (a : ι → ℝ) :
    T.surfaceFeed.logMutationPrime k a =
      Function.update a k (∑ j, max (-(T.adjacency k j : ℝ)) 0 * a j - a k) := by
  have h (j : ι) : T.surfaceFeed.ε k j = T.adjacency k j := hT.signedAdjacency_apply k j
  simp [Cluster.RationalFeed.logMutationPrime, Cluster.RationalFeed.logMonomialMinus, h]

/-- It takes the monomial image of a generator back to the generator. -/
theorem IsNondegenerate.logMutationPrime_monomialImage (hT : T.IsNondegenerate) (k i : ι) :
    T.surfaceFeed.logMutationPrime k (T.monomialImage k i) = Pi.single i 1 := by
  have h (c : ℝ) : T.surfaceFeed.logMutationPrime k (Pi.single k c) = Pi.single k (-c) := by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [hT.logMutationPrime_apply, Pi.single_apply, adjacency]
    · simp [hT.logMutationPrime_apply, hj]
  unfold monomialImage
  split_ifs with hi
  · rw [map_neg, h, hi, Pi.single_neg, neg_neg]
  · rw [map_add, map_smul, h]
    ext j
    rcases eq_or_ne j k with rfl | hj
    · have : (T.adjacency i j : ℝ) = -T.adjacency j i := by simp [adjacency]
      simp [hT.logMutationPrime_apply, Pi.single_apply, Ne.symm hi, this]
    · simp [hT.logMutationPrime_apply, hj]

/-- It carries the forms `∑ σ_ij a_j` of the flipped triangulation to the combinations of those of
the triangulation. -/
theorem IsFlip.sum_adjacency_logMutationPrime {k : ι} (hk : T.IsFlip T' k) (hT : T.IsNondegenerate)
    (hT' : T'.IsNondegenerate) (i : ι) (a : ι → ℝ) :
    ∑ j, (T'.adjacency i j : ℝ) * T.surfaceFeed.logMutationPrime k a j =
      ∑ l, T.monomialImage k i l * ∑ j, (T.adjacency l j : ℝ) * a j := by
  have := T.isFareyAction
  have hc := hk.cornerCount_eq_zero_or (isNondegenerate_iff.1 hT) (isNondegenerate_iff.1 hT')
  have hmax (j : ι) : max (-(T.adjacency k j : ℝ)) 0 = T.cornerCount j k ∧
      max (T.adjacency j k : ℝ) 0 = T.cornerCount j k := by
    rcases hc j with h | h <;> simp [adjacency, h]
  have hchange (j : ι) : T.surfaceFeed.logMutationPrime k a j =
      a j + if j = k then ∑ l, (T.cornerCount l k : ℝ) * a l - 2 * a k else 0 := by
    rw [hT.logMutationPrime_apply]
    rcases eq_or_ne j k with rfl | hj
    · simp only [Function.update_self, hmax, if_true]
      ring
    · simp [hj]
  have hright (j : ι) : (T'.adjacency j k : ℝ) = -T.adjacency j k := by
    rw [hk.adjacency_right]; push_cast; rfl
  have hself : (T.adjacency k k : ℝ) = 0 := by simp [adjacency]
  simp only [hchange, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hright]
  unfold monomialImage
  split_ifs with hi
  · subst hi
    have h (j : ι) : (T'.adjacency i j : ℝ) = -T.adjacency i j := by
      have := hk.adjacency_right j
      simp only [adjacency] at this ⊢
      push_cast
      have : (T'.cornerCount j i : ℝ) - T'.cornerCount i j =
          -(T.cornerCount j i - T.cornerCount i j) := by exact_mod_cast this
      linarith
    simp [h, hself, Pi.single_apply]
  · have h (j : ι) : (T'.adjacency i j : ℝ) * a j = T.adjacency i j * a j +
        T.adjacency i k * (T.cornerCount j k * a j) + T.cornerCount i k * (T.adjacency k j * a j) -
          if j = k then 2 * (T.adjacency i k : ℝ) * a j else 0 := by
      rcases eq_or_ne j k with rfl | hj
      · rw [hright, hself, if_pos rfl, isNondegenerate_iff.1 hT]
        push_cast
        ring
      · rw [hk.adjacency_of_ne hi hj, if_neg hj]
        simp only [adjacency]
        push_cast
        ring
    have hm : ((max (T.adjacency i k) 0 : ℤ) : ℝ) = T.cornerCount i k := by
      push_cast; exact (hmax i).2
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    ring

/-- **The monomial part of a flip.**  On the square-integrable functions of the logarithms `a` of
the `A`-coordinates let the generators of two triangulations without self-folded triangle be
`x_p = π i ħ ∂/∂a_p - ∑ σ_pq a_q`, so that `exp (i ∑ v_p x_p)` takes `f` to
`exp (-i ∑ v_p σ_pq a_q) f (a - π ħ v)`.  Then the unitary operator induced by the linear map of
the `A`-coordinates under the flip at `k`, `a_k ↦ ∑ [-σ_kq]₊ a_q - a_k`, is a monomial
intertwiner of the flip. -/
theorem isMonomialIntertwiner_of_coordinates {k : ι} (hk : T.IsFlip T' k)
    (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate) {ħ : ℝ}
    {W W' : (ι → ℝ) → Lp ℂ 2 (volume : Measure (ι → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ι → ℝ))}
    {K : Lp ℂ 2 (volume : Measure (ι → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ι → ℝ))}
    (hW : ∀ v f, W v f =ᵐ[volume] fun a =>
      Complex.exp (-(∑ i, ∑ j, v i * T.adjacency i j * a j : ℝ) * Complex.I) *
        f (a - (Real.pi * ħ) • v))
    (hW' : ∀ v f, W' v f =ᵐ[volume] fun a =>
      Complex.exp (-(∑ i, ∑ j, v i * T'.adjacency i j * a j : ℝ) * Complex.I) *
        f (a - (Real.pi * ħ) • v))
    (hK : ∀ f, K f =ᵐ[volume] fun a =>
      f (Function.update a k (∑ j, max (-(T.adjacency k j : ℝ)) 0 * a j - a k))) :
    T.IsMonomialIntertwiner k W W' K := by
  have hm := LinearMap.measurePreserving_volume_of_involutive
    (T.surfaceFeed.logMutationPrime_involutive k)
  simp only [← hT.logMutationPrime_apply] at hK
  intro i t f
  refine Lp.ext ?_
  have hsub : MeasurePreserving (fun a : ι → ℝ => a - (Real.pi * ħ) • (t • T.monomialImage k i))
    volume volume := measurePreserving_sub_right volume _
  filter_upwards [hK (W' (t • Pi.single i 1) f),
    hm.quasiMeasurePreserving.ae_eq_comp (hW' (t • Pi.single i 1) f),
    hW (t • T.monomialImage k i) (K f), hsub.quasiMeasurePreserving.ae_eq_comp (hK f)]
    with a h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h4
  rw [h1, h3, h4, h2]
  have h : ∑ l, ∑ j, (t • Pi.single i 1 : ι → ℝ) l * T'.adjacency l j *
      T.surfaceFeed.logMutationPrime k a j =
        ∑ l, ∑ j, (t • T.monomialImage k i) l * T.adjacency l j * a j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← hk.sum_adjacency_logMutationPrime hT hT' i a]
    simp [Pi.single_apply]
  rw [h, map_sub, map_smul, map_smul, hT.logMutationPrime_monomialImage]

end FareySet.IdealTriangulation
