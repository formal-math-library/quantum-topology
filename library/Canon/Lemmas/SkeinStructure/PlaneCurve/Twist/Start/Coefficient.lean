import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.ValueRepr
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Coord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Pairs

/-!
# The start of the twist

The coefficient of a Schur function in the series of the twist counts the good ideals, up to the
sign of the diagram, and these are the good chains at time zero.

## Main results

* `SkeinStructure.PlaneCurve.coeff_schurSeries_symSeries`.
* `SkeinStructure.PlaneCurve.coeff_schurSeries_twistPoly`.
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- For a polynomial with `g (0, y) = y ^ n` the good ideals are constructible and the coefficient
of a Schur function is their signed Euler characteristic. -/
theorem coeff_schurSeries_symSeries {g : Polynomial (PowerSeries ℂ)} (hg : g.Monic)
    (h0 : g.map PowerSeries.constantCoeff = Polynomial.X ^ g.natDegree) {μ : YoungDiagram}
    (hμ : μ.cells.card = g.natDegree) (l : ℕ) :
    IsConstructible (subspaceCoord '' goodIdeals g μ g.natDegree l) ∧
      PowerSeries.coeff l (schurSeries μ (symSeries g)) =
        schurSign μ * subspaceChi (goodIdeals g μ g.natDegree l) := by
  classical
  obtain ⟨N, P, a, η, G, φ, hU, hd, hP, -, -, hframe⟩ := exists_orbitPieces g hg l
  have hmem : ∀ {k W}, W ∈ P k → W ∈ idealSubspaces g l := fun h => hU ▸ mem_iUnion.2 ⟨_, h⟩
  set K := Finset.univ.filter fun k => ∃ b, IsGoodBasis μ (a k) (η k) b
  have hgood : goodIdeals g μ g.natDegree l = ⋃ k ∈ K, P k := by
    ext W
    simp only [mem_iUnion, K, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hW, h⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ (show W ∈ idealSubspaces g l from hW))
      exact ⟨k, ((hframe k W hk).exists_isGoodBasis_iff hW hμ).2 h, hk⟩
    · rintro ⟨k, hb, hk⟩
      exact ⟨hmem hk, ((hframe k W hk).exists_isGoodBasis_iff (hmem hk) hμ).1 hb⟩
  have himage : subspaceCoord '' goodIdeals g μ g.natDegree l =
      ⋃ k ∈ K, subspaceCoord '' P k := by
    simp only [hgood, image_iUnion]
  refine ⟨himage ▸ IsConstructible.iUnion_finset K fun k _ => hP k, ?_⟩
  rw [schurSeries, PowerSeries.coeff_mk, symSeries, orbitSeries, PowerSeries.coeff_mk,
    subspaceSum_eq_sum P (fun k => omega (a k) (η k)) hP hd hU fun k W hW =>
      (hframe k W hW).idealValue_eq hg (hmem hW) fun _ e a η => omega_conj e a η,
    subspaceChi, himage, chi_iUnion_finset K (fun k _ => hP k) fun k _ k' _ h =>
      (disjoint_image_iff subspaceCoord_injective).2 (hd h),
    Finset.mul_sum, map_sum, Finset.sum_apply']
  simp only [K, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  rcases (P k).eq_empty_or_nonempty with h | ⟨W, hW⟩
  · have : subspaceChi (P k) = 0 := by rw [subspaceChi, h, image_empty, chi_empty]
    rw [this, show chi (subspaceCoord '' P k) = 0 from this]
    simp
  · rw [repr_omega_of_isNilpotent μ (a k) (η k)
      ((hframe k W hW).isNilpotent hg h0 (hmem hW))]
    split_ifs
    · exact mul_comm _ _
    · exact mul_zero _

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram}

/-- **The start.** The coefficient of a Schur function in the series of the twist is the signed
Euler characteristic of the good chains at time zero. -/
theorem coeff_schurSeries_twistPoly (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree)
    (D l : ℕ) (hD : 0 < D) :
    PowerSeries.coeff l (schurSeries μ (symSeries (twistPoly f))) =
      schurSign μ * subspaceChi (goodChains f μ D 0 l) := by
  have hdeg : (twistPoly f).natDegree = f.natDegree := Polynomial.natDegree_scaleRoots _ _
  have hmon : (twistPoly f).Monic := (Polynomial.monic_scaleRoots_iff _).2 hf
  have h0 : (twistPoly f).map PowerSeries.constantCoeff =
      Polynomial.X ^ (twistPoly f).natDegree := by
    ext i
    rw [Polynomial.coeff_map, coeff_twistPoly, Polynomial.coeff_X_pow, hdeg, map_mul, map_pow,
      PowerSeries.constantCoeff_X]
    rcases lt_trichotomy i f.natDegree with h | rfl | h
    · rw [zero_pow (by omega), zero_mul, if_neg h.ne]
    · simp [hf.coeff_natDegree]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h, h.ne']
  obtain ⟨hc, hcoeff⟩ := coeff_schurSeries_symSeries hmon h0 (hμ.trans hdeg.symm) l
  rw [hdeg] at hc hcoeff
  rw [hcoeff, goodChains_zero hf hn hμ hD, (subspaceChi_image_idealChain
    (add_natDegree_lt_chainBound f l) hD f (twistPoly f) (fun i _ => coeff_twistPoly f i) hc
    fun W hW => hW.1).2]

end SkeinStructure.PlaneCurve

end
