import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.Trefoil.Eigenvalues
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.SeifertTube
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.TubeGroup

/-!
# The meridian and the longitude of the trefoil

The tube about the trefoil is Seifert framed, and the eigenvalue pairs of its meridian and
longitude cut out the curves `L = 1` and `L M⁶ = -1`.
-/

noncomputable section

open Polynomial Canon.CharacterVariety

namespace Canon.KnotExample

/-- The tube about the trefoil has the preferred longitude. -/
theorem isSeifertFramed_trefoilTube : IsSeifertFramed trefoilTube :=
  ⟨isTube_trefoilTube, isNullHomologousCurve_trefoilLongitude⟩

/-- The eigenvalue pairs in an abstract group, where the longitude is `c` over the sixth power
of the meridian. -/
private theorem eigenvalueSet_eq {G : Type} [Group G] {μ c d L : G} (hd : d = μ ^ 6)
    (hL : L = c * d⁻¹) : eigenvalueSet μ L = eigenvalueSet μ (c * (μ ^ 6)⁻¹) := by
  rw [hL, hd]

/-- The longitude through the orbit class and a power of the meridian, with the power named, so
that later comparisons do not unfold the classes. -/
private theorem exists_longitude_eq : ∃ d, d = torusClass 1 0 ^ 6 ∧
    isTube_trefoilTube.longitudeClass = torusClass 6 1 * d⁻¹ :=
  ⟨_, rfl, longitudeClass_eq⟩

theorem eigenvalueSet_trefoilTube_subset {p : ℂ × ℂ}
    (hp : p ∈ eigenvalueSet isTube_trefoilTube.meridianClass isTube_trefoilTube.longitudeClass) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (p.1 = 1 ∨ p.1 * p.2 ^ 6 = -1) := by
  obtain ⟨x, y, hxy, hgen, hlift⟩ := exists_gens_lift_trefoilTube
  obtain ⟨d, hd, hL⟩ := exists_longitude_eq
  rw [← torusClass_meridian] at hp
  exact TrefoilGroup.eigenvalueSet_subset hxy hgen hlift cuspDegree cuspDegree_torusClass_meridian
    torusClass_orbit_comm cuspDegree_orbit ((eigenvalueSet_eq hd hL).le hp)

/-- Both curves lie in the closure of the eigenvalue pairs. -/
theorem mem_closure_eigenvalueSet_trefoilTube {p : ℂ × ℂ} (hm : p.2 ≠ 0)
    (hp : p.1 = 1 ∨ p.1 * p.2 ^ 6 = -1) :
    p ∈ planeZariskiClosure
      (eigenvalueSet isTube_trefoilTube.meridianClass isTube_trefoilTube.longitudeClass) := by
  obtain ⟨x, y, hxy, hgen, hlift⟩ := exists_gens_lift_trefoilTube
  obtain ⟨l, m⟩ := p
  simp only at hm hp
  obtain ⟨d, hd, hL⟩ := exists_longitude_eq
  rw [← torusClass_meridian]
  refine (congrArg planeZariskiClosure (eigenvalueSet_eq hd hL)).ge ?_
  intro q hq
  rcases hp with rfl | hp
  · exact hq _ (TrefoilGroup.one_mem_eigenvalueSet cuspDegree cuspDegree_torusClass_meridian
      cuspDegree_orbit hm)
  · have hl : l = -(m ^ 6)⁻¹ :=
      mul_right_cancel₀ (pow_ne_zero 6 hm) (by rw [hp, neg_mul, inv_mul_cancel₀ (pow_ne_zero 6 hm)])
    set N := q.natDegree
    let h : ℂ[X] := ∑ i ∈ Finset.range (N + 1),
      q.coeff i * (C ((-1 : ℂ) ^ i) * X ^ (6 * (N - i)))
    have hh : ∀ a : ℂ, a ≠ 0 → h.eval a = (a ^ 6) ^ N * q.evalEval a (-(a ^ 6)⁻¹) := fun a ha => by
      conv_rhs => rw [evalEval, eval_eq_sum_range (p := q), eval_finsetSum, Finset.mul_sum]
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simp only [eval_mul, eval_pow, eval_X, eval_C]
      rw [pow_mul, pow_sub₀ _ (pow_ne_zero 6 ha) hiN, neg_pow ((a ^ 6)⁻¹), inv_pow]
      ring
    have h0 : h = 0 := eq_zero_of_infinite_isRoot h
      ((TrefoilGroup.infinite_curve hxy hgen hlift cuspDegree cuspDegree_torusClass_meridian
        torusClass_orbit_comm cuspDegree_orbit).mono fun a ha => by
          show h.eval a = 0
          rw [hh a ha.1, hq _ ha.2, mul_zero])
    have := hh m hm
    rw [h0, eval_zero, ← hl] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ hm))

end Canon.KnotExample

end
