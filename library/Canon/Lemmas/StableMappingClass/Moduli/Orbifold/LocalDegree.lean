/-
The local class of a simplex read through a differentiable map.
-/
import Canon.Lemmas.Duality.OrientationCycle
import Canon.Lemmas.Manifold.LocalCycleAffine
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The local degree of a differentiable map at a regular point

A small affine simplex with a positive frame, read through a map of `ℝⁿ` with a derivative of
positive determinant at its point, represents the orientation at the image: by straight segments
it is homologous, relative to the complement of the image, to the simplex of the derivative.

## Main results

* `StableMappingClass.isOrientationCycleAt_affineSimplexOn_of_hasFDerivAt`.
-/

open CategoryTheory Simplicial Opposite Module Set
open scoped Topology

noncomputable section

namespace StableMappingClass

open AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ} {π : M → EuclideanSpace ℝ (Fin n)}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- **An affine simplex read through a map with positive derivative.**  Let `f` be continuous on
`D`, let it take the value `π x` only at `p` and have there a derivative `A` of positive
determinant.  A simplex in `D` with `p` in its interior and a positive frame, read through `f`
and the local inverse `e` of `π`, represents the orientation at `x`. -/
theorem isOrientationCycleAt_affineSimplexOn_of_hasFDerivAt {x : M} (hx : x ∈ e.source)
    (he : EqOn e π e.source) {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hfc : ContinuousOn f D)
    (hfD : MapsTo f D e.target) {p : EuclideanSpace ℝ (Fin n)} (hfp : f p = π x)
    (hinj : ∀ q ∈ D, f q = π x → q = p)
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : HasFDerivAt f A p)
    (hdet : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = p)
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hb : ∀ i, b i = a i.succ - a 0)
    (hbdet : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) :
    IsOrientationCycleAt π (Finsupp.single
      (affineSimplexOn (e.continuousOn_symm.comp hfc hfD) a ha) (1 : ℤ)) x := by
  have hli : LinearIndependent ℝ fun i : Fin n => a i.succ - a 0 := by
    convert b.linearIndependent using 1
    exact funext fun i => (hb i).symm
  have hbd : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) →
      SingularSimplex.affine a t - p ≠ 0 := fun t ⟨i, hi⟩ ht => (ht₀ i).ne
    ((Manifold.eq_of_affine_eq_of_linearIndependent hli
      ((sub_eq_zero.1 ht).trans h₀.symm) i).symm.trans hi).symm
  -- the derivative bounds from below
  set L := LinearEquiv.toContinuousLinearEquiv (LinearMap.equivOfDetNeZero
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) hdet.ne') with hL
  set N := ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
  have hNA : ∀ v, ‖v‖ ≤ N * ‖A v‖ := fun v => by
    have h1 : L.symm (A v) = v := L.symm_apply_apply v
    calc ‖v‖ = ‖L.symm (A v)‖ := by rw [h1]
      _ ≤ N * ‖A v‖ :=
        (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm (A v)
  have hN1 : 0 < N + 1 := by positivity
  set ε := 1 / (N + 1)
  have hε : 0 < ε := by positivity
  have hεN : ε * N < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hN1]
    exact lt_add_one N
  -- a bound for the simplex, and a small factor
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : stdSimplex ℝ (Fin (n + 1)),
      ‖SingularSimplex.affine a t - p‖ ≤ R := by
    refine ⟨∑ k, ‖a k - p‖ + 1, by positivity, fun t => ?_⟩
    rw [Manifold.affine_sub_const_eq_sum]
    refine le_add_of_le_of_nonneg ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)) zero_le_one
    rw [norm_smul, Real.norm_of_nonneg (stdSimplex.zero_le t k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (stdSimplex.le_one t k)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1
    (e.open_target.mem_nhds (show π x ∈ e.target from he hx ▸ e.map_source hx))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.1 (hA.isLittleO.def hε)
  obtain ⟨s, hs0, hs1, hsr, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * R < r ∧
      s * R * (‖A‖ + ε) < ρ := by
    have h1 : Filter.Tendsto (fun s : ℝ => s * R) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul R)).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s : ℝ => s * R * (‖A‖ + ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.mul_const (‖A‖ + ε)
    obtain ⟨s, hs, hsr, hsρ, hs1⟩ := (eventually_mem_nhdsWithin.and
      ((h1.eventually_lt_const hr).and ((h2.eventually_lt_const hρ).and
        (nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one))))).exists
    exact ⟨s, hs, hs1, hsr, hsρ⟩
  -- the shrunk simplex
  have ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => p + s • (a k - p)) t ∈ D := fun t => by
    obtain ⟨t', ht'⟩ := Manifold.exists_affine_eq_add_smul_sub a t₀ t hs0.le hs1
    rw [h₀, ← affine_homothety] at ht'
    rw [← ht']
    exact ha t'
  have hD1 := homologousRel_affineSimplexOn_shrink (e.continuousOn_symm.comp hfc hfD) (x := x)
    (p := p) (fun q hq hqx => hinj q hq (by
      have hqx' : e.symm (f q) = x := hqx
      rw [← e.right_inv (hfD hq), hqx', he hx]))
    a ha hli t₀ ht₀ h₀ hs0 hs1 ha'
  have hrem : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      ‖f (p + s • (SingularSimplex.affine a t - p)) - π x -
        s • A (SingularSimplex.affine a t - p)‖ ≤ ε * s * ‖SingularSimplex.affine a t - p‖ := by
    intro t
    have h := hrp (y := p + s • (SingularSimplex.affine a t - p)) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_mul_of_nonneg_left (hR t) hs0.le).trans_lt hsr)
    rwa [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hs0.le, hfp, ← mul_assoc]
      at h
  -- the segments to the simplex of the derivative
  let P : stdSimplex ℝ (Fin (n + 1)) × unitInterval → EuclideanSpace ℝ (Fin n) := fun q =>
    π x + s • A (SingularSimplex.affine a q.1 - p) + (1 - (q.2 : ℝ)) •
      (f (p + s • (SingularSimplex.affine a q.1 - p)) - π x -
        s • A (SingularSimplex.affine a q.1 - p))
  have hP2 : ∀ q : stdSimplex ℝ (Fin (n + 1)) × unitInterval,
      ‖(1 - (q.2 : ℝ)) • (f (p + s • (SingularSimplex.affine a q.1 - p)) - π x -
        s • A (SingularSimplex.affine a q.1 - p))‖ ≤
      ε * s * ‖SingularSimplex.affine a q.1 - p‖ := fun q => by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [q.2.2.1])).trans (hrem q.1)
  have hPtgt : ∀ q, P q ∈ e.target := fun q => by
    refine hρt ?_
    simp only [P, Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc _ ≤ s * (‖A‖ * R) + ε * s * R := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((hP2 q).trans
            (mul_le_mul_of_nonneg_left (hR q.1) (by positivity))))
          rw [norm_smul, Real.norm_of_nonneg hs0.le]
          exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hR q.1) (norm_nonneg _))) hs0.le
      _ = s * R * (‖A‖ + ε) := by ring
      _ < ρ := hsρ
  have hPc : Continuous P := by
    have h0 : Continuous fun q : stdSimplex ℝ (Fin (n + 1)) × unitInterval =>
        SingularSimplex.affine a q.1 - p :=
      ((SingularSimplex.affine a).continuous.comp continuous_fst).sub continuous_const
    have h1 : Continuous fun q : stdSimplex ℝ (Fin (n + 1)) × unitInterval =>
        f (p + s • (SingularSimplex.affine a q.1 - p)) :=
      hfc.comp_continuous (continuous_const.add (h0.const_smul s)) fun q => by
        rw [← affine_homothety]
        exact ha' q.1
    exact (continuous_const.add ((A.continuous.comp h0).const_smul s)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        ((h1.sub continuous_const).sub ((A.continuous.comp h0).const_smul s)))
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, M) :=
    ⟨fun q => e.symm (P q), e.continuousOn_symm.comp_continuous hPc hPtgt⟩
  have hHbd : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) →
      ∀ r, H (t, r) ∈ ({x}ᶜ : Set M) := by
    intro t ht r hr
    have h1 : P (t, r) = π x := by
      rw [← e.right_inv (hPtgt (t, r)), ← he hx]
      exact congrArg e hr
    have h2 := hP2 (t, r)
    simp only [P, add_assoc, add_eq_left] at h1
    rw [eq_neg_of_add_eq_zero_right h1, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le,
      mul_comm ε s, mul_assoc] at h2
    have h3 := le_of_mul_le_mul_left h2 hs0
    have h4 := hNA (SingularSimplex.affine a t - p)
    have h5 : 0 < ‖SingularSimplex.affine a t - p‖ := norm_pos_iff.2 (hbd t ht)
    have h6 : 0 ≤ N := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 h6]
  -- the simplex of the derivative
  let A' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
  have ha'' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine
        (fun k => π x + s • A' (a k - p)) t ∈ e.target := by
    intro t
    have h := hPtgt (t, 1)
    rw [Manifold.affine_add_smul_map_sub]
    simpa [P, A'] using h
  have hfinal := Manifold.homologousRel_single_ofMap_of_homotopy ({x}ᶜ : Set M) H hHbd
    (σ₀ := ⟨fun t => e.symm (f (SingularSimplex.affine (fun k => p + s • (a k - p)) t)),
      (e.continuousOn_symm.comp hfc hfD).comp_continuous
        (SingularSimplex.affine _).continuous ha'⟩)
    (σ₁ := ⟨fun t => e.symm (SingularSimplex.affine
        (fun k => π x + s • A' (a k - p)) t),
      e.continuousOn_symm.comp_continuous (SingularSimplex.affine _).continuous ha''⟩)
    (fun t => by
      change e.symm (f _) = e.symm (P (t, 0))
      rw [affine_homothety]
      congr 1
      simp only [P, Set.Icc.coe_zero, sub_zero, one_smul]
      abel)
    fun t => by
      change e.symm _ = e.symm (P (t, 1))
      rw [Manifold.affine_add_smul_map_sub]
      simp [P, A']
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝˣ, ∀ i, (u i : ℝ) = s :=
    ⟨fun _ => Units.mk0 s hs0.ne', fun _ => rfl⟩
  refine ⟨e, _, ha'', t₀, (b.map (LinearMap.equivOfDetNeZero _ hdet.ne')).unitsSMul u, hx, he, ht₀,
    ?_, fun i => ?_, ?_, (hD1.trans hfinal).symm⟩
  · rw [Manifold.affine_add_smul_map_sub, h₀, sub_self, map_zero, smul_zero, add_zero]
  · rw [Basis.unitsSMul_apply, Basis.map_apply, Units.smul_def, hu, hb]
    change s • A' _ = _
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right]
  · have h : ((b.map (LinearMap.equivOfDetNeZero _ hdet.ne')).unitsSMul u :
        Fin n → EuclideanSpace ℝ (Fin n)) =
        (s • A') ∘ b := funext fun i => by
      rw [Basis.unitsSMul_apply, Basis.map_apply, Units.smul_def, hu]
      rfl
    rw [h, Basis.det_comp, LinearMap.det_smul]
    positivity

end StableMappingClass
