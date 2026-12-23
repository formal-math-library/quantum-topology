/-
The link of a germ whose zero set is a finite union of analytic branches.
-/
import Canon.PlaneCurve.SingularityLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.PlaneCurve.BranchCircle
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The link of a germ with finitely many branches

If the zero set of a germ near the origin is a union of finitely many injective analytic curves
that meet only at the origin, then every small sphere meets it in one positively oriented circle
on each of them, and these circles depend smoothly on the radius: the germ has a link, with one
component for each branch.

## Main results

* `PlaneCurve.exists_isSingularityLink_of_branches`: the link, from the branches.
-/

noncomputable section

open Metric Set Filter Function
open scoped Topology Manifold ContDiff ComplexConjugate

namespace PlaneCurve

/-- The real coordinates of a pair of complex numbers. -/
theorem exists_realCoords :
    ∃ L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ p, complexCoords (L p) = ![p.1, p.2]) ∧
      (∀ p, ‖L p‖ ^ 2 = Complex.normSq p.1 + Complex.normSq p.2) ∧
      ∀ v, L (⟨v 0, v 1⟩, ⟨v 2, v 3⟩) = v := by
  let F : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }
  refine ⟨F.toContinuousLinearMap, fun p => ?_, fun p => ?_, fun v => ?_⟩
  · funext j
    fin_cases j <;> simp [F, complexCoords]
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [F, Complex.normSq_apply, sq]
    ring
  · ext i
    fin_cases i <;> simp [F]

/-- **The link of a germ with finitely many branches.**  If the zero set of `f` near the origin is
covered by finitely many injective analytic curves through the origin that meet only there, then
`f` has a link, with one component for each curve. -/
theorem exists_isSingularityLink_of_branches {f : convergentSeries} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ → ℂ × ℂ) (hz : ∀ i, DifferentiableOn ℂ (z i) (ball 0 r))
    (hz0 : ∀ i, z i 0 = 0)
    (hinj : ∀ i j, ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, s ≠ 0 → z i s = z j t →
      i = j ∧ s = t)
    (hzero : ∀ i, ∀ t ∈ ball (0 : ℂ) r, eval f (z i t).1 (z i t).2 = 0)
    (hcover : ∀ ρ > 0, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), eval f p.1 p.2 = 0 →
      ∃ i t, ‖t‖ < ρ ∧ z i t = p) :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      IsSingularityLink f L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have han : ∀ i, AnalyticAt ℂ (z i) 0 := fun i => (hz i).analyticAt (ball_mem_nhds _ hr)
  have hne : ∀ i, ¬∀ᶠ t in 𝓝 0, z i t = 0 := fun i h => by
    obtain ⟨s, ⟨hs, hsr⟩, hs0⟩ := (((h.and (eventually_of_mem (ball_mem_nhds _ hr)
      fun t ht => ht)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    exact hs0 (hinj i i s hsr 0 (mem_ball_self hr) hs0 (hs.trans (hz0 i).symm)).2
  choose τ ε₀ r' hε₀ hr' hsm hτ using fun i =>
    exists_branchCircles (han i) (hz0 i) (hne i) (ball_mem_nhds (0 : ℂ) hr)
  -- one radius of parameters and one range of radii for all the branches
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, x < r' i ∧ x < ε₀ i := eventually_all.2 fun i =>
    ((eventually_lt_nhds (hr' i)).and (eventually_lt_nhds (hε₀ i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρpos⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 (hcover ρ hρpos)
  set ε₁ := min ρ δ
  have hε₁ : 0 < ε₁ := lt_min hρpos hδ
  have hmem : ∀ {ε}, ε ∈ Ioo 0 ε₁ → ∀ i, ε ∈ Ioo 0 (ε₀ i) := fun {ε} h i =>
    ⟨h.1, (h.2.trans_le (min_le_left _ _)).trans (hρ i).2⟩
  obtain ⟨L4, hcc, hnorm, hinv⟩ := exists_realCoords
  set c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun i ε θ => ε⁻¹ • L4 (z i (τ i ε θ)) with hc
  have hcC : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i θ,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => c i q.1 q.2) (ε, θ) := fun {ε} h i θ => by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => τ i q.1 q.2) (ε, θ) :=
      (hsm i).contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds (hmem h i)) univ_mem)
    have h2 : ContDiffAt ℝ ∞ (z i) (τ i ε θ) :=
      ((((hτ i ε (hmem h i)).2.1 θ).2.2.1).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (contDiffAt_fst.inv h.1.ne').smul
      (L4.contDiff.contDiffAt.comp _ (h2.comp (ε, θ) h1))
  have hsq : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i θ, c i ε θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro ε h i θ
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      one_pow, hc, norm_smul, mul_pow, hnorm, ((hτ i ε (hmem h i)).2.1 θ).2.2.2.1,
      Real.norm_of_nonneg (inv_nonneg.2 h.1.le), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h.1.ne')]
  -- the orientation
  have hpos : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i, IsPositiveCurve (c i ε) := fun {ε} h i θ => by
    obtain ⟨-, -, hγa, -, him⟩ := (hτ i ε (hmem h i)).2.1 θ
    have h1 : ContDiffAt ℝ ∞ (τ i ε) θ :=
      ((hsm i).contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds (hmem h i)) univ_mem)).comp θ
        (contDiffAt_const.prodMk contDiffAt_id)
    have h2 : HasDerivAt (c i ε) (ε⁻¹ • L4 (deriv (τ i ε) θ • deriv (z i) (τ i ε θ))) θ :=
      (L4.hasFDerivAt.comp_hasDerivAt θ (hγa.differentiableAt.hasDerivAt.scomp θ
        (h1.differentiableAt (by simp)).hasDerivAt)).const_smul ε⁻¹
    rw [h2.deriv]
    simp only [hc]
    rw [← L4.map_smul, ← L4.map_smul, hcc, hcc]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    refine lt_of_lt_of_eq (mul_pos (pow_pos (inv_pos.2 h.1) 2) him) ?_
    rw [← Complex.im_ofReal_mul]
    congr 1
    push_cast
    ring
  have hd : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i θ, deriv (c i ε) θ ≠ 0 := fun {ε} h i θ hd0 => by
    have := hpos h i θ
    rw [hd0] at this
    simp [complexCoords] at this
  have hper : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i, Periodic (c i ε) (2 * Real.pi) := fun {ε} h i θ => by
    simp only [hc]
    rw [(hτ i ε (hmem h i)).1 θ]
  have hci : ∀ {ε} (_ : ε ∈ Ioo 0 ε₁) i j s t, c i ε s = c j ε t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun {ε} h i j s t hst => by
    have hst' : z i (τ i ε s) = z j (τ j ε t) := by
      have := congrArg complexCoords (smul_right_injective _ (inv_ne_zero h.1.ne') hst)
      rw [hcc, hcc] at this
      exact Prod.ext (congrFun this 0) (congrFun this 1)
    obtain ⟨rfl, he⟩ := hinj i j _ ((hτ i ε (hmem h i)).2.1 s).1 _
      ((hτ j ε (hmem h j)).2.1 t).1 ((hτ i ε (hmem h i)).2.1 s).2.1 hst'
    exact ⟨rfl, (hτ i ε (hmem h i)).2.2.1 s t he⟩
  -- the links, and their family over the real line
  have hlink : ∀ ε ∈ Ioo 0 ε₁,
      ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        (∀ i θ, (L i θ : EuclideanSpace ℝ (Fin 4)) = c i ε θ) ∧ IsLinkAtRadius f ε L := by
    intro ε h
    refine ⟨Knot.Link.ofSphereCurve (fun i => c i ε)
      (fun i => contDiff_iff_contDiffAt.2 fun θ =>
        (hcC h i θ).comp θ (contDiffAt_const.prodMk contDiffAt_id))
      (hsq h) (hper h) (hd h) (hci h), fun i θ => rfl, ?_, fun i θ => hpos h i θ⟩
    ext p
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, zeroLocus, mem_ofPred_eq]
    constructor
    · rintro ⟨i, θ, rfl⟩
      obtain ⟨hτU, -⟩ := (hτ i ε (hmem h i)).2.1 θ
      rw [Knot.Link.ofSphereCurve_apply, hc]
      simp only [← L4.map_smul, hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst,
        Prod.smul_snd, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 h.1.ne')]
      exact hzero i _ hτU
    · intro hp
      set v := (p : EuclideanSpace ℝ (Fin 4))
      set q : ℂ × ℂ := ε • ((⟨v 0, v 1⟩ : ℂ), (⟨v 2, v 3⟩ : ℂ)) with hq
      have hq' : eval f q.1 q.2 = 0 := by
        simpa [q, complexCoords, Complex.real_smul] using hp
      have hLq : L4 q = ε • v := by rw [hq, L4.map_smul, hinv]
      have hqsq : Complex.normSq q.1 + Complex.normSq q.2 = ε ^ 2 := by
        rw [← hnorm, hLq, norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
          Real.norm_of_nonneg h.1.le]
      have hqnorm : ‖q‖ < δ := by
        refine lt_of_le_of_lt ?_ (h.2.trans_le (min_le_right _ _))
        rw [Prod.norm_def, max_le_iff]
        constructor <;>
        · refine le_of_sq_le_sq ?_ h.1.le
          rw [← hqsq, Complex.sq_norm]
          nlinarith [Complex.normSq_nonneg q.1, Complex.normSq_nonneg q.2]
      obtain ⟨i, t, ht, hzt⟩ := hδball q (mem_ball_zero_iff.2 hqnorm) hq'
      have hts : Complex.normSq (z i t).1 + Complex.normSq (z i t).2 = ε ^ 2 := by
        rw [hzt, hqsq]
      obtain ⟨θ, hθ⟩ := (hτ i ε (hmem h i)).2.2.2 t
        (mem_ball_zero_iff.2 (ht.trans (hρ i).1)) hts
      refine ⟨i, θ, Subtype.ext ?_⟩
      rw [Knot.Link.ofSphereCurve_apply, hc]
      simp only [hθ, hzt, hLq, smul_smul, inv_mul_cancel₀ h.1.ne', one_smul, v]
  choose Lk hLk hLkr using hlink
  -- the radius as a function of the parameter of an isotopy
  set e : ℝ → ℝ := fun u => ε₁ * (1 + Real.exp u)⁻¹ with he
  have hpos1 : ∀ u, (0 : ℝ) < 1 + Real.exp u := fun u => add_pos one_pos (Real.exp_pos u)
  have hemem : ∀ u, e u ∈ Ioo 0 ε₁ := fun u => by
    refine ⟨mul_pos hε₁ (inv_pos.2 (hpos1 u)), mul_lt_of_lt_one_right hε₁ ?_⟩
    exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos u))
  have hesurj : ∀ ε ∈ Ioo 0 ε₁, ∃ u, e u = ε := fun ε h => by
    refine ⟨Real.log (ε₁ / ε - 1), ?_⟩
    have h1 : 0 < ε₁ / ε - 1 := by
      rw [sub_pos, one_lt_div h.1]
      exact h.2
    rw [he]
    simp only
    rw [Real.exp_log h1, add_sub_cancel, inv_div, mul_div_cancel₀ _ hε₁.ne']
  set F := fun u => Lk (e u) (hemem u)
  have hF : Knot.Link.IsSmoothFamily F := fun i => by
    have heC : ∀ u, ContDiffAt ℝ ∞ e u := fun u => contDiffAt_const.mul
      ((contDiffAt_const.add Real.contDiff_exp.contDiffAt).inv (hpos1 u).ne')
    have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ => c i (e q.1) q.2 := contDiff_iff_contDiffAt.2 fun q =>
      ContDiffAt.comp q (g := fun p : ℝ × ℝ => c i p.1 p.2) (f := fun p => (e p.1, p.2))
        (hcC (hemem q.1) i q.2) (((heC q.1).comp q contDiffAt_fst).prodMk contDiffAt_snd)
    have hCM := Manifold.contMDiff_sphere_prod_of_contDiff (m := 3) hC
      fun q => hsq (hemem q.1) i q.2
    exact hCM.congr fun q => Subtype.ext (hLk (e q.1) (hemem q.1) i q.2)
  refine ⟨F 0, ε₁, hε₁, fun ε h0 h1 => ?_⟩
  obtain ⟨u, rfl⟩ := hesurj ε ⟨h0, h1⟩
  exact ⟨F u, hLkr _ (hemem u),
    ⟨1, by rw [Knot.Link.reindex_one]; exact Knot.Link.isotopic_of_isSmoothFamily hF u 0⟩⟩

end PlaneCurve
