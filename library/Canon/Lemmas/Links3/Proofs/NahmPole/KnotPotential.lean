/-
The potential of a model knot solution.
-/
import Canon.Lemmas.Links3.Proofs.NahmPole.KnotHiggs
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Potential
import Canon.Published3.NahmPole.KnotPotential

/-!
# The potential of a model knot solution

The estimates along a knot work with a potential, the profile from which it comes off the plane of
the knot, and the ordinary differential equation of the profile.  For the roots of a principal
triple the potentials that have a profile are those of the official definition: the fields of an
official potential are a model solution, which comes from a potential with a profile, and the
behaviour at the boundary makes the two potentials equal.

## Main results

* `Published3.Links.KnotPotential.isKnotPotential_iff`
-/

open KapustinWitten KapustinWitten.KnotEstimate Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

namespace Published3.Links.KnotPotential

variable {n ι : Type u} [Fintype n] [DecidableEq n] [Fintype ι] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}
  {Q : Coord → Matrix n n ℂ} {q : ℝ → Matrix n n ℂ}

/-- The commutator of the two parts of a matrix `W` is `(i / 2) [W, W*]`. -/
theorem commutator_parts (W : Matrix n n ℂ) :
    skewPart n W * crossPart n W - crossPart n W * skewPart n W =
      (Complex.I / 2) • (W * Wᴴ - Wᴴ * W) := by
  simp only [skewPart_apply, crossPart_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_sub, sub_mul]
  module

/-- The right side of the moment map equation in both forms. -/
theorem commutator_knotHiggs (z : Coord) :
    -(KapustinWitten.knotHiggs e Λ m Q z 1 * KapustinWitten.knotHiggs e Λ m Q z 2 -
        KapustinWitten.knotHiggs e Λ m Q z 2 * KapustinWitten.knotHiggs e Λ m Q z 1) =
      -(Complex.I / 2) • (knotRootField Λ e m Q z * (knotRootField Λ e m Q z)ᴴ -
        (knotRootField Λ e m Q z)ᴴ * knotRootField Λ e m Q z) := by
  rw [← KnotAnsatz.rootField_eq, neg_smul, ← commutator_parts]
  rfl

omit [Fintype n] [DecidableEq n] in
/-- The sum of the second derivatives in the directions across the knot. -/
theorem sum_second_deriv (z : Coord) :
    ∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z (Pi.single μ 1) =
      fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 1 1)) z (Pi.single 1 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 2 1)) z (Pi.single 2 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 3 1)) z (Pi.single 3 1) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Near a point of the boundary off the knot the angle tends to zero. -/
theorem tendsto_knotAngle {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    (∀ᶠ w in 𝓝[{w : Coord | 0 < w 3}] z, 0 < w 3 ∧ w 1 ^ 2 + w 2 ^ 2 ≠ 0) ∧
      Tendsto knotAngle (𝓝[{w : Coord | 0 < w 3}] z) (𝓝[>] 0) := by
  have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  have hev : ∀ᶠ w in 𝓝[{w : Coord | 0 < w 3}] z, 0 < w 3 ∧ w 1 ^ 2 + w 2 ^ 2 ≠ 0 :=
    eventually_mem_nhdsWithin.and (((isOpen_ne_fun (f := fun w : Coord => w 1 ^ 2 + w 2 ^ 2)
      (g := fun _ => 0) (by fun_prop) continuous_const).eventually_mem hr).filter_mono
        nhdsWithin_le_nhds)
  refine ⟨hev, tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun w hw => knotAngle_pos hw.1 hw.2⟩⟩
  have hc : ContinuousAt knotAngle z := by
    have hd : 0 < z 3 + axisDist z := by
      rw [hz, zero_add]; exact Real.sqrt_pos.2 (by positivity)
    unfold knotAngle axisDist at *
    fun_prop (disch := first | assumption | positivity)
  have h0 : knotAngle z = 0 := by
    rw [knotAngle, axisDist, hz, zero_add, zero_pow two_ne_zero, add_zero, Real.log_sqrt hs.le,
      sub_self]
  simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- A potential with a profile is a potential in the sense of the official definition. -/
theorem isKnotPotential_of_isModelPotential (P : IsModelPotential G t H e Λ m h Q q) :
    IsKnotPotential G t H Λ e m Q where
  root_mem := P.roots.mem
  root a X hX h0 := by rw [P.roots.eigen a X hX h0, mul_comm]
  sum_root := P.roots.sum
  label := P.roots.weight
  contDiffOn := P.contDiff
  mem z hz := mem_knotTorus.1 (P.mem z hz)
  invariant z w hz h3 h12 := P.invariant z hz w h3 h12
  scale := P.scale
  tendsto z hz hr := by
    obtain ⟨hev, hσ⟩ := tendsto_knotAngle hz hr
    have hmain := ((tendsto_log_sinh_div.comp hσ).smul_const (t 0)).neg.add (P.tendsto.comp hσ)
    simp only [zero_smul, neg_zero, add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [hev] with w hw
    have hs : 0 < w 1 ^ 2 + w 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw.2)
    have hn : ‖(⟨w 1, w 2⟩ : ℂ)‖ = Real.sqrt (w 1 ^ 2 + w 2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
    simp only [Function.comp_apply]
    rw [P.profile w hw.1 hw.2, profilePotential, sinh_knotAngle hw.1 hw.2, hn,
      Real.log_div (div_pos hw.1 (Real.sqrt_pos.2 hs)).ne' (knotAngle_pos hw.1 hw.2).ne',
      Real.log_div hw.1.ne' (Real.sqrt_pos.2 hs).ne', Real.log_sqrt hs.le]
    module
  laplace z hz := by rw [sum_second_deriv, P.laplace z hz, commutator_knotHiggs]

/-- The derivatives of a function with values in a subspace lie in the subspace. -/
theorem fderiv_mem_of_mem {S : Submodule ℝ (Matrix n n ℂ)} {f : Coord → Matrix n n ℂ}
    (hf : ∀ z : Coord, 0 < z 3 → f z ∈ S) {z : Coord} (hz : 0 < z 3) (hd : DifferentiableAt ℝ f z)
    (v : Coord) : fderiv ℝ f z v ∈ S := by
  let _ := Gauge.frobeniusInner n
  let L := S.starProjection
  have he : f =ᶠ[𝓝 z] fun w => L (f w) := eventually_of_mem (isOpen_upper.mem_nhds hz)
    fun w hw => (Submodule.starProjection_eq_self_iff.2 (hf w hw)).symm
  have hL : HasFDerivAt (fun w => L (f w)) (L.comp (fderiv ℝ f z)) z :=
    L.hasFDerivAt.comp z hd.hasFDerivAt
  rw [he.fderiv_eq]; erw [hL.fderiv]
  exact Submodule.starProjection_apply_mem _ _

/-- A potential does not change along the knot. -/
theorem fderiv_zero (P : IsKnotPotential G t H Λ e m Q) {z : Coord} (hz : 0 < z 3) :
    fderiv ℝ Q z (Pi.single 0 1) = 0 :=
  fderiv_eq_of_hasDerivAt_coordLine
    ((P.contDiffOn.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp))
    ((hasDerivAt_const (0 : ℝ) (Q z)).congr_of_eventuallyEq (Eventually.of_forall fun r =>
      P.invariant z _ hz (by simp) (by simp)))

/-- **The fields of an official potential are a model solution.** -/
theorem isModelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    (P : IsKnotPotential G t H Λ e m Q) :
    IsModelKnotSolution G t H (KapustinWitten.knotConnection Q)
      (KapustinWitten.knotHiggs e Λ m Q) := by
  have hΛ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
      X * e a - e a * X = ((Λ a X : ℂ) * Complex.I) • e a := fun a X hX h0 => by
    rw [P.root a X hX h0, mul_comm]
  obtain ⟨hAs, hΦs⟩ := contDiffOn_knotFields (e := e) (Λ := Λ) (m := m) isOpen_upper P.contDiffOn
  have hW : ∀ z, rootField e Λ m Q z ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := fun z =>
    sum_mem fun a _ => Submodule.smul_mem _ _ (P.root_mem a)
  have hd := fun (z : Coord) (hz : 0 < z 3) v => fderiv_mem_of_mem (fun w hw => (P.mem w hw).1) hz
    ((P.contDiffOn.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)) v
  refine ⟨⟨ht, hH⟩, hAs, hΦs, fun z hz => ⟨fun μ => ⟨?_, ?_⟩, ?_⟩, Q, P.contDiffOn, fun z hz =>
    ⟨(P.mem z hz).1, (P.mem z hz).2, fun w => P.invariant z w hz, P.scale z hz⟩, fun z hz hr => ?_,
    fun z hz => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hr => ?_⟩⟩
  · fin_cases μ <;> simp [KapustinWitten.knotConnection]
    exacts [hd z hz _, hd z hz _]
  · fin_cases μ <;> simp [KapustinWitten.knotHiggs]
    exacts [hd z hz _, (parts_mem hG (hW z)).1, (parts_mem hG (hW z)).2]
  · refine (jetEquations_knotFields hG ht hΛ isOpen_upper P.contDiffOn P.mem
      (fun w hw => fderiv_zero P hw) hz).2 ?_
    rw [commutator_knotHiggs, ← P.laplace z hz, sum_second_deriv]
  · refine (P.tendsto z hz hr).congr fun w => ?_
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  · exact (skewPart_sub_crossPart _).trans (rootField_eq_conj hΛ P.sum_root hH.1 hH.2.1 P.label
      (P.mem z hz).1 (P.mem z hz).2 hr).symm

/-- **An official potential has a profile**, for the roots of a principal triple at a label. -/
theorem exists_isModelPotential (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h)
    (P : IsKnotPotential G t H Λ e m Q) : ∃ q, IsModelPotential G t H e Λ m h Q q := by
  obtain ⟨Q', q, hQ', hprop, hf, hoff, hode, h0, -⟩ :=
    exists_profile_of_isModelKnotSolution hG ht D hH (isModelKnotSolution hG ht hH P)
  have hdQ : ∀ z : Coord, 0 < z 3 → DifferentiableAt ℝ Q z := fun z hz =>
    (P.contDiffOn.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)
  have hdQ' : ∀ z : Coord, 0 < z 3 → DifferentiableAt ℝ Q' z := fun z hz =>
    (hQ'.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)
  -- the two potentials have the same derivatives
  have hder : ∀ z ∈ {z : Coord | 0 < z 3}, fderiv ℝ Q z = fderiv ℝ Q' z := by
    intro z hz
    have h1 := congrFun (hf z hz).1 1
    have h2 := congrFun (hf z hz).1 2
    have h3 := congrFun (hf z hz).2 0
    simp only [KapustinWitten.knotConnection, KapustinWitten.knotHiggs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, neg_inj] at h1 h2 h3
    have h4 : fderiv ℝ Q' z (Pi.single 0 1) = 0 :=
      fderiv_eq_of_hasDerivAt_coordLine (hdQ' z hz) ((hasDerivAt_const (0 : ℝ) (Q' z)
        ).congr_of_eventuallyEq (Eventually.of_forall fun r => (hprop z hz).2.1 _ (by simp)
          (by simp)))
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin 4)).ext fun μ => ?_)
    rw [Pi.basisFun_apply]
    fin_cases μ
    exacts [(fderiv_zero P hz).trans h4.symm, h2, h1, h3]
  obtain ⟨c, hc⟩ := isOpen_upper.exists_eq_add_of_fderiv_eq
    (convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 0).isPreconnected
    (fun z hz => (hdQ z hz).differentiableWithinAt)
    (fun z hz => (hdQ' z hz).differentiableWithinAt) hder
  -- and the same behaviour at the boundary
  have hp : Tendsto anglePoint (𝓝[>] 0) (𝓝[{w : Coord | 0 < w 3}] ![0, 1, 0, 0]) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (continuous_pi fun μ => by
      fin_cases μ <;> simp [anglePoint]
      exacts [continuous_const, continuous_const, continuous_const, Real.continuous_sinh]) 0 _
        (by simp [anglePoint])).mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun s hs => (anglePoint_spec hs).1⟩
  have h1 := (((P.tendsto ![0, 1, 0, 0] (by simp) (by simp)).comp hp).add
    (tendsto_log_sinh_div.smul_const (t 0))).sub h0
  rw [zero_smul, add_zero, sub_zero] at h1
  have hc0 : c = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    obtain ⟨h3, h12, hσ⟩ := anglePoint_spec hs
    have hQs : Q (anglePoint s) = q s + c := by
      refine (hc h3).trans (congrArg (· + c) ?_)
      rw [hoff _ h3 (by rw [h12]; exact one_ne_zero), profilePotential, h12, hσ, Real.log_one,
        zero_div, zero_smul, zero_add]
    have hn : ‖(⟨anglePoint s 1, anglePoint s 2⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h12, Real.sqrt_one]
    simp only [Function.comp_apply]
    rw [hQs, hn, Real.log_one, Real.log_div (Real.sinh_pos_iff.2 hs).ne' hs.ne',
      show anglePoint s 3 = Real.sinh s by simp [anglePoint]]
    module
  have hQQ : ∀ z : Coord, 0 < z 3 → Q z = Q' z := fun z hz =>
    (hc hz).trans (by rw [hc0]; exact add_zero _)
  exact ⟨q, D, P.contDiffOn, fun z hz => mem_knotTorus.2 (P.mem z hz),
    fun z hz w => P.invariant z w hz, P.scale,
    fun z hz => by rw [commutator_knotHiggs, ← P.laplace z hz, sum_second_deriv],
    fun z hz hr => (hQQ z hz).trans (hoff z hz hr), hode, h0⟩

/-- **The potentials of the estimates are the official ones**, for the roots of a principal triple
at a label: an official potential is one that has a profile. -/
theorem isKnotPotential_iff (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h) :
    IsKnotPotential G t H Λ e m Q ↔ ∃ q, IsModelPotential G t H e Λ m h Q q :=
  ⟨exists_isModelPotential hG ht hH D, fun ⟨_, P⟩ => isKnotPotential_of_isModelPotential P⟩

end Published3.Links.KnotPotential
