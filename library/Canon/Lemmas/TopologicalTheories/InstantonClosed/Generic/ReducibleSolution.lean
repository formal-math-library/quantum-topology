/-
Solutions of interpolating data that are fixed by a gauge transformation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge

/-!
# Reducible solutions of interpolating data

By uniqueness a gauge transformation constant in time that fixes a solution at one time fixes it
at all times, hence both ends.  If it is not `±1` and the trivial connection is the only reducible
critical point of the data of both ends, the ends are `g₁ · 0` and `g₂ · 0` with equal degrees,
and after undoing `g₁` the whole solution commutes with one imaginary unit `n`: the imaginary
section `g₁⁻¹ n g₁` is parallel at all times.

* `FarTopology.InstantonClosed.homotopy_ends_eq`: the ends are determined by the solution.
* `FarTopology.InstantonClosed.homotopy_fixed_of_fixed`: fixed once, fixed always.
* `FarTopology.InstantonClosed.exists_normalForm_of_fixed`: the form of a reducible solution.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- A connection fixed by a gauge transformation that `g` conjugates to the constant `q`
commutes with `q` after `g` is undone. -/
theorem commute_const_of_fixed {g k : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hk : k ∈ gaugeGroup M)
    {A : Form M} (hfix : gaugeTransform e k A = A) {q : ℍ[ℝ]} (hq : ∀ x, g x * k x = q * g x)
    (a : Fin 3) (x : M) : Commute (gaugeTransform e (fun y => star (g y)) A a x) q := by
  set B := gaugeTransform e (fun y => star (g y)) A with hBdef
  have hsg := star_mem_gaugeGroup hg
  have hk' : ∀ y, k y * star (g y) = star (g y) * q := fun y => by
    calc k y * star (g y) = star (g y) * (g y * k y) * star (g y) := by
          rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
      _ = _ := by rw [hq y, mul_assoc, mul_assoc q, mul_star_of_mem_gaugeGroup hg, mul_one]
  have hq1 : ‖q‖ = 1 := by simpa [hg.2 x, hk.2 x] using (congrArg norm (hq x)).symm
  have hqG : (fun _ : M => q) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => hq1⟩
  have hB : gaugeTransform e (fun _ => q) B = B := by
    rw [hBdef, ← gaugeTransform_mul e hsg hqG, ← funext hk', gaugeTransform_mul e hk hsg, hfix]
  have h := congrFun (congrFun hB a) x
  rw [gaugeTransform, show e.deriv a (fun _ : M => q) x = 0 from
    Manifold.frameDeriv_fun_const e.toFun a q x, mul_zero, add_zero, mul_assoc] at h
  exact (inv_mul_eq_iff_eq_mul₀ fun h0 => by simp [h0] at hq1).1 h

/-- A connection that commutes with `n` after `g` is undone has `g⁻¹ n g` parallel. -/
theorem covDeriv_conj_const_eq_zero {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    {n : ℍ[ℝ]} (h : ∀ a x, Commute (gaugeTransform e (fun y => star (g y)) A a x) n) :
    covDeriv e A (fun x => star (g x) * n * g x) = 0 := by
  have hA := gaugeTransform_star_gaugeTransform (e := e) (star_mem_gaugeGroup hg) A
  simp only [star_star] at hA
  rw [← hA]
  generalize gaugeTransform e (fun y => star (g y)) A = B at h ⊢
  funext a x
  have hd := mdifferentiableAt_of_mem_gaugeGroup hg x
  have hs := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) x
  have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun _ : M => n) x := mdifferentiableAt_const
  have hsn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y) * n) x :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip n).mdifferentiableAt.comp x hs
  have hn0 : e.deriv a (fun _ : M => n) x = 0 := Manifold.frameDeriv_fun_const e.toFun a n x
  have h1 : ∀ v : ℍ[ℝ], g x * (star (g x) * v) = v := fun v => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  have h2 : ∀ v : ℍ[ℝ], n * (B a x * v) = B a x * (n * v) := fun v => by
    rw [← mul_assoc, ← (h a x).eq, mul_assoc]
  simp only [covDeriv, gaugeTransform, Pi.zero_apply, e.deriv_fun_mul a hsn hd,
    e.deriv_fun_mul a hs hn, hn0, deriv_star_of_mem_gaugeGroup (e := e) hg,
    inv_eq_star_of_mem_gaugeGroup hg, Ring.lie_def]
  simp only [add_mul, mul_add, mul_zero, zero_mul, neg_mul, mul_assoc, h1, h2]
  abel

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M}

omit [CompactSpace M] [T2Space M] in
/-- The ends of a solution of interpolating data are determined by the solution. -/
theorem homotopy_ends_eq {α' β' : Form M} (h : H.IsFlowLine α β A)
    (h' : H.IsFlowLine α' β' A) : α = α' ∧ β = β' :=
  ⟨funext fun a => funext fun x => tendsto_nhds_unique
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h.2.2.2.1 a x)
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h'.2.2.2.1 a x),
  funext fun a => funext fun x => tendsto_nhds_unique
    (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h.2.2.2.2 a x)
    (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h'.2.2.2.2 a x)⟩

/-- **A gauge transformation that fixes a solution at one time fixes it always, with its ends.** -/
theorem homotopy_fixed_of_fixed (h : H.IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) {t₀ : ℝ}
    (hfix : gaugeTransform (H.frame t₀) k (A t₀) = A t₀) :
    (∀ t, gaugeTransform (H.frame t) k (A t) = A t) ∧ gaugeTransform e k α = α ∧
      gaugeTransform e' k β = β := by
  have h₁ := homotopy_isFlowLine_gaugeTransform H hk hα hβ h
  have heq := eq_of_homotopy_flow_of_eq H h₁.2.1 h₁.1
    (fun t => funext fun a => funext fun x => h₁.2.2.1 t a x) h.2.1 h.1
    (fun t => funext fun a => funext fun x => h.2.2.1 t a x) (c := t₀) hfix
  exact ⟨congrFun heq, homotopy_ends_eq H (heq ▸ h₁) h⟩

/-- **The form of a reducible solution of interpolating data.** -/
theorem exists_normalForm_of_fixed [ConnectedSpace M] (hP : HasOnlyTrivialReducible P π)
    (hP' : HasOnlyTrivialReducible P' π') (h : H.IsFlowLine α β A)
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π') {k : M → ℍ[ℝ]}
    (hk : k ∈ gaugeGroup M) (hk1 : ¬(k = 1 ∨ k = -1)) {t₀ : ℝ}
    (hfix : gaugeTransform (H.frame t₀) k (A t₀) = A t₀) :
    ∃ g₁ ∈ gaugeGroup M, ∃ g₂ ∈ gaugeGroup M, ∃ n : ℍ[ℝ], n.re = 0 ∧ ‖n‖ = 1 ∧
      α = gaugeTransform e g₁ 0 ∧ β = gaugeTransform e' g₂ 0 ∧
      gaugeDegree e' g₂ = gaugeDegree e g₁ ∧
      (∀ t a x, Commute (gaugeTransform (H.frame t) (fun y => star (g₁ y)) (A t) a x) n) ∧
      ∀ t, covDeriv (H.frame t) (A t) (fun x => star (g₁ x) * n * g₁ x) = 0 := by
  obtain ⟨hall, hfα, hfβ⟩ := homotopy_fixed_of_fixed H h hα.1 hβ.1 hk hfix
  obtain ⟨g₁, hg₁, rfl⟩ := hP.2.2 α hα fun hi => hk1 (hi k hk hfα)
  obtain ⟨g₂, hg₂, rfl⟩ := hP'.2.2 β hβ fun hi => hk1 (hi k hk hfβ)
  obtain ⟨q, hq1, hq⟩ := exists_const_of_fixes_gaugeTransform_zero hg₁ hk hfα
  obtain ⟨q', -, hq'⟩ := exists_const_of_fixes_gaugeTransform_zero hg₂ hk hfβ
  have hqim := im_ne_zero_of_conj hg₁ hk1 hq1 hq
  have hdeg := gaugeDegree_eq_of_conj_consts (e := e) hg₁ hg₂ hqim hq hq'
  have hn : ∀ t a x, Commute (gaugeTransform (H.frame t) (fun y => star (g₁ y)) (A t) a x)
      (‖q.im‖⁻¹ • q.im) := fun t a x => by
    refine Commute.smul_right ?_ _
    rw [← sub_eq_of_eq_add' (Quaternion.re_add_im q).symm]
    exact (commute_const_of_fixed hg₁ hk (hall t) hq a x).sub_right
      (Quaternion.coe_commute _ _).symm
  exact ⟨g₁, hg₁, g₂, hg₂, ‖q.im‖⁻¹ • q.im, by simp, norm_smul_inv_norm hqim, rfl, rfl,
    (gaugeDegree_frame_eq e e' hg₂).symm.trans hdeg, hn,
    fun t => covDeriv_conj_const_eq_zero hg₁ (hn t)⟩

end FarTopology.InstantonClosed
