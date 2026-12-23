/-
The half-lines of the moduli space of a contraction at the two ends of the parameter.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli

/-!
# The ends of the parameter of a contraction

A contraction does not move near the two ends of its parameter.  So there its equation is that of
the end, the vector of the parameter vanishes, and a solution of the end without kernel gives,
with each parameter near the end, a point of the moduli space whose line of kernel is the
parameter alone.  These points are a half-line leaving every compact set.

* `FarTopology.InstantonClosed.contractionGradient_congr`: the gradients where nothing moves.
* `FarTopology.InstantonClosed.deriv_pathField_eq_zero_of_eventually`: the vector of the
  parameter vanishes there.
* `FarTopology.InstantonClosed.exists_halfLine_of_rigid`: the half-line of a rigid solution.
* `FarTopology.InstantonClosed.exists_halfLine_constant`: that of a constant solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}

/-- At parameters with one step and one path of coefficients the gradients are the same. -/
theorem contractionGradient_congr {r r₀ : ℝ} (hs : contractionStep r = contractionStep r₀)
    (hc : c r = c r₀) :
    contractionGradient H K T c r = contractionGradient H K T c r₀ := by
  funext t A
  simp [contractionGradient, hs, hc]

/-- Up to `1/4` and from `3/4` on the step is that of the end. -/
theorem contractionStep_eq_of_notMem {r : ℝ} :
    (r ≤ 1 / 4 → contractionStep r = contractionStep 0) ∧
      (3 / 4 ≤ r → contractionStep r = contractionStep 1) :=
  ⟨fun h => by rw [contractionStep_of_le h, contractionStep_of_le (by norm_num)],
    fun h => by rw [contractionStep_of_ge h, contractionStep_of_ge (by norm_num)]⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Near a parameter where frames and gradients do not move the field does not depend on it. -/
theorem deriv_pathField_eq_zero_of_eventually {G : ℝ → ℝ → Form M → Form M} {r : ℝ}
    (h : ∀ᶠ s in 𝓝 r, F s = F r ∧ G s = G r) (t : ℝ) (A : Form M) (a : Fin 3) (x : M) :
    deriv (fun s => pathField e (F s) (G s) t A a x) r = 0 := by
  rw [EventuallyEq.deriv_eq (h.mono fun s hs => by rw [hs.1, hs.2] :
    ∀ᶠ s in 𝓝 r, pathField e (F s) (G s) t A a x = pathField e (F r) (G r) t A a x)]
  exact deriv_const _ _

omit [MeasurableSpace M] [BorelSpace M] in
/-- There the linearisation in the parameter and the path is that in the path. -/
theorem parametrisedLinearization_of_eventually {G : ℝ → ℝ → Form M → Form M} {r : ℝ}
    (h : ∀ᶠ s in 𝓝 r, F s = F r ∧ G s = G r) (A : ℝ → Form M) (τ : ℝ) (u : PairPath M) :
    parametrisedLinearization e F G r A τ u = pathLinearization e (F r) (G r) A u := by
  funext t
  simp only [parametrisedLinearization, deriv_pathField_eq_zero_of_eventually h]
  exact (congrArg (pathLinearization e (F r) (G r) A u t - ·) (smul_zero τ)).trans (sub_zero _)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The linearisation vanishes at zero. -/
theorem pathLinearization_zero (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M)
    (A : ℝ → Form M) : pathLinearization e F G A 0 = 0 := by
  have hx : ∀ (f : OrientedFrame o) (B : Form M), extendedHessian f B (0 : Pair M) = 0 :=
    fun f B => by
    have h0 : IsSmoothPair (0 : Pair M) :=
      ⟨contMDiff_const, fun _ => by simp, fun _ => ⟨contMDiff_const, fun _ => by simp⟩⟩
    simpa using extendedHessian_smul f B h0 0
  have hd : ∀ t, timeDeriv (0 : PairPath M) t = 0 := fun t => by
    simp [timeDeriv, Prod.ext_iff, funext_iff]
  funext t
  simp [pathLinearization, pathOperatorAt, hx, hd, matForm, Prod.ext_iff, funext_iff]

variable {H K} {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

/-- **The half-line of a rigid solution at an end of the parameter.**  Let a contraction not move
on an open set `U` of parameters, let `B` solve its equation there without kernel, and let the
parameters `ρ τ` stay in `U`, be injective from `T₀` on and tend to a point outside the interval.
Then the points `(ρ τ, B)` are a half-line in the moduli space that leaves every compact set. -/
theorem exists_halfLine_of_rigid {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ}
    (hF : ∀ r ∈ U, F r = F r₀)
    (hG : ∀ r ∈ U, contractionGradient H K T c r = contractionGradient H K T c r₀)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {B : ℝ → Form M}
    (hB : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a)
      (gaugeTransform e g (d.rep z)) B)
    (hinj : ∀ u ∈ sections e,
      pathLinearization e (F r₀) (contractionGradient H K T c r₀) B u = 0 → u = 0)
    {ρ : ℝ → ℝ} {T₀ l : ℝ} (hρ : ContinuousOn ρ (Ici T₀)) (hρi : InjOn ρ (Ici T₀))
    (hρU : ∀ τ, ρ τ ∈ U ∩ Ioo 0 1) (hl : l ∉ Ioo (0 : ℝ) 1) (hρl : Tendsto ρ atTop (𝓝 l)) :
    ∃ f : ℝ → parametrisedModuli H K T c F d a z,
      (∀ τ, (f τ).1.1 = ρ τ ∧ ∀ t x i, (f τ).1.2 (t, x) i = B t i x) ∧
      ContinuousOn f (Ici T₀) ∧ InjOn f (Ici T₀) ∧
      ∀ S, IsCompact S → ∀ᶠ τ in atTop, f τ ∉ S := by
  obtain ⟨C, hC⟩ : ∃ C : C(ℝ × M, Fin 3 → ℍ[ℝ]), ∀ t x i, C (t, x) i = B t i x :=
    ⟨⟨fun p i => B p.1 i p.2, continuous_pi fun i => (hB.2.1 i).continuous⟩, fun _ _ _ => rfl⟩
  have hmem : ∀ τ, (ρ τ, C) ∈ parametrisedModuli H K T c F d a z := fun τ => by
    have hev : ∀ᶠ s in 𝓝 (ρ τ), F s = F (ρ τ) ∧
        contractionGradient H K T c s = contractionGradient H K T c (ρ τ) := by
      filter_upwards [hU.mem_nhds (hρU τ).1] with s hs
      exact ⟨(hF s hs).trans (hF _ (hρU τ).1).symm, (hG s hs).trans (hG _ (hρU τ).1).symm⟩
    have hlin : ∀ s u, parametrisedLinearization e F (contractionGradient H K T c) (ρ τ) B s u =
        pathLinearization e (F r₀) (contractionGradient H K T c r₀) B u := fun s u => by
      rw [parametrisedLinearization_of_eventually hev, hF _ (hρU τ).1, hG _ (hρU τ).1]
    refine ⟨(hρU τ).2, B, g, hg, by rw [hF _ (hρU τ).1, hG _ (hρU τ).1]; exact hB,
      ⟨1, 0, (Set.ext_iff.1 Cylinder.coe_sectionsSubmodule 0).1 (Submodule.zero_mem _),
        Or.inl one_ne_zero, ?_, fun s u hu h => ⟨s, by simp, ?_⟩⟩, hC⟩
    · rw [hlin, pathLinearization_zero]
    · rw [smul_zero]
      exact hinj u hu (by rwa [hlin] at h)
  refine ⟨fun τ => ⟨(ρ τ, C), hmem τ⟩, fun τ => ⟨rfl, hC⟩, ?_, fun x hx y hy h => hρi hx hy
    (congrArg (fun p => (Subtype.val p).1) h), fun S hS => ?_⟩
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (hρ.prodMk continuousOn_const)
  · set p : parametrisedModuli H K T c F d a z → ℝ := fun x => x.1.1
    have hp : IsCompact (p '' S) := hS.image (continuous_fst.comp continuous_subtype_val)
    have hlS : l ∉ p '' S := by
      rintro ⟨x, -, rfl⟩
      exact hl x.2.1
    filter_upwards [hρl.eventually (hp.isClosed.isOpen_compl.mem_nhds hlS)] with τ hτ hmemS
    exact hτ ⟨_, hmemS, rfl⟩

/-- **The half-line of the constant solution** at the end of a contraction. -/
theorem exists_halfLine_constant (hF : ∀ r, 3 / 4 ≤ r → F r = F 1) (hF1 : ∀ t, F 1 t = e)
    (hc : ∀ r, 3 / 4 ≤ r → c r = 0) (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π)
    (hflow : IsFlowLine P π (d.rep a) (d.rep a) fun _ => d.rep a)
    (hker : ∀ u ∈ sections e, linearizedOperator P π (fun _ => d.rep a) u = 0 → u = 0) :
    ∃ f : ℝ → parametrisedModuli H K T c F d a a,
      (∀ τ, (f τ).1.1 = 1 - (max τ 5)⁻¹ ∧ ∀ t x i, (f τ).1.2 (t, x) i = d.rep a i x) ∧
      ContinuousOn f (Ici 5) ∧ InjOn f (Ici 5) ∧
      ∀ S, IsCompact S → ∀ᶠ τ in atTop, f τ ∉ S := by
  have hg1 : gaugeTransform e (1 : M → ℍ[ℝ]) (d.rep a) = d.rep a := by
    funext i x
    simp [gaugeTransform, Pi.one_def, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hlim : Tendsto (fun τ : ℝ => 1 - (max τ 5)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_mono (fun τ : ℝ => le_max_left τ 5) tendsto_id))
  refine exists_halfLine_of_rigid (r₀ := 1) (U := Ioi (3 / 4 : ℝ)) isOpen_Ioi
    (fun r hr => hF r hr.le)
    (fun r hr => contractionGradient_congr H K (contractionStep_eq_of_notMem.2 hr.le)
      ((hc r hr.le).trans (hc 1 (by norm_num)).symm))
    one_mem_gaugeGroup ?_ (fun u hu h => hker u hu ?_) (l := 1) ?_ (fun x hx y hy h => ?_)
    (fun τ => ?_) (fun h => lt_irrefl _ h.2) hlim
  · rw [show (fun _ : M => (1 : ℍ[ℝ])) = 1 from rfl, hg1]
    exact (isPathSolution_contraction_one H K hF1 (hc 1 (by norm_num)) _ _ _).2 hflow
  · rw [← pathLinearization_contraction_one H K hF1 (hc 1 (by norm_num))]
    exact h
  · exact (continuous_const.sub ((continuous_id.max continuous_const).inv₀ fun τ =>
      (lt_of_lt_of_le (by norm_num) (le_max_right τ 5)).ne')).continuousOn
  · have hx' : (5 : ℝ) ≤ x := hx
    have hy' : (5 : ℝ) ≤ y := hy
    simp only [max_eq_left hx', max_eq_left hy', sub_right_inj, inv_inj] at h
    exact h
  · have h5 : (5 : ℝ) ≤ max τ 5 := le_max_right _ _
    have h0 : 0 < max τ 5 := lt_of_lt_of_le (by norm_num) h5
    have h1 : 0 < (max τ 5)⁻¹ := inv_pos.2 h0
    have h2 : (max τ 5)⁻¹ ≤ 1 / 5 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h5
    refine ⟨?_, by linarith, by linarith⟩
    show (3 : ℝ) / 4 < 1 - (max τ 5)⁻¹
    linarith

end FarTopology.InstantonClosed

end
