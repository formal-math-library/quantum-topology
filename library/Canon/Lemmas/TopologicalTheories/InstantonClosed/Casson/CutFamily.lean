/-
The flat connections of a side read off from cut maps.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CutPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatTransport
import Canon.Lemmas.Manifold.FrameDerivLocal

/-!
# Flat connections from cut maps

Unit complex functions on an open set, near each point at most one not `1`, and one path of unit
quaternions for each give a flat connection there, smooth in the parameters of the paths: where
the argument `θ` of one of them is defined it is the pure gauge form of the path at `θ`.  Along a
loop which turns that map once and no other the transport is the value at the end of the path.

* `FarTopology.InstantonClosed.Casson.exists_cutFamily`: the connections.
* `FarTopology.InstantonClosed.Casson.toFun_eq_of_cutGauge`: their transports.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {ι : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The chain rule along a field of a frame for a function of a real function. -/
theorem frameDeriv_comp_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (a : Fin 3) {h : ℝ → V} {h' : V} {θ : M → ℝ}
    {x : M} (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ) θ x) (hh : HasDerivAt h h' (θ x)) :
    Manifold.frameDeriv E a (fun y => h (θ y)) x = Manifold.frameDeriv E a θ x • h' := by
  simp only [Manifold.frameDeriv]
  rw [show (fun y => h (θ y)) = h ∘ θ from rfl,
    (hh.hasFDerivAt.hasMFDerivAt.comp x hθ.hasMFDerivAt).mfderiv]
  rfl

/-- The form `A` is near each point of `L` the pure gauge form of the path of one cut map `f i` at
a branch `θ` of its argument, the other maps being `1` there. -/
def IsCutGauge (f : ι → M → ℂ) (U : ι → ℝ → ℍ[ℝ]) (L : Set M) (A : Form M) : Prop :=
  ∀ x ∈ L, ∃ (V : Set M) (i : ι) (θ : M → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ L ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ θ V ∧
    (∀ y ∈ V, f i y = Circle.exp (2 * Real.pi * θ y) ∧ ∀ j, j ≠ i → f j y = 1) ∧
    ∀ y ∈ V, ∀ a, A a y = gaugeTransform e (fun z => U i (θ z)) 0 a y

variable {e} in
/-- Such a form vanishes where all the maps are `1` nearby. -/
theorem IsCutGauge.eq_zero {f : ι → M → ℂ} {U : ι → ℝ → ℍ[ℝ]} {L : Set M} {A : Form M}
    (hA : IsCutGauge e f U L A) {x : M} (hx : x ∈ L) (h1 : ∀ i, f i =ᶠ[𝓝 x] fun _ => 1)
    (a : Fin 3) : A a x = 0 := by
  obtain ⟨V, i, θ, hV, hxV, -, hθ, hfe, hAe⟩ := hA x hx
  have hev : ∀ᶠ y in 𝓝 x, θ y = θ x := by
    filter_upwards [hV.mem_nhds hxV, h1 i,
      (hθ.contMDiffAt (hV.mem_nhds hxV)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show θ x - 1 / 2 < θ x by linarith) (show θ x < θ x + 1 / 2 by linarith))]
      with y hy hy1 hyθ
    have he : Circle.exp (2 * Real.pi * θ y) = Circle.exp (2 * Real.pi * θ x) :=
      Subtype.ext (((hfe y hy).1.symm.trans hy1).trans
        ((hfe x hxV).1.symm.trans (h1 i).self_of_nhds).symm)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hm' : θ y = θ x + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hlt : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hyθ.1], by linarith [hyθ.2]⟩
    rw [hm', show m = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast hlt), Int.cast_zero, add_zero]
  rw [hAe x hxV a, gaugeTransform_congr_germ e (g' := fun _ => U i (θ x))
    (hev.mono fun y hy => congrArg (U i) hy) (rfl : (0 : Form M) a x = (0 : Form M) a x)]
  simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

variable [T2Space M] [Fintype ι] [Nonempty ι]

/-- **The flat connections of cut maps**, smooth in the parameters of the paths. -/
theorem exists_cutFamily {L : Set M} (hL : IsOpen L) {f : ι → M → ℂ}
    (hf : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (f i) L) (hn : ∀ i, ∀ y ∈ L, ‖f i y‖ = 1)
    (hd : ∀ y ∈ L, ∀ i j, i ≠ j → f i =ᶠ[𝓝 y] (fun _ => 1) ∨ f j =ᶠ[𝓝 y] fun _ => 1)
    {U : ι → W × ℝ → ℍ[ℝ]} (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hUn : ∀ i w σ, ‖U i (w, σ)‖ = 1)
    {c : ι → W → ℍ[ℝ]} (hshift : ∀ i w σ (n : ℤ), U i (w, σ + n) = c i w ^ n * U i (w, σ))
    (hc : ∀ i w, ‖c i w‖ = 1) :
    ∃ A : W → Form M,
      (∀ a, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : W × M => A p.1 a p.2)
        (univ ×ˢ L)) ∧
      ∀ w, (∀ x ∈ L, ∀ a, (A w a x).re = 0) ∧ (∀ x ∈ L, ∀ a, starCurvature e (A w) a x = 0) ∧
        IsCutGauge e f (fun i σ => U i (w, σ)) L (A w) := by
  classical
  choose k hk hkU using fun i => exists_cutForm (hU i) (hshift i) (hc i)
  set wt : ι → Fin 3 → M → ℝ := fun i a y =>
    (conj (f i y) * Manifold.frameDeriv e.toFun a (f i) y).im / (2 * Real.pi)
  set A : W → Form M := fun w a y => ∑ i, wt i a y • k i (w, f i y)
  have hne : ∀ i, ∀ y ∈ L, f i y ≠ 0 := fun i y hy h => by simpa [h] using hn i y hy
  have hwt : ∀ i a, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (wt i a) L := fun i a x hx => by
    obtain ⟨G, hG, hGf⟩ := Gauge.exists_contMDiff_eventuallyEq hL
      (fun y hy => (hf i).contMDiffAt (hL.mem_nhds hy)) hx
    have hdG : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
        (fun y => (conj (G y) * Manifold.frameDeriv e.toFun a G y).im / (2 * Real.pi)) x :=
      ((contDiff_id.div_const _).comp Complex.imCLM.contDiff).contMDiff.contMDiffAt.comp x
        ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.comp_contMDiff
          ((Complex.conjCLE.contDiff.contMDiff.comp hG).prodMk_space
            (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) hG)) x)
    refine (hdG.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hGf.eventuallyEq_nhds] with y hy
    simp only [wt, Manifold.frameDeriv]
    rw [hy.mfderiv_eq, hy.eq_of_nhds]
  have hsm : ∀ a, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : W × M => A p.1 a p.2) (univ ×ˢ L) := fun a => by
    refine contMDiffOn_finsetSum fun i _ => ?_
    refine ((hwt i a).comp contMDiffOn_snd fun p hp => hp.2).smul fun p hp => ?_
    exact ((hk i p.1 _ (hne i _ hp.2)).contMDiffAt.comp p
      (contMDiffAt_fst.prodMk_space (((hf i).contMDiffAt (hL.mem_nhds hp.2)).comp p
        contMDiffAt_snd))).contMDiffWithinAt
  have hloc : ∀ w, IsCutGauge e f (fun i σ => U i (w, σ)) L (A w) := fun w x hx => by
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → f j =ᶠ[𝓝 x] fun _ => 1 := by
      by_cases h : ∀ j, f j =ᶠ[𝓝 x] fun _ => 1
      · exact ⟨Classical.arbitrary ι, fun j _ => h j⟩
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact ⟨i, fun j hj => (hd x hx j i hj).resolve_right hi⟩
    set z₀ := f i x
    have hz₀ : z₀ ≠ 0 := hne i x hx
    set θ : M → ℝ := fun y => (Complex.arg (f i y * z₀⁻¹) + Complex.arg z₀) / (2 * Real.pi)
    have hnhds : {y | y ∈ L ∧ f i y * z₀⁻¹ ∈ Complex.slitPlane ∧ ∀ j, j ≠ i → f j y = 1} ∈
        𝓝 x := by
      have h2 : ∀ᶠ y in 𝓝 x, f i y * z₀⁻¹ ∈ Complex.slitPlane :=
        (((hf i).contMDiffAt (hL.mem_nhds hx)).continuousAt.mul continuousAt_const)
          |>.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
            show z₀ * z₀⁻¹ ∈ Complex.slitPlane
            rw [mul_inv_cancel₀ hz₀]
            simp))
      have h3 : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → f j y = 1 :=
        eventually_all.2 fun j => by
          by_cases hj : j = i
          · exact Eventually.of_forall fun _ h => absurd hj h
          · exact (hi j hj).mono fun y hy _ => hy
      filter_upwards [hL.mem_nhds hx, h2, h3] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 hnhds
    have hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ θ V := fun y hy => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      exact ((((Manifold.contDiffAt_arg (hVsub hy).2.1).comp (f := fun z : ℂ => z * z₀⁻¹) (f i y)
        (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const).div_const _).contMDiffAt.comp y
        ((hf i).contMDiffAt (hL.mem_nhds (hVsub hy).1))
    have hfe : ∀ y ∈ V, f i y = Circle.exp (2 * Real.pi * θ y) := fun y hy => by
      have hr : 2 * Real.pi * θ y = Complex.arg (f i y * z₀⁻¹) + Complex.arg z₀ := by
        simp only [θ]
        field_simp
      have h1 : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := fun z hz =>
        by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
      rw [hr, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h1 _ (hn i x hx),
        h1 _ (by rw [norm_mul, norm_inv, hn i y (hVsub hy).1, hn i x hx, inv_one, one_mul]),
        inv_mul_cancel_right₀ hz₀]
    refine ⟨V, i, θ, hV, hxV, fun y hy => (hVsub hy).1, hθ,
      fun y hy => ⟨hfe y hy, (hVsub hy).2.2⟩, fun y hy a => ?_⟩
    have hθd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) θ y :=
      (hθ.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
    have hwt1 : wt i a y = Manifold.frameDeriv e.toFun a θ y := by
      have hev : f i =ᶠ[𝓝 y] fun z => (Circle.exp (2 * Real.pi * θ z) : ℂ) := by
        filter_upwards [hV.mem_nhds hy] with z hz
        exact hfe z hz
      have hexp : HasDerivAt (fun r : ℝ => (Circle.exp (2 * Real.pi * r) : ℂ))
          ((Circle.exp (2 * Real.pi * θ y) : ℂ) * ((2 * Real.pi : ℝ) * Complex.I)) (θ y) := by
        simp only [Circle.coe_exp]
        simpa using ((((hasDerivAt_id (θ y)).const_mul (2 * Real.pi)).ofReal_comp).mul_const
          Complex.I).cexp
      have hdf : Manifold.frameDeriv e.toFun a (f i) y = Manifold.frameDeriv e.toFun a θ y •
          ((Circle.exp (2 * Real.pi * θ y) : ℂ) * ((2 * Real.pi : ℝ) * Complex.I)) := by
        rw [← frameDeriv_comp_real e.toFun a hθd hexp]
        simp only [Manifold.frameDeriv]
        rw [hev.mfderiv_eq]
        rfl
      have hcc : conj (Circle.exp (2 * Real.pi * θ y) : ℂ) * (Circle.exp (2 * Real.pi * θ y) : ℂ) =
          1 := by
        rw [Complex.conj_mul', Circle.norm_coe]
        norm_num
      simp only [wt]
      rw [hdf, hfe y hy, Complex.real_smul, mul_left_comm, ← mul_assoc (conj _), hcc]
      simp
    have hsum : A w a y = wt i a y • k i (w, f i y) := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
      have : wt j a y = 0 := by
        simp only [wt]
        rw [Manifold.frameDeriv_eq_zero_of_eqOn (w := (1 : ℂ)) hV
          (fun z hz => (hVsub hz).2.2 j hj) hy a, mul_zero, Complex.zero_im, zero_div]
      rw [this, zero_smul]
    have hdU : DifferentiableAt ℝ (fun r => U i (w, r)) (θ y) :=
      (((hU i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
    have hinv : (U i (w, θ y))⁻¹ = star (U i (w, θ y)) := inv_eq_of_mul_eq_one_right (by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hUn]
      simp)
    rw [hsum, hfe y hy, hkU i w, hwt1]
    simp only [gaugeTransform, hinv, Pi.zero_apply, mul_zero, zero_mul, zero_add]
    rw [show e.deriv a (fun z => U i (w, θ z)) y = _ from
      frameDeriv_comp_real e.toFun a hθd hdU.hasDerivAt, mul_smul_comm]
  refine ⟨A, hsm, fun w => ?_⟩
  have hgauge : ∀ x ∈ L, ∃ (V : Set M) (g : M → ℍ[ℝ]), IsOpen V ∧ x ∈ V ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g V ∧ (∀ y ∈ V, ‖g y‖ = 1) ∧
      ∀ y ∈ V, ∀ a, A w a y = gaugeTransform e g 0 a y := fun x hx => by
    obtain ⟨V, i, θ, hV, hxV, -, hθ, -, hA⟩ := hloc w x hx
    exact ⟨V, fun z => U i (w, θ z), hV, hxV,
      ((hU i).comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp_contMDiffOn hθ,
      fun y _ => hUn i w _, hA⟩
  refine ⟨fun x hx a => ?_, fun x hx a => ?_, hloc w⟩
  · obtain ⟨V, g, hV, hxV, hg, hgn, hA⟩ := hgauge x hx
    rw [hA x hxV a]
    exact re_gaugeTransform_zero_of_mem e hV hg hgn hxV a
  · obtain ⟨V, g, hV, hxV, hg, hgn, hA⟩ := hgauge x hx
    rw [starCurvature_congr_germ e (fun b => eventually_of_mem (hV.mem_nhds hxV) fun y hy =>
      hA y hy b) a]
    exact starCurvature_gaugeTransform_zero_of_mem e hV hg hgn hxV a

omit [T2Space M] [Fintype ι] [Nonempty ι] in
variable {e} in
/-- **The transport across the cuts.**  Along a path on which `f i` has the continuous argument
`θ` and the other maps are `1`, the transport is the change of the path `U i` between the ends of
`θ`. -/
theorem toFun_eq_of_cutGauge {f : ι → M → ℂ} {U : ι → ℝ → ℍ[ℝ]} {L : Set M}
    {A : Form M} (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hUn : ∀ i σ, ‖U i σ‖ = 1) {c : ι → ℍ[ℝ]}
    (hshift : ∀ i σ (n : ℤ), U i (σ + n) = c i ^ n * U i σ)
    (hA : IsCutGauge e f U L A) {A' : Form M} {X : Type} [TopologicalSpace X] {j : X → M}
    (hj : Continuous j) (hjL : ∀ x, j x ∈ L) (heq : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, A' a y = A a y)
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A' j τ) {x₀ x₁ : X}
    (p : Path x₀ x₁) {i : ι} {θ : C(unitInterval, ℝ)}
    (hθ : ∀ s, f i (j (p s)) = Circle.exp (2 * Real.pi * θ s) ∧
      ∀ l, l ≠ i → f l (j (p s)) = 1) :
    (τ.toFun p : ℍ[ℝ]) = star (U i (θ 0)) * U i (θ 1) := by
  set P : C(unitInterval, X) := ⟨p, p.continuous⟩
  choose u hu using fun (l : ι) (r : ℝ) => show ∃ q : unitary ℍ[ℝ], (q : ℍ[ℝ]) = U l r from
    (exists_unitary_eq (g := fun _ : Unit => U l r) fun _ => hUn l r).imp'
      (fun h => h ()) fun h hh => hh ()
  have hpot : (τ.comap P).IsPotentialOn univ fun s : unitInterval => u i (θ s) := by
    choose V' l φ hV' hxV' hV'L hφ hfe hAe using fun s : unitInterval => hA _ (hjL (P s))
    choose V hVsub hV hxV using fun s : unitInterval =>
      mem_nhds_iff.1 (inter_mem ((hV' s).mem_nhds (hxV' s)) (heq (P s)))
    have hh : ∀ s, IsUnitGauge e A' (V s) fun y => u (l s) (φ s y) := fun s => by
      refine ⟨?_, fun y hy a => ?_⟩
      · simp only [hu]
        exact (hU (l s)).contMDiff.comp_contMDiffOn
          ((hφ s).mono fun y hy => (hVsub s hy).1)
      · rw [(hVsub s hy).2 a, hAe s y (hVsub s hy).1 a]
        simp only [hu, gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add]
        rw [inv_eq_of_mul_eq_one_right (b := star (U (l s) (φ s y))) (by
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hUn]
          simp)]
    refine PathTransport.isPotentialOn_of_cover
      (fun s => (hV s).preimage (hj.comp P.continuous)) (fun s => ⟨s, hxV s⟩)
      (fun s => (hτ.comap P) (hV s) (hh s)) isOpen_univ fun k s hs => ?_
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hmem : ∀ᶠ r in 𝓝 s, j (P r) ∈ V k :=
      (hj.comp P.continuous).continuousAt.preimage_mem_nhds ((hV k).mem_nhds hs.2)
    have hint : ∀ (F G : unitInterval → ℝ), ContinuousAt F s → ContinuousAt G s →
        (∀ᶠ r in 𝓝 s, Circle.exp (2 * Real.pi * F r) = Circle.exp (2 * Real.pi * G r)) →
        ∃ n : ℤ, ∀ᶠ r in 𝓝 s, F r = G r + n := by
      intro F G hF hG hFG
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hFG.self_of_nhds
      have hn' : F s = G s + n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      refine ⟨n, ?_⟩
      filter_upwards [hFG, (hF.sub hG).preimage_mem_nhds
        (Ioo_mem_nhds (show (n : ℝ) - 1 / 2 < F s - G s by linarith)
          (show F s - G s < n + 1 / 2 by linarith))] with r hr hr'
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hr
      have hm' : F r = G r + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      have hr1 : (n : ℝ) - 1 / 2 < F r - G r := hr'.1
      have hr2 : F r - G r < n + 1 / 2 := hr'.2
      have h1 : ((n : ℤ) : ℝ) - 1 < m ∧ (m : ℝ) < n + 1 := ⟨by linarith, by linarith⟩
      have h2 : m = n := by
        have a1 : n - 1 < m := by exact_mod_cast h1.1
        have a2 : m < n + 1 := by exact_mod_cast h1.2
        omega
      rw [hm', h2]
    have hθc : ∀ r, ContinuousAt (fun r : unitInterval => θ r) r := fun r =>
      θ.continuous.continuousAt
    have hφc : ContinuousAt (fun r => φ k (j (P r))) s :=
      ((hφ k).contMDiffAt ((hV' k).mem_nhds (hVsub k hs.2).1)).continuousAt.comp
        (hj.comp P.continuous).continuousAt
    have hf1 : ∀ᶠ r in 𝓝 s, ∀ m, m ≠ l k → f m (j (P r)) = 1 :=
      hmem.mono fun r hr => (hfe k _ (hVsub k hr).1).2
    rcases eq_or_ne (l k) i with h | h
    · obtain ⟨n, hn⟩ := hint (fun r => θ r) (fun r => φ k (j (P r))) (hθc s) hφc (by
        filter_upwards [hmem] with r hr
        exact Subtype.ext (((hθ r).1.symm.trans (by rw [← h]; rfl)).trans
          (hfe k _ (hVsub k hr).1).1))
      filter_upwards [hn] with r hr
      refine Subtype.ext ?_
      show (u i (θ r) : ℍ[ℝ]) * star (u (l k) (φ k (j (P r))) : ℍ[ℝ]) =
        (u i (θ s) : ℍ[ℝ]) * star (u (l k) (φ k (j (P s))) : ℍ[ℝ])
      simp only [hu, h, hr, hn.self_of_nhds, hshift, mul_assoc, Quaternion.self_mul_star,
        Quaternion.normSq_eq_norm_mul_self, hUn]
    · obtain ⟨n, hn⟩ := hint (fun r => θ r) (fun _ => θ s) (hθc s) continuousAt_const (by
        filter_upwards [hf1] with r hr
        exact Subtype.ext ((((hθ r).1.symm.trans (hr i h.symm)).trans
          (hf1.self_of_nhds i h.symm).symm).trans (hθ s).1))
      obtain ⟨m, hm⟩ := hint (fun r => φ k (j (P r))) (fun _ => φ k (j (P s))) hφc
        continuousAt_const (by
          filter_upwards [hmem] with r hr
          exact Subtype.ext ((((hfe k _ (hVsub k hr).1).1.symm.trans
            ((hθ r).2 _ h)).trans ((hθ s).2 _ h).symm).trans (hfe k _ (hVsub k hs.2).1).1))
      have hn0 : (n : ℝ) = 0 := by linarith [hn.self_of_nhds]
      have hm0 : (m : ℝ) = 0 := by linarith [hm.self_of_nhds]
      filter_upwards [hn, hm] with r hr hr'
      rw [hn0, add_zero] at hr
      rw [hm0, add_zero] at hr'
      show u i (θ r) * (u (l k) (φ k (j (P r))))⁻¹ = u i (θ s) * (u (l k) (φ k (j (P s))))⁻¹
      rw [hr, hr']
  let q : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h1 := hpot q fun _ => mem_univ _
  rw [show (τ.comap P).toFun q = τ.toFun p from τ.toFun_congr _ _ fun _ => rfl] at h1
  rw [h1]
  show star (u i (θ 0) : ℍ[ℝ]) * (u i (θ 1) : ℍ[ℝ]) = _
  rw [hu, hu]

end FarTopology.InstantonClosed.Casson
