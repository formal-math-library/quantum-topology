/-
A pair of handles born in a chart of a four-manifold is moved towards the centre of the chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth
import Canon.Lemmas.Links5.Proofs.Cerf.BornTube
import Canon.Lemmas.Links5.Proofs.Cerf.LinearCut
import Canon.Lemmas.Links5.Proofs.Cerf.MovingLevels

/-!
# Moving a born pair of handles

The function with a pair of indices one and two born in a chart is contracted towards the centre of
the chart, and the new tube with it.  The zero level stays regular on the way, so the nodes of the
proof are isotopic.

## Main definitions

* `Links5.Cerf.movedCut`: the function with the contracted birth.

## Main results

* `Links5.Cerf.eqvGen_isProofIsotopy_movedCut`: the isotopy.
-/

open Set Filter Function Metric Canon HandleCalculus HandleCalculus.Cerf HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {g : M → ℝ} {a k : ℝ}

/-- The function `g` with a pair born in the chart `ψ`, contracted by the factor `k`. -/
def movedCut (g : M → ℝ) (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (a k : ℝ)
    (x : M) : ℝ :=
  g x + ψ.source.indicator (fun x => bump (n := 3) (morseSign 1) a 0 k (ψ x)) x

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- Outside the chart nothing changes. -/
theorem movedCut_of_notMem {x : M} (hx : x ∉ ψ.source) : movedCut g ψ a k x = g x := by
  simp [movedCut, hx]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The function in the contracted coordinates. -/
theorem movedCut_apply (hflat : ∀ x ∈ ψ.source, g x = a * flat (n := 3) (morseSign 1) (ψ x))
    (hk : k ≠ 0) {x : M} (hx : x ∈ ψ.source) :
    movedCut g ψ a k x =
      a * k * height (morseSign 1) 0 (dilate (n := 3) (morseSign 1) 0 k (ψ x)) := by
  have := flat_add_bump (n := 3) (morseSign 1) a 0 hk (ψ x)
  rw [add_zero, add_zero] at this
  rw [movedCut, indicator_of_mem hx, hflat x hx, this]

variable [IsManifold (𝓡 4) ∞ M]

/-- The contraction brings the chart of the birth into any neighbourhood of its centre. -/
theorem exists_contracted_chart (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target) {V : Set M} (hV : V ∈ 𝓝 (ψ.symm 0)) :
    ∃ (k : ℝ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))), 0 < k ∧ k ≤ 1 ∧
      φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ closedBall 0 128 ⊆ φ.target ∧
      φ.source ⊆ ψ.source ∩ V ∧ (∀ x, φ x = dilate (n := 3) (morseSign 1) 0 k (ψ x)) ∧
      (∀ z, φ.symm z = ψ.symm (contract (n := 3) (morseSign 1) 0 k z)) := by
  set S := flatCoord (n := 3) (morseSign 1) with hS
  have hS0 : S.symm 0 = 0 := S.symm_apply_eq.2 (flatCoord_zero _).symm
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ψ.target := ht (mem_closedBall_self (by norm_num))
  set W := ψ.target ∩ ψ.symm ⁻¹' interior V
  have hW : W ∈ 𝓝 0 := (ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
    ⟨h0, mem_interior_iff_mem_nhds.2 hV⟩
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : BirthModel.Space 3) 128,
      S.symm (k • S z) ∈ W :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => S.symm (k • S z) ∈ W) fun z _ => by
      have hc : Continuous fun w : ℝ × BirthModel.Space 3 => S.symm (w.1 • S w.2) := by fun_prop
      refine (hc.tendsto (0, z)).eventually (?_ : W ∈ 𝓝 (S.symm ((0 : ℝ) • S z)))
      rwa [zero_smul, hS0]
  obtain ⟨k, ⟨hkW, hk1⟩, hk⟩ := (((hev.and (eventually_le_nhds one_pos)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hk : 0 < k := hk
  have hcontract : ∀ z, contract (n := 3) (morseSign 1) 0 k z = S.symm (k • S z) := fun z => by
    rw [contract, smul_zero, add_zero]
  refine ⟨k, (ψ.restr (interior V)).transHomeomorph (dilation (n := 3) (morseSign 1) 0 hk.ne'),
    hk, hk1, transHomeomorph_dilation_mem_maximalAtlas (n := 3)
      (restr_mem_maximalAtlas _ hψ isOpen_interior) _ _ hk.ne', fun z hz => ?_, fun x hx => ?_,
    fun _ => rfl, fun _ => rfl⟩
  · have := hkW z hz
    rw [← hcontract] at this
    change contract (morseSign 1) 0 k z ∈ (ψ.restr (interior V)).target
    simpa [W] using this
  · have : x ∈ ψ.source ∩ interior V := (ψ.restr_source' _ isOpen_interior).subset hx
    exact ⟨this.1, interior_subset this.2⟩

variable [T2Space M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The functions of the contraction form a smooth family. -/
theorem contMDiff_movedCut (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : ∀ t, 0 < κ t) (hκ1 : ∀ t, κ t ≤ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => movedCut g ψ a (κ p.1) p.2 :=
  (contMDiff_shrinkFamily (n := 3) (morseSign_sq 1) hψ ht hg zero_mem_shrinkBox hκ hκ0 hκ1).1

/-- The zero level of the function with the contracted birth is regular. -/
theorem mfderiv_movedCut_ne_zero (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (ha : 0 < a)
    (hflat : ∀ x ∈ ψ.source, g x = a * flat (n := 3) (morseSign 1) (ψ x))
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0) (hk : 0 < k) (hk1 : k ≤ 1) {x : M}
    (hx : movedCut g ψ a k x = 0) : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (movedCut g ψ a k) x ≠ 0 := by
  intro hd
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (movedCut g ψ a k) :=
    (contMDiff_movedCut hψ ht hg (κ := fun _ => k) contDiff_const (fun _ => hk) fun _ => hk1).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  by_cases hxs : x ∈ ψ.source
  · set e := ψ.transHomeomorph (dilation (n := 3) (morseSign 1) 0 hk.ne')
    have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
      transHomeomorph_dilation_mem_maximalAtlas (n := 3) hψ (morseSign 1) 0 hk.ne'
    have hxe : x ∈ e.source := hxs
    have h1 := (isCriticalPoint_symm_iff hs he (e.map_source hxe)).1 (by
      rw [e.left_inv hxe]
      exact ⟨(hs x).mdifferentiableAt (by simp), hd⟩)
    have hev : movedCut g ψ a k ∘ e.symm =ᶠ[𝓝 (e x)] fun q => a * k * height (morseSign 1) 0 q := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with q hq
      rw [comp_apply, movedCut_apply hflat hk.ne' (e.map_target hq)]
      exact congrArg (fun q => a * k * height (n := 3) (morseSign 1) 0 q) (e.right_inv hq)
    rw [hev.fderiv_eq, fderiv_const_mul ((contDiff_height _ 0).differentiable (by simp) _),
      smul_eq_zero] at h1
    replace h1 := h1.resolve_left (mul_pos ha hk).ne'
    have h2 : a * k * height (n := 3) (morseSign 1) 0 (e x) = 0 :=
      (movedCut_apply hflat hk.ne' hxs).symm.trans hx
    replace h2 := (mul_eq_zero.1 h2).resolve_left (mul_pos ha hk).ne'
    obtain ⟨u, hu, hxu⟩ : ∃ u : ℝ, u ^ 2 = 1 ∧ e x = axisPoint 3 u := by
      by_contra! hne
      have := fderiv_height_field_pos (n := 3) (morseSign_sq 1) (m := 0) ⟨le_rfl, zero_le_one⟩
        (hne 1 (one_pow 2)) (hne (-1) (by norm_num))
      simp [h1] at this
    rw [hxu, height_axisPoint _ hu] at h2
    have h3 : u = 0 := by linarith
    norm_num [h3] at hu
  · have hev := (contMDiff_shrinkFamily (n := 3) (morseSign_sq 1) hψ ht hg zero_mem_shrinkBox
      (k := fun _ => k) contDiff_const (fun _ => hk) (fun _ => hk1) (a := a)).2 0 x hxs
    have hev' : movedCut g ψ a k =ᶠ[𝓝 x] g := hev.mono fun y hy => by
      rw [movedCut, hy, add_zero]
    exact hreg x (hev'.self_of_nhds.symm.trans hx) (hev'.mfderiv_eq.symm.trans hd)

variable {m : ℕ} {T : Fin m → ℝ × ℂ → M} {i₀ : Fin m}

/-- The tubes with the new one contracted. -/
def movedTubes (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (T : Fin m → ℝ × ℂ → M)
    (i₀ : Fin m) (k : ℝ) : Fin m → ℝ × ℂ → M :=
  update T i₀ fun p => ψ.symm (contract (n := 3) (morseSign 1) 0 k (ψ (T i₀ p)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The contraction stays in the chart. -/
theorem contract_mem_target (ht : closedBall 0 128 ⊆ ψ.target) (hk : 0 < k) (hk1 : k ≤ 1)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ ≤ 46) :
    contract (n := 3) (morseSign 1) 0 k q ∈ ψ.target := by
  refine ht (mem_closedBall_zero_iff.2
    (norm_le_of_flatCoord_mem_shrinkBox (n := 3) (morseSign_sq 1) ?_))
  rw [contract, Homeomorph.apply_symm_apply]
  exact combo_mem_shrinkBox (flatCoord_mem_shrinkBox (morseSign_sq 1) hq) zero_mem_shrinkBox
    hk.le hk1

omit [T2Space M] in
/-- The contracted tubes are tubes in the moved level. -/
theorem isTubeSystem_movedTubes (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target) (ha : 0 < a)
    (hflat : ∀ x ∈ ψ.source, g x = a * flat (n := 3) (morseSign 1) (ψ x))
    (hT : IsTubeSystem {x | movedCut g ψ a 1 x = 0} T) (hout : ∀ i, i ≠ i₀ → ∀ p, T i p ∉ ψ.source)
    (hin : ∀ p, T i₀ p ∈ ψ.source ∧ ‖ψ (T i₀ p)‖ ≤ 46) (hk : 0 < k) (hk1 : k ≤ 1) :
    IsTubeSystem {x | movedCut g ψ a k x = 0} (movedTubes ψ T i₀ k) := by
  set e := ψ.transHomeomorph (dilation (n := 3) (morseSign 1) 0 hk.ne')
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
    transHomeomorph_dilation_mem_maximalAtlas (n := 3) hψ (morseSign 1) 0 hk.ne'
  set P : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => ψ (T i₀ p)
  have hP : ContDiff ℝ ∞ P := by
    refine ContMDiff.contDiff (contMDiff_prod_iff.1 fun p => ?_)
    exact (contMDiffAt_of_mem_maximalAtlas hψ (hin p).1).comp p (hT.contMDiff i₀ p)
  have hPe : ∀ p, P p ∈ e.target := fun p => contract_mem_target ht hk hk1 (hin p).2
  have hPψ : ∀ p, P p ∈ ψ.target := fun p => ψ.map_source (hin p).1
  have hPT : (fun p => ψ.symm (P p)) = T i₀ := funext fun p => ψ.left_inv (hin p).1
  have hTu : IsTubeSystem univ T := ⟨hT.contMDiff, hT.periodic, hT.mfderiv_injective, hT.injective,
    fun _ _ => mem_univ _⟩
  refine isTubeSystem_update hTu i₀ (P := fun p => e.symm (P p)) (contMDiff_chart he hP hPe)
    (fun t w => ?_) (fun p => ?_) (fun s t w w' h => ?_) (fun i hi p p' h => ?_) (fun i hi p => ?_)
    fun p => ?_
  · simp only [P, hT.periodic i₀ t w]
  · rw [injective_mfderiv_chart_iff he (hP.differentiable (by simp) p) (hPe p),
      ← injective_mfderiv_chart_iff hψ (hP.differentiable (by simp) p) (hPψ p), hPT]
    exact hT.mfderiv_injective i₀ p
  · have h1 := ψ.injOn (hin _).1 (hin _).1 (e.symm.injOn (hPe _) (hPe _) h)
    exact (hT.injective i₀ i₀ s t w w' h1).2
  · exact hout i hi p (h ▸ e.map_target (hPe p'))
  · have := hT.mem i p
    rw [mem_ofPred_eq, movedCut_of_notMem (hout i hi p)] at this ⊢
    exact this
  · have h1 := hT.mem i₀ p
    rw [mem_ofPred_eq, movedCut_apply hflat one_ne_zero (hin p).1, dilate_one, mul_one] at h1
    rw [mem_ofPred_eq, movedCut_apply hflat hk.ne' (e.map_target (hPe p))]
    have h2 : dilate (n := 3) (morseSign 1) 0 k (ψ (e.symm (P p))) = P p := e.right_inv (hPe p)
    rw [h2, (mul_eq_zero.1 h1).resolve_left ha.ne', mul_zero]

/-- **A born pair of handles is moved by isotopies**: the functions and the tubes are contracted
towards the centre of the chart in which the pair was born. -/
theorem eqvGen_isProofIsotopy_movedCut [CompactSpace M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (ha : 0 < a)
    (hflat : ∀ x ∈ ψ.source, g x = a * flat (n := 3) (morseSign 1) (ψ x))
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hT : IsTubeSystem {x | movedCut g ψ a 1 x = 0} T) (hout : ∀ i, i ≠ i₀ → ∀ p, T i p ∉ ψ.source)
    (hin : ∀ p, T i₀ p ∈ ψ.source ∧ ‖ψ (T i₀ p)‖ ≤ 46) (hk : 0 < k) (hk1 : k ≤ 1) :
    Relation.EqvGen IsProofIsotopy ⟨movedCut g ψ a 1, m, T⟩
      ⟨movedCut g ψ a k, m, movedTubes ψ T i₀ k⟩ := by
  set κ : ℝ → ℝ := fun t => 1 - Real.smoothTransition t * (1 - k) with hκdef
  have hκ : ContDiff ℝ ∞ κ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  have hκ0 : ∀ t, 0 < κ t := fun t => by
    simp only [hκdef]
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  have hκ1 : ∀ t, κ t ≤ 1 := fun t => by
    simp only [hκdef]
    nlinarith [Real.smoothTransition.nonneg t]
  have h0 : κ 0 = 1 := by simp [hκdef]
  have h1 : κ 1 = k := by simp [hκdef]
  have hT0 : movedTubes ψ T i₀ 1 = T := by
    refine funext fun i => funext fun p => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [movedTubes, contract, ψ.left_inv (hin p).1]
    · simp [movedTubes, hi]
  set P : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => ψ (T i₀ p)
  have hP : ContDiff ℝ ∞ P := by
    refine ContMDiff.contDiff (contMDiff_prod_iff.1 fun p => ?_)
    exact (contMDiffAt_of_mem_maximalAtlas hψ (hin p).1).comp p (hT.contMDiff i₀ p)
  have key := eqvGen_isProofIsotopy_of_family (contMDiff_movedCut (a := a) hψ ht hg hκ hκ0 hκ1)
    (fun t x hx => mfderiv_movedCut_ne_zero hψ ht hg ha hflat hreg (hκ0 t) (hκ1 t) hx)
    (T := fun t => movedTubes ψ T i₀ (κ t)) (fun i => ?_)
    fun t => isTubeSystem_movedTubes hψ ht ha hflat hT hout hin (hκ0 t) (hκ1 t)
  · simpa only [h0, h1, hT0] using key
  · rcases eq_or_ne i i₀ with rfl | hi
    · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
          contract (n := 3) (morseSign 1) 0 (κ q.1) (P q.2) :=
        (contDiff_flatCoord_symm (morseSign 1)).comp (((hκ.comp contDiff_fst).smul
          ((contDiff_flatCoord (morseSign 1)).comp (hP.comp contDiff_snd))).add
            ((contDiff_const.sub (hκ.comp contDiff_fst)).smul contDiff_const))
      simp only [movedTubes, update_self]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff
        (contMDiff_family_iff.2 h2.contMDiff)
        fun q => contract_mem_target ht (hκ0 q.1) (hκ1 q.1) (hin q.2).2
    · simp only [movedTubes, update_of_ne hi]
      exact (hT.contMDiff i).comp contMDiff_snd

end Links5.Cerf
