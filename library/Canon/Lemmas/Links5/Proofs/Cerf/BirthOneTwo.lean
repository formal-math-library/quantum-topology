/-
Births of a 1-handle and a 2-handle, and those of the proof.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.Links5.Proofs.Cerf.BirthFamily
import Canon.Lemmas.Links5.Proofs.Cerf.BirthOneTwoBack
import Canon.Lemmas.Links5.Proofs.Cerf.BornTube
import Canon.Lemmas.Published5.Cerf.BirthHandle

/-!
# Births of a 1-handle and a 2-handle

In such a birth the function changes along a family in which a pair of critical points is born at
the level, and in a ball of a chart all functions are those of the model.  In the proof the function
is changed at once, in a chart in which it has a fixed form.  A smaller ball and a shorter time give
this form, and the tubes are followed by isotopies.

## Main results

* `Links5.Cerf.exists_isBirthFamily`: the family of functions of a birth in the coordinates of the
  proof.
* `Links5.Cerf.exists_isBirthOneTwo`: every such birth is one of the proof.
* `Links5.Cerf.exists_isBirthOneTwo_iff`: attaching links differ by isotopies and one birth in both
  senses or in none.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The coordinates multiplied by given factors. -/
def stretch (w : Fin 4 → ℝˣ) : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.smulLeft (w i)).trans
      (EuclideanSpace.equiv (Fin 4) ℝ).symm)

theorem stretch_apply (w : Fin 4 → ℝˣ) (q : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    stretch w q i = w i * q i := rfl

/-- The smaller of two vectors with comparable entries is shorter. -/
theorem norm_le_of_abs_le {p q : EuclideanSpace ℝ (Fin 4)} (h : ∀ i, |p i| ≤ |q i|) :
    ‖p‖ ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg q) |>.2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

omit [IsManifold (𝓡 4) ∞ M] in
/-- In a birth the centre is the only critical zero. -/
theorem eq_symm_zero_of_isCriticalPoint [T2Space M] {f g : M → ℝ}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r R σ : ℝ}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hr : 0 < r) (hrR : r < R)
    (hR : closedBall 0 R ⊆ c.target) (hg : ∀ x, g x = 0 → ¬IsCriticalPoint (𝓡 4) g x)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hout : ∀ x ∉ c.symm '' closedBall 0 R, f x = g x)
    (hmodel : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r,
      f (c.symm x) = Published5.Cerf.birthModel σ x)
    (hcrit : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R,
      IsCriticalPoint (𝓡 4) f (c.symm x) → ‖x‖ ≤ r) {x : M} (h0 : f x = 0)
    (hx : IsCriticalPoint (𝓡 4) f x) : x = c.symm 0 := by
  by_cases hxR : x ∈ c.symm '' closedBall 0 R
  · obtain ⟨y, hy, rfl⟩ := hxR
    have hyr := mem_closedBall_zero_iff.2 (hcrit y hy hx)
    obtain ⟨h1, h2, h3, h4⟩ := (Published5.Cerf.isCriticalPoint_symm_iff hf hc hr
      ((closedBall_subset_closedBall hrR.le).trans hR) hmodel hyr).1 hx
    rw [hmodel y hyr, Published5.Cerf.birthModel, h2, h3, h4] at h0
    have h5 : y 0 = 0 := pow_eq_zero_iff three_ne_zero |>.1
      (by linear_combination (y 0 * h1 - h0) / 2)
    refine congrArg c.symm (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h5, h2, h3, h4]
  · have hcl : IsClosed (c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hR)).isClosed
    have hev : f =ᶠ[𝓝 x] g := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hxR] with z hz using hout z hz
    exact absurd ((isCriticalPoint_congr_of_eventuallyEq hev).1 hx)
      (hg x (hev.self_of_nhds.symm.trans h0))

/-- **The family of functions of a birth in the coordinates of the proof.** -/
theorem exists_isBirthFamily {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r η : ℝ}
    {f : ℝ → M → ℝ} (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hr : 0 < r)
    (hball : ball 0 r ⊆ c.target) (hη : 0 < η)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f p.1 p.2)
    (hmodel : ∀ σ ∈ Icc (-η) η, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
      f σ (c.symm x) = Published5.Cerf.birthModel σ x)
    (hcrit : ∀ σ ∈ Icc (-η) η, ∀ x, f σ x = 0 → IsCriticalPoint (𝓡 4) (f σ) x → x = c.symm 0) :
    ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (v : ℝ), 0 < v ∧
      IsBirthFamily φ (v ^ 2) (fun s => f ((1 - 2 * s) * η)) ∧ φ.source = c.symm '' ball 0 r ∧
      (∀ d ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target, scale (n := 3) d q ∈ φ.target) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r, φ (c.symm x) 0 = x 0 / √(η / 3) ∧
        φ (c.symm x) 2 = x 2 / v ∧ φ (c.symm x) 3 = x 3 / v := by
  set u := √(η / 3)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = η / 3 := Real.sq_sqrt (by positivity)
  set v := √(η * u)
  have hv : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = η * u := Real.sq_sqrt (by positivity)
  set L := stretch ![Units.mk0 u hu.ne', Units.mk0 v hv.ne', Units.mk0 v hv.ne', Units.mk0 v hv.ne']
  set U : Set M := c.source ∩ c ⁻¹' ball 0 r
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  set φ := (c.restr U).transHomeomorph L.symm.toHomeomorph
  have hφt : ∀ q, q ∈ φ.target ↔ L q ∈ ball 0 r := fun q => by
    show L q ∈ c.target ∩ c.symm ⁻¹' interior U ↔ _
    rw [hU.interior_eq]
    exact ⟨fun hq => c.right_inv hq.1 ▸ hq.2.2, fun hq => ⟨hball hq, c.map_target (hball hq), by
      rwa [mem_preimage, c.right_inv (hball hq)]⟩⟩
  have hL : ∀ q, L q 0 = u * q 0 ∧ L q 1 = v * q 1 ∧ L q 2 = v * q 2 ∧ L q 3 = v * q 3 :=
    fun q => ⟨rfl, rfl, rfl, rfl⟩
  have hsymm : φ.symm 0 = c.symm 0 := congrArg c.symm (map_zero L)
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, (1 - 2 * s) * η ∈ Icc (-η) η := fun s hs =>
    ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  refine ⟨φ, v, hv, ⟨?_, ?_, by positivity, ?_, fun s hs q hq => ?_, fun s hs x hx h0 => ?_⟩, ?_,
    fun d hd q hq => ?_, fun x hx => ?_⟩
  · exact Canon.transHomeomorph_mem_maximalAtlas_of_contDiff (restr_mem_maximalAtlas _ hc hU) _
      L.symm.contDiff L.contDiff
  · rw [hφt, map_zero]
    exact mem_ball_self hr
  · exact (hf.comp (((ContDiff.contMDiff (f := fun s : ℝ => (1 - 2 * s) * η) (by fun_prop)).comp
      contMDiff_snd).prodMk contMDiff_fst)).contMDiffOn
  · rw [hφt] at hq
    refine (hmodel _ (hI s hs) (L q) hq).trans ?_
    obtain ⟨h0, h1, h2, h3⟩ := hL q
    rw [Published5.Cerf.birthModel, h0, h1, h2, h3, birthFlat]
    linear_combination (u * q 0 ^ 3) * hu2 - (q 0 ^ 3 / 3 + q 0 - 2 * s * q 0) * hv2
  · have hs' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ((1 - 2 * s) * η)) :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    exact (hcrit _ (hI s hs) x hx ⟨hs'.mdifferentiableAt (by simp), h0⟩).trans hsymm.symm
  · show c.source ∩ interior U = _
    rw [hU.interior_eq, c.symm_image_eq_source_inter_preimage hball, ← inter_assoc, inter_self]
  · rw [hφt, mem_ball_zero_iff] at hq ⊢
    refine (norm_le_of_abs_le fun i => ?_).trans_lt hq
    have h1 : L (scale (n := 3) d q) i = d ^ weight i * L q i := mul_left_comm _ _ _
    rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hd.1 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.1 hd.2)
  · have h1 : φ (c.symm x) = L.symm x := congrArg L.symm (c.right_inv (hball hx))
    obtain ⟨h0, -, h2, h3⟩ := hL (L.symm x)
    rw [L.apply_symm_apply] at h0 h2 h3
    rw [h1, h0, h2, h3]
    exact ⟨by field_simp, by field_simp, by field_simp⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube in the target of a chart is a tube in space. -/
theorem contDiff_of_contMDiff_chart {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {P : ℝ × ℂ → M}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ P) (hm : ∀ p, P p ∈ φ.source) :
    ContDiff ℝ ∞ fun p => φ (P p) := by
  have h := (contMDiffOn_of_mem_maximalAtlas hφ).comp_contMDiff hP hm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

variable {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {a : ℝ} {f : ℝ → M → ℝ} {m : ℕ}
  {U : Fin m → ℝ × ℂ → M} {i₀ : Fin m} {q : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The tubes at an earlier time after the birth: the new one is smaller. -/
theorem IsBirthFamily.isTubeSystem_scale (h : IsBirthFamily φ a f)
    (hsc : ∀ d ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target, scale (n := 3) d q ∈ φ.target)
    (hU : IsTubeSystem {x | f 1 x = 0} U) (hq : ContDiff ℝ ∞ q) (hqφ : ∀ p, q p ∈ φ.target)
    (hUq : ∀ p, U i₀ p = φ.symm (q p))
    (hout : ∀ i, i ≠ i₀ → ∀ p, U i p ∉ φ.source ∧ ∀ s ∈ Icc (0 : ℝ) 1, f s (U i p) = 0)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    IsTubeSystem {x | f ((1 + d ^ 4) / 2) x = 0}
      (update U i₀ fun p => φ.symm (scale (n := 3) d (q p))) := by
  have hd4 : 0 < d ^ 4 := by positivity
  have hd4' : d ^ 4 ≤ 1 := pow_le_one₀ hd.le hd1
  have hI : (1 + d ^ 4) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdI : d ∈ Icc (0 : ℝ) 1 := ⟨hd.le, hd1⟩
  have hinj : Injective (scale (n := 3) d) := (scaleHomeomorph hd.ne').symm.injective
  have hqd : ∀ p, Injective (fderiv ℝ q p) := fun p => by
    have := hU.mfderiv_injective i₀ p
    rwa [show U i₀ = fun p => φ.symm (q p) from funext hUq,
      injective_mfderiv_chart_iff h.mem_atlas (hq.differentiable (by simp) p) (hqφ p)] at this
  have hsq : ContDiff ℝ ∞ fun p => scale (n := 3) d (q p) := (scale d).contDiff.comp hq
  refine isTubeSystem_update (hU.mono (subset_univ _)) i₀
    (contMDiff_chart h.mem_atlas hsq fun p => hsc d hdI _ (hqφ p)) (fun t w => ?_) (fun p => ?_)
    (fun s t w w' e => ?_) (fun i hi p p' e => (hout i hi p).1 (e ▸ φ.map_target
      (hsc d hdI _ (hqφ p')))) (fun i hi p => (hout i hi p).2 _ hI) fun p => ?_
  · have : q (t + 2 * π, w) = q (t, w) := φ.symm.injOn (hqφ _) (hqφ _) (by
      rw [← hUq, ← hUq, hU.periodic])
    rw [this]
  · rw [injective_mfderiv_chart_iff h.mem_atlas (hsq.differentiable (by simp) p)
      (hsc d hdI _ (hqφ p))]
    have := (scale (n := 3) d).hasFDerivAt.comp p (hq.differentiable (by simp) p).hasFDerivAt
    rw [show (fun p => scale (n := 3) d (q p)) = scale (n := 3) d ∘ q from rfl, this.fderiv]
    exact hinj.comp (hqd p)
  · have h1 := hinj (φ.symm.injOn (hsc d hdI _ (hqφ _)) (hsc d hdI _ (hqφ _)) e)
    exact (hU.injective i₀ i₀ s t w w' (by rw [hUq, hUq, h1])).2
  · have h1 := (h.rescale hd hd1).apply_symm 1 (right_mem_Icc.2 zero_le_one) (q p)
      (hsc d hdI _ (hqφ p))
    have h2 := h.apply_symm 1 (right_mem_Icc.2 zero_le_one) (q p) (hqφ p)
    rw [← hUq, show f 1 (U i₀ p) = 0 from hU.mem i₀ p, eq_comm, mul_eq_zero,
      or_iff_right h.pos.ne'] at h2
    show f ((1 + d ^ 4) / 2) (φ.symm (scale (n := 3) d (q p))) = 0
    rw [show (1 + d ^ 4) / 2 = (1 - d ^ 4) / 2 + d ^ 4 * 1 by ring]
    exact h1.trans (by rw [h2, mul_zero])

omit [IsManifold (𝓡 4) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The scaled coordinates depend smoothly on the scale. -/
theorem contDiff_scale_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E → ℝ}
    (hD : ContDiff ℝ ∞ D) {q : E → EuclideanSpace ℝ (Fin 4)} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => scale (n := 3) (D x) (q x) :=
  (contDiff_piLp 2).2 fun i => (hD.pow (weight i)).mul ((contDiff_piLp 2).1 hq i)

variable [T2Space M] [CompactSpace M]

/-- **After the birth the level with the tubes grows.** -/
theorem IsBirthFamily.eqvGen_isProofIsotopy_after (h : IsBirthFamily φ a f)
    (hsc : ∀ d ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target, scale (n := 3) d q ∈ φ.target)
    (hU : IsTubeSystem {x | f 1 x = 0} U) (hq : ContDiff ℝ ∞ q) (hqφ : ∀ p, q p ∈ φ.target)
    (hUq : ∀ p, U i₀ p = φ.symm (q p))
    (hout : ∀ i, i ≠ i₀ → ∀ p, U i p ∉ φ.source ∧ ∀ s ∈ Icc (0 : ℝ) 1, f s (U i p) = 0)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    Relation.EqvGen IsProofIsotopy
      ⟨f ((1 + d ^ 4) / 2), m, update U i₀ fun p => φ.symm (scale (n := 3) d (q p))⟩
      ⟨f 1, m, U⟩ := by
  set χ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  set D : ℝ → ℝ := fun u => d + (1 - d) * χ u
  have hD : ContDiff ℝ ∞ D := contDiff_const.add (contDiff_const.mul hχ)
  have hD0 : ∀ u, 0 < D u := fun u => by
    have := mul_nonneg (sub_nonneg.2 hd1) (Real.smoothTransition.nonneg u)
    simp only [D]
    linarith
  have hD1 : ∀ u, D u ≤ 1 := fun u => by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) (sub_nonneg.2 hd1)
    simp only [D]
    linarith
  have hD4 : ∀ u, (1 + D u ^ 4) / 2 ∈ Icc (0 : ℝ) 1 ∧ (1 + D u ^ 4) / 2 ≠ 1 / 2 := fun u => by
    have h1 : 0 < D u ^ 4 := pow_pos (hD0 u) 4
    have h2 : D u ^ 4 ≤ 1 := pow_le_one₀ (hD0 u).le (hD1 u)
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have key := eqvGen_isProofIsotopy_of_family
    (H := fun z : ℝ × M => f ((1 + D z.1 ^ 4) / 2) z.2)
    (h.contMDiff_comp (σ := fun z : ℝ × M => (1 + D z.1 ^ 4) / 2)
      ((ContDiff.contMDiff (f := fun u : ℝ => (1 + D u ^ 4) / 2) (by fun_prop)).comp
        contMDiff_fst) fun z => (hD4 z.1).1)
    (fun u x hx => h.mfderiv_ne_zero (hD4 u).1 (hD4 u).2 hx)
    (T := fun u => update U i₀ fun p => φ.symm (scale (n := 3) (D u) (q p))) (fun i => ?_)
    fun u => h.isTubeSystem_scale hsc hU hq hqφ hUq hout (hD0 u) (hD1 u)
  · have e0 : D 0 = d := by simp [D, χ]
    have e1 : D 1 = 1 := by simp [D, χ]
    have e2 : scale (n := 3) 1 = ContinuousLinearMap.id ℝ _ := by
      ext p i
      simp
    have e3 : update U i₀ (fun p => φ.symm (q p)) = U := by
      rw [show (fun p => φ.symm (q p)) = U i₀ from funext fun p => (hUq p).symm,
        update_eq_self]
    simpa [e0, e1, e2, e3] using key
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      rw [contMDiff_family_iff]
      exact (contMDiffOn_symm_of_mem_maximalAtlas h.mem_atlas).comp_contMDiff
        (contDiff_scale_comp (hD.comp contDiff_fst) (hq.comp contDiff_snd)).contMDiff
        fun x => hsc _ ⟨(hD0 _).le, hD1 _⟩ _ (hqφ _)
    · simp only [update_of_ne hi]
      exact (hU.contMDiff i).comp contMDiff_snd

omit [IsManifold (𝓡 4) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [T2Space M] [CompactSpace M] in
/-- Small scales bring a given ball into a neighbourhood of the origin. -/
theorem exists_scale_mem {P : Set (EuclideanSpace ℝ (Fin 4))} (hP : P ∈ 𝓝 0) (R : ℝ) :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R,
      scale (n := 3) d q ∈ P := by
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhds_iff.1 hP
  have h1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d * R < ε := nhdsWithin_le_nhds
    ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul R) |>.eventually
      (eventually_lt_nhds hε))
  obtain ⟨d, ⟨hdR, hd1⟩, hd⟩ := (h1.and (nhdsWithin_le_nhds
    (eventually_lt_nhds (zero_lt_one (α := ℝ))))).and self_mem_nhdsWithin |>.exists
  replace hd : 0 < d := hd
  refine ⟨d, ⟨hd, hd1⟩, fun q hq => hεP (mem_ball_zero_iff.2 ?_)⟩
  have h2 : ‖scale (n := 3) d q‖ ≤ ‖d • q‖ := norm_le_of_abs_le fun i => by
    show |d ^ weight i * q i| ≤ |d * q i|
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_pos hd]
    refine (pow_le_pow_of_le_one hd.le hd1.le (m := 1) ?_).trans_eq (pow_one d)
    exact Fin.cases (by simp) (fun i => by simp) i
  refine h2.trans_lt (lt_of_le_of_lt ?_ hdR)
  rw [norm_smul, Real.norm_of_nonneg hd.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) hd.le

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- The level after the birth in the coordinates of the chart. -/
theorem IsBirthFamily.ovalQ_eq (h : IsBirthFamily φ a f) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ φ.target) : f 1 (φ.symm q) = 0 ↔
      ovalQ (Kirby.firstCoord q + 1) = ‖Kirby.secondCoord q‖ ^ 2 := by
  rw [h.apply_symm 1 (right_mem_Icc.2 zero_le_one) q hq, mul_eq_zero, or_iff_right h.pos.ne',
    ovalQ, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, birthFlat]
  have h1 : (Kirby.firstCoord q + 1).re = q 0 + 1 := rfl
  have h2 : (Kirby.firstCoord q + 1).im = q 1 := add_zero _
  have h3 : (Kirby.secondCoord q).re = q 2 := rfl
  have h4 : (Kirby.secondCoord q).im = q 3 := rfl
  rw [h1, h2, h3, h4]
  constructor <;> intro e <;> linear_combination -e

/-- **A family which gives birth to a pair, with a tube about the oval, is a birth of the proof**,
up to isotopies before and after. -/
theorem IsBirthFamily.exists_isBirthOneTwo (h : IsBirthFamily φ a f)
    (hsc : ∀ d ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target, scale (n := 3) d q ∈ φ.target) {n : ℕ}
    (e : Option (Fin n) ≃ Fin m) (hU : IsTubeSystem {x | f 1 x = 0} U) (hq : ContDiff ℝ ∞ q)
    (hqφ : ∀ p, q p ∈ φ.target) (hUq : ∀ p, U (e none) p = φ.symm (q p))
    (hout : ∀ k p, U (e (some k)) p ∉ φ.source ∧
      ∀ s ∈ Icc (0 : ℝ) 1, f s (U (e (some k)) p) = 0)
    (hlt : ∀ p, q p 0 < 1) {κ : ℂ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) {c : ℝ} (hc : 0 < c)
    (hκd : HasFDerivAt κ (c • ContinuousLinearMap.id ℝ ℂ) 0) (hκs : ∀ w, ‖κ w‖ ^ 2 < 1 / 8)
    (hqκ : ∀ p, Kirby.secondCoord (q p) = κ p.2) :
    ∃ A₁ B₁ : Node M, Relation.EqvGen IsProofIsotopy ⟨f 0, n, fun k => U (e (some k))⟩ A₁ ∧
      A₁.IsBirthOneTwo B₁ ∧ Relation.EqvGen IsProofIsotopy B₁ ⟨f 1, m, U⟩ := by
  have hsome : ∀ i, i ≠ e none → ∃ k, e (some k) = i := fun i hi => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    exacts [absurd rfl hi, ⟨k, rfl⟩]
  have hout' : ∀ i, i ≠ e none → ∀ p, U i p ∉ φ.source ∧
      ∀ s ∈ Icc (0 : ℝ) 1, f s (U i p) = 0 := fun i hi p => by
    obtain ⟨k, rfl⟩ := hsome i hi
    exact hout k p
  have hlev : ∀ p, ovalQ (Kirby.firstCoord (q p) + 1) = ‖Kirby.secondCoord (q p)‖ ^ 2 := fun p =>
    (h.ovalQ_eq (hqφ p)).1 (hUq p ▸ hU.mem (e none) p)
  have hqn : ∀ p, ‖q p‖ < 4 := fun p => by
    obtain ⟨θ, -, -, -, hθ⟩ := exists_oval_angle hq (fun t w => φ.symm.injOn (hqφ _) (hqφ _) (by
      rw [← hUq, ← hUq, hU.periodic])) hlev hlt fun p => by
        rw [hqκ]
        exact hκs _
    rw [hθ p]
    exact (ovalSpace_spec (by
      show ‖Kirby.secondCoord (q p)‖ ^ 2 < 1 / 8
      rw [hqκ]
      exact hκs _)).2.1
  -- a small birth in the chart
  obtain ⟨d, hd, hdb⟩ := exists_scale_mem (φ.open_target.mem_nhds h.zero_mem) 128
  have hd4 : 0 < d ^ 4 := pow_pos hd.1 4
  have hd4' : d ^ 4 ≤ 1 := pow_le_one₀ hd.1.le hd.2.le
  set ψ := φ.transHomeomorph (scaleHomeomorph (n := 3) hd.1.ne')
  set F : ℝ → M → ℝ := fun t => f ((1 - d ^ 4) / 2 + d ^ 4 * t)
  have hF : IsBirthFamily ψ (a * d ^ 6) F := h.rescale hd.1 hd.2.le
  have hF0 : F 0 = f ((1 - d ^ 4) / 2) := congrArg f (by ring)
  have hF1 : F 1 = f ((1 + d ^ 4) / 2) := congrArg f (by ring)
  have hFI : ∀ t ∈ Icc (0 : ℝ) 1, (1 - d ^ 4) / 2 + d ^ 4 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [mul_nonneg hd4.le ht.1], by nlinarith [mul_le_mul_of_nonneg_left ht.2 hd4.le]⟩
  have hb : closedBall 0 46 ⊆ ψ.target := fun y hy =>
    hdb y (closedBall_subset_closedBall (by norm_num) hy)
  have hqψ : ∀ p, q p ∈ ψ.target := fun p => hsc d ⟨hd.1.le, hd.2.le⟩ _ (hqφ p)
  set T' : Fin m → ℝ × ℂ → M := update U (e none) fun p => ψ.symm (q p)
  have hT' : IsTubeSystem {x | F 1 x = 0} T' :=
    hF1 ▸ h.isTubeSystem_scale hsc hU hq hqφ hUq hout' hd.1 hd.2.le
  have hlast : Relation.EqvGen IsProofIsotopy ⟨F 1, m, T'⟩ ⟨f 1, m, U⟩ :=
    hF1 ▸ h.eqvGen_isProofIsotopy_after hsc hU hq hqφ hUq hout' hd.1 hd.2.le
  have hT'e : ∀ p, T' (e none) p = ψ.symm (q p) := fun p => by
    simp only [T', update_self]
  have hT'n : ∀ i, i ≠ e none → T' i = U i := fun i hi => update_of_ne hi _ _
  -- the function which differs from the first one in the chart only
  have hone : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 4, innerTime ψ (ψ.symm y) = 1 :=
    fun y hy => by
      rw [innerTime_symm (hb (closedBall_subset_closedBall (by norm_num)
        (ball_subset_closedBall hy)))]
      exact cutoff_eq_one (n := 3) (by nlinarith [mem_ball_zero_iff.1 hy, norm_nonneg y])
  have hinner : ∀ i p, (∀ s ∈ Icc (0 : ℝ) 1, F s (T' i p) = 0) ∨
      innerTime ψ (T' i p) = 1 ∧ F 1 (T' i p) = 0 := fun i p => by
    rcases eq_or_ne i (e none) with rfl | hi
    · exact .inr ⟨hT'e p ▸ hone _ (mem_ball_zero_iff.2 (hqn p)), hT'.mem _ p⟩
    · rw [hT'n i hi]
      exact .inl fun s hs => (hout' i hi p).2 _ (hFI s hs)
  have hmid := hF.eqvGen_isProofIsotopy_inner hb (hT'.mono (subset_univ _)) hinner
  set g : M → ℝ := fun x => F (innerTime ψ x) x
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := by
    have := (hF.contMDiff_inner hb (χ := fun _ => 0) contDiff_const
      fun _ => left_mem_Icc.2 zero_le_one).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    simpa [g, Function.comp_def] using this
  have hgreg : ∀ x, g x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx => by
    have := hF.mfderiv_inner_ne_zero hb (left_mem_Icc.2 zero_le_one) (x := x)
      (by simpa [g] using hx)
    rwa [show (fun y => F (0 + (1 - 0) * innerTime ψ y) y) = g from
      funext fun y => by simp [g]] at this
  have hT'g : IsTubeSystem {x | g x = 0} T' :=
    ⟨hT'.contMDiff, hT'.periodic, hT'.mfderiv_injective, hT'.injective, fun i p => by
      rcases hinner i p with h1 | ⟨h1, h2⟩
      · exact h1 _ (innerTime_mem_Icc _)
      · refine Eq.trans ?_ h2
        show F (innerTime ψ (T' i p)) (T' i p) = _
        rw [h1]⟩
  obtain ⟨q', hq', hq'w, hiso⟩ := exists_born_tube hg hgreg hT'g (i₀ := e none) hF.mem_atlas
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans hb))
    (fun y hy hyo => by
      show F (innerTime ψ (ψ.symm y)) (ψ.symm y) = 0
      rw [hone y hy]
      exact (hF.ovalQ_eq (hb (closedBall_subset_closedBall (by norm_num)
        (ball_subset_closedBall hy)))).2 hyo) hq hqψ hT'e hlev hlt hκ hκ0 hc hκd hκs hqκ
    fun i hi p => by
      rw [hT'n i hi]
      rintro ⟨y, hy, hyp⟩
      exact (hout' i hi p).1 (hyp ▸ ψ.map_target (hb (closedBall_subset_closedBall (by norm_num)
        (ball_subset_closedBall hy))))
  have hqt : ∀ p, q' p ∈ ψ.target := fun p => hb (closedBall_subset_closedBall (by norm_num)
    (mem_closedBall_zero_iff.2 (hq' p).1.le))
  have hTs : IsTubeSystem univ fun k => U (e (some k)) :=
    ⟨fun k => hU.contMDiff _, fun k => hU.periodic _, fun k => hU.mfderiv_injective _,
      fun k k' s t w w' he => by
        obtain ⟨h1, h2⟩ := hU.injective _ _ s t w w' he
        exact ⟨Option.some_injective _ (e.injective h1), h2⟩, fun _ _ => mem_univ _⟩
  refine ⟨⟨F 0, n, fun k => U (e (some k))⟩,
    ⟨g, m, update T' (e none) fun p => ψ.symm (q' p)⟩, ?_,
    ⟨(Equiv.optionEquivSumPUnit _).symm.trans e, ψ, a * d ^ 6, hF.pos, hF.mem_atlas, hdb,
      fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun k => ?_, fun k => ?_, fun s w hw => ?_⟩, ?_⟩
  · rw [hF0]
    exact h.eqvGen_isProofIsotopy_before (by linarith) (by linarith) hTs fun k p => (hout k p).2
  · have := hF.apply_symm 0 (left_mem_Icc.2 zero_le_one) (ψ x) (ψ.map_source hx)
    rw [ψ.left_inv hx] at this
    simpa using this
  · have := hF.apply_symm _ (innerTime_mem_Icc (φ := ψ) x) (ψ x) (ψ.map_source hx)
    rw [ψ.left_inv hx] at this
    refine this.trans ?_
    rw [innerTime, indicator_of_mem hx, birthHeight]
  · show F (innerTime ψ x) x = F 0 x
    rw [innerTime, indicator_of_notMem hx]
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨p, -, rfl⟩
    exact (hout k p).1 hx
  · have hk : e (some k) ≠ e none := fun h => by simpa using e.injective h
    show update T' (e none) _ (e (some k)) = U (e (some k))
    rw [update_of_ne hk, hT'n _ hk]
  · have h1 : (⟨g, m, update T' (e none) fun p => ψ.symm (q' p)⟩ : Node M).tube
        (((Equiv.optionEquivSumPUnit _).symm.trans e) (.inr ())) (s, w) = ψ.symm (q' (s, w)) := by
      show update T' (e none) _ (e none) (s, w) = _
      rw [update_self]
    rw [h1, ψ.right_inv (hqt _)]
    exact ⟨ψ.map_target (hqt _), (hq' _).1, (hq' _).2, hq'w s w hw⟩
  · refine .trans _ ⟨g, m, T'⟩ _ ?_ (.trans _ _ _ hmid hlast)
    have hR : (⟨g, m, T'⟩ : Node M).IsRegular := ⟨hg, hgreg, hT'g⟩
    refine .symm _ _ (.rel _ _ ⟨hR, ⟨hg, hgreg, ?_⟩, .inr (.inl
      (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _) (Equiv.refl _) hiso))⟩)
    obtain ⟨H, -, hH, -, h1⟩ := id hiso
    exact h1 ▸ hH 1

variable {A B : Node M} {N N' : Published5.Cerf.AttachingLink M}

/-- **A birth of a 1-handle and a 2-handle is one of the proof**, up to isotopies before and
after. -/
theorem exists_isBirthOneTwo (hA : Shows A N) (hB : Shows B N') (h : N.IsBirthOneTwo N') :
    ∃ A₁ B₁ : Node M, Relation.EqvGen IsProofIsotopy A A₁ ∧ A₁.IsBirthOneTwo B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B := by
  obtain ⟨e, c, r, R, η, δ, F, hc, hrR, hR, hη, hδ, hkeep, hf, hF0, hF1, hout, hmodel, hcrit,
    hnew⟩ := h
  have hr : 0 < r := by
    obtain ⟨x, hx, -⟩ := hnew 0 0 (by simp)
    exact (norm_nonneg x).trans_lt (mem_ball_zero_iff.1 hx)
  have hrR' : ball (0 : EuclideanSpace ℝ (Fin 4)) r ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
  obtain ⟨φ, v, hv, hF, hφs, hsc, hφc⟩ := exists_isBirthFamily hc hr (hrR'.trans hR) hη hf
    (fun σ hσ x hx => hmodel σ hσ x (ball_subset_closedBall hx)) fun σ hσ x h0 hx =>
      eq_symm_zero_of_isCriticalPoint hc hr hrR hR (isHandleCut N).not_isCriticalPoint
        (hf.comp (contMDiff_const.prodMk contMDiff_id)) (hout σ hσ) (hmodel σ hσ) (hcrit σ hσ) h0 hx
  set f : ℝ → M → ℝ := fun s => F ((1 - 2 * s) * η)
  have hf0 : f 0 = N.cut := by simpa [f] using hF0
  have hf1 : f 1 = N'.cut := by
    rw [← hF1]
    exact congrArg F (by ring)
  -- the new solid torus is to the left of the saddle
  set α := √(η / 3)
  have hα : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα2 : 3 * α ^ 2 = η := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hcore : Published5.Cerf.BirthCore N' (e none) c r (3 * α ^ 2) δ :=
    ⟨hc, (closedBall_subset_closedBall hrR.le).trans hR, fun x hx => by
      rw [← hF1, hα2, hmodel _ (left_mem_Icc.2 (by linarith)) x hx], hnew⟩
  -- thin solid tori
  set l := min (1 / 2) (v / (8 * δ))
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl2 : l ≤ 1 / 2 := min_le_left _ _
  have hw : ∀ w, ‖shrinkDisc l w‖ ≤ 1 := fun w =>
    (norm_shrinkDisc_le hl hl2 w).trans (by linarith)
  have hA₁ := hA.isProofIsotopy_shrinkDisc hl hl2
  have hB₁ := hB.isProofIsotopy_shrinkDisc hl hl2
  set U : Fin N'.numTubes → ℝ × ℂ → M := fun i p => N'.tube i (p.1, shrinkDisc l p.2)
  have hU : IsTubeSystem {x | f 1 x = 0} U := by
    rw [hf1]
    exact hB₁.2.1.isTubeSystem
  have hUk : ∀ k p, U (e (some k)) p = N.tube k (p.1, shrinkDisc l p.2) := fun k p =>
    (hkeep k _ _ (hw _)).1
  have hUn : ∀ p, U (e none) p ∈ φ.source ∧ φ (U (e none) p) 0 < 1 ∧
      Kirby.secondCoord (φ (U (e none) p)) = (δ / v) • shrinkDisc l p.2 := fun p => by
    obtain ⟨x, hx, hxU, h2, h3⟩ := hnew p.1 (shrinkDisc l p.2) (hw _)
    have h0 : x 0 < α := by
      have := (hcore.curve_bounds hα (hw p.2)).2 p.1
      rwa [Published5.Cerf.BirthCore.curve, hxU, c.right_inv (hR (hrR' hx))] at this
    obtain ⟨g0, g2, g3⟩ := hφc x hx
    rw [show U (e none) p = c.symm x from hxU]
    refine ⟨hφs ▸ mem_image_of_mem _ hx, ?_, Complex.ext ?_ ?_⟩
    · rw [g0]
      exact (div_lt_one hα).2 h0
    · show φ (c.symm x) 2 = _
      rw [g2, h2, Complex.smul_re, smul_eq_mul]
      ring
    · show φ (c.symm x) 3 = _
      rw [g3, h3, Complex.smul_im, smul_eq_mul]
      ring
  have hκs : ∀ w, ‖(δ / v) • shrinkDisc l w‖ ^ 2 < 1 / 8 := fun w => by
    have h1 : ‖(δ / v) • shrinkDisc l w‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc δ / v * ‖shrinkDisc l w‖ ≤ δ / v * (2 * (v / (8 * δ))) :=
            mul_le_mul_of_nonneg_left ((norm_shrinkDisc_le hl hl2 w).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)) (by positivity)
        _ = 1 / 4 := by field_simp; norm_num
    nlinarith [norm_nonneg ((δ / v) • shrinkDisc l w)]
  have hout' : ∀ k p, U (e (some k)) p ∉ φ.source ∧
      ∀ s ∈ Icc (0 : ℝ) 1, f s (U (e (some k)) p) = 0 := fun k p => by
    have h1 := (hkeep k p.1 _ (hw p.2)).2
    rw [hUk, hφs]
    exact ⟨fun hp => h1 (image_mono hrR' hp), fun s hs => (hout _ ⟨by nlinarith [hs.2],
      by nlinarith [hs.1]⟩ _ h1).trans (N.isTubeFamily.apply_eq_zero k _)⟩
  obtain ⟨A₁, B₁, h₁, h, h₂⟩ := hF.exists_isBirthOneTwo hsc e hU
    (contDiff_of_contMDiff_chart hF.mem_atlas (hU.contMDiff (e none)) fun p => (hUn p).1)
    (fun p => φ.map_source (hUn p).1) (fun p => (φ.left_inv (hUn p).1).symm) hout'
    (fun p => (hUn p).2.1) (κ := fun w => (δ / v) • shrinkDisc l w)
    ((contDiff_shrinkDisc hl.le (hl2.trans (by norm_num))).const_smul _) (by simp [shrinkDisc])
    (c := δ / v * l) (by positivity)
    (((hasFDerivAt_shrinkDisc_zero l).fun_const_smul (δ / v)).congr_fderiv (smul_smul _ _ _)) hκs
    fun p => (hUn p).2.2
  refine ⟨A₁, B₁, .trans _ _ _ (.rel _ _ hA₁) ?_, h, .trans _ _ _ h₂ ?_⟩
  · rw [hf0, show (fun k => U (e (some k))) = fun i p => N.tube i (p.1, shrinkDisc l p.2) from
      funext fun k => funext (hUk k)] at h₁
    exact h₁
  · rw [hf1]
    exact .symm _ _ (.rel _ _ hB₁)

/-- **Births of a 1-handle and a 2-handle are those of the proof**: two attaching links differ by
isotopies and such a birth if and only if the nodes of the proof which show them do. -/
theorem exists_isBirthOneTwo_iff (hA : Shows A N) (hB : Shows B N') :
    (∃ N₁ N₂, Relation.EqvGen IsIsotopy N N₁ ∧ N₁.IsBirthOneTwo N₂ ∧
      Relation.EqvGen IsIsotopy N₂ N') ↔
    ∃ A₁ B₁, Relation.EqvGen IsProofIsotopy A A₁ ∧ A₁.IsBirthOneTwo B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B :=
  exists_iff_of_shows exists_isBirthOneTwo exists_published_isBirthOneTwo hA hB

end Links5.Cerf
