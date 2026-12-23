import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.InteriorCoordinates
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A band about an interior ideal arc

An interior ideal arc has a band: a smooth open embedding of the plane into any given neighbourhood
of the open arc, with positive frames, whose middle line runs along the arc and whose two ends
shrink to the ends of the arc.

## Main result

* `Canon.IdealArc.exists_band`
-/

noncomputable section

open Set Filter Topology Module TopologicalSpace Function
open scoped Manifold ContDiff

namespace Canon

/-- The map of the plane onto the set `|t| < δ s` which squeezes the second coordinate by the
sigmoid. -/
def squeezeBand (δ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, δ z.1 * (2 * Real.sigmoid z.2 - 1))

/-- The inverse of `squeezeBand`. -/
def stretchBand (δ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, arcLogit ((z.2 / δ z.1 + 1) / 2))

section Squeeze

variable {δ : ℝ → ℝ}

/-- The squeeze keeps within the bound. -/
lemma abs_squeezeBand_lt (hδ : ∀ s, 0 < δ s) (z : ℝ × ℝ) :
    |(squeezeBand δ z).2| < δ (squeezeBand δ z).1 := by
  have h₀ := Real.sigmoid_pos z.2
  have h₁ := Real.sigmoid_lt_one z.2
  simp only [squeezeBand, abs_mul, abs_of_pos (hδ z.1)]
  exact mul_lt_of_lt_one_right (hδ z.1) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- The squeeze is undone by the stretch. -/
lemma stretchBand_squeezeBand (hδ : ∀ s, 0 < δ s) (z : ℝ × ℝ) :
    stretchBand δ (squeezeBand δ z) = z := by
  refine Prod.ext rfl ?_
  simp only [stretchBand, squeezeBand, mul_div_cancel_left₀ _ (hδ z.1).ne']
  rw [show (2 * Real.sigmoid z.2 - 1 + 1) / 2 = Real.sigmoid z.2 by ring]
  exact arcLogit_sigmoid _

/-- Within the bound the argument of the stretch lies in the open interval. -/
lemma stretchBand_mem_Ioo {z : ℝ × ℝ} (hz : |z.2| < δ z.1) :
    (z.2 / δ z.1 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < δ z.1 := (abs_nonneg _).trans_lt hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hz
  have h₃ : -1 < z.2 / δ z.1 := by rw [lt_div_iff₀ hd]; linarith
  have h₄ : z.2 / δ z.1 < 1 := by rw [div_lt_iff₀ hd]; linarith
  constructor <;> linarith

/-- Within the bound the stretch is undone by the squeeze. -/
lemma squeezeBand_stretchBand {z : ℝ × ℝ} (hz : |z.2| < δ z.1) :
    squeezeBand δ (stretchBand δ z) = z := by
  have hd : 0 < δ z.1 := (abs_nonneg _).trans_lt hz
  refine Prod.ext rfl ?_
  simp only [stretchBand, squeezeBand, sigmoid_arcLogit (stretchBand_mem_Ioo hz)]
  field_simp
  ring

/-- The squeeze is smooth. -/
lemma contDiff_squeezeBand (hδ : ContDiff ℝ ∞ δ) : ContDiff ℝ ∞ (squeezeBand δ) :=
  contDiff_fst.prodMk ((hδ.comp contDiff_fst).mul
    ((contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp contDiff_snd)).sub
      contDiff_const))

/-- The stretch is smooth within the bound. -/
lemma contDiffAt_stretchBand (hδ : ContDiff ℝ ∞ δ) {z : ℝ × ℝ} (hz : |z.2| < δ z.1) :
    ContDiffAt ℝ ∞ (stretchBand δ) z :=
  contDiffAt_fst.prodMk (ContDiffAt.comp (g := arcLogit)
    (f := fun w : ℝ × ℝ => (w.2 / δ w.1 + 1) / 2) z (contDiffAt_arcLogit (stretchBand_mem_Ioo hz))
    (((contDiffAt_snd.div (hδ.contDiffAt.comp z contDiffAt_fst)
      ((abs_nonneg _).trans_lt hz).ne').add contDiffAt_const).div_const 2))

/-- The squeeze is an open map. -/
lemma isOpenMap_squeezeBand (hδ : ContDiff ℝ ∞ δ) (hδ0 : ∀ s, 0 < δ s) :
    IsOpenMap (squeezeBand δ) := fun A hA => by
  have hΩ : IsOpen {z : ℝ × ℝ | |z.2| < δ z.1} :=
    isOpen_lt continuous_snd.abs (hδ.continuous.comp continuous_fst)
  have h : squeezeBand δ '' A = {z | |z.2| < δ z.1} ∩ stretchBand δ ⁻¹' A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨abs_squeezeBand_lt hδ0 z, by rw [mem_preimage, stretchBand_squeezeBand hδ0]; exact hz⟩
    · rintro ⟨hw, hwA⟩
      exact ⟨_, hwA, squeezeBand_stretchBand hw⟩
  rw [h]
  exact ContinuousOn.isOpen_inter_preimage
    (fun z hz => (contDiffAt_stretchBand hδ hz).continuousAt.continuousWithinAt) hΩ hA

end Squeeze

namespace MarkedSurface

variable {S : MarkedSurface}

/-- At each point positivity of a frame is the sign of its determinant times a fixed number. -/
lemma exists_isPositiveFrame_iff (x : S.carrier) : ∃ k : ℝ, k ≠ 0 ∧
    ∀ v w : EuclideanSpace ℝ (Fin 2),
      IsPositiveFrame x v w ↔ 0 < k * (v 0 * w 1 - w 0 * v 1) := by
  obtain ⟨f, hf, hfo⟩ : ∃ (f : EuclideanSpace ℝ (Fin 2)
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      rayOfNeZero ℝ f hf = S.orientation.orient x := by
    induction S.orientation.orient x using Module.Ray.ind with
    | h f hf => exact ⟨f, hf, rfl⟩
  refine ⟨f planeFrameBasis, (f.map_basis_ne_zero_iff _).2 hf, fun v w => ?_⟩
  rw [IsPositiveFrame, ← hfo, isPositiveFrame_rayOfNeZero, apply_planeFrame]

/-- A linear map carrying two vectors that span to a positive frame is injective. -/
lemma injective_of_isPositiveFrame {x : S.carrier} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} {u v : E}
    (hspan : ∀ z : E, ∃ a b : ℝ, z = a • u + b • v) (h : IsPositiveFrame x (A u) (A v)) :
    Injective A := by
  obtain ⟨k, -, hiff⟩ := exists_isPositiveFrame_iff x
  have hpos := (hiff _ _).1 h
  have hd : A u 0 * A v 1 - A v 0 * A u 1 ≠ 0 := fun h0 => by simp [h0] at hpos
  refine (injective_iff_map_eq_zero A).2 fun z hz => ?_
  obtain ⟨a, b, rfl⟩ := hspan z
  rw [map_add, map_smul, map_smul] at hz
  have h₀ := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hz
  have h₁ := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hz
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h₀ h₁
  have ha : a = 0 := mul_left_cancel₀ hd (by linear_combination A v 1 * h₀ - A v 0 * h₁)
  have hb : b = 0 := mul_left_cancel₀ hd (by linear_combination A u 0 * h₁ - A u 1 * h₀)
  simp [ha, hb]

end MarkedSurface

namespace IdealArc

variable {S : MarkedSurface} (a : IdealArc S)

/-- The arc read on the whole line. -/
lemma continuous_sigmoid_comp : Continuous fun s => a (Real.sigmoid s) :=
  (a.continuousOn.comp_continuous continuous_sigmoid fun s =>
    ⟨(Real.sigmoid_pos s).le, (Real.sigmoid_lt_one s).le⟩)

/-- An interior ideal arc has a band inside any neighbourhood of it, shrinking to the two ends. -/
theorem exists_band (ha : a.IsInterior) {W₀ : Set S.carrier} (hW₀ : IsOpen W₀)
    (haW : a.inner ⊆ W₀) :
    ∃ b : ℝ × ℝ → S.carrier, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b ∧ IsOpenEmbedding b ∧
      (∀ z, MarkedSurface.IsPositiveFrame (b z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (0, 1))) ∧
      (∀ s, b (s, 0) = a (Real.sigmoid s)) ∧ range b ⊆ W₀ ∩ S.interior ∧
      (∀ z, b z ∉ S.marked) ∧
      Tendsto b (atBot ×ˢ (⊤ : Filter ℝ)) (𝓝 (a 0)) ∧
      Tendsto b (atTop ×ˢ (⊤ : Filter ℝ)) (𝓝 (a 1)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  let : MetricSpace S.carrier := TopologicalSpace.metrizableSpaceMetric S.carrier
  obtain ⟨W, Φ, hW, haW', hWi, hWm, hΦ, hval, hpos⟩ := a.exists_coordinates_interior ha
  set γ : ℝ → S.carrier := fun s => a (Real.sigmoid s) with hγ
  have hsig : ∀ s, Real.sigmoid s ∈ Ioo (0 : ℝ) 1 := fun s =>
    ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩
  have hγΦ : ∀ s, Φ (γ s) = (s, 0) := fun s => by
    rw [hγ, hval _ (hsig s), arcLogit_sigmoid]
  have hγW : ∀ s, γ s ∈ W ∩ W₀ := fun s =>
    ⟨haW' (mem_image_of_mem _ (hsig s)), haW (mem_image_of_mem _ (hsig s))⟩
  have hΦd : ∀ x ∈ W, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ x := fun x hx =>
    (hΦ.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hbij : ∀ s, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (γ s)) := by
    intro s
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (γ s)
    set v := a.velocity (Real.sigmoid s)
    have hv : L v = (deriv arcLogit (Real.sigmoid s), 0) :=
      a.mfderiv_velocity (hsig s) (hΦd _ (hγW s).1)
        (Eventually.mono (isOpen_Ioo.eventually_mem (hsig s)) fun u hu => hval u hu)
    obtain ⟨k, hk, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (γ s)
    have hv0 : v ≠ 0 := a.immersion _ (hsig s)
    have hn : 0 < v 0 * v 0 + v 1 * v 1 := by
      have h := real_inner_self_pos.2 hv0
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa [← pow_two] using h
    obtain ⟨w, hw⟩ : ∃ w, MarkedSurface.IsPositiveFrame (γ s) v w := by
      refine ⟨(-k * v 1) • EuclideanSpace.single 0 1 + (k * v 0) • EuclideanSpace.single 1 1,
        (hiff _ _).2 ?_⟩
      simp
      nlinarith [mul_pos hn (mul_self_pos.2 hk)]
    have hLw : 0 < (L w).2 := hpos _ (hsig s) w hw
    have hd := deriv_arcLogit_pos (hsig s)
    have hsurj : Surjective L := fun p => by
      refine ⟨((p.1 - p.2 / (L w).2 * (L w).1) / deriv arcLogit (Real.sigmoid s)) • v +
        (p.2 / (L w).2) • w, ?_⟩
      rw [map_add, map_smul, map_smul, hv]
      ext <;> simp <;> field_simp; ring
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).2 hsurj, hsurj⟩
  choose U O g hU hUm hUW hO hg hUO hgΦ hΦg using fun s =>
    MarkedSurface.exists_localInverse_interior (hW.inter hW₀) (hΦ.mono inter_subset_left) (hγW s)
      (hWi (hγW s).1) (hbij s)
  obtain ⟨V, hV, hVW, hVγ, hVinj, hVd, hVU⟩ := exists_isOpen_injOn_near_line
    a.continuous_sigmoid_comp (hW.inter hW₀) (hΦ.continuousOn.mono inter_subset_left) hγΦ hU
    hUm hUW (fun s x hx y hy h => by rw [← hgΦ s x hx, ← hgΦ s y hy, h])
    (ε := fun s => 1 / (1 + s ^ 2))
    (continuous_const.div (continuous_const.add (continuous_pow 2)) fun s => by positivity)
    fun s => by positivity
  have : Nonempty S.carrier := ⟨γ 0⟩
  set G := invFunOn Φ V with hG
  have hloc : ∀ x ∈ V, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ Φ x ∈ N ∧ N ⊆ Φ '' V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G N := by
    intro x hx
    obtain ⟨s, hxs⟩ := hVU x hx
    have heq : EqOn G (g s) (O s ∩ g s ⁻¹' V) := fun p hp => by
      have h := invFunOn_pos (f := Φ) (s := V) ⟨g s p, hp.2, (hΦg s p hp.1).2⟩
      exact hVinj h.1 hp.2 (h.2.trans (hΦg s p hp.1).2.symm)
    refine ⟨O s ∩ g s ⁻¹' V, (hg s).continuousOn.isOpen_inter_preimage (hO s) hV,
      ⟨hUO s hxs, by rw [mem_preimage, hgΦ s x hxs]; exact hx⟩,
      fun p hp => ⟨g s p, hp.2, (hΦg s p hp.1).2⟩, ((hg s).mono inter_subset_left).congr heq⟩
  have hΩ : IsOpen (Φ '' V) := isOpen_iff_mem_nhds.2 fun p ⟨x, hx, hxp⟩ => by
    obtain ⟨N, hN, hxN, hNV, -⟩ := hloc x hx
    exact Filter.mem_of_superset (hN.mem_nhds (hxp ▸ hxN)) hNV
  obtain ⟨δ, hδ, hδP⟩ := exists_contDiff_pos_of_local
    (P := fun s e => ∀ t, |t| ≤ e → (s, t) ∈ Φ '' V)
    (fun s e e' _ hle h t ht => h t (ht.trans hle)) fun s => by
      obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ (s, 0) ⟨γ s, hVγ s, hγΦ s⟩
      refine ⟨r / 2, half_pos hr, ?_⟩
      filter_upwards [Metric.ball_mem_nhds s hr] with x hx t ht
      refine hrΩ ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx, by rw [Real.dist_eq, sub_zero]; linarith⟩
  have hδ0 : ∀ s, 0 < δ s := fun s => (hδP s).1
  have hsq : ∀ z, squeezeBand δ z ∈ Φ '' V := fun z =>
    (hδP _).2 _ (abs_squeezeBand_lt hδ0 z).le
  set b : ℝ × ℝ → S.carrier := fun z => G (squeezeBand δ z) with hb
  have hbV : ∀ z, b z ∈ V ∧ Φ (b z) = squeezeBand δ z := fun z => invFunOn_pos (hsq z)
  have hbs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b := fun z => by
    obtain ⟨x, hx, hxz⟩ := hsq z
    obtain ⟨N, hN, hxN, -, hGN⟩ := hloc x hx
    exact (hGN.contMDiffAt (hN.mem_nhds (hxz ▸ hxN))).comp z
      (contDiff_squeezeBand hδ).contMDiff.contMDiffAt
  have hinv : ∀ z, stretchBand δ (Φ (b z)) = z := fun z => by
    rw [(hbV z).2, stretchBand_squeezeBand hδ0]
  have hbinj : Injective b := fun z w h => by rw [← hinv z, h, hinv w]
  have hbo : IsOpenMap b := fun A hA => by
    have h : b '' A = V ∩ Φ ⁻¹' (squeezeBand δ '' A) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(hbV z).1, z, hz, (hbV z).2.symm⟩
      · rintro ⟨hx, z, hz, hzx⟩
        exact ⟨z, hz, hVinj (hbV z).1 hx ((hbV z).2.trans hzx)⟩
    rw [h]
    exact (hΦ.continuousOn.mono fun x hx => (hVW hx).1).isOpen_inter_preimage hV
      (isOpenMap_squeezeBand hδ hδ0 A hA)
  have hbase : ∀ s, b (s, 0) = γ s := fun s => by
    refine hVinj (hbV _).1 (hVγ s) ?_
    rw [(hbV _).2, hγΦ]
    simp [squeezeBand, Real.sigmoid_zero]
  -- the differential
  have hm : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z := fun z =>
    (hbs z).mdifferentiableAt (by simp)
  have hsd : ∀ z, DifferentiableAt ℝ (squeezeBand δ) z := fun z =>
    (contDiff_squeezeBand hδ).differentiable (by simp) z
  have hchain : ∀ z v, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z v) = fderiv ℝ (squeezeBand δ) z v := by
    intro z v
    have h1 := (hΦd _ (hVW (hbV z).1).1).hasMFDerivAt.comp z (hm z).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Φ ∘ b) z (fderiv ℝ (squeezeBand δ) z) := by
      rw [show Φ ∘ b = squeezeBand δ from funext fun z => (hbV z).2]
      exact (hsd z).hasFDerivAt.hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  have hdinj : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z) := fun z v w h => by
    have h2 := congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b z)) h
    rw [hchain, hchain] at h2
    have h3 : fderiv ℝ (stretchBand δ ∘ squeezeBand δ) z =
        (fderiv ℝ (stretchBand δ) (squeezeBand δ z)).comp (fderiv ℝ (squeezeBand δ) z) :=
      fderiv_comp z ((contDiffAt_stretchBand hδ (abs_squeezeBand_lt hδ0 z)).differentiableAt
        (by simp)) (hsd z)
    rw [show stretchBand δ ∘ squeezeBand δ = id from funext (stretchBand_squeezeBand hδ0),
      fderiv_id] at h3
    have h4 := DFunLike.congr_fun h3 v
    have h5 := DFunLike.congr_fun h3 w
    exact h4.trans ((congrArg (fderiv ℝ (stretchBand δ) (squeezeBand δ z)) h2).trans h5.symm)
  have hpos0 : MarkedSurface.IsPositiveFrame (b (0, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (0, 0) (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (0, 0) (0, 1)) := by
    set M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (0, 0)
    set c := deriv Real.sigmoid 0
    have hc : 0 < c := by
      show 0 < deriv Real.sigmoid 0
      rw [Real.deriv_sigmoid]
      norm_num [Real.sigmoid_zero]
    set v := a.velocity (Real.sigmoid 0)
    have hMv : M (1, 0) = c • v := by
      set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun (Real.sigmoid 0)
      have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) 0
          (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
        (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
      have h1 := HasMFDerivAt.comp (g := b) (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ)
        (hm (0, 0)).hasMFDerivAt hl
      have hσ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) Real.sigmoid 0
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) :=
        (differentiable_sigmoid 0).hasDerivAt.hasFDerivAt.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (b ∘ fun s : ℝ => (s, (0 : ℝ))) 0
          (A.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)) := by
        rw [show (b ∘ fun s : ℝ => (s, (0 : ℝ))) = a.toFun ∘ Real.sigmoid from funext hbase]
        exact ((a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hsig 0))).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp 0 hσ
      have h3 : M (1, 0) = A ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) 1) :=
        DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
      rw [h3, show (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) 1 = c • (1 : ℝ) by simp,
        map_smul]
      rfl
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b (0, 0))
    have hLw : 0 < (L (M (0, 1))).2 := by
      have h : L (M (0, 1)) = fderiv ℝ (squeezeBand δ) (0, 0) (0, 1) := hchain _ _
      have hs2 := HasDerivAt.comp_hasFDerivAt (f := Prod.snd) ((0, 0) : ℝ × ℝ)
        (differentiable_sigmoid 0).hasDerivAt (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hd1 := (hδ.differentiable (by simp) 0).hasFDerivAt.comp (g := δ)
        ((0, 0) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hd : HasFDerivAt (fun z : ℝ × ℝ => δ z.1 * (2 * Real.sigmoid z.2 - 1)) _ (0, 0) :=
        hd1.mul ((hs2.const_mul 2).sub_const 1)
      rw [h, show squeezeBand δ = fun z => (z.1, δ z.1 * (2 * Real.sigmoid z.2 - 1)) from rfl,
        (hasFDerivAt_fst.prodMk hd).fderiv]
      simp [Real.sigmoid_zero]
      nlinarith [mul_pos (hδ0 0) hc]
    have hLv : (L v).2 = 0 := by
      have h := a.mfderiv_velocity (hsig 0) (hΦd _ (hγW 0).1)
        (Eventually.mono (isOpen_Ioo.eventually_mem (hsig 0)) fun u hu => hval u hu)
      have e : b (0, 0) = a (Real.sigmoid 0) := hbase 0
      show (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b (0, 0)) v : ℝ × ℝ).2 = 0
      rw [e]
      exact congrArg Prod.snd h
    obtain ⟨k, hk, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (b (0, 0))
    change MarkedSurface.IsPositiveFrame (b (0, 0)) (M (1, 0)) (M (0, 1))
    rw [hMv, hiff]
    set w := M (0, 1)
    have hv0 : v ≠ 0 := a.immersion _ (hsig 0)
    suffices h : 0 < k * (v 0 * w 1 - w 0 * v 1) by
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos hc h]
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hneg | hzero
    · have hp : MarkedSurface.IsPositiveFrame (a (Real.sigmoid 0)) v (-w) := by
        have hp' : MarkedSurface.IsPositiveFrame (b (0, 0)) v (-w) :=
          (hiff _ _).2 (by simp; linarith)
        rwa [hbase 0] at hp'
      have h := hpos _ (hsig 0) (-w) hp
      have e : b (0, 0) = a (Real.sigmoid 0) := hbase 0
      have h' : 0 < (L (-w)).2 := by
        show 0 < (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b (0, 0)) (-w) : ℝ × ℝ).2
        rw [e]
        exact h
      rw [map_neg, Prod.snd_neg] at h'
      linarith
    · -- a vanishing determinant makes `w` a multiple of the velocity
      have hd0 : v 0 * w 1 - w 0 * v 1 = 0 := (mul_eq_zero.1 hzero).resolve_left hk
      have hn : 0 < v 0 * v 0 + v 1 * v 1 := by
        have h := real_inner_self_pos.2 hv0
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        simpa [← pow_two] using h
      have hwv : (v 0 * v 0 + v 1 * v 1) • w = (v 0 * w 0 + v 1 * w 1) • v := by
        ext j
        fin_cases j <;> simp
        · linear_combination -(v 1) * hd0
        · linear_combination (v 0) * hd0
      have h := congrArg (fun u => (L u).2) hwv
      simp only [map_smul, Prod.smul_snd, smul_eq_mul, hLv, mul_zero] at h
      exact hLw.ne' ((mul_eq_zero.1 h).resolve_left hn.ne')
  have hfr := MarkedSurface.isPositiveFrame_of_isPreconnected isOpen_univ isPreconnected_univ
    hbs.contMDiffOn (fun z _ => hdinj z) (mem_univ ((0, 0) : ℝ × ℝ)) hpos0
  -- the two ends
  have hd : ∀ z, dist (b z) (γ z.1) < 1 / (1 + z.1 ^ 2) := fun z => by
    have h := hVd _ (hbV z).1
    rwa [(hbV z).2] at h
  have hend : ∀ {l : Filter ℝ} {x : S.carrier}, Tendsto γ l (𝓝 x) →
      Tendsto (fun s : ℝ => 1 / (1 + s ^ 2)) l (𝓝 0) → Tendsto b (l ×ˢ ⊤) (𝓝 x) := by
    intro l x hx hl
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun z => (dist_triangle _ (γ z.1) _).trans (add_le_add (hd z).le le_rfl)) ?_)
    simpa using (hl.comp tendsto_fst).add ((tendsto_iff_dist_tendsto_zero.1 hx).comp tendsto_fst)
  refine ⟨b, hbs, .of_continuous_injective_isOpenMap hbs.continuous hbinj hbo,
    fun z => hfr z (mem_univ z), hbase, range_subset_iff.2 fun z => ?_,
    fun z => disjoint_left.1 hWm (hVW (hbV z).1).1, hend ?_ ?_, hend ?_ ?_⟩
  · exact ⟨(hVW (hbV z).1).2, hWi (hVW (hbV z).1).1⟩
  · exact (a.continuousOn 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atBot, .of_forall fun s => Ioo_subset_Icc_self (hsig s)⟩)
  · refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 ?_)
    simpa [Function.comp_def] using (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
      tendsto_neg_atBot_atTop
  · exact (a.continuousOn 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atTop, .of_forall fun s => Ioo_subset_Icc_self (hsig s)⟩)
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      (tendsto_pow_atTop (by norm_num)))

end IdealArc

end Canon

end
