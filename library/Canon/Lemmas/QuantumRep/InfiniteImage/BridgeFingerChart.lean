/-
The chart of the unwrapped region round the hole `0`: the model chart of the bridge arm and the
tube chart glued.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTube
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriplePicture
import Canon.Lemmas.Skein.ChartOfDet

/-!
# The chart of the unwrapped region

The two strands of the bridge which run round the hole `0` lie in a tube with a periodic chart
(`Surface.StandardModel.exists_bridgeTubeChart`), which in the box of the bridge arm is the model
chart of the bridge arm.  Cutting the tube at one height and unwrapping it, the model chart on
the box part and the tube chart on the rest glue to one chart of a region of the neighbourhood
of the handlebody which contains the box part of all three strands and the whole way round the
hole of two of them.

## Main statement

* `Surface.StandardModel.exists_unwrappedChart`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.StripTube

variable {g : ℕ} {ε : ℝ}

/-- The coordinates `(p 0, p 1)` of a point of `ℝ³`, as a continuous map. -/
theorem continuous_fst_snd_coord :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1) : ℝ × ℝ) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)

/-- **The chart of the unwrapped region.**  Let `χ` be a chart on the tube
`Surface.StandardModel.bridgeTube g` about the strands round the hole `0`, of period `8 s` in the
height `p 0` and injective up to the period (`s = 1 / (20 g)`), which is the model chart of the
bridge arm for `|p 0| ≤ 2 s` and meets the image of the box `|q 0| ≤ 2 s`, `|q 1| ≤ 4 s` of the
model chart only there.  Let `R` be an open region of the plane of the coordinates
`(p 0, p 1)`, at most one period high, with `p 1 < 4 s`, which lies in the tube from the height
`a < 2 s` on.  Then the model chart below the height `a` and `χ` from there on form one map
`χP`, which is a chart of the neighbourhood of the handlebody on the open set `Z` of the points
over `R` of depth `-s < p 2 < 5 s` which it maps into the neighbourhood, with a smooth inverse
`ψP` on the open image; the points of depth `0 ≤ p 2 ≤ 4 s` belong to `Z`. -/
theorem exists_unwrappedChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : s = 1 / (20 * (g : ℝ))) (hχs : ContDiffOn ℝ ∞ χ (bridgeTube g))
    (hbox : ∀ p ∈ bridgeTube g, |p 0| ≤ 1 / (10 * g) → χ p = bridgeModelChart g p)
    (hdef : ∀ p ∈ bridgeTube g, 0 ≤ p 2 → p 2 ≤ 1 / (5 * g) → defect g (χ p) ≤ 0)
    (hder : ∀ p ∈ bridgeTube g, ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ χ p)
    (hinjT : ∀ p ∈ bridgeTube g, ∀ q ∈ bridgeTube g, χ p = χ q →
      ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))))
    (hglue : ∀ p ∈ bridgeTube g, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 1 / (10 * g) →
      |q 1| ≤ 1 / (5 * g) → χ p = bridgeModelChart g q →
      ∃ k : ℤ, p = q + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))))
    {R : Set (ℝ × ℝ)} (hR : IsOpen R) {y₀ y₂ a : ℝ} (ha : a < 2 * s) (hy₀ : -(2 * s) ≤ y₀)
    (hy₂ : y₂ ≤ y₀ + 8 * s)
    (hRsub : ∀ p ∈ R, y₀ < p.1 ∧ p.1 < y₂ ∧ -(10 * s / 3) < p.2 ∧ p.2 < 4 * s ∧
      (a ≤ p.1 → p.2 < 2 * s / 3)) :
    ∃ χP ψP : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOpen {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε} ∧
      ContDiffOn ℝ ∞ χP
        {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε} ∧
      IsOpen (χP '' {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε}) ∧
      ContDiffOn ℝ ∞ ψP
        (χP '' {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε}) ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R → -s < p 2 → p 2 < 5 * s →
        χP p ∈ handleNbhd hg ε → ψP (χP p) = p) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R →
        (p 0 < a → χP p = bridgeModelChart g p) ∧ (p 1 < 2 * s / 3 → χP p = χ p) ∧
        (0 ≤ p 2 → p 2 ≤ 4 * s → χP p ∈ handleNbhd hg ε) := by
  classical
  have hgr : (0 : ℝ) < g := by
    have : 0 < g := by omega
    exact_mod_cast this
  have hs0 : 0 < s := by rw [hs]; positivity
  have e2 : (1 : ℝ) / (10 * g) = 2 * s := by rw [hs]; field_simp; norm_num
  have e4 : (1 : ℝ) / (5 * g) = 4 * s := by rw [hs]; field_simp; norm_num
  have e8 : (2 : ℝ) / (5 * g) = 8 * s := by rw [hs]; field_simp; norm_num
  have e6 : (1 : ℝ) / (6 * g) = 10 * s / 3 := by rw [hs]; field_simp; norm_num
  have e30 : (1 : ℝ) / (30 * g) = 2 * s / 3 := by rw [hs]; field_simp; norm_num
  rw [e2] at hbox hglue
  rw [e4] at hdef hglue
  rw [e8] at hinjT hglue
  have hs16 : 16 * s ≤ 1 := by
    have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    rw [hs, mul_one_div, div_le_one (by positivity)]
    linarith
  have hT : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ bridgeTube g ↔
      -(10 * s / 3) < p 1 ∧ p 1 < 2 * s / 3 := fun p => by
    show (-(1 / (6 * (g : ℝ))) < p 1 ∧ p 1 < 1 / (30 * (g : ℝ))) ↔ _
    rw [e6, e30]
  set Z₀ : Set (EuclideanSpace ℝ (Fin 3)) := {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s}
    with hZ₀
  set TB := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hTB
  have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hZ₀o : IsOpen Z₀ :=
    (hR.preimage continuous_fst_snd_coord).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))
  have hTo : IsOpen (bridgeTube g) :=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)
  have hZT : ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R → p 1 < 2 * s / 3 →
      p ∈ bridgeTube g := fun p hp h1 => (hT p).2 ⟨(hRsub _ hp).2.2.1, h1⟩
  -- the box
  have hcylTB : cyl (Icc (-(2 * s)) (2 * s)) (16 * s) ⊆ TB := by
    rw [cyl_Icc_eq_cylinder _ (by positivity)]
    exact cylinder_subset_twistBall_of_le_one hg hε e2.ge (by positivity) hs16
  have hZTB : ∀ p ∈ Z₀, p 0 < a → p ∈ TB := by
    intro p hp h0
    obtain ⟨h1, -, h3, h4, -⟩ := hRsub _ hp.1
    refine hcylTB ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hn : ‖cx p‖ ≤ |p 1| + |p 2| := Complex.norm_le_abs_re_add_abs_im (cx p)
    have e1 : |p 1| ≤ 5 * s := abs_le.2 ⟨by linarith, by linarith⟩
    have e2 : |p 2| ≤ 5 * s := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    linarith
  have hcover : ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R →
      p 0 < a ∨ p 1 < 2 * s / 3 := fun p hp => by
    rcases lt_or_ge (p 0) a with h | h
    · exact Or.inl h
    · exact Or.inr ((hRsub _ hp).2.2.2.2 h)
  -- the glued map
  set χP : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    if p 0 < a then bridgeModelChart g p else χ p with hχP
  have h1 : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 < a → χP p = bridgeModelChart g p :=
    fun p h0 => by simp only [hχP, if_pos h0]
  have h2 : ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R → p 1 < 2 * s / 3 → χP p = χ p :=
    fun p hp h1' => by
      by_cases h0 : p 0 < a
      · simp only [hχP, if_pos h0]
        refine (hbox p (hZT p hp h1') ?_).symm
        have := (hRsub _ hp).1
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · simp only [hχP, if_neg h0]
  have hev1 : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 < a → χP =ᶠ[𝓝 p] bridgeModelChart g :=
    fun p h0 => by
      filter_upwards [(isOpen_lt hc0 continuous_const).mem_nhds h0] with q hq0
      exact h1 q hq0
  have hev2 : ∀ p ∈ Z₀, p 1 < 2 * s / 3 → χP =ᶠ[𝓝 p] χ := fun p hp h1' => by
    filter_upwards [hZ₀o.mem_nhds hp, (isOpen_lt hc1 continuous_const).mem_nhds h1'] with q hq hq1
    exact h2 q hq.1 hq1
  have hbs := contDiffOn_bridgeModelChart hg hε hε'
  have hTBo : IsOpen TB := isOpen_twistBall _ _
  have hχPs₀ : ContDiffOn ℝ ∞ χP Z₀ := by
    intro p hp
    rcases hcover p hp.1 with h | h
    · exact ((hbs.contDiffAt (hTBo.mem_nhds (hZTB p hp h))).congr_of_eventuallyEq
        (hev1 p h)).contDiffWithinAt
    · exact ((hχs.contDiffAt (hTo.mem_nhds (hZT p hp.1 h))).congr_of_eventuallyEq
        (hev2 p hp h)).contDiffWithinAt
  have hinv₀ : ∀ p ∈ Z₀, ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ χP p := by
    intro p hp
    rcases hcover p hp.1 with h | h
    · rw [(hev1 p h).fderiv_eq]
      have h1 := det_fderiv_bridgeModelChart_pos hg hε hε' (hZTB p hp h)
      have h2 : (fun j => fderiv ℝ (bridgeModelChart g) p (EuclideanSpace.single j (1 : ℝ))) =
          ((fderiv ℝ (bridgeModelChart g) p :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
        funext j
        simp
      rw [h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h1
      exact ⟨(fderiv ℝ (bridgeModelChart g) p).toContinuousLinearEquivOfDetNeZero h1.ne',
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
    · rw [(hev2 p hp h).fderiv_eq]
      exact hder p (hZT p hp.1 h)
  -- injectivity
  have hbinj := injOn_bridgeModelChart hg hε hε'
  have hk0 : ∀ (p q : EuclideanSpace ℝ (Fin 3)) (k : ℤ), (p 0, p 1) ∈ R → (q 0, q 1) ∈ R →
      q = p + EuclideanSpace.single 0 ((k : ℝ) * (8 * s)) → q = p := by
    intro p q k hp hq hk
    have e0 : q 0 = p 0 + k * (8 * s) := by rw [hk]; simp
    obtain ⟨hp0, hp2, -⟩ := hRsub _ hp
    obtain ⟨hq0, hq2, -⟩ := hRsub _ hq
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith
      have : |k| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hk, hk0]
    simp
  have hmixed : ∀ p ∈ Z₀, p 0 < a → ∀ q ∈ Z₀, q 1 < 2 * s / 3 →
      bridgeModelChart g p = χ q → p = q := by
    intro p hp hp0 q hq hq1 hpq
    obtain ⟨h1, -, h3, h4, -⟩ := hRsub _ hp.1
    obtain ⟨k, hk⟩ := hglue q (hZT q hq.1 hq1) p (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) hpq.symm
    exact (hk0 p q k hp.1 hq.1 hk).symm
  have hinj₀ : InjOn χP Z₀ := by
    intro p hp q hq hpq
    rcases hcover p hp.1 with hp0 | hp1 <;> rcases hcover q hq.1 with hq0 | hq1
    · rw [h1 p hp0, h1 q hq0] at hpq
      exact hbinj (hZTB p hp hp0) (hZTB q hq hq0) hpq
    · rw [h1 p hp0, h2 q hq.1 hq1] at hpq
      exact hmixed p hp hp0 q hq hq1 hpq
    · rw [h2 p hp.1 hp1, h1 q hq0] at hpq
      exact (hmixed q hq hq0 p hp hp1 hpq.symm).symm
    · rw [h2 p hp.1 hp1, h2 q hq.1 hq1] at hpq
      obtain ⟨k, hk⟩ := hinjT p (hZT p hp.1 hp1) q (hZT q hq.1 hq1) hpq
      exact (hk0 p q k hp.1 hq.1 hk).symm
  -- the part which is mapped into the neighbourhood
  set ZE : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | (p 0, p 1) ∈ R ∧ -s < p 2 ∧ p 2 < 5 * s ∧ χP p ∈ handleNbhd hg ε} with hZE
  have hZEeq : ZE = Z₀ ∩ χP ⁻¹' (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext p
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
  have hZEsub : ZE ⊆ Z₀ := fun p h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hZEo : IsOpen ZE := by
    rw [hZEeq]
    exact hχPs₀.continuousOn.isOpen_inter_preimage hZ₀o (handleNbhd hg ε).isOpen
  have hχPs : ContDiffOn ℝ ∞ χP ZE := hχPs₀.mono hZEsub
  have hinv : ∀ p ∈ ZE, ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ χP p :=
    fun p hp => hinv₀ p (hZEsub hp)
  obtain ⟨ψP, hψP, hleft⟩ := exists_contDiffOn_leftInverse hZEo hχPs hinv (hinj₀.mono hZEsub)
  refine ⟨χP, ψP, hZEo, hχPs, isOpen_image_of_contDiffOn hZEo hχPs hinv, hψP,
    fun p hpR hp2 hp2' hpU => hleft p ⟨hpR, hp2, hp2', hpU⟩,
    fun p hpR => ⟨h1 p, h2 p hpR, fun hp2 hp2' => ?_⟩⟩
  have hp0 : p ∈ Z₀ := ⟨hpR, by linarith, by linarith⟩
  rcases hcover p hpR with h | h
  · rw [h1 p h]
    exact mapsTo_bridgeModelChart hg hε hε' (hZTB p hp0 h)
  · rw [h2 p hpR h]
    exact defect_nonpos_subset_handleSet hg hε (hdef p (hZT p hpR h) hp2 hp2')

end Surface.StandardModel
