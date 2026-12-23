/-
Annuli with charts by a periodic strip, and maps between them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedClass
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Charts of annuli by a strip

A chart of an annulus is a map of the square with the two upright sides glued: its bottom and top
go onto the two rims, and it and a right inverse have boundedly many pieces.  A map of the rims
that extends continuously over the annulus turns both rims the same way.  So its two monotone
lifts, each shifted to start in `[0, 1)`, extend over the square by coning from two corners, and
this gives a bijection of the annuli with boundedly many pieces.

## Main definitions

* `LowDimensionalTopology.Tower.ringBox`, `LowDimensionalTopology.Tower.IsRingChart`.

## Main results

* `LowDimensionalTopology.Tower.exists_stripMap`: the extension over the square.
* `LowDimensionalTopology.Tower.IsRingChart.exists_map`: **the map of two charted annuli**.
-/

open Set Real Topology Filter

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The unit square of the complex plane. -/
def ringBox : Set ℂ :=
  Icc 0 1 ×ℂ Icc 0 1

/-- The map `Ψ` of the square with the upright sides glued parametrises the annulus `A`, bottom
onto `R₀` and top onto `R₁`, with `K` pieces, as has its right inverse `Ψi`. -/
structure IsRingChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : ℕ)
    (A R₀ R₁ : Set V) (Ψ : ℂ → V) (Ψi : V → ℂ) : Prop where
  continuousOn : ContinuousOn Ψ ringBox
  mapsTo : MapsTo Ψ ringBox A
  mapsTo_inv : MapsTo Ψi A ringBox
  right_inv : ∀ x ∈ A, Ψ (Ψi x) = x
  closing : ∀ u ∈ Icc (0 : ℝ) 1, Ψ ⟨0, u⟩ = Ψ ⟨1, u⟩
  injOn : InjOn Ψ (Ico 0 1 ×ℂ Icc 0 1)
  image_bottom : Ψ '' (Icc 0 1 ×ℂ {0}) = R₀
  image_top : Ψ '' (Icc 0 1 ×ℂ {1}) = R₁
  pieces : HasPiecesOn K Ψ ringBox
  pieces_inv : HasPiecesOn K Ψi A

/-- The square is compact. -/
theorem isCompact_ringBox : IsCompact ringBox :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- The points of the square. -/
theorem mem_ringBox {z : ℂ} : z ∈ ringBox ↔ z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The point of given height is continuous in the turn. -/
theorem continuous_mk_left (u : ℝ) : Continuous fun x : ℝ => (⟨x, u⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- The point of given turn is continuous in the height. -/
theorem continuous_mk_right (x : ℝ) : Continuous fun u : ℝ => (⟨x, u⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

namespace IsRingChart

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K K' N : ℕ} {A R₀ R₁ : Set V} {A' R₀' R₁' : Set W} {Ψ : ℂ → V}
  {Ψi : V → ℂ}

/-- More pieces may be allowed. -/
theorem mono (h : IsRingChart K A R₀ R₁ Ψ Ψi) {L : ℕ} (hKL : K ≤ L) :
    IsRingChart L A R₀ R₁ Ψ Ψi :=
  { h with pieces := h.pieces.mono hKL, pieces_inv := h.pieces_inv.mono hKL }

/-- Points of one height with congruent turns have one image. -/
theorem apply_eq_of_congr (h : IsRingChart K A R₀ R₁ Ψ Ψi) {z w : ℂ} (hz : z ∈ ringBox)
    (hw : w ∈ ringBox) (him : z.im = w.im) {k : ℤ} (hk : z.re = w.re + k) : Ψ z = Ψ w := by
  obtain ⟨⟨a₁, a₂⟩, hu⟩ := mem_ringBox.1 hz
  obtain ⟨⟨b₁, b₂⟩, -⟩ := mem_ringBox.1 hw
  have hk1 : (-1 : ℤ) ≤ k := by
    have h' : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast h'
  have hk2 : k ≤ 1 := by
    have h' : (k : ℝ) ≤ (1 : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  interval_cases k <;> simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero] at hk
  · have e : z = ⟨0, z.im⟩ ∧ w = ⟨1, z.im⟩ :=
      ⟨Complex.ext (show z.re = 0 by linarith) rfl,
        Complex.ext (show w.re = 1 by linarith) him.symm⟩
    rw [e.1, e.2]
    exact h.closing _ hu
  · rw [Complex.ext hk him]
  · have e : z = ⟨1, z.im⟩ ∧ w = ⟨0, z.im⟩ :=
      ⟨Complex.ext (show z.re = 1 by linarith) rfl,
        Complex.ext (show w.re = 0 by linarith) him.symm⟩
    rw [e.1, e.2]
    exact (h.closing _ hu).symm

/-- The height and the turn modulo one are decided by the image. -/
theorem congr_of_apply_eq (h : IsRingChart K A R₀ R₁ Ψ Ψi) {z w : ℂ} (hz : z ∈ ringBox)
    (hw : w ∈ ringBox) (e : Ψ z = Ψ w) : z.im = w.im ∧ ∃ k : ℤ, z.re = w.re + k := by
  have key : ∀ p ∈ ringBox, ∃ p' ∈ Ico (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1,
      Ψ p' = Ψ p ∧ p'.im = p.im ∧ ∃ k : ℤ, p.re = p'.re + k := fun p hp => by
    obtain ⟨⟨a₁, a₂⟩, hu⟩ := mem_ringBox.1 hp
    rcases a₂.lt_or_eq with a | a
    · exact ⟨p, ⟨⟨a₁, a⟩, hu⟩, rfl, rfl, 0, by simp⟩
    · refine ⟨⟨0, p.im⟩, ⟨⟨le_rfl, one_pos⟩, hu⟩, ?_, rfl, 1, by simp [a]⟩
      rw [h.closing _ hu]
      exact congrArg Ψ (Complex.ext a.symm rfl)
  obtain ⟨z', hz', ez, zim, k, zk⟩ := key z hz
  obtain ⟨w', hw', ew, wim, l, wl⟩ := key w hw
  obtain rfl := h.injOn hz' hw' (ez.trans (e.trans ew.symm))
  refine ⟨zim.symm.trans wim, k - l, ?_⟩
  push_cast
  linarith

/-- A function of height and turn descends to the annulus. -/
theorem continuousOn_of_congr {Z : Type*} [TopologicalSpace Z]
    (h : IsRingChart K A R₀ R₁ Ψ Ψi) {f : ℂ → Z} (hf : ContinuousOn f ringBox)
    (hcongr : ∀ z ∈ ringBox, ∀ w ∈ ringBox, z.im = w.im → (∃ k : ℤ, z.re = w.re + k) →
      f z = f w) : ContinuousOn (f ∘ Ψi) A := by
  have himg : Ψ '' ringBox = A :=
    subset_antisymm (image_subset_iff.2 h.mapsTo) fun x hx =>
      ⟨Ψi x, h.mapsTo_inv hx, h.right_inv x hx⟩
  rw [← himg]
  refine continuousOn_image_of_comp isCompact_ringBox h.continuousOn (hf.congr fun z hz => ?_)
  obtain ⟨him, hk⟩ := h.congr_of_apply_eq (h.mapsTo_inv (h.mapsTo hz)) hz
    (h.right_inv _ (h.mapsTo hz))
  exact hcongr _ (h.mapsTo_inv (h.mapsTo hz)) z hz him hk

/-- The turn of a point is a continuous map to the circle. -/
theorem continuousOn_turn (h : IsRingChart K A R₀ R₁ Ψ Ψi) :
    ContinuousOn (fun x => Circle.exp (2 * π * (Ψi x).re)) A := by
  refine h.continuousOn_of_congr (f := fun z : ℂ => Circle.exp (2 * π * z.re))
    (by fun_prop) fun z _ w _ _ hk => ?_
  exact exp_turn_eq.2 hk

/-- The points of a rim have its height. -/
theorem im_inv_eq (h : IsRingChart K A R₀ R₁ Ψ Ψi) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {x : V}
    (hx : x ∈ Ψ '' (Icc 0 1 ×ℂ {v})) : (Ψi x).im = v := by
  obtain ⟨z, ⟨hz, hzv⟩, rfl⟩ := hx
  have hzb : z ∈ ringBox := mem_ringBox.2 ⟨hz, (mem_singleton_iff.1 hzv).symm ▸ hv⟩
  exact ((h.congr_of_apply_eq (h.mapsTo_inv (h.mapsTo hzb)) hzb
    (h.right_inv _ (h.mapsTo hzb))).1).trans hzv

/-- The chart carried by a map with pieces that has a left inverse with pieces. -/
theorem map (h : IsRingChart K A R₀ R₁ Ψ Ψi) {B : Set W} {f : V → W} {fi : W → V} {L : ℕ}
    (hfc : ContinuousOn f A) (hfb : BijOn f A B) (hfi : LeftInvOn fi f A)
    (hfp : HasPiecesOn L f A) (hfip : HasPiecesOn L fi B) :
    IsRingChart (L * K) B (f '' R₀) (f '' R₁) (f ∘ Ψ) (Ψi ∘ fi) := by
  have hmem : MapsTo fi B A := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hfb.surjOn hy
    rwa [hfi hx]
  have hsub : Ico (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 ⊆ ringBox := fun z hz =>
    ⟨Ico_subset_Icc_self hz.1, hz.2⟩
  refine ⟨hfc.comp h.continuousOn h.mapsTo, hfb.mapsTo.comp h.mapsTo, h.mapsTo_inv.comp hmem,
    fun y hy => ?_, fun u hu => congrArg f (h.closing u hu), fun z hz w hw e => ?_, ?_, ?_,
    hfp.comp h.pieces h.mapsTo, (h.pieces_inv.comp hfip hmem).mono (Nat.mul_comm _ _).le⟩
  · obtain ⟨x, hx, rfl⟩ := hfb.surjOn hy
    simp only [Function.comp_apply, hfi hx, h.right_inv x hx]
  · exact h.injOn hz hw (hfb.injOn (h.mapsTo (hsub hz)) (h.mapsTo (hsub hw)) e)
  · rw [image_comp, h.image_bottom]
  · rw [image_comp, h.image_top]

/-- The chart read backwards. -/
theorem reflect (h : IsRingChart K A R₀ R₁ Ψ Ψi) :
    IsRingChart K A R₀ R₁ (fun z => Ψ ⟨1 - z.re, z.im⟩) fun x => ⟨1 - (Ψi x).re, (Ψi x).im⟩ := by
  let r : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ 1 - Complex.conjCLE.toLinearEquiv.toLinearMap.toAffineMap
  have hr : ∀ z : ℂ, (⟨1 - z.re, z.im⟩ : ℂ) = r z := fun z => by
    apply Complex.ext <;> simp [r]
  have hm : ∀ {s : Set ℝ}, MapsTo (fun z : ℂ => (⟨1 - z.re, z.im⟩ : ℂ)) (Icc 0 1 ×ℂ s)
      (Icc 0 1 ×ℂ s) := fun {s} z hz => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
    exact ⟨⟨by simpa using h₂, by simpa using h₁⟩, h₃⟩
  have himage : ∀ s : Set ℝ, (fun z => Ψ ⟨1 - z.re, z.im⟩) '' (Icc 0 1 ×ℂ s) =
      Ψ '' (Icc 0 1 ×ℂ s) := fun s => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hm hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hm hz, congrArg Ψ (Complex.ext (by simp) rfl)⟩
  have hcont : Continuous fun z : ℂ => (⟨1 - z.re, z.im⟩ : ℂ) := by
    rw [funext hr]
    exact r.continuous_of_finiteDimensional
  refine ⟨h.continuousOn.comp hcont.continuousOn hm, h.mapsTo.comp hm,
    fun x hx => hm (h.mapsTo_inv hx), fun x hx => ?_, fun u hu => ?_, fun z hz w hw e => ?_,
    (himage _).trans h.image_bottom, (himage _).trans h.image_top, ?_, ?_⟩
  · simpa using h.right_inv x hx
  · simpa using (h.closing u hu).symm
  · have hz' : z ∈ ringBox := ⟨Ico_subset_Icc_self hz.1, hz.2⟩
    have hw' : w ∈ ringBox := ⟨Ico_subset_Icc_self hw.1, hw.2⟩
    obtain ⟨him, k, hk⟩ := h.congr_of_apply_eq (hm hz') (hm hw') e
    simp only at him hk
    obtain ⟨⟨a₁, a₂⟩, -⟩ := hz
    obtain ⟨⟨b₁, b₂⟩, -⟩ := hw
    obtain rfl : k = 0 := by
      have h₁ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith
      have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have h₁' : k < 1 := by exact_mod_cast h₁
      have h₂' : -1 < k := by exact_mod_cast h₂
      omega
    push_cast at hk
    exact Complex.ext (by linarith) him
  · rw [funext fun z => congrArg Ψ (hr z)]
    exact (h.pieces.comp (hasPiecesOn_affine r ringBox) fun z hz => hr z ▸ hm hz).mono (by simp)
  · rw [funext fun x => hr (Ψi x)]
    exact ((hasPiecesOn_affine r univ).comp h.pieces_inv fun _ _ => mem_univ _).mono (by simp)

end IsRingChart

/-- **The extension over the square**: two monotone lifts that start in `[0, 1)` and gain one
extend to the square, monotone on every level, by coning from two corners. -/
theorem exists_stripMap {K : ℕ} {G₀ G₁ : ℝ → ℝ} (hp₀ : HasPiecesOn K G₀ (Icc 0 1))
    (hp₁ : HasPiecesOn K G₁ (Icc 0 1)) (hc₀ : ContinuousOn G₀ (Icc 0 1))
    (hc₁ : ContinuousOn G₁ (Icc 0 1)) (hm₀ : StrictMonoOn G₀ (Icc 0 1))
    (hm₁ : StrictMonoOn G₁ (Icc 0 1)) (h₀ : G₀ 1 = G₀ 0 + 1) (h₁ : G₁ 1 = G₁ 0 + 1)
    (s₀ : G₀ 0 ∈ Ico (0 : ℝ) 1) (s₁ : G₁ 0 ∈ Ico (0 : ℝ) 1) :
    ∃ F : ℂ → ℝ, Continuous F ∧ HasPiecesOn (K + K) F ringBox ∧
      (∀ x ∈ Icc (0 : ℝ) 1, F ⟨x, 0⟩ = G₀ x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, F ⟨x, 1⟩ = G₁ x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x : ℝ => F ⟨x, u⟩) (Icc 0 1) ∧
        F ⟨1, u⟩ = F ⟨0, u⟩ + 1 ∧ F ⟨0, u⟩ ∈ Ico (0 : ℝ) 1 := by
  set C₀ := IccExtend (zero_le_one' ℝ) fun x => G₀ x.1
  set C₁ := IccExtend (zero_le_one' ℝ) fun x => G₁ x.1
  have hC : ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) →
      Continuous (IccExtend (zero_le_one' ℝ) fun x => G x.1) ∧
        ∃ M, ∀ y, |IccExtend (zero_le_one' ℝ) (fun x => G x.1) y| ≤ M := fun G hG => by
    refine ⟨(continuousOn_iff_continuous_domRestrict.1 hG).Icc_extend', ?_⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hG).isBounded.exists_norm_le
    exact ⟨M, fun y => by
      simpa [IccExtend] using hM _ (mem_image_of_mem G (projIcc 0 1 zero_le_one y).2)⟩
  have he₀ : ∀ y ∈ Icc (0 : ℝ) 1, C₀ y = G₀ y := fun y hy => IccExtend_of_mem _ _ hy
  have he₁ : ∀ y ∈ Icc (0 : ℝ) 1, C₁ y = G₁ y := fun y hy => IccExtend_of_mem _ _ hy
  -- a bounded function of a ratio times its denominator is continuous
  have hmul : ∀ (D E : ℂ → ℝ) (C : ℝ → ℝ), Continuous D → Continuous E → Continuous C →
      (∃ M, ∀ y, |C y| ≤ M) → Continuous fun z => D z * C (E z / D z) := by
    intro D E C hD hE hCc ⟨M, hM⟩
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : D z = 0
    · have h0 : Tendsto (fun w => D w * C (E w / D w)) (𝓝 z) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun w => |D w| * M) (fun w => ?_) ?_
        · rw [norm_mul, norm_eq_abs, norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
        · simpa [hz] using ((hD.abs).tendsto z).mul_const M
      simpa [ContinuousAt, hz] using h0
    · exact hD.continuousAt.mul (hCc.continuousAt.comp (hE.continuousAt.div hD.continuousAt hz))
  let low : ℂ → ℝ := fun z => (1 - z.im) * C₀ ((z.re - z.im) / (1 - z.im)) + z.im * G₁ 1
  let up : ℂ → ℝ := fun z => (1 - z.im) * G₀ 0 + z.im * C₁ (z.re / z.im)
  let F : ℂ → ℝ := fun z => if z.im ≤ z.re then low z else up z
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hdiag : ∀ z : ℂ, z.im = z.re → low z = up z := fun z hz => by
    have e₀ : (1 - z.im) * C₀ ((z.re - z.im) / (1 - z.im)) = (1 - z.im) * G₀ 0 := by
      simp [hz, he₀ 0 h01]
    have e₁ : z.im * C₁ (z.re / z.im) = z.im * G₁ 1 := by
      rcases eq_or_ne z.im 0 with h | h
      · simp [h]
      · rw [← hz, div_self h, he₁ 1 h11]
    simp only [low, up, e₀, e₁]
  have hlowc : Continuous low :=
    (hmul _ _ _ (by fun_prop) (by fun_prop) (hC G₀ hc₀).1 (hC G₀ hc₀).2).add (by fun_prop)
  have hupc : Continuous up :=
    Continuous.add (by fun_prop) (hmul _ _ _ (by fun_prop) (by fun_prop) (hC G₁ hc₁).1
      (hC G₁ hc₁).2)
  have hbot : ∀ x ∈ Icc (0 : ℝ) 1, F ⟨x, 0⟩ = G₀ x := fun x hx => by
    simp [F, low, hx.1, he₀ x hx]
  have htop : ∀ x ∈ Icc (0 : ℝ) 1, F ⟨x, 1⟩ = G₁ x := fun x hx => by
    rcases hx.2.eq_or_lt with rfl | hlt
    · simp [F, low]
    · simp [F, up, not_le.2 hlt, he₁ x hx]
  refine ⟨F, Continuous.if_le hlowc hupc Complex.continuous_im Complex.continuous_re hdiag, ?_,
    hbot, htop, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · -- the pieces
    have hline : ∀ {G : ℝ → ℝ}, HasPiecesOn K G (Icc 0 1) → ∃ a b : Fin K → ℝ,
        ∀ x ∈ Icc (0 : ℝ) 1, ∃ i, G x = a i * x + b i := fun {G} ⟨A, hA⟩ => by
      refine ⟨fun i => (A i).linear 1, fun i => A i 0, fun x hx => (hA x hx).imp fun i hi => ?_⟩
      have h := congrFun (A i).decomp x
      simp only [Pi.add_apply] at h
      rw [hi, h, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    obtain ⟨a₀, b₀, hA₀⟩ := hline hp₀
    obtain ⟨a₁, b₁, hA₁⟩ := hline hp₁
    let P : ℂ →ᵃ[ℝ] ℝ := Complex.reLm.toAffineMap
    let Q : ℂ →ᵃ[ℝ] ℝ := Complex.imLm.toAffineMap
    let cst : ℝ → ℂ →ᵃ[ℝ] ℝ := fun r => AffineMap.const ℝ ℂ r
    let L₀ : Fin K → ℂ →ᵃ[ℝ] ℝ := fun i => a₀ i • (P - Q) + b₀ i • (cst 1 - Q) + G₁ 1 • Q
    let L₁ : Fin K → ℂ →ᵃ[ℝ] ℝ := fun i => G₀ 0 • (cst 1 - Q) + a₁ i • P + b₁ i • Q
    have hsplit : ringBox = (ringBox ∩ {z | z.im ≤ z.re}) ∪ (ringBox ∩ {z | z.re < z.im}) := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => (le_or_gt z.im z.re).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
    rw [hsplit]
    refine HasPiecesOn.union ⟨L₀, fun z ⟨hz, hle⟩ => ?_⟩ ⟨L₁, fun z ⟨hz, hlt⟩ => ?_⟩
    · obtain ⟨hre, him⟩ := mem_ringBox.1 hz
      have hF : F z = low z := if_pos hle
      rcases him.2.eq_or_lt with h | h
      · obtain ⟨i, -⟩ := hA₀ 0 h01
        have hx : z.re = 1 := le_antisymm hre.2 (h ▸ hle)
        exact ⟨i, by simp [hF, low, L₀, P, Q, cst, h, hx]⟩
      · have hy : (z.re - z.im) / (1 - z.im) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.2 hle) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hre.2])⟩
        obtain ⟨i, hi⟩ := hA₀ _ hy
        refine ⟨i, ?_⟩
        rw [hF]
        simp only [low, he₀ _ hy, hi]
        simp [L₀, P, Q, cst]
        have : (1 : ℝ) - z.im ≠ 0 := by linarith
        field_simp
    · obtain ⟨hre, him⟩ := mem_ringBox.1 hz
      have hpos : 0 < z.im := hre.1.trans_lt hlt
      have hy : z.re / z.im ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hre.1 hpos.le, (div_le_one hpos).2 hlt.le⟩
      obtain ⟨i, hi⟩ := hA₁ _ hy
      refine ⟨i, ?_⟩
      rw [show F z = up z from if_neg (not_le.2 hlt)]
      simp only [up, he₁ _ hy, hi]
      simp [L₁, P, Q, cst]
      field_simp
      ring
  · rcases hu.1.eq_or_lt with rfl | h0
    · exact hm₀.congr fun x hx => (hbot x hx).symm
    rcases hu.2.eq_or_lt with rfl | h1
    · exact hm₁.congr fun x hx => (htop x hx).symm
    rw [← Icc_union_Icc_eq_Icc hu.1 hu.2]
    refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc hu.1) (isLeast_Icc hu.2)
    · refine StrictMonoOn.congr (f₁ := fun x : ℝ => up ⟨x, u⟩) (fun x hx y hy hxy => ?_)
        fun x hx => ?_
      · have hx' : x / u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 h0.le, (div_le_one h0).2 hx.2⟩
        have hy' : y / u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 h0.le, (div_le_one h0).2 hy.2⟩
        simp only [up, he₁ _ hx', he₁ _ hy']
        gcongr
        exact hm₁ hx' hy' (div_lt_div_of_pos_right hxy h0)
      · rcases hx.2.lt_or_eq with h | h
        · simp [F, not_le.2 h]
        · simp [F, h, hdiag]
    · refine StrictMonoOn.congr (f₁ := fun x : ℝ => low ⟨x, u⟩) (fun x hx y hy hxy => ?_)
        fun x hx => ?_
      · have hd : 0 < 1 - u := sub_pos.2 h1
        have hx' : (x - u) / (1 - u) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
        have hy' : (y - u) / (1 - u) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.2 hy.1) hd.le, (div_le_one hd).2 (by linarith [hy.2])⟩
        simp only [low, he₀ _ hx', he₀ _ hy']
        gcongr
        exact hm₀ hx' hy' (div_lt_div_of_pos_right (by linarith) hd)
      · simp [F, hx.1]
  · rcases hu.1.eq_or_lt with rfl | h0
    · rw [hbot 1 h11, hbot 0 h01, h₀]
    rcases hu.2.eq_or_lt with rfl | h1
    · rw [htop 1 h11, htop 0 h01, h₁]
    simp only [F, low, up, if_pos h1.le, if_neg (not_le.2 h0), div_self (sub_pos.2 h1).ne',
      zero_div, he₀ 1 h11, he₁ 0 h01, h₀, h₁]
    ring
  · rcases hu.1.eq_or_lt with rfl | h0
    · rw [hbot 0 h01]; exact s₀
    simp only [F, up, if_neg (not_le.2 h0), zero_div, he₁ 0 h01]
    constructor
    · nlinarith [s₀.1, s₁.1, hu.1, hu.2]
    · nlinarith [mul_le_mul_of_nonneg_left s₀.2.le (sub_nonneg.2 hu.2),
        mul_lt_mul_of_pos_left s₁.2 h0]

/-- A continuous lift of an injective loop is strictly monotone and gains or loses one turn. -/
theorem strictMono_or_anti_of_loop {l : ℝ → ℝ} (hl : ContinuousOn l (Icc 0 1))
    (hinj : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, ∀ k : ℤ, l x = l y + k → x = y) {d : ℤ}
    (hd : l 1 = l 0 + d) :
    (d = 1 ∧ StrictMonoOn l (Icc 0 1)) ∨ (d = -1 ∧ StrictAntiOn l (Icc 0 1)) := by
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hI : InjOn l (Ico 0 1) := fun x hx y hy e => hinj x hx y hy 0 (by simp [e])
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, add_zero] at hd
    have hh : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hne : l 0 ≠ l (1 / 2) := fun e => by simpa using hI h01 hh e
    -- a value between is taken twice
    set v := (l 0 + l (1 / 2)) / 2
    have hv : v ∈ uIcc (l 0) (l (1 / 2)) := by
      rw [mem_uIcc]
      rcases le_total (l 0) (l (1 / 2)) with h | h
      · exact .inl ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
      · exact .inr ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    obtain ⟨x, hx, hxv⟩ := intermediate_value_uIcc (hl.mono (by
      rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))) hv
    obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hl.mono (by
      rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
      (show v ∈ uIcc (l (1 / 2)) (l 1) by rw [hd, uIcc_comm]; exact hv)
    rw [uIcc_of_le (by norm_num)] at hx hy
    have hxne : x ≠ 1 / 2 := fun e => hne (by rw [e] at hxv; simp only [v] at hxv; linarith)
    have hy1 : y < 1 := hy.2.lt_of_ne fun e =>
      hne (by rw [e, hd] at hyv; simp only [v] at hyv; linarith)
    have := hI ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy1⟩ (hxv.trans hyv.symm)
    exact hxne (le_antisymm hx.2 (this ▸ hy.1))
  have hIcc : InjOn l (Icc 0 1) := fun x hx y hy e => by
    by_contra hne
    rcases hx.2.lt_or_eq with hx1 | rfl <;> rcases hy.2.lt_or_eq with hy1 | rfl
    · exact hne (hI ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ e)
    · obtain rfl := hinj x ⟨hx.1, hx1⟩ 0 h01 d (by rw [e, hd])
      refine hd0 ?_
      have : (d : ℝ) = 0 := by linarith
      exact_mod_cast this
    · obtain rfl := hinj y ⟨hy.1, hy1⟩ 0 h01 d (by rw [← e, hd])
      refine hd0 ?_
      have : (d : ℝ) = 0 := by linarith
      exact_mod_cast this
    · exact hne rfl
  have hmid : ∀ v ∈ Ioo (l 0) (l 1) ∪ Ioo (l 1) (l 0), ∀ k : ℤ, v ≠ l 0 + k := by
    intro v hv k hk
    obtain ⟨x, hx, hxv⟩ : v ∈ l '' uIcc 0 1 := intermediate_value_uIcc
      (by rwa [uIcc_of_le zero_le_one]) (mem_uIcc.2 (hv.imp (fun h => ⟨h.1.le, h.2.le⟩)
        fun h => ⟨h.1.le, h.2.le⟩))
    rw [uIcc_of_le zero_le_one] at hx
    have hx1 : x ≠ 1 := fun e => by
      rw [e] at hxv; rcases hv with h | h <;> linarith [h.1, h.2]
    obtain rfl := hinj x ⟨hx.1, hx.2.lt_of_ne hx1⟩ 0 h01 k (hxv.trans hk)
    rcases hv with h | h <;> linarith [h.1, h.2]
  rcases hl.strictMonoOn_of_injOn_Icc' zero_le_one hIcc with hm | hm
  · refine .inl ⟨?_, hm⟩
    have hpos := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
    rw [hd] at hpos
    have hd1 : 1 ≤ d := by
      have : (0 : ℝ) < d := by linarith
      exact_mod_cast this
    by_contra h
    have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    exact hmid (l 0 + 1) (.inl ⟨by linarith, by rw [hd]; linarith⟩) 1 (by simp)
  · refine .inr ⟨?_, hm⟩
    have hpos := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
    rw [hd] at hpos
    have hd1 : d ≤ -1 := by
      have : (d : ℝ) < 0 := by linarith
      have : d < 0 := by exact_mod_cast this
      omega
    by_contra h
    have : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
    exact hmid (l 0 - 1) (.inr ⟨by rw [hd]; linarith, by linarith⟩) (-1) (by simp; ring)

namespace IsRingChart

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K K' N : ℕ} {A R₀ R₁ : Set V} {A' : Set W} {Ψ : ℂ → V}
  {Ψi : V → ℂ} {Ψ' : ℂ → W} {Ψi' : W → ℂ} {g : V → W}

/-- A point of a rim is the chart at some turn of the height of the rim. -/
theorem exists_of_mem_rim (h : IsRingChart K A R₀ R₁ Ψ Ψi) {v : ℝ} (hv : v = 0 ∨ v = 1) {x : V}
    (hx : x ∈ if v = 0 then R₀ else R₁) :
    x ∈ A ∧ (Ψi x).im = v ∧ (⟨(Ψi x).re, v⟩ : ℂ) = Ψi x := by
  have hmem : x ∈ Ψ '' (Icc 0 1 ×ℂ {v}) := by
    rcases hv with rfl | rfl
    · rw [h.image_bottom]; simpa using hx
    · rw [h.image_top]; simpa using hx
  have hv' : v ∈ Icc (0 : ℝ) 1 := by rcases hv with rfl | rfl <;> simp
  have him := h.im_inv_eq hv' hmem
  obtain ⟨z, ⟨hz, hzv⟩, rfl⟩ := hmem
  exact ⟨h.mapsTo (mem_ringBox.2 ⟨hz, (mem_singleton_iff.1 hzv).symm ▸ hv'⟩), him,
    Complex.ext rfl him.symm⟩

/-- The bounded extension when the rims turn forwards. -/
theorem exists_map_of_forward (h : IsRingChart K A R₀ R₁ Ψ Ψi)
    (h' : IsRingChart K' A' (g '' R₀) (g '' R₁) Ψ' Ψi') (hg : HasPiecesOn N g (R₀ ∪ R₁))
    {l : ℝ → ℝ → ℝ}
    (hl : ∀ v : ℝ, v = 0 ∨ v = 1 → ContinuousOn (l v) (Icc 0 1) ∧
      StrictMonoOn (l v) (Icc 0 1) ∧ l v 1 = l v 0 + 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, l v x = (Ψi' (g (Ψ ⟨x, v⟩))).re + k) :
    ∃ φ, HasPiecesOn (K' * (3 * (4 * (K' * (N * K)) + 4 * (K' * (N * K)))) * K) φ A ∧
      ContinuousOn φ A ∧ BijOn φ A A' ∧ EqOn φ g (R₀ ∪ R₁) := by
  -- the lifts shifted to start in the first turn
  set G : ℝ → ℝ → ℝ := fun v x => l v x - ⌊l v 0⌋
  have hrim : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ x ∈ Icc (0 : ℝ) 1,
      Ψ ⟨x, v⟩ ∈ R₀ ∪ R₁ ∧ g (Ψ ⟨x, v⟩) ∈ (if v = 0 then g '' R₀ else g '' R₁) := by
    intro v hv x hx
    rcases hv with rfl | rfl
    · have hm : Ψ ⟨x, 0⟩ ∈ R₀ := h.image_bottom ▸ mem_image_of_mem Ψ ⟨hx, rfl⟩
      exact ⟨.inl hm, by simpa using mem_image_of_mem g hm⟩
    · have hm : Ψ ⟨x, 1⟩ ∈ R₁ := h.image_top ▸ mem_image_of_mem Ψ ⟨hx, rfl⟩
      exact ⟨.inr hm, by simpa using mem_image_of_mem g hm⟩
  have hGc : ∀ v : ℝ, v = 0 ∨ v = 1 → ContinuousOn (G v) (Icc 0 1) ∧
      StrictMonoOn (G v) (Icc 0 1) ∧ G v 1 = G v 0 + 1 ∧ G v 0 ∈ Ico (0 : ℝ) 1 := fun v hv => by
    obtain ⟨hc, hm, hend, -⟩ := hl v hv
    exact ⟨hc.sub continuousOn_const, fun x hx y hy hxy => sub_lt_sub_right (hm hx hy hxy) _,
      by simp only [G, hend]; ring, Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hGk : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ k : ℤ, G v x = (Ψi' (g (Ψ ⟨x, v⟩))).re + k := fun v hv x hx => by
    obtain ⟨k, hk⟩ := (hl v hv).2.2.2 x hx
    exact ⟨k - ⌊l v 0⌋, by simp only [G, hk]; push_cast; ring⟩
  have hGp : ∀ v : ℝ, v = 0 ∨ v = 1 → HasPiecesOn (4 * (K' * (N * K))) (G v) (Icc 0 1) := by
    intro v hv
    let ι : ℝ →ᵃ[ℝ] ℂ := Complex.ofRealAm.toLinearMap.toAffineMap +
      AffineMap.const ℝ ℝ (v * Complex.I)
    have hι : ∀ x : ℝ, ι x = ⟨x, v⟩ := fun x => Complex.ext (by simp [ι]) (by simp [ι])
    have hιm : MapsTo ι (Icc 0 1) ringBox := fun x hx => by
      rw [hι]
      exact mem_ringBox.2 ⟨hx, by rcases hv with rfl | rfl <;> simp⟩
    have hgm : MapsTo (g ∘ Ψ ∘ ι) (Icc 0 1) A' := fun x hx => by
      simp only [Function.comp_apply, hι]
      exact (h'.exists_of_mem_rim hv (hrim v hv x hx).2).1
    have hp₂ : HasPiecesOn (N * K) (g ∘ Ψ ∘ ι) (Icc 0 1) :=
      (hg.comp (h.pieces.comp (hasPiecesOn_affine ι _) hιm) fun x hx => by
        simpa only [Function.comp_apply, hι] using (hrim v hv x hx).1).mono (by simp)
    obtain ⟨A₃, hA₃⟩ := h'.pieces_inv.comp hp₂ hgm
    let shift : Fin 4 → ℂ →ᵃ[ℝ] ℝ := fun j =>
      Complex.reLm.toAffineMap + AffineMap.const ℝ ℂ ((j : ℕ) - 1 : ℝ)
    let e : Fin 4 × Fin (K' * (N * K)) ≃ Fin (4 * (K' * (N * K))) := finProdFinEquiv
    refine ⟨fun o => (shift (e.symm o).1).comp (A₃ (e.symm o).2), fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hA₃ x hx
    obtain ⟨k, hk⟩ := hGk v hv x hx
    have hre : (Ψi' (g (Ψ ⟨x, v⟩))).re ∈ Icc (0 : ℝ) 1 :=
      (mem_ringBox.1 (h'.mapsTo_inv (by
        simpa only [Function.comp_apply, hι] using hgm hx))).1
    obtain ⟨hc, hm, hend, hs⟩ := hGc v hv
    have hlo := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1
    have hhi := hm.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2
    have hk1 : -1 ≤ k := by
      have h' : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith [hs.1, hre.2]
      exact_mod_cast h'
    have hk2 : k ≤ 2 := by
      have h' : (k : ℝ) ≤ (2 : ℤ) := by push_cast; linarith [hs.2, hre.1]
      exact_mod_cast h'
    refine ⟨e (⟨(k + 1).toNat, by omega⟩, i), ?_⟩
    have hcast : (((k + 1).toNat : ℕ) : ℝ) = k + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast; rfl
    have hi' : A₃ i x = Ψi' (g (Ψ ⟨x, v⟩)) := by
      rw [← hi]; simp [hι]
    simp [shift, hi', hcast, hk]
  obtain ⟨F, hFc, hFp, hF₀, hF₁, hF⟩ := exists_stripMap (hGp 0 (.inl rfl)) (hGp 1 (.inr rfl))
    (hGc 0 (.inl rfl)).1 (hGc 1 (.inr rfl)).1 (hGc 0 (.inl rfl)).2.1 (hGc 1 (.inr rfl)).2.1
    (hGc 0 (.inl rfl)).2.2.1 (hGc 1 (.inr rfl)).2.2.1 (hGc 0 (.inl rfl)).2.2.2
    (hGc 1 (.inr rfl)).2.2.2
  let T : ℂ → ℂ := fun z => ⟨Int.fract (F z), z.im⟩
  have hTbox : MapsTo T ringBox (Ico 0 1 ×ℂ Icc 0 1) := fun z hz =>
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (mem_ringBox.1 hz).2⟩
  have hIco : Ico (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 ⊆ ringBox := fun z hz =>
    ⟨Ico_subset_Icc_self hz.1, hz.2⟩
  have hFcongr : ∀ z ∈ ringBox, ∀ w ∈ ringBox, z.im = w.im → (∃ k : ℤ, z.re = w.re + k) →
      T z = T w := by
    rintro ⟨x, u⟩ hz ⟨y, u'⟩ hw (rfl : u = u') ⟨k, (hk : x = y + k)⟩
    obtain ⟨⟨hx₁, hx₂⟩, hu⟩ := mem_ringBox.1 hz
    obtain ⟨⟨hy₁, hy₂⟩, -⟩ := mem_ringBox.1 hw
    simp only at hx₁ hx₂ hy₁ hy₂ hu
    obtain ⟨-, hFend, -⟩ := hF u hu
    have hk1 : -1 ≤ k := by
      have h' : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast h'
    have hk2 : k ≤ 1 := by
      have h' : (k : ℝ) ≤ (1 : ℤ) := by push_cast; linarith
      exact_mod_cast h'
    refine Complex.ext ?_ rfl
    simp only [T]
    interval_cases k <;> simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero] at hk
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 1 := ⟨by linarith, by linarith⟩
      simp [hFend]
    · rw [hk]
    · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 0 := ⟨by linarith, by linarith⟩
      simp [hFend]
  let φ : V → W := fun a => Ψ' (T (Ψi a))
  have hmem : MapsTo φ A A' := fun a ha => h'.mapsTo (hIco (hTbox (h.mapsTo_inv ha)))
  have hmono : ∀ z ∈ ringBox, F ⟨0, z.im⟩ ≤ F z ∧ F z ≤ F ⟨0, z.im⟩ + 1 := fun z hz => by
    obtain ⟨hre, him⟩ := mem_ringBox.1 hz
    obtain ⟨hm, hend, -⟩ := hF z.im him
    exact ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) hre hre.1,
      hend ▸ hm.monotoneOn hre (right_mem_Icc.2 zero_le_one) hre.2⟩
  refine ⟨φ, ?_, ?_, ⟨hmem, fun a ha b hb e => ?_, fun a' ha' => ?_⟩, fun a ha => ?_⟩
  · -- the pieces
    have hT : HasPiecesOn (3 * (4 * (K' * (N * K)) + 4 * (K' * (N * K)))) T ringBox := by
      obtain ⟨A₁, hA₁⟩ := hFp
      let e : Fin 3 × Fin _ ≃ Fin (3 * (4 * (K' * (N * K)) + 4 * (K' * (N * K)))) := finProdFinEquiv
      let Λ : ℝ →ₗ[ℝ] ℂ := Complex.ofRealAm.toLinearMap
      let J : ℂ →ₗ[ℝ] ℂ := (LinearMap.toSpanSingleton ℝ ℂ Complex.I).comp Complex.imLm
      refine ⟨fun o => Λ.toAffineMap.comp (A₁ (e.symm o).2 -
        AffineMap.const ℝ ℂ (((e.symm o).1 : ℕ) : ℝ)) + J.toAffineMap, fun z hz => ?_⟩
      obtain ⟨i, hi⟩ := hA₁ z hz
      obtain ⟨hlo, hhi⟩ := hmono z hz
      obtain ⟨s1, s2⟩ := (hF z.im (mem_ringBox.1 hz).2).2.2
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (s1.trans hlo))
      have hj3 : j < 3 := by
        have h' : ⌊F z⌋ < 3 := Int.floor_lt.2 (by push_cast; linarith)
        omega
      refine ⟨e (⟨j, hj3⟩, i), ?_⟩
      have hfr : Int.fract (F z) = F z - (j : ℝ) := by
        rw [Int.fract, hj]; simp
      refine Complex.ext ?_ ?_ <;> simp [T, Λ, J, ← hi, hfr]
    exact (h'.pieces.comp hT (hTbox.mono_right hIco)).comp h.pieces_inv h.mapsTo_inv
  · refine h.continuousOn_of_congr (f := fun z => Ψ' (T z)) ?_
      fun z hz w hw him hk => congrArg Ψ' (hFcongr z hz w hw him hk)
    rw [continuousOn_iff_continuous_domRestrict]
    let Φ : ringBox → ℝ → W := fun z y => Ψ' ⟨y, (z : ℂ).im⟩
    refine ContinuousOn.comp_fract (f := Φ) ?_ (hFc.comp continuous_subtype_val) fun z => ?_
    · refine h'.continuousOn.comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk (Complex.continuous_im.comp
          (continuous_subtype_val.comp continuous_fst)))).continuousOn fun p hp => ?_
      exact mem_ringBox.2 ⟨hp.2, (mem_ringBox.1 p.1.2).2⟩
    · exact h'.closing _ (mem_ringBox.1 z.2).2
  · obtain ⟨ia, ib⟩ := And.intro (h.mapsTo_inv ha) (h.mapsTo_inv hb)
    have e' := h'.injOn (hTbox ia) (hTbox ib) e
    simp only [T, Complex.mk.injEq] at e'
    obtain ⟨efr, eim⟩ := e'
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 efr
    obtain ⟨hua, hub⟩ := And.intro (mem_ringBox.1 ia) (mem_ringBox.1 ib)
    obtain ⟨hm, hend, -⟩ := hF _ hua.2
    obtain ⟨la, ra⟩ := hmono _ ia
    obtain ⟨lb, rb⟩ := hmono _ ib
    rw [← eim] at lb rb
    have hFa : F ⟨(Ψi a).re, (Ψi a).im⟩ = F (Ψi a) := rfl
    have hFb : F ⟨(Ψi b).re, (Ψi a).im⟩ = F (Ψi b) := by rw [eim]
    rw [← h.right_inv a ha, ← h.right_inv b hb]
    have hk1 : -1 ≤ k := by
      have h' : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast h'
    have hk2 : k ≤ 1 := by
      have h' : (k : ℝ) ≤ (1 : ℤ) := by push_cast; linarith
      exact_mod_cast h'
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    interval_cases k <;> simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hk
    · have hx : (Ψi a).re = 0 := hm.injOn hua.1 h01 (by simp only [hFa]; linarith)
      have hy : (Ψi b).re = 1 := hm.injOn hub.1 h11 (by simp only [hFb, hend]; linarith)
      exact h.apply_eq_of_congr ia ib eim (k := -1) (by rw [hx, hy]; simp)
    · have hx : (Ψi a).re = (Ψi b).re :=
        hm.injOn hua.1 hub.1 (by simp only [hFa, hFb]; linarith)
      exact h.apply_eq_of_congr ia ib eim (k := 0) (by simp [hx])
    · have hx : (Ψi a).re = 1 := hm.injOn hua.1 h11 (by simp only [hFa, hend]; linarith)
      have hy : (Ψi b).re = 0 := hm.injOn hub.1 h01 (by simp only [hFb]; linarith)
      exact h.apply_eq_of_congr ia ib eim (k := 1) (by rw [hx, hy]; simp)
  · obtain ⟨hx', hu⟩ := mem_ringBox.1 (h'.mapsTo_inv ha')
    set x' := (Ψi' a').re with hx'def
    set u := (Ψi' a').im with hudef
    obtain ⟨hm, hend, -⟩ := hF u hu
    set m : ℤ := ⌈F ⟨0, u⟩ - x'⌉
    have hmlo : F ⟨0, u⟩ ≤ x' + m := by linarith [Int.le_ceil (F ⟨0, u⟩ - x')]
    have hmhi : x' + m ≤ F ⟨1, u⟩ := by linarith [Int.ceil_lt_add_one (F ⟨0, u⟩ - x'), hend]
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc zero_le_one
      ((hFc.comp (continuous_mk_left u)).continuousOn) ⟨hmlo, hmhi⟩
    simp only [Function.comp_apply] at hFx
    have hz : (⟨x, u⟩ : ℂ) ∈ ringBox := mem_ringBox.2 ⟨hx, hu⟩
    refine ⟨Ψ ⟨x, u⟩, h.mapsTo hz, ?_⟩
    obtain ⟨him, k, hk⟩ := h.congr_of_apply_eq (h.mapsTo_inv (h.mapsTo hz)) hz
      (h.right_inv _ (h.mapsTo hz))
    simp only [φ, hFcongr _ (h.mapsTo_inv (h.mapsTo hz)) _ hz him ⟨k, hk⟩]
    refine (h'.apply_eq_of_congr (hIco (hTbox hz)) (h'.mapsTo_inv ha') rfl
      (k := m - ⌊x' + m⌋) ?_).trans (h'.right_inv a' ha')
    simp only [T, hFx, Int.fract]
    push_cast
    ring
  · obtain ⟨v, hv, hav, hgv⟩ : ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ a ∈ (if v = 0 then R₀ else R₁) ∧
        g a ∈ if v = 0 then g '' R₀ else g '' R₁ := by
      rcases ha with ha | ha
      · exact ⟨0, .inl rfl, by simpa using ha, by simpa using mem_image_of_mem g ha⟩
      · exact ⟨1, .inr rfl, by simpa using ha, by simpa using mem_image_of_mem g ha⟩
    obtain ⟨haA, him, hz⟩ := h.exists_of_mem_rim hv hav
    obtain ⟨hgA, him', hz'⟩ := h'.exists_of_mem_rim hv hgv
    have hre := (mem_ringBox.1 (h.mapsTo_inv haA)).1
    obtain ⟨k, hk⟩ := hGk v hv _ hre
    rw [hz, h.right_inv a haA] at hk
    have hFa : F (Ψi a) = G v (Ψi a).re := by
      conv_lhs => rw [← hz]
      rcases hv with rfl | rfl
      · exact hF₀ _ hre
      · exact hF₁ _ hre
    refine (h'.apply_eq_of_congr (hIco (hTbox (h.mapsTo_inv haA))) (h'.mapsTo_inv hgA)
      (him.trans him'.symm) (k := k - ⌊F (Ψi a)⌋) ?_).trans (h'.right_inv _ hgA)
    simp only [T, Int.fract, Int.cast_sub]
    linarith [hFa, hk]

/-- **The map of two charted annuli.**  A map of the rims with `N` pieces that a continuous
injective map of the annuli extends is extended by a bijection with boundedly many pieces. -/
theorem exists_map (h : IsRingChart K A R₀ R₁ Ψ Ψi)
    (h' : IsRingChart K' A' (g '' R₀) (g '' R₁) Ψ' Ψi') (hg : HasPiecesOn N g (R₀ ∪ R₁))
    {Θ : V → W} (hΘc : ContinuousOn Θ A) (hΘm : MapsTo Θ A A') (hΘi : InjOn Θ A)
    (hΘ : EqOn Θ g (R₀ ∪ R₁)) :
    ∃ φ, HasPiecesOn (K' * (3 * (4 * (K' * (N * K)) + 4 * (K' * (N * K)))) * K) φ A ∧
      ContinuousOn φ A ∧ BijOn φ A A' ∧ EqOn φ g (R₀ ∪ R₁) := by
  have hturn : ContinuousOn (fun z => Circle.exp (2 * π * (Ψi' (Θ (Ψ z))).re)) ringBox :=
    h'.continuousOn_turn.comp (hΘc.comp h.continuousOn h.mapsTo) (hΘm.comp h.mapsTo)
  have hbox₀ : (0 : ℂ) ∈ ringBox := mem_ringBox.2 ⟨by simp, by simp⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, Circle.exp θ₀ = Circle.exp (2 * π * (Ψi' (Θ (Ψ 0))).re) := ⟨_, rfl⟩
  have hconv : Convex ℝ ringBox := by
    rw [ringBox, ← Complex.preimage_equivRealProd_prod]
    exact ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
      Complex.equivRealProdLm.toLinearMap
  obtain ⟨L, hL, -, hLexp⟩ := exists_circle_lift_of_convex hconv hturn hbox₀ hθ₀
  set l : ℝ → ℝ → ℝ := fun v x => L ⟨x, v⟩ / (2 * π)
  have hturnEq : ∀ z ∈ ringBox, ∃ k : ℤ, L z / (2 * π) = (Ψi' (Θ (Ψ z))).re + k := fun z hz => by
    refine exp_turn_eq.1 ?_
    rw [← hLexp z hz]
    congr 1
    field_simp
  -- the gain of a turn is the same on every level
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, l u 1 = l u 0 + d := by
    have hb : ∀ u ∈ Icc (0 : ℝ) 1, (⟨1, u⟩ : ℂ) ∈ ringBox ∧ (⟨0, u⟩ : ℂ) ∈ ringBox := fun u hu =>
      ⟨mem_ringBox.2 ⟨by simp, hu⟩, mem_ringBox.2 ⟨by simp, hu⟩⟩
    have hcl : ∀ u ∈ Icc (0 : ℝ) 1, Circle.exp (L ⟨1, u⟩) = Circle.exp (L ⟨0, u⟩) :=
      fun u hu => by rw [hLexp _ (hb u hu).1, hLexp _ (hb u hu).2, h.closing u hu]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 (hcl 0 h0)
    refine ⟨d, fun u hu => ?_⟩
    have hdiff := sub_eq_sub_of_exp_eq isPreconnected_Icc
      (θ := fun u : ℝ => L ⟨1, u⟩) (θ' := fun u : ℝ => L ⟨0, u⟩)
      (hL.comp (continuous_mk_right 1).continuousOn fun u hu => (hb u hu).1)
      (hL.comp (continuous_mk_right 0).continuousOn fun u hu => (hb u hu).2) hcl hu h0
    simp only [l]
    field_simp
    linarith
  have hboxv : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ x ∈ Icc (0 : ℝ) 1, (⟨x, v⟩ : ℂ) ∈ ringBox :=
    fun v hv x hx => mem_ringBox.2 ⟨hx, by rcases hv with rfl | rfl <;> simp⟩
  have hrim : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ x ∈ Icc (0 : ℝ) 1, Ψ ⟨x, v⟩ ∈ R₀ ∪ R₁ ∧
      (Ψi' (Θ (Ψ ⟨x, v⟩))).im = v := fun v hv x hx => by
    rcases hv with rfl | rfl
    · have hm : Ψ ⟨x, 0⟩ ∈ R₀ := h.image_bottom ▸ mem_image_of_mem Ψ ⟨hx, rfl⟩
      refine ⟨.inl hm, ?_⟩
      rw [hΘ (.inl hm)]
      exact h'.im_inv_eq (by simp) (h'.image_bottom ▸ mem_image_of_mem g hm)
    · have hm : Ψ ⟨x, 1⟩ ∈ R₁ := h.image_top ▸ mem_image_of_mem Ψ ⟨hx, rfl⟩
      refine ⟨.inr hm, ?_⟩
      rw [hΘ (.inr hm)]
      exact h'.im_inv_eq (by simp) (h'.image_top ▸ mem_image_of_mem g hm)
  have hcase : ∀ v : ℝ, v = 0 ∨ v = 1 → ContinuousOn (l v) (Icc 0 1) ∧
      ((d = 1 ∧ StrictMonoOn (l v) (Icc 0 1)) ∨ (d = -1 ∧ StrictAntiOn (l v) (Icc 0 1))) := by
    intro v hv
    have hv' : v ∈ Icc (0 : ℝ) 1 := by rcases hv with rfl | rfl <;> simp
    have hc : ContinuousOn (l v) (Icc 0 1) :=
      (hL.comp (continuous_mk_left v).continuousOn fun x hx => hboxv v hv x hx).div_const _
    refine ⟨hc, strictMono_or_anti_of_loop hc (fun x hx y hy k hk => ?_) (hd v hv')⟩
    have hx' := hboxv v hv x (Ico_subset_Icc_self hx)
    have hy' := hboxv v hv y (Ico_subset_Icc_self hy)
    obtain ⟨i, hi⟩ := hturnEq _ hx'
    obtain ⟨j, hj⟩ := hturnEq _ hy'
    have mx := hΘm (h.mapsTo hx')
    have my := hΘm (h.mapsTo hy')
    have e : Θ (Ψ ⟨x, v⟩) = Θ (Ψ ⟨y, v⟩) := by
      rw [← h'.right_inv _ mx, ← h'.right_inv _ my]
      refine h'.apply_eq_of_congr (h'.mapsTo_inv mx) (h'.mapsTo_inv my)
        ((hrim v hv x (Ico_subset_Icc_self hx)).2.trans
          (hrim v hv y (Ico_subset_Icc_self hy)).2.symm) (k := k + j - i) ?_
      simp only [l] at hk
      push_cast
      linarith
    exact congrArg Complex.re (h.injOn ⟨hx, hv'⟩ ⟨hy, hv'⟩
      (hΘi (h.mapsTo hx') (h.mapsTo hy') e))
  have hg' : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ k : ℤ, l v x = (Ψi' (g (Ψ ⟨x, v⟩))).re + k := fun v hv x hx => by
    rw [← hΘ (hrim v hv x hx).1]
    exact hturnEq _ (hboxv v hv x hx)
  rcases (hcase 0 (.inl rfl)).2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine h.exists_map_of_forward h' hg (l := l) fun v hv => ?_
    obtain ⟨hc, hm | hm⟩ := hcase v hv
    · exact ⟨hc, hm.2, by simpa using hd v (by rcases hv with rfl | rfl <;> simp), hg' v hv⟩
    · norm_num at hm
  · refine h.reflect.exists_map_of_forward h' hg (l := fun v x => l v (1 - x)) fun v hv => ?_
    have hflip : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨hc, hm | hm⟩ := hcase v hv
    · norm_num at hm
    · refine ⟨hc.comp (by fun_prop) hflip, fun x hx y hy hxy =>
        hm.2 (hflip hy) (hflip hx) (by linarith), ?_, fun x hx => hg' v hv _ (hflip hx)⟩
      have hdv := hd v (by rcases hv with rfl | rfl <;> simp)
      push_cast at hdv
      simp only [sub_self, sub_zero]
      linarith

end IsRingChart

end LowDimensionalTopology.Tower
