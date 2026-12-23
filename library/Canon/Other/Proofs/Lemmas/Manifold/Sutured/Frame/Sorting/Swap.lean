import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.AngleNear
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CollarSwap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Part
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# A core is lowered or left by the sheet

In a collared part the band of the body retracts onto it along the sheet. If on some component of
the body off the sheet no class of the body dies, then the class of the sheet is zero on the edge,
hence on the band, and the collar swap leaves a sheet that keeps the part.

## Main results

* `Canon.Sutured.Piece.IsCollaredPart.exists_bandRetraction`
* `Canon.Sutured.Piece.IsCollaredPart.isLoweredPart_or_exists_kept`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {P : Piece SphereThree} {ψ φ : SphereThree → ℂ} {g k : SphereThree → ℝ} {δ : ℝ}

/-- The band retracts onto the body along a flow that keeps the sheet. -/
theorem Piece.IsCollaredPart.exists_bandRetraction {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {ψ φ : N → ℂ} {g k : N → ℝ}
    (h : P.IsCollaredPart ψ φ g k δ) (hψ : P.IsDiscSystem ψ)
    {Φ : ℝ → N → N} (hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hmove : ∀ x, (0 < P.height x ∧ 0 < g x) → Piece.cutGauge ψ x * P.height x ∈ Icc (δ / 2) δ →
      ∀ t ∈ Icc (δ / 2 - Piece.cutGauge ψ x * P.height x)
          (δ - Piece.cutGauge ψ x * P.height x),
        Piece.cutGauge ψ (Φ t x) * P.height (Φ t x) = Piece.cutGauge ψ x * P.height x + t ∧
          (φ (Φ t x) = 1 ↔ φ x = 1)) :
    ∃ H, IsBandRetraction k (δ / 2) H ∧
      ∀ x, -(δ / 2) ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1, φ (H (t, x)) = 1 ↔ φ x = 1 := by
  have hδ := h.pos
  obtain ⟨H, hH, hpush⟩ := h.cutsOffPart.exists_collarPush hψ
    (show δ / 2 ∈ Ioc 0 δ from ⟨by linarith, by linarith⟩) hΦ hΦ0 hmove
  have hp : ∀ x, -(δ / 2) ≤ k x →
      k x = Piece.cutGauge ψ x * P.height x - δ ∧ (0 < P.height x ∧ 0 < g x) ∧
        δ / 2 ≤ Piece.cutGauge ψ x * P.height x := fun x hx => by
    obtain ⟨hV, hq⟩ := h.band_eq.le hx
    exact ⟨h.eq_weight x hV (by linarith), hV, hq⟩
  have hband : ∀ x, -(δ / 2) ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1,
      -(δ / 2) ≤ k (H (t, x)) ∧ (φ (H (t, x)) = 1 ↔ φ x = 1) := fun x hx t ht => by
    obtain ⟨-, hV, hq⟩ := hp x hx
    obtain ⟨hV', hle, hiff⟩ := (hpush x hV hq).2.2.2.2 t ht
    exact ⟨h.band_eq.ge ⟨hV', hq.trans hle⟩, hiff⟩
  refine ⟨H, ⟨hH.continuousOn, fun p hp' => (hband p.2 hp'.2 p.1 hp'.1).1, fun x hx => ?_,
    fun x hx => ?_, fun x hx hk0 => ?_, fun x hx t _ => ?_⟩, fun x hx t ht => (hband x hx t ht).2⟩
  · exact (hpush x (hp x hx).2.1 (hp x hx).2.2).1
  · obtain ⟨hk, -, -⟩ := hp _ (hband x hx 1 (right_mem_Icc.2 zero_le_one)).1
    linarith [(hpush x (hp x hx).2.1 (hp x hx).2.2).2.1]
  · obtain ⟨hk, -, -⟩ := hp _ (hband x hx 1 (right_mem_Icc.2 zero_le_one)).1
    linarith [(hpush x (hp x hx).2.1 (hp x hx).2.2).2.2.1 (by linarith [(hp x hx).1])]
  · obtain ⟨hk, hV, hq⟩ := hp x (le_trans (by linarith) hx)
    exact (hpush x hV hq).2.2.2.1 (by linarith) t

/-- A class with a lift on the edge of a body has a smooth one on a band that retracts on it. -/
private theorem exists_band_angle (hk : P.IsBody k) (hφ : P.IsSheet φ) {a : ℝ}
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x}) {H : ℝ × SphereThree → SphereThree}
    (hH : IsBandRetraction k a H) (hl : HasLiftOn (sheetClass φ) {x | k x = 0}) :
    ∃ θ : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      ∃ U : Set SphereThree, IsOpen U ∧ {x | -a ≤ k x} ⊆ U ∧
        ∀ x ∈ U, φ x = Complex.exp (θ x * Complex.I) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hkc := hk.isCompactSide.contMDiff.continuous
  have hg : ContinuousOn (sheetClass φ) {x | -a ≤ k x} :=
    continuousOn_sheetClass hφ.contMDiff.continuous.continuousOn fun x hx =>
      hφ.norm_eq_one x (show 0 < P.height x from haP hx).le
  have hbody := HasLiftOn.side_of_edge hkc
    (continuousOn_sheetClass hφ.contMDiff.continuous.continuousOn fun x hx =>
      hφ.norm_eq_one x (show 0 < P.height x from hk.subset hx).le) hl
  have hend : HasLiftOn (fun x => sheetClass φ (H (1, x))) {x | -a ≤ k x} :=
    hbody.comp_mapsTo (hH.continuousOn.comp (by fun_prop : ContinuousOn
      (fun x => ((1 : ℝ), x)) {x | -a ≤ k x}) fun x hx => ⟨right_mem_Icc.2 zero_le_one, hx⟩)
      fun x hx => hH.nonneg x hx
  have hd := hasLiftOn_div_of_homotopy hg hH.continuousOn hH.mapsTo hH.zero
  obtain ⟨θ₀, hθ₀, hθ₀φ⟩ : HasLiftOn (sheetClass φ) {x | -a ≤ k x} :=
    ((hd.zpow (-1)).mul hend).congr fun x _ => by
      simp only [zpow_neg, zpow_one, inv_div, div_mul_cancel]
  obtain ⟨θ, U, hU, hUh, hband, hθ, -, hθU⟩ := exists_contMDiff_angle_near hφ.contMDiff
    P.isCompactSide.isOpen_pos
    (P.isCompact_side.of_isClosed_subset (isClosed_le continuous_const hkc) fun x hx =>
      le_of_lt (show 0 < P.height x from haP hx)) haP
    (fun x hx => hφ.norm_eq_one x (show 0 < P.height x from hx).le) hθ₀
    fun x hx => by
      rw [hθ₀φ x hx, coe_sheetClass (hφ.norm_eq_one x (show 0 < P.height x from haP hx).le)]
  exact ⟨θ, hθ, U, hU, hband, fun x hx => by rw [← hθU x hx, Circle.coe_exp]⟩

/-- **One core.** A collared part is lowered by the sheet, or the sheet is swapped off the body
inside the part above the level `δ / 2` so that the part is kept. -/
theorem Piece.IsCollaredPart.isLoweredPart_or_exists_kept (h : P.IsCollaredPart ψ φ g k δ)
    (hψ : P.IsDiscSystem ψ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hpos : Piece.IsDiscSystem.IsTransversal P ψ φ)
    (hband : ∀ x, (0 < P.height x ∧ 0 < g x) → Piece.cutGauge ψ x * P.height x ∈ Icc (δ / 2) δ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge ψ y * P.height y) x ≠ 0 ∧
        (φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (Piece.cutGauge ψ y * P.height y, (φ y).im)) x)))
    (hflow : ∃ Φ : ℝ → SphereThree → SphereThree,
      (Continuous fun p : ℝ × SphereThree => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∀ x, (0 < P.height x ∧ 0 < g x) → Piece.cutGauge ψ x * P.height x ∈ Icc (δ / 2) δ →
        ∀ t ∈ Icc (δ / 2 - Piece.cutGauge ψ x * P.height x)
            (δ - Piece.cutGauge ψ x * P.height x),
          Piece.cutGauge ψ (Φ t x) * P.height (Φ t x) = Piece.cutGauge ψ x * P.height x + t ∧
            (φ (Φ t x) = 1 ↔ φ x = 1)) :
    IsLoweredPart φ k (δ / 2) ∨
      ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ EqOn φ' φ P.edge ∧
        (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
          ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
        (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') ∧
        (∀ x, ((0 < P.height x ∧ 0 < g x) → Piece.cutGauge ψ x * P.height x ≤ δ / 2) →
          φ' x = φ x) ∧
        IsKeptPart φ' k (δ / 2) := by
  have hδ := h.pos
  obtain ⟨Φ, hΦ, hΦ0, hmove⟩ := hflow
  obtain ⟨H, hH, hiff⟩ := h.exists_bandRetraction hψ hΦ hΦ0 hmove
  by_cases hall : ∀ x, 0 ≤ k x → φ x ≠ 1 →
      IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ φ y ≠ 1} x)
  · exact .inl ⟨⟨H, hH, hiff⟩, hall⟩
  push Not at hall
  obtain ⟨x₀, hx₀, hx₀φ, hnot⟩ := hall
  refine .inr ?_
  have hkP : {x | 0 ≤ k x} ⊆ {x | 0 < P.height x} := h.isBody.subset
  have haP : {x | -(δ / 2) ≤ k x} ⊆ {x | 0 < P.height x} := fun x hx => (h.band_eq.le hx).1.1
  -- the class of the sheet is zero on the edge
  have hedge : HasLiftOn (sheetClass φ) {x | k x = 0} := by
    refine not_not.1 fun hne => hnot ⟨sheetClass φ, continuousOn_sheetClass
      hφ.contMDiff.continuous.continuousOn fun x hx => hφ.norm_eq_one x (hkP hx).le,
      hφ.hasLiftOn_sheetClass.mono fun x hx => ?_, hne⟩
    obtain ⟨hx0, hx1⟩ := connectedComponentIn_subset {y | 0 ≤ k y ∧ φ y ≠ 1} x₀ hx
    exact ⟨show 0 ≤ P.height x from (show 0 < P.height x from hkP hx0).le, fun h' => hx1 h'.2⟩
  obtain ⟨θ, hθ, U, hU, hbandU, hθU⟩ := exists_band_angle h.isBody hφ haP hH hedge
  -- about a point of the band
  have hnear : ∀ x, k x ∈ Icc (-(δ / 2)) 0 → (0 < P.height x ∧ 0 < g x) ∧
      Piece.cutGauge ψ x * P.height x ∈ Icc (δ / 2) δ ∧
      k =ᶠ[𝓝 x] fun y => Piece.cutGauge ψ y * P.height y - δ := fun x hx => by
    obtain ⟨hV, hq⟩ := h.band_eq.le (show -(δ / 2) ≤ k x from hx.1)
    refine ⟨hV, ⟨hq, by linarith [hx.2, h.eq_weight x hV (by linarith)]⟩, ?_⟩
    filter_upwards [h.isOpen_part.mem_nhds hV, (isOpen_lt continuous_const
      ((Piece.contMDiff_cutGauge hψ.contMDiff).continuous.mul P.continuous_height)).mem_nhds
        (show δ / 3 < Piece.cutGauge ψ x * P.height x by linarith)] with y hy hy'
    exact h.eq_weight y hy (le_of_lt hy')
  have hqd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => Piece.cutGauge ψ y * P.height y) x := fun x =>
    (((Piece.contMDiff_cutGauge hψ.contMDiff).mul P.isCompactSide.contMDiff) x).mdifferentiableAt
      (by simp)
  have hdk : ∀ x, k x ∈ Icc (-(δ / 2)) 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge ψ y * P.height y) x := fun x hx => by
    rw [(hnear x hx).2.2.mfderiv_eq,
      show (fun y => Piece.cutGauge ψ y * P.height y - δ) =
        (fun y => Piece.cutGauge ψ y * P.height y) - fun _ => δ from rfl,
      ((hqd x).hasMFDerivAt.sub (hasMFDerivAt_const δ x)).mfderiv]
    exact sub_zero _
  have hdθ : ∀ x, k x ∈ Icc (-(δ / 2)) 0 → φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x hx h1 => by
    have hev : (fun y => (φ y).im) =ᶠ[𝓝 x] fun y => Real.sin (θ y) := by
      filter_upwards [hU.mem_nhds (hbandU (show -(δ / 2) ≤ k x from hx.1))] with y hy
      rw [hθU y hy, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos (θ x) = 1 := by
      rw [← Complex.exp_ofReal_mul_I_re, ← hθU x (hbandU (show -(δ / 2) ≤ k x from hx.1)), h1,
        Complex.one_re]
    rw [hev.mfderiv_eq]
    exact ((Real.hasDerivAt_sin (θ x)).hasFDerivAt.hasMFDerivAt.comp x
      ((hθ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv.trans (by
        rw [hcos]
        ext v
        exact (smul_eq_mul (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) 1).trans (mul_one _))
  have hfree : ∀ x ∈ P.sheet φ, IsEmpty (connectedComponentIn (P.sheet φ) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun e => by
    obtain ⟨y, hy, hyE⟩ := hm x hx
    exact hφ.height_ne_zero_of_sphere hy e hyE⟩
  -- outside the body the sheet leads to the edge
  have houter : ∀ x, k x = 0 → φ x = 1 →
      (connectedComponentIn (P.sheet φ ∩ {y | k y ≤ 0}) x ∩ P.edge).Nonempty := by
    intro x hx0 hx1
    obtain ⟨hV, hqx, -⟩ := hnear x ⟨by linarith, hx0.le⟩
    set q : SphereThree → ℝ := fun y => Piece.cutGauge ψ y * P.height y
    have hqx' : q x = δ := by linarith [h.eq_weight x hV (by linarith [hqx.1]), hx0]
    set R : Set SphereThree := {y | k y ≤ 0}
    have hR : IsClosed R := isClosed_le h.isBody.isCompactSide.contMDiff.continuous continuous_const
    have hlow : {z | q z ≤ δ / 2} ⊆ R := fun z hz => show k z ≤ 0 from le_of_not_gt fun hkz => by
      obtain ⟨hzV, hzq⟩ := h.band_eq.le (show -(δ / 2) ≤ k z by linarith)
      linarith [h.eq_weight z hzV (by linarith), show q z ≤ δ / 2 from hz]
    have hseg : ∀ t ∈ Icc (δ / 2 - δ) 0, q (Φ t x) = δ + t ∧ Φ t x ∈ P.sheet φ ∩ R := fun t ht => by
      obtain ⟨h1, h2⟩ := hmove x hV hqx t
        (show t ∈ Icc (δ / 2 - q x) (δ - q x) by rw [hqx', sub_self]; exact ht)
      have h1' : q (Φ t x) = δ + t := by rw [← hqx']; exact h1
      refine ⟨h1', ⟨(pos_of_mul_pos_right (show 0 < q (Φ t x) by linarith [ht.1])
        (Complex.normSq_nonneg _)).le, h2.2 hx1⟩,
          show k (Φ t x) ≤ 0 from le_of_not_gt fun hpos' => ?_⟩
      obtain ⟨hzV, hzq⟩ := h.band_eq.le (show -(δ / 2) ≤ k (Φ t x) by linarith)
      linarith [h.eq_weight _ hzV (by linarith), ht.2]
    have hend := hseg (δ / 2 - δ) ⟨le_rfl, by linarith⟩
    obtain ⟨w, hw, hwE⟩ := hψ.component_sheet_inter_edge_nonempty hφ.contMDiff.continuous hpos
      hend.2.1 (b := δ / 2) (by linarith) (hend.1.trans (by ring))
      (fun a ha => by
        obtain ⟨Ψ, hΨ, hΨ0, hΨm⟩ := h.exists_flow a ha
        have hq' : q (Φ (δ / 2 - δ) x) = δ / 2 := hend.1.trans (by ring)
        refine ⟨Ψ, hΨ, hΨ0, fun t ht => ?_⟩
        obtain ⟨h1, h2⟩ :=
          hΨm (Φ (δ / 2 - δ) x) (show q _ ∈ Icc a (δ / 2) by rw [hq']; exact ⟨ha.2, le_rfl⟩) t
          (show t ∈ Icc (a - q _) (δ / 2 - q _) by rw [hq', sub_self]; exact ht)
        exact ⟨h1.trans (congrArg (· + t) hq'), h2⟩) hR hlow
    refine ⟨w, ?_, hwE⟩
    have hconn : (fun t => Φ t x) '' Icc (δ / 2 - δ) 0 ⊆
        connectedComponentIn (P.sheet φ ∩ R) x :=
      (isPreconnected_Icc.image _ (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn
        ).subset_connectedComponentIn ⟨0, ⟨by linarith, le_rfl⟩, hΦ0 x⟩
        (image_subset_iff.2 fun t ht => (hseg t ht).2)
    rwa [connectedComponentIn_eq (hconn ⟨δ / 2 - δ, ⟨le_rfl, by linarith⟩, rfl⟩)]
  obtain ⟨φ', hs', hm', hfree', hchi, hθ', heq, hoff, H', y, hy, hc, hmaps, hprops, hfix, hcomp⟩ :=
    h.isBody.exists_collar_swap hφ hm hfree hinc hθ (a := δ / 2) (by linarith) haP
      (fun x hx => hθU x (hbandU hx))
      (fun x hx => hdk x hx ▸ (hband x (hnear x hx).1 (hnear x hx).2.1).1)
      (fun x hx h1 p => by
        obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hqd x)
          ((hφ.contMDiff_im x).mdifferentiableAt (by simp))
          ((hband x (hnear x hx).1 (hnear x hx).2.1).2 h1) (show ℝ × ℝ from p).1
          (show ℝ × ℝ from p).2
        refine ⟨v, (mfderiv_pair_apply ((h.isBody.isCompactSide.contMDiff x).mdifferentiableAt
          (by simp)) ((hθ x).mdifferentiableAt (by simp)) v).trans (Prod.ext ?_ ?_)⟩
        · exact (DFunLike.congr_fun (hdk x hx) v).trans hv
        · exact (DFunLike.congr_fun (hdθ x hx h1) v).symm.trans hv')
      houter hx₀ hx₀φ hnot
  refine ⟨φ', hs', hm', fun x hx => heq x (le_of_not_gt fun hlt => ?_), hθ', hfree', hchi,
    fun x hx => heq x (le_of_not_gt fun hlt => ?_),
    hoff, H', y, hy, ⟨hc, hmaps, fun z hz => (hprops z hz).1, fun z hz => (hprops z hz).2.1,
      fun z hz => (hprops z hz).2.2, hfix⟩, hcomp⟩
  · exact absurd (show P.height x = 0 from hx) (haP hlt.le).ne'
  · obtain ⟨hV, hq⟩ := h.band_eq.le hlt.le
    linarith [h.eq_weight x hV (by linarith), hx hV]

end Canon.Sutured

end
