/-
A flow along the levels of the rounded cuts that crosses their sutures.
-/
import Canon.KnotFloer.Proofs.Fibred.CutLevelFlows
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Orbits
import Canon.Lemmas.Links5.Proofs.SuturedCut.Images
import Canon.Lemmas.Links5.Proofs.SuturedCut.Signs

/-!
# A flow across the sutures of a cut

The edges of the rounded cuts of a sutured piece along a sheet are the levels of the product of the
gauge and the height.  One flow keeps them all.  Near the edge of the piece it raises the imaginary
part of the sheet map near the sheet, and the suture function where that is small; on the edges of
narrow cuts it raises the suture function of the cut where that is zero.

## Main results

* `Links5.SuturedCut.exists_cutFlow`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- Where the edge of a narrow cut is high, it is near the sheet, and the side of the sheet gives
the sign. -/
theorem sign_of_high {c u g h s ε κ y M : ℝ} (hg : g = 2 - 2 * c) (hc : c ^ 2 + u ^ 2 = 1)
    (hε : g * h = ε) (hε0 : 0 < ε) (hy : 0 < y) (hyh : y ≤ h) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hs : |s| ≤ M) (h1 : ε < κ ^ 2 * y) (h2 : ε * (2 * M ^ 2) < y ^ 3) :
    |u| < κ ∧ 0 < c ∧ (u < 0 → 0 < g * s - h * u) ∧ (0 < u → g * s - h * u < 0) := by
  have hh : 0 < h := hy.trans_le hyh
  have hg0 : 0 < g := pos_of_mul_pos_left (hε ▸ hε0) hh.le
  have hgκ : g < κ ^ 2 := by
    by_contra hn
    nlinarith [mul_le_mul (not_lt.1 hn) hyh hy.le hg0.le]
  have hκ1 : κ ^ 2 < 1 := by nlinarith [hκ.1, hκ.2]
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hu : u ^ 2 = (1 - c) * (1 + c) := by linarith
  have huκ : |u| < κ := abs_lt_of_sq_lt_sq (by nlinarith) hκ.1.le
  have hkey : g * M < h * |u| := by
    by_contra hn
    have hM : 0 ≤ M := (abs_nonneg s).trans hs
    have e1 : (h * |u|) ^ 2 ≤ (g * M) ^ 2 := pow_le_pow_left₀ (by positivity) (not_lt.1 hn) 2
    rw [mul_pow, mul_pow, sq_abs] at e1
    have e2 : g / 2 ≤ u ^ 2 := by nlinarith
    have e3 : h ^ 2 * (g / 2) ≤ g ^ 2 * M ^ 2 :=
      (mul_le_mul_of_nonneg_left e2 (sq_nonneg h)).trans e1
    have e4 : h ^ 2 ≤ 2 * g * M ^ 2 := by
      by_contra hn'
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hn') hg0]
    have e5 : h ^ 3 ≤ ε * (2 * M ^ 2) := by
      rw [← hε]
      nlinarith [mul_le_mul_of_nonneg_left e4 hh.le]
    exact absurd (pow_le_pow_left₀ hy.le hyh 3) (by linarith)
  have hgs : |g * s| ≤ g * M := by
    rw [abs_mul, abs_of_pos hg0]
    exact mul_le_mul_of_nonneg_left hs hg0.le
  have hgs' := abs_le.1 hgs
  refine ⟨huκ, hc0, fun h' => ?_, fun h' => ?_⟩
  · rw [abs_of_neg h'] at hkey
    linarith
  · rw [abs_of_pos h'] at hkey
    linarith

/-- Near the sheet the suture function of a narrow cut rises at its zeros. -/
theorem rise_of_near {c u g h s ε κ M a b p : ℝ} (hg : g = 2 - 2 * c) (hc : c ^ 2 + u ^ 2 = 1)
    (hε : g * h = ε) (hε0 : 0 < ε) (hh : 0 < h) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 2)) (hu : |u| < κ)
    (hc0 : 0 < c) (hσ : g * s - h * u = 0) (hp : c * p = 2 * u) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (hb : |b| ≤ M) (hab : |s| < κ → a = 1 ∧ b = 0) (h1 : ε * M ^ 3 < κ ^ 4) :
    0 < g * (g * a - h * p * b) + s * (g * p) - (h * g + u * -(h * p)) := by
  have hg0 : 0 < g := pos_of_mul_pos_left (hε ▸ hε0) hh.le
  have hc1 : c ≤ 1 := by linarith
  have hch : 1 / 2 ≤ c := by nlinarith [sq_abs u, abs_nonneg u, hκ.2, hκ.1]
  have hup : 2 * g ≤ u * p := by
    have e : c * (u * p) = g * (1 + c) := by
      rw [mul_left_comm, hp, hg]
      linarith
    by_contra hn
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hn) hc0]
  have hmain : 0 < g * a - h * p * b + 3 * h := by
    by_cases hs : |s| < κ
    · obtain ⟨rfl, rfl⟩ := hab hs
      linarith
    have hpu : |p| ≤ 4 * |u| := by
      have e : c * |p| = 2 * |u| := by
        have := congrArg abs hp
        rwa [abs_mul, abs_mul, abs_of_pos hc0, abs_two] at this
      nlinarith [abs_nonneg p]
    have hgs : g * κ ≤ h * |u| := by
      have e : g * |s| = h * |u| := by
        have := congrArg abs (sub_eq_zero.1 hσ)
        rwa [abs_mul, abs_mul, abs_of_pos hg0, abs_of_pos hh] at this
      rw [← e]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hs) hg0.le
    have hug : |u| * |u| ≤ g := by nlinarith [sq_abs u]
    have hu0 : 0 < |u| := pos_of_mul_pos_right ((mul_pos hg0 hκ.1).trans_le hgs) hh.le
    have hκh : κ * |u| ≤ h := le_of_mul_le_mul_right
      (by nlinarith [mul_le_mul_of_nonneg_left hug hκ.1.le]) hu0
    have hcube : κ * |u| ^ 3 ≤ ε := by
      rw [← hε]
      nlinarith [mul_le_mul hκh hug (mul_nonneg hu0.le hu0.le) hh.le]
    have hMu : M * |u| < κ := by
      refine lt_of_pow_lt_pow_left₀ 3 hκ.1.le ?_
      rw [mul_pow]
      have h3 : 0 < M ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcube h3.le, hκ.1]
    have h4 : -(g * M) ≤ g * a := by nlinarith [(abs_le.1 ha).1]
    have h5 : h * p * b ≤ h * (4 * |u|) * M := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hh]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpu hh.le) hb (abs_nonneg b) (by positivity)
    have h6 : g * κ * M ≤ h * |u| * M := mul_le_mul_of_nonneg_right hgs (by linarith)
    have h7 : 0 < κ * (g * a - h * p * b + 3 * h) := by
      have h8 : κ * (h * p * b) ≤ κ * (h * (4 * |u|) * M) := mul_le_mul_of_nonneg_left h5 hκ.1.le
      have h9 : κ * (-(g * M)) ≤ κ * (g * a) := mul_le_mul_of_nonneg_left h4 hκ.1.le
      have h10 : h * (M * |u|) < h * κ := mul_lt_mul_of_pos_left hMu hh
      have h11 : κ * (h * (4 * |u|) * M) ≤ 2 * (h * (M * |u|)) := by
        have : 0 ≤ h * (M * |u|) := by positivity
        nlinarith [hκ.2]
      linarith
    exact pos_of_mul_pos_right h7 hκ.1.le
  have e : g * (g * a - h * p * b) + s * (g * p) - (h * g + u * -(h * p)) =
      g * (g * a - h * p * b) + 2 * h * (u * p) - h * g := by
    have : s * (g * p) = h * u * p := by rw [← sub_eq_zero.1 hσ]; ring
    rw [this]
    ring
  rw [e]
  nlinarith [mul_pos hg0 hmain, mul_le_mul_of_nonneg_left hup hh.le]

/-- The velocity field of a flow is smooth. -/
theorem contMDiff_field {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {Φ : ℝ → N → N}
    {X : N → EuclideanSpace ℝ (Fin n)} (hΦ : IsFlowOf Φ X) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N) := by
  have h1 := hΦ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl
  have h2 : ContMDiff (𝓡 n) (𝓘(ℝ).prod (𝓡 n)).tangent ∞ fun x : N =>
      (equivTangentBundleProd 𝓘(ℝ) ℝ (𝓡 n) N).symm
        ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ), (⟨x, 0⟩ : TangentBundle (𝓡 n) N)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : N → Type _)))
  refine (h1.comp h2).congr fun x => ?_
  have hd := ((hΦ.contMDiff (0, x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hx : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 n)) (fun t : ℝ => (t, x)) 0
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ))).prod 0) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const x (0 : ℝ))
  have h3 := DFunLike.congr_fun
    (hasMFDerivAt_unique (hd.comp (0 : ℝ) hx) (hΦ.isIntegralCurve x 0)) (1 : ℝ)
  have h4 : (show EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) (fun p : ℝ × N => Φ p.1 p.2) (0, x) ((1 : ℝ), 0)) =
      X x := by
    refine Eq.trans h3 ((one_smul ℝ (X (Φ 0 x))).trans ?_)
    rw [hΦ.map_zero]
  rw [← h4]
  exact congrArg (fun y => (⟨y, (show EuclideanSpace ℝ (Fin n) from
    mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) (fun p : ℝ × N => Φ p.1 p.2) (0, x) ((1 : ℝ), 0))⟩ :
      TangentBundle (𝓡 n) N)) (hΦ.map_zero x).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Two fields that raise, near the edge, the imaginary part of the sheet map together with the
suture function, and the height. -/
theorem exists_adaptedFields (hφ : P.IsSheet φ) : ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ y > (0 : ℝ),
    ∃ A B : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, A x⟩ : TangentBundle (𝓡 3) N)) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, B x⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ x, 0 ≤ P.height x → P.height x ≤ y →
        rate P.height x (A x) = 0 ∧ rate P.height x (B x) = 1 ∧
        (|(φ x).im| < κ → 0 < (φ x).re →
          rate (fun z => (φ z).im) x (A x) = 1 ∧ rate (fun z => (φ z).im) x (B x) = 0) ∧
        (|P.sign x| < κ → rate P.sign x (A x) = 1 ∧ rate P.sign x (B x) = 0) := by
  obtain ⟨δ, hδ, hδ1, hind⟩ := hφ.exists_pos_independent
  have key := fun a b c => hφ.exists_adapted_flow hδ1 (z := fun _ => (0 : ℝ)) contMDiff_const
    (r := 2) (fun x _ h => absurd h (by norm_num; linarith)) hind P.isCompact_edge subset_rfl a b c
  obtain ⟨Φ, A, V, hΦ, hV, hEV, hA⟩ := key 0 1 1
  obtain ⟨Ψ, B, W, hΨ, hW, hEW, hB⟩ := key 1 0 0
  obtain ⟨y, hy, hVW⟩ := FarFloer.FibredDetection.exists_pos_subset (hV.inter hW) P.isCompact_side
    P.continuous_height fun x hx h => ⟨hEV (le_antisymm h hx), hEW (le_antisymm h hx)⟩
  refine ⟨δ, ⟨hδ, hδ1⟩, y, hy, A, B, contMDiff_field hΦ, contMDiff_field hΨ, fun x hx hxy => ?_⟩
  obtain ⟨hxV, hxW⟩ := hVW x hx hxy
  exact ⟨(hA x hxV).1, (hB x hxW).1, fun h h' => ⟨(hA x hxV).2.1 h h', (hB x hxW).2.1 h h'⟩,
    fun h => ⟨(hA x hxV).2.2.1 h, (hB x hxW).2.2.1 h⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Inside the piece the gauge changes with the imaginary part of the sheet map. -/
theorem re_mul_rate_cutGauge (hφ : P.IsSheet φ) {x : N} (hx : 0 < P.height x)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (φ x).re * rate (Piece.cutGauge φ) x v = 2 * (φ x).im * rate (fun z => (φ z).im) x v := by
  have hd := (hφ.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).re) x :=
    (Complex.reCLM.mdifferentiableAt).comp x hd
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) x :=
    (Complex.imCLM.mdifferentiableAt).comp x hd
  have hc : ∀ a : ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun _ : N => a) x := fun a =>
    mdifferentiableAt_const
  have hc0 : ∀ a : ℝ, rate (fun _ : N => a) x v = 0 := fun a =>
    DFunLike.congr_fun (mfderiv_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := a) (x := x)) v
  have hpos : ∀ᶠ z in 𝓝 x, 0 ≤ P.height z :=
    (P.isCompactSide.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hz => hz.le
  have e1 : Piece.cutGauge φ =ᶠ[𝓝 x] fun z => 2 - 2 * (φ z).re :=
    hpos.mono fun z hz => (cutGauge_eq hφ hz).1
  have e2 : (fun z => (φ z).re * (φ z).re) =ᶠ[𝓝 x] fun z => 1 - (φ z).im * (φ z).im :=
    hpos.mono fun z hz => by
      show _ = _
      linarith [(cutGauge_eq hφ hz).2]
  have r1 : rate (Piece.cutGauge φ) x v = rate (fun z => 2 - 2 * (φ z).re) x v :=
    DFunLike.congr_fun e1.mfderiv_eq v
  have r2 : rate (fun z => (φ z).re * (φ z).re) x v =
      rate (fun z => 1 - (φ z).im * (φ z).im) x v := DFunLike.congr_fun e2.mfderiv_eq v
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => 2 * (φ z).re) x := (hc 2).mul hre
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im * (φ z).im) x := him.mul him
  rw [rate_sub (hc 2) h2, rate_mul (hc 2) hre, hc0] at r1
  rw [rate_mul hre hre, rate_sub (hc 1) h3, rate_mul him him, hc0] at r2
  rw [r1]
  linarith

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- On the edge of a cut the gauge and the height are positive. -/
theorem pos_of_cutHeight_eq_zero {ε : ℝ} (hε : 0 < ε) {x : N} (hx : P.cutHeight φ ε x = 0) :
    Piece.cutGauge φ x * P.height x = ε ∧ 0 < Piece.cutGauge φ x ∧ 0 < P.height x := by
  have h1 : Piece.cutGauge φ x * P.height x = ε := sub_eq_zero.1 hx
  have h2 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
  have h3 := pos_of_mul_pos_right (h1 ▸ hε) h2
  exact ⟨h1, pos_of_mul_pos_left (h1 ▸ hε) h3.le, h3⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The edge of a cut is compact. -/
theorem isCompact_cutEdge (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | P.cutHeight φ ε x = 0} :=
  P.isCompact_side.of_isClosed_subset (isClosed_eq (((Complex.continuous_normSq.comp
    (hφ.sub continuous_const)).mul P.continuous_height).sub continuous_const) continuous_const)
    fun _ hx => (pos_of_cutHeight_eq_zero hε hx).2.2.le

/-- **A flow across the sutures of the cuts.**  It keeps every rounded cut.  On the edges of the
narrow ones, at small height, it raises the imaginary part of the sheet map near the sheet, and the
suture function of the piece where that is small; everywhere it raises the suture function of the
cut where that is zero. -/
theorem exists_cutFlow (hφ : P.IsSheet φ) : ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ y > (0 : ℝ),
    ∃ (Φ : ℝ → N → N) (Z : N → EuclideanSpace ℝ (Fin 3)), IsFlowOf Φ Z ∧
      (∀ ε t x, P.cutHeight φ ε (Φ t x) = P.cutHeight φ ε x) ∧
      ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x, P.cutHeight φ ε x = 0 →
        (y ≤ P.height x → |(φ x).im| < κ ∧ 0 < (φ x).re ∧
          ((φ x).im < 0 → 0 < P.cutSign φ x) ∧ (0 < (φ x).im → P.cutSign φ x < 0)) ∧
        (|(φ x).im| < κ → 0 < (φ x).re → P.height x ≤ y →
          0 < rate (fun z => (φ z).im) x (Z x)) ∧
        (κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0 → κ ^ 2 ≤ Piece.cutGauge φ x ∧ P.height x < y ∧
          (δ ≤ P.sign x → 0 < P.cutSign φ x) ∧ (P.sign x ≤ -δ → P.cutSign φ x < 0)) ∧
        (|P.sign x| < κ → P.height x ≤ y → 0 < rate P.sign x (Z x)) ∧
        (P.cutSign φ x = 0 → 0 < rate (P.cutSign φ) x (Z x)) := by
  obtain ⟨κ₀, hκ₀, y, hy, A, B, hA, hB, hAB⟩ := exists_adaptedFields hφ
  have hg := Piece.contMDiff_cutGauge hφ.contMDiff
  have hh := P.isCompactSide.contMDiff
  have hs := P.contMDiff_sign
  have hσ := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  set q : N → ℝ := fun z => Piece.cutGauge φ z * P.height z with hqdef
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := hg.mul hh
  have hqA := contMDiff_differential_apply hq hA
  have hqB := contMDiff_differential_apply hq hB
  -- the field along the levels
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K, hK, hPK⟩ := exists_compact_superset P.isCompact_side
  obtain ⟨w, hw1, hw0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡 3) (n := ⊤)
    P.isCompact_side.isClosed hPK
  set Z : N → EuclideanSpace ℝ (Fin 3) := fun x =>
    w x • (rate q x (B x) • A x - rate q x (A x) • B x) with hZdef
  have hZs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N) :=
    w.contMDiff.smul_section ((hqB.smul_section hA).sub_section (hqA.smul_section hB))
  have hZ0 : ∀ x ∉ K, Z x = 0 := fun x hx => by simp [hZdef, hw0 x hx]
  obtain ⟨Φ, h0, hadd, hint, -⟩ := Canon.exists_flow_of_eq_zero hZs hK hZ0
  have hΦ : IsFlowOf Φ Z :=
    ⟨Canon.contMDiff_flow_of_eq_zero hZs h0 hint hK hZ0, h0, hadd, hint⟩
  have hrate : ∀ (f : N → ℝ) x, rate f x (Z x) =
      w x * (rate q x (B x) * rate f x (A x) - rate q x (A x) * rate f x (B x)) := fun f x => by
    simp only [rate, hZdef, map_smul, map_sub, smul_eq_mul]
  have hZ : ∀ (f : N → ℝ) x, 0 ≤ P.height x → rate f x (Z x) =
      rate q x (B x) * rate f x (A x) - rate q x (A x) * rate f x (B x) := fun f x hx => by
    rw [hrate, hw1.self_of_nhdsSet x hx, one_mul]
  have hinv : ∀ t x, q (Φ t x) = q x := fun t x => by
    have hd : ∀ r, HasDerivAt (fun r => q (Φ r x)) 0 r := fun r => by
      refine (HandleCalculus.hasDerivAt_comp_flow hΦ x r
        ((hq _).mdifferentiableAt (by simp))).congr_deriv ((hrate q _).trans ?_)
      ring
    have h1 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
    rwa [h0] at h1
  -- the rates of gauge and height
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    fun hf x => (hf x).mdifferentiableAt (by simp)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hqr : ∀ x v, rate q x v =
      Piece.cutGauge φ x * rate P.height x v + P.height x * rate (Piece.cutGauge φ) x v :=
    fun x v => rate_mul (hd hg x) (hd hh x) v
  have hσr : ∀ x v, rate (P.cutSign φ) x v =
      Piece.cutGauge φ x * rate P.sign x v + P.sign x * rate (Piece.cutGauge φ) x v -
        (P.height x * rate (fun z => (φ z).im) x v + (φ x).im * rate P.height x v) := fun x v =>
    (rate_sub (hd (hg.mul hs) x) (hd (hh.mul hu) x) v).trans
      (congrArg₂ (· - ·) (rate_mul (hd hg x) (hd hs x) v) (rate_mul (hd hh x) (hd hu x) v))
  have hcZ : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → Continuous fun x => rate f x (Z x) :=
    fun hf => (contMDiff_differential_apply hf hZs).continuous
  obtain ⟨κ, hκ, hκ₀κ⟩ : ∃ κ ∈ Ioc (0 : ℝ) (1 / 2), κ < κ₀ :=
    ⟨κ₀ / 2, ⟨half_pos hκ₀.1, by linarith [hκ₀.2]⟩, half_lt_self hκ₀.1⟩
  -- away from the sheet
  set far : Set N := P.side ∩ {x | κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0}
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hfar : IsCompact far := P.isCompact_side.inter_right
    ((isClosed_le continuous_const hu.continuous.abs).union (isClosed_le hre continuous_const))
  have hgfar : ∀ x ∈ far, κ ^ 2 ≤ Piece.cutGauge φ x := fun x hx => by
    obtain ⟨h1, h2⟩ := cutGauge_eq hφ hx.1
    rcases hx.2 with h | h
    · nlinarith [pow_le_pow_left₀ hκ.1.le h 2, sq_abs (φ x).im]
    · nlinarith [hκ.1, hκ.2]
  refine ⟨κ, ⟨hκ.1, by linarith [hκ.2]⟩, y, hy, Φ, Z, hΦ,
    fun ε t x => congrArg (· - ε) (hinv t x), fun δ hδ => ?_⟩
  obtain ⟨e, he, hfe⟩ := FarFloer.FibredDetection.exists_pos_subset
    (V := {x | (P.cutSign φ x ≠ 0 ∨ 0 < rate (P.cutSign φ) x (Z x)) ∧
      (κ < |P.sign x| ∨ 0 < rate P.sign x (Z x)) ∧ (P.sign x < δ ∨ 0 < P.cutSign φ x) ∧
      (-δ < P.sign x ∨ P.cutSign φ x < 0)})
    (((isOpen_ne_fun hσ.continuous continuous_const).union
        (isOpen_lt continuous_const (hcZ hσ))).inter
      (((isOpen_lt continuous_const hs.continuous.abs).union
          (isOpen_lt continuous_const (hcZ hs))).inter
        (((isOpen_lt hs.continuous continuous_const).union
            (isOpen_lt continuous_const hσ.continuous)).inter
          ((isOpen_lt continuous_const hs.continuous).union
            (isOpen_lt hσ.continuous continuous_const))))) hfar P.continuous_height
    fun x hx hx0 => by
      have hx0 : P.height x = 0 := le_antisymm hx0 hx.1
      have hg0 : 0 < Piece.cutGauge φ x := (pow_pos hκ.1 2).trans_le (hgfar x hx)
      have hσx : P.cutSign φ x = Piece.cutGauge φ x * P.sign x := by
        rw [Piece.cutSign, hx0, zero_mul, sub_zero]
      obtain ⟨hA0, hB1, -, hAB⟩ := hAB x hx.1 (hx0.trans_le hy.le)
      have hqA0 : rate q x (A x) = 0 := by rw [hqr, hA0, hx0, mul_zero, zero_mul, add_zero]
      have hqB0 : rate q x (B x) = Piece.cutGauge φ x := by
        rw [hqr, hB1, hx0, mul_one, zero_mul, add_zero]
      have hZ' : ∀ f : N → ℝ, rate f x (Z x) = Piece.cutGauge φ x * rate f x (A x) := fun f => by
        rw [hZ f x hx.1, hqA0, hqB0, zero_mul, sub_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases h0 : P.sign x = 0
        · right
          rw [hσr, hZ' P.sign, (hAB (by rw [h0, abs_zero]; exact hκ₀.1)).1, hZ' P.height, hA0, hx0,
            h0]
          nlinarith
        · left
          rw [hσx]
          exact mul_ne_zero hg0.ne' h0
      · refine (lt_or_ge κ |P.sign x|).imp_right fun h => ?_
        rw [hZ', (hAB (h.trans_lt hκ₀κ)).1, mul_one]
        exact hg0
      · refine (lt_or_ge (P.sign x) δ).imp_right fun h => ?_
        rw [hσx]
        exact mul_pos hg0 (hδ.trans_le h)
      · refine (lt_or_ge (-δ) (P.sign x)).imp_right fun h => ?_
        rw [hσx]
        exact mul_neg_of_pos_of_neg hg0 (by linarith)
  -- bounds on the piece
  obtain ⟨M, hM1, hM⟩ : ∃ M ≥ (1 : ℝ), ∀ x, 0 ≤ P.height x →
      |rate P.sign x (A x)| ≤ M ∧ |rate P.sign x (B x)| ≤ M ∧ |P.sign x| ≤ M := by
    obtain ⟨M, hM⟩ := P.isCompact_side.exists_bound_of_continuousOn
      (f := fun x => |rate P.sign x (A x)| + |rate P.sign x (B x)| + |P.sign x|)
      (((contMDiff_differential_apply hs hA).continuous.abs.add
        (contMDiff_differential_apply hs hB).continuous.abs).add hs.continuous.abs).continuousOn
    refine ⟨max M 1, le_max_right _ _, fun x hx => ?_⟩
    have h := (le_abs_self _).trans ((hM x hx).trans (le_max_left M 1))
    have h1 := abs_nonneg (rate P.sign x (A x))
    have h2 := abs_nonneg (rate P.sign x (B x))
    have h3 := abs_nonneg (P.sign x)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ.1 2
  refine ⟨min (min (e * κ ^ 2) (κ ^ 2 * y)) (min (y ^ 3 / (2 * M ^ 2)) (κ ^ 4 / M ^ 3)),
    lt_min (lt_min (mul_pos he hκ2) (mul_pos hκ2 hy)) (lt_min (by positivity)
      (div_pos (pow_pos hκ.1 4) (by positivity))), fun ε hε x hx => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)] at hεlt
  obtain ⟨⟨hε1, hε2⟩, hε3, hε4⟩ := hεlt
  have hgh : Piece.cutGauge φ x * P.height x = ε := sub_eq_zero.1 hx
  have hg0 : 0 < Piece.cutGauge φ x := (Complex.normSq_nonneg _).lt_of_ne fun h0 => by
    rw [Piece.cutGauge, ← h0, zero_mul] at hgh
    exact hε0.ne hgh
  have hh0 : 0 < P.height x := pos_of_mul_pos_right (hgh ▸ hε0) hg0.le
  obtain ⟨hgc, hcu⟩ := cutGauge_eq hφ hh0.le
  obtain ⟨hMa, hMb, hMs⟩ := hM x hh0.le
  have hhigh := fun h : y ≤ P.height x => sign_of_high hgc hcu hgh hε0 hy h
    ⟨hκ.1, hκ.2.trans_lt (by norm_num)⟩ hMs hε2 hε3
  have hfar' : κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0 → κ ^ 2 ≤ Piece.cutGauge φ x ∧ P.height x < y ∧ _ :=
    fun h => by
      have hxf : x ∈ far := ⟨hh0.le, h⟩
      have h1 := hgfar x hxf
      have h2 : P.height x * κ ^ 2 ≤ ε := by
        rw [← hgh, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 hh0.le
      exact ⟨h1, by nlinarith, hfe x hxf (by nlinarith)⟩
  -- the rates near the sheet
  have hnear : |(φ x).im| < κ → 0 < (φ x).re → P.height x ≤ y →
      rate q x (B x) = Piece.cutGauge φ x ∧ rate (Piece.cutGauge φ) x (B x) = 0 ∧
      rate q x (A x) = P.height x * rate (Piece.cutGauge φ) x (A x) ∧
      (φ x).re * rate (Piece.cutGauge φ) x (A x) = 2 * (φ x).im := fun h1 h2 h3 => by
    obtain ⟨hA0, hB1, hAB, -⟩ := hAB x hh0.le h3
    obtain ⟨hAu, hBu⟩ := hAB (h1.trans hκ₀κ) h2
    have hgB : rate (Piece.cutGauge φ) x (B x) = 0 := by
      have h := re_mul_rate_cutGauge hφ hh0 (B x)
      rw [hBu, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h2.ne'
    have hgA := re_mul_rate_cutGauge hφ hh0 (A x)
    rw [hAu, mul_one] at hgA
    refine ⟨?_, hgB, ?_, hgA⟩
    · rw [hqr, hB1, hgB, mul_one, mul_zero, add_zero]
    · rw [hqr, hA0, mul_zero, zero_add]
  have hcases : (|(φ x).im| < κ ∧ 0 < (φ x).re) ∨ (κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0) := by
    by_cases h1 : |(φ x).im| < κ
    · exact (lt_or_ge 0 (φ x).re).imp (fun h => ⟨h1, h⟩) .inr
    · exact .inr (.inl (not_lt.1 h1))
  refine ⟨hhigh, fun h1 h2 h3 => ?_, fun h => ?_, fun h1 h2 => ?_, fun h0 => ?_⟩
  · obtain ⟨hqB, -, -, -⟩ := hnear h1 h2 h3
    obtain ⟨-, -, hAB, -⟩ := hAB x hh0.le h3
    obtain ⟨hAu, hBu⟩ := hAB (h1.trans hκ₀κ) h2
    rw [hZ _ x hh0.le, hqB, hAu, hBu, mul_one, mul_zero, sub_zero]
    exact hg0
  · obtain ⟨h1, h2, -, -, h3, h4⟩ := hfar' h
    exact ⟨h1, h2, fun h' => h3.resolve_left h'.not_gt, fun h' => h4.resolve_left h'.not_gt⟩
  · rcases hcases with ⟨h3, h4⟩ | h
    · obtain ⟨hqB, -, -, -⟩ := hnear h3 h4 h2
      obtain ⟨-, -, -, hAB⟩ := hAB x hh0.le h2
      obtain ⟨hAs, hBs⟩ := hAB (h1.trans hκ₀κ)
      rw [hZ _ x hh0.le, hqB, hAs, hBs, mul_one, mul_zero, sub_zero]
      exact hg0
    · exact (hfar' h).2.2.2.1.resolve_left h1.not_gt
  · rcases hcases with ⟨h3, h4⟩ | h
    · have hy' : P.height x < y := by
        by_contra hn
        obtain ⟨-, -, h5, h6⟩ := hhigh (not_lt.1 hn)
        rcases lt_trichotomy (φ x).im 0 with h | h | h
        · exact (h5 h).ne' h0
        · rw [h] at hcu
          nlinarith
        · exact (h6 h).ne h0
      obtain ⟨hqB, hgB, hqA, hgA⟩ := hnear h3 h4 hy'.le
      obtain ⟨hA0, hB1, hABu, hABs⟩ := hAB x hh0.le hy'.le
      obtain ⟨hAu, hBu⟩ := hABu (h3.trans hκ₀κ) h4
      have key := rise_of_near hgc hcu hgh hε0 hh0 hκ h3 h4 h0 hgA hM1 hMa hMb
        (fun h => hABs (h.trans hκ₀κ)) hε4
      rw [hσr]
      simp only [hZ _ x hh0.le, hqB, hqA, hgB, hA0, hB1, hAu, hBu, mul_one, mul_zero, sub_zero,
        zero_sub]
      exact key
    · exact (hfar' h).2.2.1.resolve_left fun h' => h' h0

end Links5.SuturedCut

end
