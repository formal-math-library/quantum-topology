import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The tube about the patches of a rerouting

Short orbits of a flow that raises `b` at unit speed make a tube about the patches. The flow keeps
the edge and the sign of a function `q` that is an angle of the discs near them and positive on the
patches off them; near the zeros of `q` it keeps `q` itself.

## Main definitions

* `Canon.Sutured.Frame.RerouteTube`

## Main results

* `Canon.Sutured.Frame.nonempty_rerouteTube`, `Canon.Sutured.Frame.IsReroute.nonempty_tube`
* `Canon.Sutured.Frame.sign_along`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- A tube about `G` along which `b` rises at unit speed. -/
structure RerouteTube (F : Frame O P) (b : N → ℝ) (s : ℝ) (G : Set N) where
  /-- The angle of the discs, continued to be positive on the patches. -/
  level : N → ℝ
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ level
  abs_level_le : ∀ x, |level x| ≤ 2
  level_pos : ∀ x ∈ G, x ∉ discSet P F.core F.disc → 0 < level x
  eventually_level : ∀ x ∈ discSet P F.core F.disc,
    ∀ᶠ y in 𝓝 x, level y = s * Complex.arg (F.disc y)
  /-- The flow. -/
  flow : ℝ → N → N
  /-- Its field. -/
  field : (x : N) → TangentSpace (𝓡 3) x
  contMDiff_flow : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => flow p.1 p.2
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ r t x, flow (r + t) x = flow r (flow t x)
  isMIntegralCurve : ∀ x, IsMIntegralCurve (fun t => flow t x) field
  /-- The feet. -/
  dom : Set N
  isOpen_dom : IsOpen dom
  subset_dom : G ⊆ dom
  /-- The half length. -/
  radius : ℝ
  radius_pos : 0 < radius
  b_flow : ∀ x ∈ dom, ∀ t, |t| ≤ radius → b (flow t x) = b x + t
  height_flow : ∀ x ∈ dom, ∀ t, |t| ≤ radius →
    (0 ≤ P.height (flow t x) ↔ 0 ≤ P.height x) ∧ (P.height (flow t x) = 0 ↔ P.height x = 0)
  level_flow : ∀ x ∈ dom, ∀ t, |t| ≤ radius →
    (0 < level (flow t x) ↔ 0 < level x) ∧ (level (flow t x) = 0 ↔ level x = 0)
  /-- A neighbourhood of the zeros of the level on the patches. -/
  flat : Set N
  isOpen_flat : IsOpen flat
  mem_flat : ∀ x ∈ G, level x = 0 → x ∈ flat
  level_flow_eq : ∀ x ∈ flat, ∀ t, |t| ≤ radius → level (flow t x) = level x
  off : ∀ x ∈ dom, ∀ t, |t| ≤ radius →
    (∀ i, F.core i (flow t x) < 0) ∧ flow t x ∉ P.sutures

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where a unit map is one, the angle has the differential of the imaginary part. -/
theorem hasMFDerivAt_arg {ψ : N → ℂ} {x : N} (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ψ x)
    (h1 : ψ x = 1) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Complex.arg (ψ y)) x
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x) := by
  have hl : HasFDerivAt (fun z : ℂ => (Complex.log z).im) Complex.imCLM (ψ x) := by
    rw [h1]
    have h := (Complex.hasStrictFDerivAt_log_real
      (Complex.mem_slitPlane_iff.2 (.inl (by simp : (0 : ℝ) < (1 : ℂ).re)))).hasFDerivAt
    refine (Complex.imCLM.hasFDerivAt.comp (1 : ℂ) h).congr_fderiv ?_
    ext z
    simp
  have hA := hl.hasMFDerivAt.comp x hψ.hasMFDerivAt
  rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
    Complex.imCLM.comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ψ x) from
    (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hψ.hasMFDerivAt).mfderiv]
  exact hA.congr_of_eventuallyEq (Eventually.of_forall fun y => (Complex.log_im (ψ y)).symm)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Along a stretch of a curve of a field a function keeps its sign, if the field does not move it
near the zeros there. -/
theorem sign_along {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {X : (y : N) → TangentSpace (𝓡 3) y} {W : Set N} (hW : IsOpen W)
    (hXW : ∀ y ∈ W, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = (0 : ℝ)) {γ : ℝ → N}
    (hγ : IsMIntegralCurve γ X) {r : ℝ}
    (hin : ∀ t ∈ Icc (-r) r, f (γ t) = 0 → γ t ∈ W) {t : ℝ} (ht : t ∈ Icc (-r) r) :
    (0 < f (γ t) ↔ 0 < f (γ 0)) ∧ (f (γ t) = 0 ↔ f (γ 0) = 0) := by
  have hr : 0 ≤ r := by linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  have hfc : Continuous fun t => f (γ t) :=
    hf.continuous.comp (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  have hzero : ∀ a ∈ Icc (-r) r, ∀ c ∈ Icc (-r) r, f (γ a) = 0 → f (γ c) = 0 := by
    intro a ha c hc hfa
    have := map_curve_eq_add_smul (v := (0 : ℝ)) hγ hf.continuous hW
      (fun y hy => ⟨(hf y).mdifferentiableAt (by simp), hXW y hy⟩) ha
      (fun t ht he => hin t ht (by simpa [hfa] using he)) c hc
    simpa [hfa] using this
  refine ⟨?_, ⟨hzero t ht 0 h0, hzero 0 h0 t ht⟩⟩
  have key : ∀ a ∈ Icc (-r) r, ∀ c ∈ Icc (-r) r, 0 < f (γ a) → 0 < f (γ c) := by
    intro a ha c hc hpos
    by_contra hle
    obtain ⟨e, he, he0⟩ := isPreconnected_Icc.intermediate_value hc ha hfc.continuousOn
      (show (0 : ℝ) ∈ Icc (f (γ c)) (f (γ a)) from ⟨not_lt.1 hle, hpos.le⟩)
    exact hpos.ne' (hzero e he a ha he0)
  exact ⟨key t ht 0 h0, key 0 h0 t ht⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- The angle of the discs, continued to be positive on the patches. -/
private theorem exists_level {F : Frame O P} {s : ℝ} {G : Set N} (hs : s = 1 ∨ s = -1)
    (hG : IsCompact G) (hoff : G ⊆ offCores P F.core)
    (hside : ∀ x ∈ G ∩ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x,
      y ∈ G → 0 ≤ s * (F.disc y).im) :
    ∃ q : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ (∀ x, |q x| ≤ 2) ∧
      (∀ x ∈ G, x ∉ discSet P F.core F.disc → 0 < q x) ∧
      ∀ x ∈ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x, q y = s * Complex.arg (F.disc y) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set u : N → ℝ := fun y => s * Complex.arg (F.disc y)
  set W : Set N := {y | 0 < (F.disc y).re} ∩ interior {y | y ∈ G → 0 ≤ s * (F.disc y).im}
  have hre : IsOpen {y | 0 < (F.disc y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hDW : discSet P F.core F.disc ⊆ W := fun x hx => by
    refine ⟨by simp [show F.disc x = 1 from hx.2], mem_interior_iff_mem_nhds.2 ?_⟩
    by_cases hxG : x ∈ G
    · exact hside x ⟨hxG, hx⟩
    · exact mem_of_superset (hG.isClosed.isOpen_compl.mem_nhds hxG)
        fun y hy hyG => absurd hyG hy
  obtain ⟨K, hK, hDK, hKW⟩ :=
    exists_compact_between F.isCompact_discSet (hre.inter isOpen_interior) hDW
  obtain ⟨K', hK', hDK', hK'K⟩ := exists_compact_between F.isCompact_discSet isOpen_interior hDK
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hxS => hx (hK'K hxS))
  let q : N → ℝ := fun y => χ y * u y + (1 - χ y)
  have hu : ∀ x ∈ W, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ u x := fun x hx => by
    refine ((contMDiffAt_const (c := s)).mul
      (((Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log
        (Complex.mem_slitPlane_iff.2 (.inl hx.1))).restrict_scalars ℝ))).contMDiffAt.comp x
          F.contMDiff.contMDiffAt)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => by simp [u, Complex.log_im]
  have hout : ∀ x ∉ interior K, q x = 1 := fun x hx => by simp [q, show χ x = 0 from hχ0 hx]
  have harg : ∀ x ∈ K, |u x| < 2 := fun x hx => by
    have h1 : |Complex.arg (F.disc x)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (hKW hx).1)
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    show |s * _| < 2
    rw [abs_mul, hs', one_mul]
    linarith [Real.pi_le_four]
  refine ⟨q, fun x => ?_, fun x => ?_, fun x hxG hxD => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ K
    · exact (χ.contMDiff.contMDiffAt.mul (hu x (hKW hx))).add
        (contMDiffAt_const.sub χ.contMDiff.contMDiffAt)
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hout y fun h => hy (interior_subset h)
  · by_cases hx : x ∈ interior K
    · obtain ⟨h1, h2⟩ := abs_lt.1 (harg x (interior_subset hx))
      have hc := hχI x
      rw [abs_le]
      constructor <;> nlinarith [hc.1, hc.2]
    · rw [hout x hx]; norm_num
  · by_cases hx : x ∈ interior K
    · obtain ⟨hre', hsgn⟩ := hKW (interior_subset hx)
      have hsn : 0 ≤ s * (F.disc x).im := interior_subset hsgn hxG
      have him : (F.disc x).im ≠ 0 := fun h0 => hxD ⟨hoff hxG, by
        have h1 : (F.disc x).re * (F.disc x).re + (F.disc x).im * (F.disc x).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
            F.norm_eq_one x (hoff hxG), one_pow]
        refine Complex.ext ?_ (by simpa using h0)
        have : (0 : ℝ) < (F.disc x).re := hre'
        rw [Complex.one_re]
        rw [h0] at h1
        nlinarith⟩
      have hupos : 0 < u x := by
        rcases hs with rfl | rfl
        · have := lt_of_le_of_ne (by linarith : 0 ≤ (F.disc x).im) (Ne.symm him)
          simpa [u] using (Complex.arg_nonneg_iff.2 this.le).lt_of_ne'
            fun h0 => him (Complex.arg_eq_zero_iff.1 h0).2
        · have := lt_of_le_of_ne (by linarith : (F.disc x).im ≤ 0) him
          simpa [u] using Complex.arg_neg_iff.2 this
      have hc := hχI x
      rcases hc.1.eq_or_lt with h0 | h0
      · simp [q, ← h0]
      · have := mul_pos h0 hupos
        show 0 < χ x * u x + (1 - χ x)
        linarith [hc.2]
    · rw [hout x hx]; norm_num
  · filter_upwards [isOpen_interior.mem_nhds (hDK' hx)] with y hy
    simp [q, u, show χ y = 1 from hχ1 (interior_subset hy)]

/-- A tube exists about patches in a level of `b`, off the cores and the sutures and beside the
discs, on which `b` is regular and transversal to the edge and the discs. -/
theorem nonempty_rerouteTube {F : Frame O P} {b : N → ℝ} {s : ℝ} {G : Set N}
    (hs : s = 1 ∨ s = -1) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) (hG : IsCompact G)
    (hGside : G ⊆ P.side) (hcore : ∀ x ∈ G, ∀ i, F.core i x < 0) (hsut : Disjoint G P.sutures)
    (hside : ∀ x ∈ G ∩ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x,
      y ∈ G → 0 ≤ s * (F.disc y).im)
    (hreg : ∀ x ∈ G, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x ≠ 0)
    (htr : ∀ x ∈ G, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, b y)) x))
    (htd : ∀ x ∈ G ∩ discSet P F.core F.disc,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (b y, (F.disc y).im)) x))
    (hte : ∀ x ∈ G ∩ discSet P F.core F.disc, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, b y, (F.disc y).im)) x)) :
    Nonempty (F.RerouteTube b s G) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨q, hq, hq2, hqpos, hqu⟩ :=
    exists_level hs hG (fun x hx => ⟨hGside hx, fun i => (hcore x hx i).le⟩) hside
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let σ : Bool → N → ℝ := fun j => bif j then q else P.height
  let Z : Bool → Set N := fun j => {x | σ j x = 0}
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by
    rintro (_ | _); exacts [P.isCompactSide.contMDiff, hq]
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hZ : ∀ j, IsClosed (Z j) := fun j => isClosed_eq (hσ j).continuous continuous_const
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hind : ∀ x ∈ G, ∀ (c : ℝ) (v : Bool → ℝ), ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x w = c ∧
        ∀ j, x ∈ Z j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ j) x w = v j := by
    intro x hx c v
    by_cases hD : x ∈ discSet P F.core F.disc
    · have hA : x ∈ G ∩ discSet P F.core F.disc := ⟨hx, hD⟩
      have hdq : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x =
          s • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x :=
        ((hasMFDerivAt_arg ((F.contMDiff x).mdifferentiableAt (by simp)) hD.2).const_smul s
          |>.congr_of_eventuallyEq (hqu x hD)).mfderiv
      have hsv : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x w = (s * v true : ℝ) →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x w = (v true : ℝ) := fun w hw => by
        let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x
        rw [hdq]
        show s * L w = v true
        rw [show L w = s * v true from hw, ← mul_assoc, hss, one_mul]
      by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd P.isCompactSide.contMDiff x)
          (hmd hb x) (hmd him x) (hte x hA h0) (v false) c (s * v true)
        exact ⟨w, hw2, fun j _ => by cases j; exacts [hw1, hsv w hw3]⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd hb x) (hmd him x)
          (htd x hA) c (s * v true)
        refine ⟨w, hw1, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, hsv w hw2]
    · have hne : x ∉ Z true := fun h0 => (hqpos x hx hD).ne' h0
      by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd P.isCompactSide.contMDiff x)
          (hmd hb x) (htr x hx h0) (v false) c
        refine ⟨w, hw2, ?_⟩
        rintro (_ | _) hj
        exacts [hw1, absurd hj hne]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (hreg x hx) c
        refine ⟨w, hw, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, absurd hj hne]
  let Ω : Set N := interior {y | ∀ (c : ℝ) (v : Bool → ℝ), ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y w = c ∧
        ∀ j, y ∈ Z j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ j) y w = v j} ∩
    ((⋂ i, {y | F.core i y < 0}) ∩ P.suturesᶜ)
  obtain ⟨C, hC, hGC, hCΩ⟩ := exists_compact_between hG
    (isOpen_interior.inter ((isOpen_iInter_of_finite fun i =>
      isOpen_lt (F.continuous_core i) continuous_const).inter
        P.isCompact_sutures.isClosed.isOpen_compl))
    (show G ⊆ Ω from fun x hx => ⟨mem_interior_iff_mem_nhds.2
      (eventually_independent hb hσ hZ (hind x hx)),
      mem_iInter.2 fun i => hcore x hx i, disjoint_left.1 hsut hx⟩)
  obtain ⟨Y, K, V, W, hY, hK, hY0, hV, hCV, hYb, hW⟩ := exists_constrained_field hb hσ
    hC hZ fun x hx => interior_subset (hCΩ hx).1
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hK hY0
  have hΦ := contMDiff_flow_of_eq_zero hY h0 hint hK hY0
  obtain ⟨U, hU, hGU, hUC⟩ := exists_compact_between hG isOpen_interior hGC
  obtain ⟨U', hU', hGU', hU'W⟩ := exists_compact_between
    (hG.inter_right (hZ true))
    (hW true).1 fun x hx => (hW true).2.1 ⟨interior_subset (hGC hx.1), hx.2⟩
  -- short orbits stay where the field is good
  have hshort : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ x ∈ U, Φ t x ∈ interior C) ∧ ∀ x ∈ U', Φ t x ∈ W true :=
    (hU.eventually_forall_of_forall_eventually fun x hx =>
      hΦ.continuous.continuousAt.eventually_mem (isOpen_interior.mem_nhds
        (show Φ ((0 : ℝ), x).1 ((0 : ℝ), x).2 ∈ interior C by simpa [h0] using hUC hx))).and
    (hU'.eventually_forall_of_forall_eventually fun x hx =>
      hΦ.continuous.continuousAt.eventually_mem ((hW true).1.mem_nhds
        (show Φ ((0 : ℝ), x).1 ((0 : ℝ), x).2 ∈ W true by simpa [h0] using hU'W hx)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hshort
  have hin : ∀ x ∈ U, ∀ t ∈ Icc (-(r / 2)) (r / 2), Φ t x ∈ C := fun x hx t ht =>
    interior_subset ((hball (show dist t 0 < r by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1 x hx)
  have hsign : ∀ j, ∀ x ∈ U, ∀ t ∈ Icc (-(r / 2)) (r / 2),
      (0 < σ j (Φ t x) ↔ 0 < σ j x) ∧ (σ j (Φ t x) = 0 ↔ σ j x = 0) := fun j x hx t ht => by
    have := sign_along (hσ j) (hW j).1 (hW j).2.2 (hint x)
      (fun t' ht' h' => (hW j).2.1 ⟨hin x hx t' ht', h'⟩) ht
    simpa [h0] using this
  refine ⟨{
    level := q
    contMDiff_level := hq
    abs_level_le := hq2
    level_pos := hqpos
    eventually_level := hqu
    flow := Φ
    field := Y
    contMDiff_flow := hΦ
    flow_zero := h0
    flow_add := hadd
    isMIntegralCurve := hint
    dom := interior U
    isOpen_dom := isOpen_interior
    subset_dom := hGU
    radius := r / 2
    radius_pos := half_pos hr
    b_flow := fun x hx t ht => ?_
    height_flow := fun x hx t ht => ?_
    level_flow := fun x hx t ht => hsign true x (interior_subset hx) t (abs_le.1 ht)
    flat := interior U'
    isOpen_flat := isOpen_interior
    mem_flat := fun x hx h' => hGU' ⟨hx, h'⟩
    level_flow_eq := fun x hx t ht => ?_
    off := fun x hx t ht => ?_ }⟩
  · have := map_curve_eq_add_smul (v := (1 : ℝ)) (hint x) hb.continuous hV
      (fun y hy => ⟨hmd hb y, hYb y hy⟩) (a := -(r / 2)) (b := r / 2) (t₀ := 0)
      ⟨by linarith, by linarith⟩ (fun t' ht' _ => hCV (hin x (interior_subset hx) t' ht')) t
      (abs_le.1 ht)
    simpa [h0] using this
  · obtain ⟨h1, h2⟩ := hsign false x (interior_subset hx) t (abs_le.1 ht)
    change (0 < P.height (Φ t x) ↔ _) at h1
    change (P.height (Φ t x) = 0 ↔ _) at h2
    refine ⟨?_, h2⟩
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, h2]
    exact or_congr h1 eq_comm
  · have := map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) hq.continuous (hW true).1
      (fun y hy => ⟨hmd hq y, (hW true).2.2 y hy⟩) (a := -(r / 2)) (b := r / 2) (t₀ := 0)
      ⟨by linarith, by linarith⟩ (fun t' ht' _ => (hball (show dist t' 0 < r by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht'.1, ht'.2])).2 x
          (interior_subset hx)) t (abs_le.1 ht)
    simpa [h0] using this
  · have h1 := hCΩ (hin x (interior_subset hx) t (abs_le.1 ht))
    exact ⟨fun i => mem_iInter.1 h1.2.1 i, h1.2.2⟩

/-- The tube exists. -/
theorem IsReroute.nonempty_tube {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}
    (h : F.IsReroute b s D B G X) : Nonempty (F.RerouteTube b s G) :=
  nonempty_rerouteTube h.sign_eq h.contMDiff h.isCompact_patches h.patches_subset
    (fun x hx => h.core_neg x (.inr hx)) (h.disjoint_moved_sutures.mono_left subset_union_right)
    (fun x hx => (h.eventually_patches_arcs x ⟨h.inter_discSet hx, hx.1⟩).mono
      fun _ hy hyG => ((hy (h.patches_subset hyG)).1 hyG).2)
    h.regular h.transverse (fun x hx => h.transverse_disc x ⟨h.inter_discSet hx, hx.1⟩)
    fun x hx => h.transverse_edge x ⟨h.inter_discSet hx, hx.1⟩

end Canon.Sutured.Frame

end
