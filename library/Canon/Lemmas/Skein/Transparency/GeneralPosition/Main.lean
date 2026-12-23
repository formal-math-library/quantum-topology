/-
A moving band in general position: perturbed, rel ends, to cross given cores transversally.
-/
import Canon.Lemmas.Skein.Transparency.GeneralPosition.Open
import Canon.Lemmas.Skein.Transparency.GeneralPosition.Push
import Canon.Lemmas.Skein.Transparency.GeneralPosition.Step
import Canon.Lemmas.Skein.Transparency.MovingBand
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# General position for a moving band

A band moving in an oriented three-manifold, whose core meets none of finitely many fixed cores
at the two ends, can be deformed rel ends, keeping it off a given closed set of times and points,
into one whose core crosses the fixed cores transversally only.  The deformation is made in
finitely many charts, each time by a generic small translation in the chart, switched off near the two ends.

## Main results

* `Skein.Transparency.exists_transverse_perturbation`: general position of a moving band.
-/

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A moving band which may replace `F` in the search for general position: same ends, off the
set `K`, its core off the fixed cores within `η` of the ends. -/
structure IsCompetitor (I : ModelWithCorners ℝ E H) (F : ℝ → ℝ × ℝ → M)
    (b : Fin n → ℝ × ℝ → M) (K : Set (ℝ × M)) (η : ℝ) (G : ℝ → ℝ × ℝ → M) : Prop where
  /-- The motion is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 p.2
  /-- The band has period `1`. -/
  periodic : ∀ u s t, G u (s + 1, t) = G u (s, t)
  /-- At every time it is an embedded band. -/
  band : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun _ : Fin 1 => G u
  /-- It stays off the closed set of times and points. -/
  avoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → (u, G u (s, t)) ∉ K
  /-- The start is kept. -/
  start : G 0 = F 0
  /-- The end is kept. -/
  stop : G 1 = F 1
  /-- Near the ends the core meets no fixed core. -/
  free : ∀ u ∈ Icc 0 η ∪ Icc (1 - η) 1, ∀ s i r, coreMap G (u, s) ≠ b i (r, 0)

omit [IsManifold I ∞ M] in
/-- The differential of a curve of period `1` has period `1`. -/
theorem mfderiv_add_int {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : Periodic c 1)
    (r : ℝ) (k : ℤ) : (mfderiv 𝓘(ℝ, ℝ) I c (r + k) : ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ) I c r := by
  have e : c ∘ (fun x : ℝ => x + k) = c := funext fun x => by
    simpa using hper.int_mul k x
  have hs : HasFDerivAt (fun x : ℝ => x + k) (ContinuousLinearMap.id ℝ ℝ) r :=
    (hasFDerivAt_id r).add_const _
  have h1 := mfderiv_comp r (g := c) (f := fun x : ℝ => x + k)
    (hc.mdifferentiableAt (by simp)) hs.differentiableAt.mdifferentiableAt
  rw [e, mfderiv_eq_fderiv, hs.fderiv] at h1
  exact h1.symm

/-- In dimension three an injective joint differential is onto. -/
theorem exists_add_eq_of_injective [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    (A : ℝ × ℝ →L[ℝ] E) (B : ℝ →L[ℝ] E) (h : Injective (A.coprod (-B))) (v : E) :
    ∃ (a : ℝ × ℝ) (d : ℝ), A a + B d = v := by
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by simp [hE]
  obtain ⟨⟨a, d⟩, hd⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (A.coprod (-B) : (ℝ × ℝ) × ℝ →ₗ[ℝ] E))).1 h v
  exact ⟨a, -d, by simpa using hd⟩

variable [T2Space M] [FiniteDimensional ℝ E]

omit [T2Space M] in
/-- A whole-space chart is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_wholeChart (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {ψ : E3 → M} {g : M → E3}
    (h : Homotopy.IsWholeChart o ψ g) (z : E3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ ψ z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ E := by simp [hE]
  let T : E3 →L[ℝ] E := mfderiv 𝓘(ℝ, E3) I ψ z
  have hbij : Bijective T :=
    ⟨injective_mfderiv_wholeChart h z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim (f := T.toLinearMap)).1 (injective_mfderiv_wholeChart h z)⟩
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => h.contMDiff.contMDiffAt) hbij

/-- **One generic translation.**  Given a competitor whose core runs through the regions `R j`
inside the charts `ψ j` and is transverse in the regions of `s`, a small generic translation in
the chart `ψ k` makes it transverse in the region `R k` as well. -/
theorem exists_competitor_insert (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M}
    {b : Fin n → ℝ × ℝ → M} (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    {F G : ℝ → ℝ × ℝ → M} {K : Set (ℝ × M)} (hK : IsClosed K) {η : ℝ} (hη : 0 < η)
    (hG : IsCompetitor I F b K η G) {ι : Type*} [DecidableEq ι] {t s : Finset ι} {k : ι}
    (hk : k ∈ t)
    {ψ : ι → E3 → M} {g : ι → M → E3} (hψ : ∀ j, Homotopy.IsWholeChart o (ψ j) (g j))
    {R : ι → Set (ℝ × ℝ)} (hR : ∀ j, IsCompact (R j))
    (hRk : ∀ q ∈ R k, q.1 ∈ Icc η (1 - η))
    (hin : ∀ j ∈ t, ∀ q ∈ R j, coreMap G q ∈ ψ j '' Metric.ball 0 1)
    (htr : ∀ j ∈ s, ∀ q ∈ R j, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, coreMap G q = b i (r, 0) →
      Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap G) q : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) r : ℝ →L[ℝ] E)))) :
    ∃ G', IsCompetitor I F b K η G' ∧
      (∀ j ∈ t, ∀ q ∈ R j, coreMap G' q ∈ ψ j '' Metric.ball 0 1) ∧
      ∀ j ∈ insert k s, ∀ q ∈ R j, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, coreMap G' q = b i (r, 0) →
        Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap G') q : ℝ × ℝ →L[ℝ] E).coprod
          (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) r : ℝ →L[ℝ] E))) := by
  classical
  obtain ⟨Φ, δ, hδ, hΦs, hΦd, hΦ0, -, hΦL⟩ := exists_chart_translations
    (isLocalDiffeomorphAt_wholeChart hE (hψ k)) (hψ k).injective
    (isCompact_closedBall (0 : E3) 1)
  set β : ℝ → ℝ := fun u =>
    Real.smoothTransition (2 * u / η) * Real.smoothTransition (2 * (1 - u) / η) with hβ
  have hβs : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hβ0 : β 0 = 0 := by simp [hβ]
  have hβ1 : β 1 = 0 := by simp [hβ]
  have hβone : ∀ u ∈ Icc (η / 2) (1 - η / 2), β u = 1 := fun u hu => by
    have h1 : (1 : ℝ) ≤ 2 * u / η := by rw [le_div_iff₀ hη]; linarith [hu.1]
    have h2 : (1 : ℝ) ≤ 2 * (1 - u) / η := by rw [le_div_iff₀ hη]; linarith [hu.2]
    simp [hβ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  set Θ : E3 × (ℝ × ℝ × ℝ) → M := fun z => Φ (β z.2.1 • z.1) (G z.2.1 z.2.2) with hΘdef
  have hΘs : ContMDiff 𝓘(ℝ, E3 × (ℝ × ℝ × ℝ)) I ∞ Θ := by
    have hv : ContMDiff 𝓘(ℝ, E3 × (ℝ × ℝ × ℝ)) 𝓘(ℝ, E3) ∞
        fun z : E3 × (ℝ × ℝ × ℝ) => β z.2.1 • z.1 :=
      contMDiff_iff_contDiff.2 ((hβs.comp (contDiff_fst.comp contDiff_snd)).smul contDiff_fst)
    have hsnd : ContMDiff 𝓘(ℝ, E3 × (ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun z : E3 × (ℝ × ℝ × ℝ) => z.2 := contMDiff_iff_contDiff.2 contDiff_snd
    have hp : ContMDiff 𝓘(ℝ, E3 × (ℝ × ℝ × ℝ)) (𝓘(ℝ, E3).prod I) ∞
        fun z : E3 × (ℝ × ℝ × ℝ) => (β z.2.1 • z.1, G z.2.1 z.2.2) :=
      hv.prodMk (hG.smooth.comp hsnd)
    exact ContMDiff.comp (g := fun p : E3 × M => Φ p.1 p.2) hΦs hp
  set Ψ : E3 × (ℝ × ℝ) → M := fun z => Φ (β z.2.1 • z.1) (coreMap G z.2) with hΨdef
  have hΨs : ContMDiff 𝓘(ℝ, E3 × (ℝ × ℝ)) I ∞ Ψ := by
    have h1 : ContDiff ℝ ∞ fun z : E3 × (ℝ × ℝ) => (z.1, (z.2.1, ((z.2.2, 0) : ℝ × ℝ))) := by
      fun_prop
    exact ContMDiff.comp (g := Θ)
      (f := fun z : E3 × (ℝ × ℝ) => (z.1, (z.2.1, ((z.2.2, 0) : ℝ × ℝ)))) hΘs
      (contMDiff_iff_contDiff.2 h1)
  have hΨ0 : ∀ q, Ψ (0, q) = coreMap G q := fun q => by simp [hΨdef, hΦ0]
  have hbc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun x => b i (x, 0) := fun i =>
    (hb i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  -- conditions which small translations keep
  have hA : ∀ᶠ v in 𝓝 (0 : E3),
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), (p.1, Θ (v, p)) ∉ K := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun p hp => ?_
    refine (hK.preimage ((continuous_fst.comp continuous_snd).prodMk hΘs.continuous)).isOpen_compl
      |>.mem_nhds (x := ((0 : E3), p)) ?_
    show (p.1, Θ (0, p)) ∉ K
    simp only [hΘdef, smul_zero, hΦ0]
    exact hG.avoid p.1 hp.1 p.2.1 p.2.2 (abs_le.2 hp.2.2)
  have hB : ∀ᶠ v in 𝓝 (0 : E3), ∀ i, ∀ p ∈
      ((Icc 0 η ∪ Icc (1 - η) 1) ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1,
      Ψ (v, p.1) ≠ b i (p.2, 0) := by
    refine eventually_all.2 fun i => ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc
      |>.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
    have hcl : IsClosed {z : E3 × ((ℝ × ℝ) × ℝ) | Ψ (z.1, z.2.1) = b i (z.2.2, 0)} :=
      isClosed_eq (hΨs.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))) ((hbc i).continuous.comp
          (continuous_snd.comp continuous_snd))
    refine hcl.isOpen_compl.mem_nhds (x := ((0 : E3), p)) ?_
    show Ψ (0, p.1) ≠ b i (p.2, 0)
    rw [hΨ0]
    exact hG.free p.1.1 hp.1.1 p.1.2 i p.2
  have hC : ∀ᶠ v in 𝓝 (0 : E3), ∀ j ∈ t, ∀ q ∈ R j, Ψ (v, q) ∈ ψ j '' Metric.ball 0 1 := by
    refine (Filter.eventually_all_finset t).2 fun j hj =>
      (hR j).eventually_forall_of_forall_eventually fun q hq => ?_
    refine ((Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball
      fun z _ => isLocalDiffeomorphAt_wholeChart hE (hψ j) z).preimage
      hΨs.continuous).mem_nhds (x := ((0 : E3), q)) ?_
    show Ψ (0, q) ∈ ψ j '' Metric.ball 0 1
    rw [hΨ0]
    exact hin j hj q hq
  have hD : ∀ᶠ v in 𝓝 (0 : E3), ∀ j ∈ s, ∀ i, ∀ p ∈ R j ×ˢ Icc (0 : ℝ) 1,
      Ψ (v, p.1) = b i (p.2, 0) → Injective
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ψ (v, q)) p.1 : ℝ × ℝ →L[ℝ] E).coprod
          (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) p.2 : ℝ →L[ℝ] E))) := by
    refine (Filter.eventually_all_finset s).2 fun j hj => eventually_all.2 fun i =>
      eventually_forall_injective hΨs (hbc i) ((hR j).prod isCompact_Icc) fun p hp he => ?_
    rw [hΨ0] at he
    rw [show (fun q => Ψ ((0 : E3), q)) = coreMap G from funext hΨ0]
    exact htr j hj p.1 hp.1 i p.2 hp.2 he
  -- a generic small translation
  have hgen : ∀ᵐ v : E3 ∂volume, ∀ i, ∀ (q : ℝ × ℝ) (r : ℝ), coreMap G q ∈ range (ψ k) →
      b i (r, 0) ∈ range (ψ k) → g k (coreMap G q) + v = g k (b i (r, 0)) → ∀ Gv : ℝ × ℝ → M,
      (Gv =ᶠ[𝓝 q] fun p => ψ k (g k (coreMap G p) + v)) →
      Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) I Gv q : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) r : ℝ →L[ℝ] E))) :=
    ae_all_iff.2 fun i => ae_transverse_translation (hψ k) (contMDiff_coreMap hG.smooth) (hbc i)
  have hnear := hA.and (hB.and (hC.and (hD.and
    (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun (y : E3) (hy : dist y 0 < δ) =>
      show ‖y‖ < δ by simpa [dist_eq_norm] using hy⟩))))
  obtain ⟨v, hv₁, hv⟩ := (MeasureTheory.Measure.dense_of_ae hgen).inter_open_nonempty _
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hnear⟩
  obtain ⟨hvA, hvB, hvC, hvD, hvδ⟩ := interior_subset hv₁
  have hper : ∀ u x t, Φ (β u • v) (G u (x + 1, t)) = Φ (β u • v) (G u (x, t)) := fun u x t => by
    rw [hG.periodic]
  have hfr : ∀ u x t, G u (x, t) = G u (Int.fract x, t) := fun u x t => by
    have e := apply_add_int_of_periodic (hG.periodic u) ⌊x⌋ (Int.fract x) t
    rwa [Int.fract_add_floor] at e
  refine ⟨fun u p => Φ (β u • v) (G u p), ⟨?_, hper, fun u hu => ?_, fun u hu x t ht => ?_,
    ?_, ?_, fun u hu x i r => ?_⟩, fun j hj q hq => hvC j hj q hq, ?_⟩
  · exact hΘs.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  · exact isBandFamily_comp_of_isLocalDiffeomorph (hG.band u hu) (hΦd _).1.1 (hΦd _).2
  · rw [hfr]
    exact hvA (u, Int.fract x, t)
      ⟨hu, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, abs_le.1 ht⟩
  · funext p
    simp [hβ0, hΦ0, hG.start]
  · funext p
    simp [hβ1, hΦ0, hG.stop]
  · have hr : b i (r, 0) = b i (Int.fract r, 0) := by
      have e := apply_add_int_of_periodic (hbper i) ⌊r⌋ (Int.fract r) 0
      rwa [Int.fract_add_floor] at e
    have := hvB i ((u, Int.fract x), Int.fract r)
      ⟨⟨hu, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    rw [hr]
    intro h
    refine this (Eq.trans ?_ h)
    show Φ (β u • v) (G u (Int.fract x, 0)) = Φ (β u • v) (G u (x, 0))
    rw [← hfr]
  · intro j hj q hq i r hr he
    rcases Finset.mem_insert.1 hj with hjk | hj
    · rw [hjk] at hq
      obtain ⟨z, -, hz⟩ := hin k hk q hq
      have hqU : ∀ᶠ p in 𝓝 q, p.1 ∈ Icc (η / 2) (1 - η / 2) ∧
          coreMap G p ∈ ψ k '' Metric.ball 0 1 := by
        refine Filter.Eventually.and ?_ ?_
        · exact mem_of_superset ((isOpen_Ioo.preimage continuous_fst).mem_nhds
            (show q.1 ∈ Ioo (η / 2) (1 - η / 2) from
              ⟨by linarith [(hRk q hq).1], by linarith [(hRk q hq).2]⟩)) fun p hp =>
              Ioo_subset_Icc_self hp
        · exact ((Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball
            fun z _ => isLocalDiffeomorphAt_wholeChart hE (hψ k) z).preimage
            (contMDiff_coreMap hG.smooth).continuous).mem_nhds (hin k hk q hq)
      have heq : (coreMap fun u p => Φ (β u • v) (G u p)) =ᶠ[𝓝 q]
          fun p => ψ k (g k (coreMap G p) + v) := by
        filter_upwards [hqU] with p ⟨hp1, w, hw, hwp⟩
        show Φ (β p.1 • v) (coreMap G p) = ψ k (g k (coreMap G p) + v)
        rw [hβone p.1 hp1, one_smul, ← hwp,
          hΦL v hvδ.le w (Metric.ball_subset_closedBall hw), (hψ k).left_inv]
      have hrk : b i (r, 0) = ψ k (g k (coreMap G q) + v) := he.symm.trans heq.eq_of_nhds
      refine hv i q r ⟨z, hz⟩ ⟨_, hrk.symm⟩ ?_ _ heq
      rw [hrk, (hψ k).left_inv]
    · exact hvD j hj i (q, r) ⟨hq, hr⟩ he

/-- **General position.**  A band moving through band families, off the closed set `K`, whose
core meets none of the fixed cores at the two ends, can be replaced by one with the same ends,
still off `K`, whose core hits the fixed cores transversally only. -/
theorem exists_transverse_perturbation (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {b : Fin n → ℝ × ℝ → M}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hper : ∀ u s t, F u (s + 1, t) = F u (s, t))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun _ : Fin 1 => F u)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hFK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → (u, F u (s, t)) ∉ K)
    (h0 : ∀ i s r, coreMap F (0, s) ≠ b i (r, 0))
    (h1 : ∀ i s r, coreMap F (1, s) ≠ b i (r, 0)) :
    ∃ G : ℝ → ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => G p.1 p.2) ∧
      (∀ u s t, G u (s + 1, t) = G u (s, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun _ : Fin 1 => G u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → (u, G u (s, t)) ∉ K) ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i r, coreMap G (u, s) = b i (r, 0) →
        IsTransverseHit I G (b i) (u, s) r := by
  classical
  have hbc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun x => b i (x, 0) := fun i =>
    (hb i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  have hfrac : ∀ i r, b i (r, 0) = b i (Int.fract r, 0) := fun i r => by
    have e := apply_add_int_of_periodic (hbper i) ⌊r⌋ (Int.fract r) 0
    rwa [Int.fract_add_floor] at e
  -- no meetings near the ends
  have hend : ∀ u₀ : ℝ, (∀ i s r, coreMap F (u₀, s) ≠ b i (r, 0)) →
      ∀ᶠ u in 𝓝 u₀, ∀ s i r, coreMap F (u, s) ≠ b i (r, 0) := by
    intro u₀ h
    have hev : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        coreMap F (u, p.1) ≠ b i (p.2, 0) := by
      refine eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc)
        |>.eventually_forall_of_forall_eventually fun p _ => ?_
      have hcl : IsClosed {z : ℝ × ℝ × ℝ | coreMap F (z.1, z.2.1) = b i (z.2.2, 0)} :=
        isClosed_eq ((contMDiff_coreMap hF).continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))) ((hbc i).continuous.comp
            (continuous_snd.comp continuous_snd))
      exact hcl.isOpen_compl.mem_nhds (x := (u₀, p)) (h i p.1 p.2)
    filter_upwards [hev] with u hu s i r he
    refine hu i (Int.fract s, Int.fract r) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩⟩ ?_
    rw [← hfrac, ← he]
    show F u (Int.fract s, 0) = F u (s, 0)
    have e := apply_add_int_of_periodic (hper u) ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at e
    exact e.symm
  obtain ⟨δ₀, hδ₀, hfree0⟩ := Metric.eventually_nhds_iff.1 (hend 0 h0)
  obtain ⟨δ₁, hδ₁, hfree1⟩ := Metric.eventually_nhds_iff.1 (hend 1 h1)
  set η : ℝ := min (min δ₀ δ₁) (1 / 2) / 2 with hηdef
  have hη : 0 < η := by positivity
  have hηδ₀ : η < δ₀ := by
    have := min_le_left δ₀ δ₁
    have := min_le_left (min δ₀ δ₁) (1 / 2)
    linarith
  have hηδ₁ : η < δ₁ := by
    have := min_le_right δ₀ δ₁
    have := min_le_left (min δ₀ δ₁) (1 / 2)
    linarith
  have hcomp : IsCompetitor I F b K η F :=
    { smooth := hF
      periodic := hper
      band := hband
      avoid := hFK
      start := rfl
      stop := rfl
      free := fun u hu => by
        rcases hu with hu | hu
        · refine hfree0 (y := u) ?_
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1]
          linarith [hu.2]
        · refine hfree1 (y := u) ?_
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
          linarith [hu.1] }
  -- finitely many regions inside charts
  set Q₀ : Set (ℝ × ℝ) := Icc η (1 - η) ×ˢ Icc (0 : ℝ) 1 with hQ₀
  have hint : ∀ q ∈ Q₀, I.IsInteriorPoint (coreMap F q) := fun q hq =>
    (hband q.1 ⟨hη.le.trans hq.1.1, by linarith [hq.1.2]⟩).2.2.2.2 0 q.2 0 (by simp)
  choose ψ g hψ hψ0 _ using fun q : Q₀ =>
    Homotopy.exists_isWholeChart o hE (hint q.1 q.2) (U := univ) univ_mem
  have hnb : ∀ q : Q₀, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ p ∈ Metric.closedBall (q : ℝ × ℝ) ρ, coreMap F p ∈ ψ q '' Metric.ball 0 1 := by
    intro q
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball
        fun z _ => isLocalDiffeomorphAt_wholeChart hE (hψ q) z).preimage
        (contMDiff_coreMap hF).continuous).mem_nhds
        (x := (q : ℝ × ℝ)) ⟨0, Metric.mem_ball_self one_pos, hψ0 q⟩)
    exact ⟨ρ, hρ, hρsub⟩
  choose ρ hρ hρin using hnb
  obtain ⟨t, ht⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact Q₀).elim_nhds_subcover'
    (fun q hq => Metric.closedBall q (ρ ⟨q, hq⟩))
    fun q hq => Metric.closedBall_mem_nhds q (hρ ⟨q, hq⟩)
  have key : ∀ s : Finset Q₀, s ⊆ t → ∃ G, IsCompetitor I F b K η G ∧
      (∀ j ∈ t, ∀ q ∈ Metric.closedBall (j : ℝ × ℝ) (ρ j) ∩ Q₀,
        coreMap G q ∈ ψ j '' Metric.ball 0 1) ∧
      ∀ j ∈ s, ∀ q ∈ Metric.closedBall (j : ℝ × ℝ) (ρ j) ∩ Q₀, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
        coreMap G q = b i (r, 0) → Injective
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap G) q : ℝ × ℝ →L[ℝ] E).coprod
            (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) r : ℝ →L[ℝ] E))) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact fun _ => ⟨F, hcomp, fun j _ q hq => hρin j q hq.1,
        fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert k s _ ih =>
      intro hks
      obtain ⟨G, hG, hin, htr⟩ := ih (Finset.insert_subset_iff.1 hks).2
      exact exists_competitor_insert hE hb hbper hK hη hG
        (hks (Finset.mem_insert_self k s)) hψ
        (fun j => (isCompact_closedBall _ _).inter_right
          (isClosed_Icc.prod isClosed_Icc)) (fun q hq => hq.2.1) hin htr
  obtain ⟨G, hG, -, htr⟩ := key t subset_rfl
  refine ⟨G, hG.smooth, hG.periodic, hG.band, hG.avoid, hG.start, hG.stop,
    fun u hu s hs i r he => ?_⟩
  have hu' : u ∈ Icc η (1 - η) := by
    by_contra hc
    refine hG.free u ?_ s i r he
    by_cases h : u ≤ η
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr ⟨(not_le.1 fun h' => hc ⟨(not_le.1 h).le, h'⟩).le, hu.2⟩
  have hq : (u, s) ∈ Q₀ := ⟨hu', hs⟩
  obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 (ht hq)
  have hmeet : coreMap G (u, s) = b i (Int.fract r, 0) := he.trans (hfrac i r)
  have hinj := htr j hj (u, s) ⟨hqj, hq⟩ i (Int.fract r)
    ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩ hmeet
  have hd : (mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) r : ℝ →L[ℝ] E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun x => b i (x, 0)) (Int.fract r) := by
    have e := mfderiv_add_int (hbc i) (fun x => hbper i x 0) (Int.fract r) ⌊r⌋
    rwa [Int.fract_add_floor] at e
  rw [← hd] at hinj
  intro w
  exact exists_add_eq_of_injective hE _ _ hinj w

end Skein.Transparency
