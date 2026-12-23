import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local

/-!
# The crossings of a thin cut on a disc

At small width the sutures of a cut cross a disc of a frame once near each of its crossings with
the sutures, once near each of its points on the rim and nowhere else; there they are transversal
to it.

## Main results

* `Canon.Sutured.Frame.finite_sutures_union_rim`
* `Canon.Sutured.Frame.eventually_exists_bijOn_crossings`
* `Canon.Sutured.Frame.eventually_ncard_crossings`
* `Canon.Sutured.Frame.eventually_surjective_crossings`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Solutions of a family of equations near a point at which the differential is bijective. -/
private theorem exists_nhds_existsUnique {S : ℝ → Set N} {T : Set N} {G : N → ℝ × ℝ × ℝ}
    {U : Set N} {p : N} (hU : IsOpen U) (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ G U)
    (hpU : p ∈ U) (hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G p))
    {b : ℝ → ℝ × ℝ × ℝ} (hb : Tendsto b (𝓝[>] 0) (𝓝 (G p)))
    (hT : ∀ᶠ y in 𝓝 p, y ∈ T → G y = G p)
    (hiff : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p, z.2 ∈ S z.1 ↔ G z.2 = b z.1) :
    ∃ W ∈ 𝓝 p, (∀ y ∈ W, y ∈ T → y = p) ∧
      ∀ V ∈ 𝓝 p, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ V, ∀ y ∈ W, y ∈ S δ ↔ y = x := by
  obtain ⟨Φ, hp, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hG hpU hbij
  set e := Φ.toOpenPartialHomeomorph
  have he : ∀ y ∈ e.source, G y = e y := fun y hy => hΦ hy
  obtain ⟨pa, ha, pb, hpb, hab⟩ := eventually_prod_iff.1 hiff
  refine ⟨e.source ∩ {y | pb y ∧ (y ∈ T → G y = G p)},
    inter_mem (e.open_source.mem_nhds hp) (hpb.and hT), fun y hy hyT => e.injOn hy.1 hp ?_,
    fun V hV => ?_⟩
  · rw [← he y hy.1, ← he p hp]
    exact hy.2.2 hyT
  have hσ : Tendsto (fun δ => e.symm (b δ)) (𝓝[>] 0) (𝓝 p) := by
    rw [he p hp] at hb
    have h := (e.continuousAt_symm (e.map_source hp)).tendsto
    rw [e.left_inv hp] at h
    exact h.comp hb
  have hbt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), b δ ∈ e.target :=
    hb.eventually (e.open_target.mem_nhds (he p hp ▸ e.map_source hp))
  filter_upwards [ha, hbt, hσ.eventually hV] with δ hδ hbδ hσV
  refine ⟨_, hσV, fun y hy => (hab hδ hy.2.1).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [he y hy.1] at h
    rw [← h, e.left_inv hy.1]
  · rw [he y hy.1, h, e.right_inv hbδ]

/-- Near a point with bijective differential all differentials are bijective. -/
private theorem eventually_bijective_mfderiv {G : N → ℝ × ℝ × ℝ} {U : Set N} {p : N}
    (hU : IsOpen U) (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ G U) (hpU : p ∈ U)
    (hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G p)) :
    ∀ᶠ y in 𝓝 p, Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G y) := by
  obtain ⟨Φ, hp, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hG hpU hbij
  filter_upwards [Φ.open_source.mem_nhds hp] with y hy
  exact (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (x := y) ⟨Φ, hy, hΦ⟩
    (by simp)).bijective

omit [IsManifold (𝓡 3) ∞ N] in
/-- A chain rule in which further coordinates do not count. -/
private theorem bijective_mfderiv_comp_prod {H : N → ℝ × ℝ × ℝ} {K : N → ℝ × ℝ}
    {Φ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ} {A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {p : N}
    (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) H p)
    (hK : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) K p)
    (hΦ : HasFDerivAt Φ (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (H p, K p))
    (hA : Injective A) (hbij : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) H p)) :
    Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => Φ (H y, K y)) p) := by
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ × ℝ) (fun y => (H y, K y)) p
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) H p).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) K p)) :=
    ⟨hH.hasMFDerivAt.1.prodMk hK.hasMFDerivAt.1, hH.hasMFDerivAt.2.prodMk hK.hasMFDerivAt.2⟩
  rw [show (fun y => Φ (H y, K y)) = Φ ∘ fun y => (H y, K y) from rfl,
    (hΦ.hasMFDerivAt.comp p h).mfderiv]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) H p
  show Bijective fun v => A (L v)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp
  have hL : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hbij
  exact ⟨hA.comp hL, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hA).comp
    hbij⟩

private theorem gauge_eq {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    Complex.normSq (z - 1) = 2 / (1 + z.re) * z.im ^ 2 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  field_simp
  linear_combination (z.re - 1) * h

variable [T2Space N] {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ} {D : Set N}

/-- The crossings of the cut of width `δ` on a disc. -/
private abbrev crossings (P : Piece N) (φ : N → ℂ) (D : Set N) (δ : ℝ) : Set N :=
  D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}

/-- Where the first coordinate vanishes the change of coordinates at a point of the rim does not
see the further ones to first order. -/
private theorem hasFDerivAt_rim (s₀ : ℝ) {a : ℝ × ℝ × ℝ} {k : ℝ × ℝ} (ha : a.1 = 0)
    (hk : 1 + k.1 ≠ 0) :
    HasFDerivAt
      (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
        (2 / (1 + w.2.1) * w.2.2 ^ 2 * w.1.1 + s₀ * w.1.2.1 ^ 3, -w.2.2 * w.1.1, w.1.2.2))
      (((((2 / (1 + k.1) * k.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
          (3 * s₀ * a.2.1 ^ 2) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((-k.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (a, k) := by
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) (a, k)).fst
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) (a, k)).snd
  have hμ : DifferentiableAt ℝ (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => 2 / (1 + w.2.1)) (a, k) :=
    by fun_prop (disch := exact hk)
  refine ((((hμ.hasFDerivAt.mul (h2.snd.pow 2)).mul h1.fst).add
    ((h1.snd.fst.pow 3).const_mul s₀)).prodMk
    ((h2.snd.neg.mul h1.fst).prodMk h1.snd.snd)).congr_fderiv
      (ContinuousLinearMap.ext fun v => Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [ha]
  ring

/-- The new sutures of the cuts are transversal to the disc at their crossings in the set. -/
private abbrev IsTransversalOn (F : Frame O P) (φ : N → ℂ) (D W : Set N) : Prop :=
  ∀ y ∈ W, ∀ δ > (0 : ℝ), y ∈ crossings P φ D δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) y)

omit [T2Space N] in
/-- Near a crossing with the sutures there is one crossing of each thin cut. -/
private theorem exists_nhds_suture (hφ : P.IsSheet φ) (hD : D ∈ F.discs) {q : N} (hq : q ∈ D)
    (hqs : q ∈ P.sutures) (hq1 : φ q ≠ 1) :
    ∃ W ∈ 𝓝 q, (∀ y ∈ W, y ∈ D ∩ P.sutures ∪ D ∩ P.rim φ → y = q) ∧
      IsTransversalOn F φ D W ∧ ∀ V ∈ 𝓝 q, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ x ∈ V, ∀ y ∈ W, y ∈ crossings P φ D δ ↔ y = x := by
  set g : N → ℝ := Piece.cutGauge φ
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := by
    have : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact this.contMDiff.comp hφ.contMDiff
  have hh := P.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hdi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  let H : N → ℝ × ℝ × ℝ := fun y => (P.height y, P.sign y, (F.disc y).im)
  let K : N → ℝ × ℝ := fun y => (g y, (φ y).im)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ H :=
    hh.prodMk_space (P.contMDiff_sign.prodMk_space hdi)
  have hK : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ K := hg.prodMk_space him
  let Φ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (w.2.1 * w.1.1, w.2.1 * w.1.2.1 - w.1.1 * w.2.2, w.1.2.2)
  have hΦc : ContDiff ℝ ∞ Φ := by fun_prop
  have hg0 : 0 < g q := Complex.normSq_pos.2 (sub_ne_zero.2 hq1)
  have hdiq : (F.disc q).im = 0 := by simp [show F.disc q = 1 from (F.subset_discSet hD hq).2]
  have hG0 : Φ (H q, K q) = 0 := by simp [Φ, H, K, hqs.1, hqs.2, hdiq]
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (g q • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((g q • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          (φ q).im • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hΦd : HasFDerivAt Φ (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (H q, K q) := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (H q, K q)).fst
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) (H q, K q)).snd
    refine ((h2.fst.mul h1.fst).prodMk (((h2.fst.mul h1.snd.fst).sub (h1.fst.mul h2.snd)).prodMk
      h1.snd.snd)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [A, H, K, hqs.1, hqs.2, hdiq]
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    simp only [A, ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.mk_eq_zero, mul_eq_zero, hg0.ne', false_or] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    rw [h1, mul_zero, sub_zero, mul_eq_zero, or_iff_right hg0.ne'] at h2
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hbij := bijective_mfderiv_comp_prod ((hH q).mdifferentiableAt (by simp))
    ((hK q).mdifferentiableAt (by simp)) hΦd hA
    (F.transverse_sutures q (F.subset_discSet hD hq) hqs.1 hqs.2)
  have hne : ∀ᶠ y in 𝓝 q, 0 < g y :=
    continuousAt_const.eventually_lt hg.continuous.continuousAt hg0
  have hsurj := eventually_bijective_mfderiv (G := fun y => Φ (H y, K y)) isOpen_univ
    (hΦc.comp_contMDiff (hH.prodMk_space hK)).contMDiffOn (mem_univ q) hbij
  refine (exists_nhds_existsUnique (G := fun y => Φ (H y, K y)) (S := crossings P φ D)
    (T := D ∩ P.sutures ∪ D ∩ P.rim φ) (b := fun δ => (δ, 0, 0)) isOpen_univ
    (hΦc.comp_contMDiff (hH.prodMk_space hK)).contMDiffOn (mem_univ q) hbij ?_ ?_ ?_).elim
    fun W ⟨hW, hT, hone⟩ => ⟨_, inter_mem hW hsurj, fun y hy => hT y hy.1,
      fun y hy δ _ _ => hy.2.2, fun V hV => (hone V hV).mono
        fun δ ⟨x, hx, h⟩ => ⟨x, hx, fun y hy => h y hy.1⟩⟩
  · rw [hG0]
    exact ((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  · filter_upwards [hne] with y hy hyT
    rcases hyT with ⟨hyD, h⟩ | ⟨-, h⟩
    · rw [hG0]
      simp [Φ, H, K, h.1, h.2, show F.disc y = 1 from (F.subset_discSet hD hyD).2]
    · simp [g, Piece.cutGauge, h.2] at hy
  · have hiff := F.eventually_mem_iff_of_core_neg hD hq (F.core_neg_of_mem_sutures hqs)
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (hne.and hiff)] with
      ⟨δ, y⟩ ⟨(hδ : 0 < δ), hy, hyiff⟩
    simp only [mem_inter_iff, mem_ofPred_eq, hyiff, Piece.cutHeight, Piece.cutSign, sub_eq_zero,
      Φ, H, K, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, hd⟩, hu, hw⟩ => ⟨hu, hw, hd⟩, fun ⟨hu, hw, hd⟩ =>
      ⟨⟨(pos_of_mul_pos_right (hu ▸ hδ) hy.le).le, hd⟩, hu, hw⟩⟩

omit [T2Space N] in
/-- Near a point of the rim off the sutures there is one crossing of each thin cut. -/
private theorem exists_nhds_rim (hφ : P.IsSheet φ) (hD : D ∈ F.discs) {p : N} (hp : p ∈ D)
    (hpr : p ∈ P.rim φ) (hps : P.sign p ≠ 0) (hk : ∀ i, F.core i p < 0)
    (htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (F.disc y).im)) p)) :
    ∃ W ∈ 𝓝 p, (∀ y ∈ W, y ∈ D ∩ P.sutures ∪ D ∩ P.rim φ → y = p) ∧
      IsTransversalOn F φ D W ∧ ∀ V ∈ 𝓝 p, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ x ∈ V, ∀ y ∈ W, y ∈ crossings P φ D δ ↔ y = x := by
  set s₀ := P.sign p
  have hh := P.isCompactSide.contMDiff
  let H : N → ℝ × ℝ × ℝ := fun y => (P.height y, (φ y).im, (F.disc y).im)
  let K : N → ℝ × ℝ := fun y => (P.sign y, (φ y).re)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ H :=
    hh.prodMk_space ((Complex.imCLM.contMDiff.comp hφ.contMDiff).prodMk_space
      (Complex.imCLM.contMDiff.comp F.contMDiff))
  have hK : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ K :=
    P.contMDiff_sign.prodMk_space (Complex.reCLM.contMDiff.comp hφ.contMDiff)
  let c : ℝ × ℝ → ℝ := fun w => ((2 / (1 + w.2)) ^ 2 * w.1 / s₀) ^ ((3 : ℕ) : ℝ)⁻¹
  let Φ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (w.1.1 - 2 / (1 + w.2.2) * w.1.2.1 * w.2.1, w.1.2.1 * c w.2, w.1.2.2)
  let U : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ) := {w | 0 < w.2.2 ∧ 0 < w.2.1 / s₀}
  have hUo : IsOpen U := (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => w.2.2)).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (by fun_prop : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => w.2.1 / s₀))
  have hbase : ∀ w ∈ U, 0 < (2 / (1 + w.2.2)) ^ 2 * w.2.1 / s₀ := fun w hw => by
    rw [mul_div_assoc]
    exact mul_pos (pow_pos (div_pos two_pos (add_pos one_pos hw.1)) 2) hw.2
  have hμ : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => 2 / (1 + w.2.2)) U :=
    contDiffOn_const.div (by fun_prop) fun w hw => (add_pos one_pos hw.1).ne'
  have hc : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => c w.2) U :=
    (((hμ.pow 2).mul (by fun_prop)).div_const s₀).rpow_const_of_ne fun w hw => (hbase w hw).ne'
  have hΦc : ContDiffOn ℝ ∞ Φ U :=
    ((by fun_prop : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => w.1.1) U).sub
      ((hμ.mul (by fun_prop)).mul (by fun_prop))).prodMk
      (((by fun_prop : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ × ℝ => w.1.2.1) U).mul hc).prodMk
        (by fun_prop))
  have hJ : ContMDiff (𝓡 3) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ × ℝ) ∞ fun y => (H y, K y) := hH.prodMk_space hK
  have hpU : (H p, K p) ∈ U := ⟨by simp [K, hpr.2], by simp [K, s₀, div_self hps]⟩
  have hdp : (F.disc p).im = 0 := by simp [show F.disc p = 1 from (F.subset_discSet hD hp).2]
  have hG0 : Φ (H p, K p) = 0 := by simp [Φ, H, K, hpr.1, hpr.2, hdp]
  have hc1 : c (K p) = 1 := by
    show ((2 / (1 + (φ p).re)) ^ 2 * P.sign p / s₀) ^ ((3 : ℕ) : ℝ)⁻¹ = 1
    rw [hpr.2, Complex.one_re, show ((2 : ℝ) / (1 + 1)) ^ 2 = 1 by norm_num, one_mul, div_self hps,
      Real.one_rpow]
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        s₀ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hΦd : HasFDerivAt Φ (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) (H p, K p) := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (H p, K p)).fst
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) (H p, K p)).snd
    have hμd := ((hμ.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have hcd := ((hc.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    refine ((h1.fst.sub ((hμd.mul h1.snd.fst).mul h2.fst)).prodMk
      ((h1.snd.fst.mul hcd).prodMk h1.snd.snd)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp only [K, hpr.2, Complex.one_re] at hc1
    simp [A, H, K, hpr.1, hpr.2, hdp, s₀, hc1, hps]
    norm_num
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    simp only [A, ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2⟩ := hv
    rw [h2, Prod.fst_zero, mul_zero, sub_zero] at h1
    exact Prod.ext h1 h2
  have hbij := bijective_mfderiv_comp_prod ((hH p).mdifferentiableAt (by simp))
    ((hK p).mdifferentiableAt (by simp)) hΦd hA htr
  let t : ℝ → ℝ := fun δ => s₀ / |s₀| * (δ / |s₀|) ^ ((3 : ℕ) : ℝ)⁻¹
  have hnear : ∀ᶠ y in 𝓝 p, 0 < (φ y).re ∧ 0 < P.sign y / s₀ :=
    hJ.continuous.continuousAt.eventually (hUo.mem_nhds hpU)
  have hsurj := eventually_bijective_mfderiv (G := fun y => Φ (H y, K y))
    (hUo.preimage hJ.continuous) (hΦc.contMDiffOn.comp hJ.contMDiffOn fun y hy => hy) hpU hbij
  refine (exists_nhds_existsUnique (G := fun y => Φ (H y, K y)) (S := crossings P φ D)
    (T := D ∩ P.sutures ∪ D ∩ P.rim φ) (b := fun δ => (0, t δ, 0)) (hUo.preimage hJ.continuous)
    (hΦc.contMDiffOn.comp hJ.contMDiffOn fun y hy => hy) hpU hbij ?_ ?_ ?_).elim
    fun W ⟨hW, hT, hone⟩ => ⟨_, inter_mem hW (hnear.and hsurj), fun y hy => hT y hy.1,
      fun y hy δ hδ hyc => ?_, fun V hV => (hone V hV).mono
        fun δ ⟨x, hx, h⟩ => ⟨x, hx, fun y hy => h y hy.1⟩⟩
  · rw [hG0]
    have ht : Continuous t :=
      continuous_const.mul ((continuous_id.div_const _).rpow_const fun _ => .inr (by positivity))
    refine ((continuous_const.prodMk (ht.prodMk continuous_const)).tendsto' 0 0 ?_).mono_left
      nhdsWithin_le_nhds
    simp [t, Prod.ext_iff]
  · filter_upwards [hnear] with y hy hyT
    rcases hyT with ⟨-, h⟩ | ⟨hyD, h⟩
    · simp [h.2] at hy
    · rw [hG0]
      simp [Φ, H, K, h.1, h.2, show F.disc y = 1 from (F.subset_discSet hD hyD).2]
  · have hiff := F.eventually_mem_iff_of_core_neg hD hp hk
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (hnear.and hiff)] with
      ⟨δ, y⟩ ⟨(hδ : 0 < δ), ⟨hre, hsy⟩, hyiff⟩
    simp only [mem_inter_iff, mem_ofPred_eq, hyiff, Piece.cutHeight, Piece.cutSign, sub_eq_zero,
      Piece.cutGauge, Φ, H, K, Prod.mk.injEq]
    set a := (φ y).re
    set v := (φ y).im
    set h := P.height y
    set s := P.sign y
    set μ := 2 / (1 + a)
    have hμ0 : 0 < μ := div_pos two_pos (by linarith)
    have hcube : c (s, a) ^ 3 = μ ^ 2 * s / s₀ :=
      Real.rpow_inv_natCast_pow (hbase ((0, 0, 0), s, a) ⟨hre, hsy⟩).le (by norm_num)
    have ht : t δ ^ 3 = δ / s₀ := by
      rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
      rcases lt_or_gt_of_ne hps with h' | h'
      · rw [abs_of_neg h', show s₀ / -s₀ = -1 by field_simp]; ring
      · rw [abs_of_pos h', div_self hps]; ring
    constructor
    · rintro ⟨⟨h0, hd⟩, hu, hw⟩
      have hg := gauge_eq (hφ.norm_eq_one y h0) hre
      rw [hg] at hu hw
      have hv : v ≠ 0 := fun e => by
        rw [show (φ y).im = 0 from e] at hu
        simp at hu
        linarith
      have he : h = μ * v * s := mul_right_cancel₀ hv (by linear_combination -hw)
      refine ⟨he, (Odd.strictMono_pow (show Odd 3 by decide)).injective ?_, hd⟩
      simp only [mul_pow, hcube, ht]
      rw [← hu, he]
      ring
    · rintro ⟨he, hvc, hd⟩
      have he' : h = μ * v * s := he
      have hkey : μ ^ 2 * v ^ 3 * s = δ := by
        have := congrArg (· ^ 3) hvc
        simp only [mul_pow, hcube, ht] at this
        field_simp at this
        linarith
      have hvs : 0 < v * s := by
        by_contra hle
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ μ ^ 2 * v ^ 2)
          (not_lt.1 hle)]
      have h0 : 0 ≤ h := by
        rw [he']
        nlinarith [mul_pos hμ0 hvs]
      rw [gauge_eq (hφ.norm_eq_one y h0) hre]
      exact ⟨⟨h0, hd⟩, by rw [he']; linear_combination hkey, by rw [he']; ring⟩
  · -- near a crossing the cut reads through the chart with a bijective derivative
    obtain ⟨-, ⟨hre, hsy⟩, hy⟩ := hy
    obtain ⟨-, hu, hw⟩ := hyc
    have hu' : Piece.cutGauge φ y * P.height y = δ := sub_eq_zero.1 hu
    have hg0 : 0 ≤ Piece.cutGauge φ y := Complex.normSq_nonneg _
    have hpos : 0 < P.height y := pos_of_mul_pos_right (hu' ▸ hδ) hg0
    have hg := gauge_eq (hφ.norm_eq_one y hpos.le) hre
    have hv : (φ y).im ≠ 0 := fun e => by
      rw [Piece.cutGauge, hg, e] at hu'
      simp at hu'
      linarith
    let G : N → ℝ × ℝ × ℝ := fun z => Φ (H z, K z)
    let Θ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
      (2 / (1 + w.2.1) * w.2.2 ^ 2 * w.1.1 + s₀ * w.1.2.1 ^ 3, -w.2.2 * w.1.1, w.1.2.2)
    have heq : (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) =ᶠ[𝓝 y]
        fun z => Θ (G z, (φ z).re, (φ z).im) := by
      filter_upwards [P.isCompactSide.contMDiff.continuous.continuousAt.eventually_const_lt hpos,
        (hUo.preimage hJ.continuous).mem_nhds (show (H y, K y) ∈ U from ⟨hre, hsy⟩)] with z hz hzU
      have hzg := gauge_eq (hφ.norm_eq_one z hz.le) hzU.1
      have hcube : c (P.sign z, (φ z).re) ^ 3 =
          (2 / (1 + (φ z).re)) ^ 2 * P.sign z / s₀ :=
        Real.rpow_inv_natCast_pow (hbase _ hzU).le (by norm_num)
      simp only [Θ, G, Φ, H, K, Piece.cutSign, Piece.cutGauge, hzg, Prod.mk.injEq, and_true,
        mul_pow, hcube]
      refine ⟨?_, by ring⟩
      rw [mul_left_comm s₀, mul_div_cancel₀ _ hps]
      ring
    rw [heq.mfderiv_eq]
    have hval := heq.eq_of_nhds
    simp only [Θ, hu', hw, Prod.mk.injEq] at hval
    have hG1 : (G y).1 = 0 :=
      (mul_eq_zero.1 hval.2.1.symm).resolve_left (neg_ne_zero.2 hv)
    have hG2 : (G y).2.1 ≠ 0 := fun e => by
      rw [hG1, e] at hval
      simp at hval
      linarith [hval.1]
    let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (((2 / (1 + (φ y).re) * (φ y).im ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
          (3 * s₀ * (G y).2.1 ^ 2) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((-(φ y).im • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have hΘ : HasFDerivAt Θ (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)))
        (G y, (φ y).re, (φ y).im) :=
      hasFDerivAt_rim s₀ (a := G y) (k := ((φ y).re, (φ y).im)) hG1
        (show 1 + (φ y).re ≠ 0 by linarith)
    have hA' : Injective A := (injective_iff_map_eq_zero A).2 fun v hv' => by
      simp only [A, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, hv, false_or] at hv'
      obtain ⟨h1, h2, h3⟩ := hv'
      have h4 : 3 * s₀ * (G y).2.1 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero three_ne_zero hps) (pow_ne_zero 2 hG2)
      rw [h2, mul_zero, zero_add] at h1
      exact Prod.ext h2 (Prod.ext ((mul_eq_zero.1 h1).resolve_left h4) h3)
    have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G y :=
      ((hΦc.contMDiffOn.comp hJ.contMDiffOn fun z hz => hz).contMDiffAt
        ((hUo.preimage hJ.continuous).mem_nhds
          (show (H y, K y) ∈ U from ⟨hre, hsy⟩))).mdifferentiableAt (by simp)
    exact (bijective_mfderiv_comp_prod (H := G) hGd
      ((((Complex.reCLM.contMDiff.comp hφ.contMDiff).prodMk_space
        (Complex.imCLM.contMDiff.comp hφ.contMDiff)) y).mdifferentiableAt (by simp))
      hΘ hA' hy.2).2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Elsewhere on a disc a thin cut has no crossing. -/
private theorem eventually_notMem_crossings (hφ : P.IsSheet φ) (hD : D ∈ F.discs) {x : N}
    (hx : x ∈ D) (hxT : x ∉ D ∩ P.sutures ∪ D ∩ P.rim φ) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), 0 < z.1 → z.2 ∉ crossings P φ D z.1 := by
  have hgc : Continuous (Piece.cutGauge φ) :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  have hhc : Continuous P.height := P.isCompactSide.contMDiff.continuous
  have hsc : Continuous P.sign := P.contMDiff_sign.continuous
  have hvc : Continuous fun y => (φ y).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  have h0x : 0 ≤ P.height x := (F.subset_discSet hD hx).1.1
  rcases eq_or_ne (Piece.cutGauge φ x * P.height x) 0 with hu | hu
  swap
  · have : ∀ᶠ z in 𝓝 ((0 : ℝ), x), z.1 < Piece.cutGauge φ z.2 * P.height z.2 :=
      continuousAt_fst.eventually_lt ((hgc.comp continuous_snd).mul
        (hhc.comp continuous_snd)).continuousAt
        ((mul_nonneg (Complex.normSq_nonneg _) h0x).lt_of_ne hu.symm)
    exact this.mono fun z hz _ hc => hz.ne' (sub_eq_zero.1 hc.2.1)
  by_cases h1 : φ x = 1
  · -- at the sheet inside the piece the height outweighs
    have hpos : 0 < P.height x := h0x.lt_of_ne fun e => hxT (.inr ⟨hx, e.symm, h1⟩)
    have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), x), 0 < (φ z.2).re ∧
        2 * |(φ z.2).im| * |P.sign z.2| < P.height z.2 :=
      (continuousAt_const.eventually_lt (Complex.continuous_re.comp
        (hφ.contMDiff.continuous.comp continuous_snd)).continuousAt (by simp [h1])).and
      ((((hvc.comp continuous_snd).abs.const_mul 2).mul
        (hsc.comp continuous_snd).abs).continuousAt.eventually_lt
        (hhc.comp continuous_snd).continuousAt (by simpa [h1] using hpos))
    refine hev.mono fun z hz hδ hc => ?_
    obtain ⟨hcD, hcu, hcw⟩ := hc
    have hg := gauge_eq (hφ.norm_eq_one z.2 (F.subset_discSet hD hcD).1.1) hz.1
    simp only [Piece.cutHeight, Piece.cutSign, Piece.cutGauge, sub_eq_zero, hg] at hcu hcw
    set v := (φ z.2).im
    set μ := 2 / (1 + (φ z.2).re)
    have hv : v ≠ 0 := fun e => by simp [e] at hcu; linarith
    have he : P.height z.2 = μ * v * P.sign z.2 := mul_right_cancel₀ hv (by linear_combination -hcw)
    have hμ : μ ≤ 2 := div_le_self two_pos.le (by linarith [hz.1])
    have hle := le_abs_self (v * P.sign z.2)
    rw [abs_mul] at hle
    nlinarith [hz.2, hle, div_pos (two_pos : (0 : ℝ) < 2) (show 0 < 1 + (φ z.2).re by
        linarith [hz.1]),
      mul_nonneg (abs_nonneg v) (abs_nonneg (P.sign z.2))]
  · have hg0 : Piece.cutGauge φ x ≠ 0 := (Complex.normSq_pos.2 (sub_ne_zero.2 h1)).ne'
    have hh0 : P.height x = 0 := (mul_eq_zero.1 hu).resolve_left hg0
    have hs : P.sign x ≠ 0 := fun e => hxT (.inl ⟨hx, hh0, e⟩)
    have hw : Piece.cutSign P φ x ≠ 0 := by simp [Piece.cutSign, hh0, hg0, hs]
    have hc : Continuous fun z : ℝ × N => Piece.cutSign P φ z.2 :=
      ((hgc.mul hsc).sub (hhc.mul hvc)).comp continuous_snd
    exact (hc.continuousAt (x := ((0 : ℝ), x))).eventually_ne hw
      |>.mono fun z hz _ hc => hz hc.2.2

section

variable (hφ : P.IsSheet φ) (hD : D ∈ F.discs)
  (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
  (hcorner : ∀ x ∈ D ∩ P.sutures, φ x ≠ 1)
  (hedge : ∀ x ∈ D, P.height x = 0 → φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
include hφ hD hcores hcorner hedge

omit [T2Space N] in
/-- Near each crossing with the sutures or the rim there is one crossing of each thin cut. -/
private theorem exists_nhds_centre {p : N} (hp : p ∈ D ∩ P.sutures ∪ D ∩ P.rim φ) :
    ∃ W ∈ 𝓝 p, (∀ y ∈ W, y ∈ D ∩ P.sutures ∪ D ∩ P.rim φ → y = p) ∧
      IsTransversalOn F φ D W ∧ ∀ V ∈ 𝓝 p, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ x ∈ V, ∀ y ∈ W, y ∈ crossings P φ D δ ↔ y = x := by
  rcases hp with ⟨hp, hps⟩ | ⟨hp, hpr⟩
  · exact F.exists_nhds_suture hφ hD hp hps (hcorner p ⟨hp, hps⟩)
  · exact F.exists_nhds_rim hφ hD hp hpr (fun e => hcorner p ⟨hp, hpr.1, e⟩ hpr.2)
      (F.core_neg_of_eq_one hD hp hpr.2 hcores) (hedge p hp hpr.1 hpr.2)

/-- A disc meets the sutures and the rim in finitely many points. -/
theorem finite_sutures_union_rim : (D ∩ P.sutures ∪ D ∩ P.rim φ).Finite := by
  have hc : IsCompact (D ∩ P.sutures ∪ D ∩ P.rim φ) :=
    ((F.isCompact_of_mem_discs hD).inter_right P.isCompact_sutures.isClosed).union
      ((F.isCompact_of_mem_discs hD).inter_right
        ((isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const).inter
          (isClosed_eq hφ.contMDiff.continuous continuous_const)))
  choose! W hW hWT _ _ using fun p hp => exists_nhds_centre F hφ hD hcores hcorner hedge (p := p) hp
  obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov hy)
  rwa [hWT p (ht p hp) y hyp hy]

/-- At small width each point on the sutures and the rim has its crossing, as near as given. -/
theorem eventually_exists_bijOn_crossings {U : N → Set N}
    (hU : ∀ p ∈ D ∩ P.sutures ∪ D ∩ P.rim φ, U p ∈ 𝓝 p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ : N → N,
      BijOn σ (D ∩ P.sutures ∪ D ∩ P.rim φ)
        (D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}) ∧
      ∀ p ∈ D ∩ P.sutures ∪ D ∩ P.rim φ, σ p ∈ U p := by
  have hTfin := finite_sutures_union_rim F hφ hD hcores hcorner hedge
  set T := D ∩ P.sutures ∪ D ∩ P.rim φ
  choose! W hW hWT _ hone using fun p (hp : p ∈ T) =>
    exists_nhds_centre F hφ hD hcores hcorner hedge (p := p) hp
  obtain ⟨V, hV, hdisj⟩ := hTfin.t2_separation
  have hVW : ∀ p ∈ T, V p ∩ interior (W p) ∈ 𝓝 p := fun p hp =>
    inter_mem ((hV p).2.mem_nhds (hV p).1) (interior_mem_nhds.2 (hW p hp))
  set B := ⋃ p ∈ T, V p ∩ interior (W p)
  have hrest : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ D \ B, 0 < δ → y ∉ crossings P φ D δ := by
    have hK := (F.isCompact_of_mem_discs hD).diff
      (isOpen_biUnion fun p _ => (hV p).2.inter isOpen_interior : IsOpen B)
    refine hK.eventually_forall_of_forall_eventually fun x hx =>
      F.eventually_notMem_crossings hφ hD hx.1 fun hxT => hx.2 ?_
    exact mem_biUnion hxT (mem_of_mem_nhds (hVW x hxT))
  filter_upwards [nhdsWithin_le_nhds hrest, self_mem_nhdsWithin,
    (eventually_all_finite hTfin).2 fun p hp => hone p hp _ (inter_mem (hVW p hp) (hU p hp))]
    with δ hr (hδ : 0 < δ) hall
  choose! σ hσV hσ using hall
  refine ⟨σ, ⟨fun p hp => (hσ p hp _ (interior_subset (hσV p hp).1.2)).2 rfl,
    fun p hp q hq h => by_contra fun hne =>
      (hdisj hp hq hne).le_bot ⟨(hσV p hp).1.1, h ▸ (hσV q hq).1.1⟩, fun y hy => ?_⟩,
    fun p hp => (hσV p hp).2⟩
  by_cases hyB : y ∈ B
  · obtain ⟨p, hp, -, hyW⟩ := mem_iUnion₂.1 hyB
    exact ⟨p, hp, ((hσ p hp y (interior_subset hyW)).1 hy).symm⟩
  · exact absurd hy (hr y ⟨hy.1, hyB⟩ hδ)

/-- At small width the crossings on a disc are as many as its points on the sutures and the rim. -/
theorem eventually_ncard_crossings :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).Finite ∧
      (D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard =
        (D ∩ P.sutures).ncard + (D ∩ P.rim φ).ncard := by
  have hTfin := finite_sutures_union_rim F hφ hD hcores hcorner hedge
  filter_upwards [eventually_exists_bijOn_crossings F hφ hD hcores hcorner hedge
    (U := fun _ => univ) fun _ _ => univ_mem] with δ ⟨σ, hσ, _⟩
  refine ⟨hσ.image_eq ▸ hTfin.image σ, ?_⟩
  rw [← hσ.image_eq, hσ.injOn.ncard_image, ncard_union_eq ?_ (hTfin.subset subset_union_left)
    (hTfin.subset subset_union_right)]
  exact disjoint_left.2 fun y hy hy' => hcorner y hy hy'.2.2

omit [T2Space N] in
/-- At small width the new sutures are transversal to a disc. -/
theorem eventually_surjective_crossings :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0},
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) y) := by
  set T := D ∩ P.sutures ∪ D ∩ P.rim φ
  choose! W hW _ htr _ using fun p (hp : p ∈ T) =>
    exists_nhds_centre F hφ hD hcores hcorner hedge (p := p) hp
  set B := ⋃ p ∈ T, interior (W p)
  have hrest : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ D \ B, 0 < δ → y ∉ crossings P φ D δ :=
    ((F.isCompact_of_mem_discs hD).diff
      (isOpen_biUnion fun p _ => isOpen_interior : IsOpen B)).eventually_forall_of_forall_eventually
      fun x hx => F.eventually_notMem_crossings hφ hD hx.1 fun hxT =>
        hx.2 (mem_biUnion hxT (mem_interior_iff_mem_nhds.2 (hW x hxT)))
  filter_upwards [nhdsWithin_le_nhds hrest, self_mem_nhdsWithin] with δ hr (hδ : 0 < δ) y hy
  by_cases hyB : y ∈ B
  · obtain ⟨p, hp, hyW⟩ := mem_iUnion₂.1 hyB
    exact htr p hp y (interior_subset hyW) δ hδ hy
  · exact absurd hy (hr y ⟨hy.1, hyB⟩ hδ)

end

end Canon.Sutured.Frame

end
