import Canon.Other.Proofs.Lemmas.Manifold.Regular.Family
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Levels
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A middle level straightened to a competitor

A level of the level function that is below it on the edge left of the band and above it right of
the band, along fibres across which the function does not fall, is moved near the edge to the zero
set of the suture function. All members of the linear family are transversal, so the straightened
level is a competitor homeomorphic to the level.

## Main results

* `Canon.Sutured.Piece.exists_isCompetitor_levelSlice`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Where an affine combination of two functions and a third one are submersive together, so they
are at nearby parameters and points. -/
private theorem eventually_surjective_mix {f g h : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {s₀ : ℝ} {x : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y + s₀ * (g y - f y), h y)) x)) :
    ∀ᶠ p : ℝ × N in 𝓝 (s₀, x), Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y + p.1 * (g y - f y), h y)) p.2) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hsm : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := fun hf => contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)))
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ z ∈ e.target,
      HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) z) z := fun hf z hz =>
    (((hsm hf).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  set A := fun z => fderiv ℝ (f ∘ e.symm) z
  set B := fun z => fderiv ℝ (g ∘ e.symm) z
  set H := fun z => fderiv ℝ (h ∘ e.symm) z
  have hiff : ∀ (s : ℝ) {y : N}, y ∈ e.source →
      (Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y + s * (g y - f y), h y)) y) ↔
        Surjective fun v => ((A (e y) + s • (B (e y) - A (e y))) v, H (e y) v)) :=
          fun s {y} hy => by
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (f y + s * (g y - f y), h y) :=
      (hf.add (contMDiff_const.mul (hg.sub hf))).prodMk_space hh
    rw [surjective_mfderiv_iff x hy ((hG y).mdifferentiableAt (by simp))]
    have h1 : HasFDerivAt ((fun y => (f y + s * (g y - f y), h y)) ∘ e.symm)
        ((A (e y) + s • (B (e y) - A (e y))).prod (H (e y))) (e y) :=
      ((hd hf _ (e.map_source hy)).add (((hd hg _ (e.map_source hy)).sub
        (hd hf _ (e.map_source hy))).const_mul s)).prodMk (hd hh _ (e.map_source hy))
    rw [h1.fderiv]
    exact Iff.rfl
  obtain ⟨p, hp⟩ := (hiff s₀ hxe).1 hs (1, 0)
  obtain ⟨q, hq⟩ := (hiff s₀ hxe).1 hs (0, 1)
  simp only [Prod.mk.injEq] at hp hq
  have hex : Tendsto (fun r : ℝ × N => e r.2) (𝓝 (s₀, x)) (𝓝 (e x)) :=
    (e.continuousAt hxe).tendsto.comp (continuous_snd.tendsto (s₀, x))
  have hc : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ v, ContinuousAt
      (fun r : ℝ × N => fderiv ℝ (f ∘ e.symm) (e r.2) v) (s₀, x) := fun hf v =>
    ((((hsm hf).continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds (e.map_source hxe))).clm_apply continuousAt_const).tendsto.comp hex
  let M : ℝ × N → EuclideanSpace ℝ (Fin 3) → ℝ := fun r v =>
    A (e r.2) v + r.1 * (B (e r.2) v - A (e r.2) v)
  have hM : ∀ v, ContinuousAt (fun r => M r v) (s₀, x) := fun v =>
    (hc hf v).add (continuousAt_fst.mul ((hc hg v).sub (hc hf v)))
  have hdet : ContinuousAt (fun r => M r p * H (e r.2) q - M r q * H (e r.2) p) (s₀, x) :=
    ((hM p).mul (hc hh q)).sub ((hM q).mul (hc hh p))
  have hMp : ∀ r v, (A (e (r : ℝ × N).2) + r.1 • (B (e r.2) - A (e r.2))) v = M r v :=
    fun r v => rfl
  rw [hMp (s₀, x)] at hp hq
  have h0 : M (s₀, x) p * H (e x) q - M (s₀, x) q * H (e x) p ≠ 0 := by
    rw [hp.1, hp.2, hq.1, hq.2]; norm_num
  filter_upwards [hdet.eventually_ne h0,
    continuousAt_snd.eventually (e.open_source.mem_nhds hxe)] with r hr hre
  refine (hiff r.1 hre).2 fun ⟨a, b⟩ => ?_
  set D := M r p * H (e r.2) q - M r q * H (e r.2) p
  refine ⟨((a * H (e r.2) q - b * M r q) / D) • p + ((b * M r p - a * H (e r.2) p) / D) • q, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  simp only [hMp]
  refine Prod.ext ?_ ?_ <;> field_simp <;> ring

variable [T2Space N] {P : Piece N} {δ : ℝ}

/-- A level that lies in the band on the edge and is crossed upwards there by fibres is
homeomorphic to a competitor. -/
theorem exists_isCompetitor_levelSlice [SigmaCompactSpace N] {U : N → ℝ}
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) (i : ℤ) (hd : 0 < δ)
    (hneg : ∀ x ∈ P.edge, P.sign x ≤ -δ → U x < i + 1 / 2)
    (hpos : ∀ x ∈ P.edge, δ ≤ P.sign x → i + 1 / 2 < U x)
    (hfib : ∀ x ∈ P.edge, |P.sign x| < δ → ∃ v : TangentSpace (𝓡 3) x,
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v : ℝ) = 0 ∧
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v : ℝ) = 1 ∧
      (0 : ℝ) ≤ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x v)
    (hsf : SphereFree (P.levelSlice U i)) :
    ∃ g, P.IsCompetitor g ∧ Nonempty (P.levelSlice U i ≃ₜ ↥(P.side ∩ g ⁻¹' {0})) := by
  set F : N → ℝ := fun x => U x - (i + 1 / 2)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := hU.sub contMDiff_const
  have hσ := P.contMDiff_sign
  have hh := P.isCompactSide.contMDiff
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hFd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x := fun x =>
    ((hmd hU x).hasMFDerivAt.sub (hasMFDerivAt_const ((i : ℝ) + 1 / 2) x)).mfderiv.trans
      (sub_zero _)
  -- the differential of a combination of the two functions
  let D : (x : N) → (N → ℝ) → TangentSpace (𝓡 3) x → ℝ := fun x f v =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v
  have hmix : ∀ (s : ℝ) x (v : TangentSpace (𝓡 3) x),
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (F y + s * (P.sign y - F y), P.height y)) x v : ℝ × ℝ) =
      (D x U v + s * (D x P.sign v - D x U v), D x P.height v) := fun s x v => by
    have hA := ((hmd hF x).hasMFDerivAt.add (((hmd hσ x).hasMFDerivAt.sub
      (hmd hF x).hasMFDerivAt).const_smul s)).congr_of_eventuallyEq
        (f₁ := fun y => F y + s * (P.sign y - F y))
        (Eventually.of_forall fun y => by simp [smul_eq_mul])
    refine (mfderiv_pair_apply hA.mdifferentiableAt (hmd hh x) v).trans (Prod.ext ?_ rfl)
    rw [hA.mfderiv, hFd x]
    rfl
  -- on the edge every member is transversal
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.edge, F x + s * (P.sign x - F x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (F y + s * (P.sign y - F y), P.height y)) x) := by
    intro s hs x hx h0
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [show (fun y => (F y + 0 * (P.sign y - F y), P.height y)) =
        fun y => (F y, P.height y) from funext fun y => by simp]
      intro p
      obtain ⟨z, hz⟩ := (ht x (show 0 ≤ P.height x from hx.ge) i
        (sub_eq_zero.1 (show F x = 0 by simpa using h0))).2 hx p
      refine ⟨z, (mfderiv_pair_apply (hmd hF x) (hmd hh x) z).trans ?_⟩
      rw [hFd x]
      exact (mfderiv_pair_apply (hmd hU x) (hmd hh x) z).symm.trans hz
    have hband : |P.sign x| < δ := by
      rw [abs_lt]
      constructor <;> by_contra! hle
      · nlinarith [hneg x hx hle, show F x = U x - (i + 1 / 2) from rfl, hs.2, hs0, hd]
      · nlinarith [hpos x hx hle, show F x = U x - (i + 1 / 2) from rfl, hs.2, hs0, hd]
    obtain ⟨v, hv0, hv1, hv⟩ := hfib x hx hband
    obtain ⟨w, hw⟩ : ∃ w, D x P.height w = 1 :=
      surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x hx) (1 : ℝ)
    set a := D x U v + s * (D x P.sign v - D x U v)
    have ha : 0 < a := by
      show 0 < D x U v + s * (D x P.sign v - D x U v)
      rw [show D x P.sign v = 1 from hv1]
      nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (show 0 ≤ D x U v from hv)]
    intro p
    set c := ((show ℝ × ℝ from p).1 - (show ℝ × ℝ from p).2 *
      (D x U w + s * (D x P.sign w - D x U w))) / a
    refine ⟨c • v + (show ℝ × ℝ from p).2 • w, (hmix s x _).trans ?_⟩
    have hlin : ∀ f : N → ℝ, D x f (c • v + (show ℝ × ℝ from p).2 • w) =
        c * D x f v + (show ℝ × ℝ from p).2 * D x f w := fun f => by
      simp only [D, map_add, map_smul]; rfl
    refine Prod.ext ?_ ?_
    · simp only [hlin]
      have hca : c * a = (show ℝ × ℝ from p).1 - (show ℝ × ℝ from p).2 *
          (D x U w + s * (D x P.sign w - D x U w)) := div_mul_cancel₀ _ ha.ne'
      linear_combination hca
    · simp only [hlin, hw, show D x P.height v = 0 from hv0, mul_zero, zero_add, mul_one]
  -- so it is below some height
  obtain ⟨m, hm, htube⟩ : ∃ m > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, P.height x ≤ m →
      F x + s * (P.sign x - F x) = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (F y + s * (P.sign y - F y), P.height y)) x) := by
    set S := {p : ℝ × N | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (F y + p.1 * (P.sign y - F y), P.height y)) p.2)}
    set O := interior S
    set K := (Icc (0 : ℝ) 1 ×ˢ P.side) ∩
      {p : ℝ × N | F p.2 + p.1 * (P.sign p.2 - F p.2) = 0} ∩ Oᶜ
    have hK : IsCompact K := ((isCompact_Icc.prod P.isCompact_side).inter_right
      (isClosed_eq ((hF.continuous.comp continuous_snd).add (continuous_fst.mul
        ((hσ.continuous.comp continuous_snd).sub (hF.continuous.comp continuous_snd))))
        continuous_const)).inter_right isOpen_interior.isClosed_compl
    have hpos' : ∀ p ∈ K, 0 < P.height p.2 := fun p ⟨⟨⟨hs, hx⟩, h0⟩, hO⟩ =>
      lt_of_le_of_ne hx fun h => hO (mem_interior_iff_mem_nhds.2
        (eventually_surjective_mix hF hσ hh (hedge p.1 hs p.2 h.symm h0)))
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun s hs x hx _ h0 => by_contra fun hn =>
        (he.le ⟨⟨⟨hs, hx⟩, h0⟩,
          fun hO => hn (interior_subset (show (s, x) ∈ interior S from hO))⟩ : _)⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne (hh.continuous.comp continuous_snd).continuousOn
    exact ⟨P.height p₀.2 / 2, half_pos (hpos' p₀ hp₀),
      fun s hs x hx hle h0 => by_contra fun hn => by
      have : P.height p₀.2 ≤ P.height x :=
        hmin (a := (s, x)) ⟨⟨⟨hs, hx⟩, h0⟩,
          fun hO => hn (interior_subset (show (s, x) ∈ interior S from hO))⟩
      linarith [hpos' p₀ hp₀]⟩
  let κ : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t / m)
  have hκ : ContDiff ℝ ∞ κ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const m))
  have hκ0 : κ 0 = 1 := by simp [κ, Real.smoothTransition.zero_of_nonpos]
  have hκ1 : ∀ t, κ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hκm : ∀ t, m ≤ t → κ t = 0 := fun t ht =>
    sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by rwa [le_div_iff₀ hm, one_mul])).symm
  let q : N → ℝ := fun x => κ (P.height x) * (P.sign x - F x)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := (hκ.contMDiff.comp hh).mul (hσ.sub hF)
  have hqd : ∀ (τ : ℝ) x, ∃ c : ℝ, ∀ v : TangentSpace (𝓡 3) x,
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y + τ * q y, P.height y)) x v : ℝ × ℝ) =
      (D x U v + τ * κ (P.height x) * (D x P.sign v - D x U v) + c * D x P.height v,
        D x P.height v) := fun τ x => by
    refine ⟨τ * deriv κ (P.height x) * (P.sign x - F x), fun v => ?_⟩
    have h1 :=
      (((hκ.differentiable (by simp)) (P.height x)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp
      x (hmd hh x).hasMFDerivAt).mul ((hmd hσ x).hasMFDerivAt.sub (hmd hF x).hasMFDerivAt)
    have hA := ((hmd hF x).hasMFDerivAt.add (h1.const_smul τ)).congr_of_eventuallyEq
      (f₁ := fun y => F y + τ * q y) (Eventually.of_forall fun y => by simp [q, smul_eq_mul])
    refine (mfderiv_pair_apply hA.mdifferentiableAt (hmd hh x) v).trans (Prod.ext ?_ rfl)
    rw [hA.mfderiv, hFd x]
    show D x U v + τ * (κ (P.height x) * (D x P.sign v - D x U v) +
      (P.sign x - F x) * (D x P.height v * deriv κ (P.height x))) = _
    ring
  have hτreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ P.height x → F x + τ * q x = 0 →
      P.height x ≤ m →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y + τ * q y, P.height y)) x) := by
    intro τ hτ x hx h0 hle
    have h0' : F x + τ * κ (P.height x) * (P.sign x - F x) = 0 := by rwa [mul_assoc]
    have hs := htube (τ * κ (P.height x)) ⟨mul_nonneg hτ.1 (hκ1 _).1,
      mul_le_one₀ hτ.2 (hκ1 _).1 (hκ1 _).2⟩ x hx hle h0'
    obtain ⟨c, hc⟩ := hqd τ x
    intro p
    obtain ⟨v, hv⟩ := hs (((show ℝ × ℝ from p).1 - c * (show ℝ × ℝ from p).2,
      (show ℝ × ℝ from p).2) : ℝ × ℝ)
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 ((hmix _ x v).symm.trans hv)
    refine ⟨v, (hc v).trans (Prod.ext ?_ hv2)⟩
    show D x U v + τ * κ (P.height x) * (D x P.sign v - D x U v) + c * D x P.height v = _
    rw [show D x P.height v = _ from hv2, show D x U v + _ = _ from hv1]
    ring
  have hτone : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ P.height x → F x + τ * q x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => F y + τ * q y) x) := by
    intro τ hτ x hx h0
    rcases le_or_gt (P.height x) m with hle | hlt
    · intro t
      obtain ⟨v, hv⟩ := hτreg τ hτ x hx h0 hle ((show ℝ from t), (0 : ℝ))
      exact ⟨v, congrArg Prod.fst ((mfderiv_pair_apply
        ((hmd hF x).add ((mdifferentiableAt_const (c := τ)).mul (hmd hq x))) (hmd hh x)
          v).symm.trans
          hv)⟩
    have heq : (fun y => F y + τ * q y) =ᶠ[𝓝 x] F := by
      filter_upwards [hh.continuous.continuousAt.eventually (eventually_gt_nhds hlt)] with y hy
      simp [q, hκm _ hy.le]
    have hFx : F x = 0 := by simpa [q, hκm _ hlt.le] using h0
    rw [heq.mfderiv_eq, hFd]
    exact surjective_mfderiv_of_ne_zero (ht x hx i (sub_eq_zero.1 hFx)).1
  obtain ⟨e, -⟩ := exists_homeomorph_of_regular_family (f := P.height) (g := F) (q := q) hh
    P.isCompact_side hF hq hτone fun τ hτ x hx h0 =>
      hτreg τ hτ x hx.ge h0 (hx.le.trans hm.le)
  set g : N → ℝ := fun x => F x + q x
  have hgedge : ∀ x, P.height x = 0 → g x = P.sign x := fun x hx => by
    simp only [g, q, hx, hκ0, one_mul]
    ring
  have hg1 : (fun y => F y + 1 * q y) = g := funext fun y => by simp [g]
  let h : P.levelSlice U i ≃ₜ ↥(P.side ∩ g ⁻¹' {0}) := ((Homeomorph.setCongr
    (show P.levelSlice U i = {x | 0 ≤ P.height x ∧ F x = 0} by
      simp [levelSlice, F, sub_eq_zero])).trans e).trans (Homeomorph.setCongr rfl)
  refine ⟨g, ⟨hF.add hq, fun x hx h0 hd0 => ?_, fun x hx h0 => ?_,
    fun x hx => by rw [hgedge x hx], fun x hx => by rw [hgedge x hx], fun x hx => ⟨fun E => ?_⟩⟩,
    ⟨h⟩⟩
  · obtain ⟨v, hv⟩ := hτone 1 (right_mem_Icc.2 zero_le_one) x hx (by simpa [g] using h0) (1 : ℝ)
    rw [hg1, hd0] at hv
    exact zero_ne_one (show (0 : ℝ) = 1 from hv)
  · have := hτreg 1 (right_mem_Icc.2 zero_le_one) x hx.ge (by simpa [g] using h0)
      (hx.le.trans hm.le)
    rw [show (fun y => (F y + 1 * q y, P.height y)) = fun y =>
      (g y, P.height y) by simp [g]] at this
    exact surjective_mfderiv_swap_pair (hmd hh x) (hmd (hF.add hq) x) this
  · -- a sphere component would be one of the level
    have : CompactSpace ↥(P.levelSlice U i) :=
      isCompact_iff_compactSpace.1 (isCompact_levelSlice hU.continuous i)
    set S := P.side ∩ g ⁻¹' {0}
    set y := (h.symm ⟨x, hx⟩).1
    have hy : y ∈ P.levelSlice U i := (h.symm ⟨x, hx⟩).2
    have himg : h '' connectedComponent ⟨y, hy⟩ = connectedComponent ⟨x, hx⟩ := by
      rw [← connectedComponentIn_univ, h.image_connectedComponentIn (mem_univ _), image_univ,
        h.surjective.range_eq, connectedComponentIn_univ]
      exact congrArg connectedComponent (h.apply_symm_apply _)
    exact (hsf y hy).false ((((Homeomorph.setCongr (connectedComponentIn_eq_image hy)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans ((h.image _).trans
        (Homeomorph.setCongr himg))).trans (((IsEmbedding.subtypeVal.homeomorphImage _).trans
          (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)).trans E))

end Canon.Sutured.Piece

end
