import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Admissible widths of a sheet

Near the edge and the sheet the rounded cuts of small width are regular and their suture functions
transversal, as the sheet is transversal to the edge and to the sutures; so small widths are
admissible. Below an admissible width the cut height has no critical point, so every point there is
joined downwards to the edge or to the sheet.

## Main results

* `Canon.Sutured.Piece.exists_isAdmissibleWidth_family`: one width for a family of sheets
* `Canon.Sutured.Piece.IsSheet.exists_isAdmissibleWidth`
* `Canon.Sutured.Piece.IsAdmissibleWidth.inter_nonempty`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two functionals with a non-zero minor are jointly onto. -/
private theorem surjective_prod_of_minor {A B : E →L[ℝ] ℝ} {p q : E}
    (h : A p * B q - A q * B p ≠ 0) : Surjective (A.prod B) := fun ⟨a, b⟩ =>
  ⟨((a * B q - b * A q) / (A p * B q - A q * B p)) • p +
      ((b * A p - a * B p) / (A p * B q - A q * B p)) • q, by
    simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, smul_eq_mul, Prod.smul_mk,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;>
      ring⟩

/-- Near a pair of functionals that is onto, pairs are onto. -/
private theorem eventually_surjective_prod {X : Type*} [TopologicalSpace X] {A B : X → E →L[ℝ] ℝ}
    {x : X} (hA : ContinuousAt A x) (hB : ContinuousAt B x) (h : Surjective ((A x).prod (B x))) :
    ∀ᶠ y in 𝓝 x, Surjective ((A y).prod (B y)) := by
  obtain ⟨p, hp⟩ := h (1, 0)
  obtain ⟨q, hq⟩ := h (0, 1)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp hq
  have hc : ContinuousAt (fun y => A y p * B y q - A y q * B y p) x :=
    (((hA.clm_apply continuousAt_const).mul (hB.clm_apply continuousAt_const)).sub
      ((hA.clm_apply continuousAt_const).mul (hB.clm_apply continuousAt_const)))
  exact (hc.eventually_ne (by simp [hp.1, hp.2, hq.1, hq.2])).mono fun y hy =>
    surjective_prod_of_minor hy

end Linear

/-- In coordinates: near a point of the edge or the sheet the rounded cuts are regular and their
sutures transversal, uniformly in a parameter. Here `H` is the height, `S` the
sign and `U`, `V` the coordinates of the sheet map. -/
private theorem eventually_regular_cut {X : Type*} [TopologicalSpace X]
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsOpen T)
    {H S U V : X → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hH : ∀ s, ContDiffOn ℝ ∞ (H s) T) (hS : ∀ s, ContDiffOn ℝ ∞ (S s) T)
    (hU : ∀ s, ContDiffOn ℝ ∞ (U s) T) (hV : ∀ s, ContDiffOn ℝ ∞ (V s) T)
    (hnorm : ∀ s, ∀ z ∈ T, 0 ≤ H s z → U s z ^ 2 + V s z ^ 2 = 1)
    {z₀ : X × EuclideanSpace ℝ (Fin 3)}
    (cH : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (H z.1) z.2) z₀)
    (cH' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => H z.1 z.2) z₀)
    (cS : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (S z.1) z.2) z₀)
    (cS' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => S z.1 z.2) z₀)
    (cU : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (U z.1) z.2) z₀)
    (cU' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => U z.1 z.2) z₀)
    (cV : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (V z.1) z.2) z₀)
    (cV' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => V z.1 z.2) z₀)
    (hz₀ : z₀.2 ∈ T) (hH₀ : 0 ≤ H z₀.1 z₀.2) (h0 : H z₀.1 z₀.2 = 0 ∨ U z₀.1 z₀.2 = 1)
    (he : H z₀.1 z₀.2 = 0 → Surjective (fderiv ℝ (H z₀.1) z₀.2))
    (hes : H z₀.1 z₀.2 = 0 → S z₀.1 z₀.2 = 0 →
      Surjective ((fderiv ℝ (H z₀.1) z₀.2).prod (fderiv ℝ (S z₀.1) z₀.2)))
    (hs : U z₀.1 z₀.2 = 1 → Surjective (fderiv ℝ (V z₀.1) z₀.2))
    (her : H z₀.1 z₀.2 = 0 → U z₀.1 z₀.2 = 1 →
      Surjective ((fderiv ℝ (H z₀.1) z₀.2).prod (fderiv ℝ (V z₀.1) z₀.2)))
    (hrs : H z₀.1 z₀.2 = 0 → U z₀.1 z₀.2 = 1 → S z₀.1 z₀.2 = 0 →
      Surjective ((fderiv ℝ (H z₀.1) z₀.2).prod
        ((fderiv ℝ (S z₀.1) z₀.2).prod (fderiv ℝ (V z₀.1) z₀.2)))) :
    ∀ᶠ z in 𝓝 z₀, 0 < H z.1 z.2 → 0 < (U z.1 z.2 - 1) ^ 2 + V z.1 z.2 ^ 2 →
      fderiv ℝ (fun w => ((U z.1 w - 1) ^ 2 + V z.1 w ^ 2) * H z.1 w) z.2 ≠ 0 ∧
      (((U z.1 z.2 - 1) ^ 2 + V z.1 z.2 ^ 2) * S z.1 z.2 - H z.1 z.2 * V z.1 z.2 = 0 →
        Surjective ((fderiv ℝ (fun w => ((U z.1 w - 1) ^ 2 + V z.1 w ^ 2) * H z.1 w) z.2).prod
          (fderiv ℝ (fun w => ((U z.1 w - 1) ^ 2 + V z.1 w ^ 2)
            * S z.1 w - H z.1 w * V z.1 w) z.2))) := by
  set G : X → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun s w => (U s w - 1) ^ 2 + V s w ^ 2 with hGdef
  have hG : ∀ s, ContDiffOn ℝ ∞ (G s) T := fun s =>
    (((hU s).sub contDiffOn_const).pow 2).add ((hV s).pow 2)
  set C : X → EuclideanSpace ℝ (Fin 3) → ℝ := fun s w => G s w * H s w with hCdef
  set R : X → EuclideanSpace ℝ (Fin 3) → ℝ := fun s w => G s w * S s w - H s w * V s w with hRdef
  have hd : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffOn ℝ ∞ f T →
      ∀ z ∈ T, HasFDerivAt f (fderiv ℝ f z) z := fun hf z hz =>
    ((hf.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dH := fun s => hd (hH s)
  have dS := fun s => hd (hS s)
  have dU := fun s => hd (hU s)
  have dV := fun s => hd (hV s)
  have dG := fun s => hd (hG s)
  have fC : ∀ s, ∀ z ∈ T, fderiv ℝ (C s) z = G s z • fderiv ℝ (H s) z + H s z • fderiv ℝ (G s) z :=
    fun s z hz => ((dG s z hz).mul (dH s z hz)).fderiv
  have fR : ∀ s, ∀ z ∈ T, fderiv ℝ (R s) z = (G s z • fderiv ℝ (S s) z + S s z • fderiv ℝ (G s) z) -
      (H s z • fderiv ℝ (V s) z + V s z • fderiv ℝ (H s) z) :=
    fun s z hz => (((dG s z hz).mul (dS s z hz)).sub ((dH s z hz).mul (dV s z hz))).fderiv
  have hTmem : ∀ᶠ z in 𝓝 z₀, z.2 ∈ T := continuousAt_snd.eventually (hT.mem_nhds hz₀)
  have cG' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => G z.1 z.2) z₀ :=
    ((cU'.sub continuousAt_const).pow 2).add (cV'.pow 2)
  have cG : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (G z.1) z.2) z₀ := by
    have hc : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) =>
        (2 * (U z.1 z.2 - 1)) • fderiv ℝ (U z.1) z.2 +
          (2 * V z.1 z.2) • fderiv ℝ (V z.1) z.2) z₀ :=
      ((continuousAt_const.mul (cU'.sub continuousAt_const)).smul cU).add
        ((continuousAt_const.mul cV').smul cV)
    refine hc.congr (hTmem.mono fun z hz => ?_)
    have h := (((dU z.1 z.2 hz).sub_const 1).pow 2).add ((dV z.1 z.2 hz).pow 2)
    refine ContinuousLinearMap.ext fun p => ?_
    show _ = fderiv ℝ (G z.1) z.2 p
    rw [show fderiv ℝ (G z.1) z.2 = _ from h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, Nat.add_one_sub_one, pow_one, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
  have cC : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (C z.1) z.2) z₀ :=
    ((cG'.smul cH).add (cH'.smul cG)).congr (hTmem.mono fun z hz => (fC z.1 z.2 hz).symm)
  have cR : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (R z.1) z.2) z₀ :=
    (((cG'.smul cS).add (cS'.smul cG)).sub ((cH'.smul cV).add (cV'.smul cH))).congr
      (hTmem.mono fun z hz => (fR z.1 z.2 hz).symm)
  have cR' : ContinuousAt (fun z : X × EuclideanSpace ℝ (Fin 3) => R z.1 z.2) z₀ :=
    (cG'.mul cS').sub (cH'.mul cV')
  by_cases hU₀ : U z₀.1 z₀.2 = 1
  swap
  · -- near the edge, off the sheet
    have hH0 : H z₀.1 z₀.2 = 0 := h0.resolve_right hU₀
    have hG0 : G z₀.1 z₀.2 ≠ 0 := fun h => hU₀ (by
      nlinarith [sq_nonneg (U z₀.1 z₀.2 - 1), sq_nonneg (V z₀.1 z₀.2), h])
    have hCs : Surjective (fderiv ℝ (C z₀.1) z₀.2) := fun t => by
      obtain ⟨p, hp⟩ := he hH0 (t / G z₀.1 z₀.2)
      exact ⟨p, by simp [fC z₀.1 z₀.2 hz₀, hH0, hp, mul_div_cancel₀ _ hG0]⟩
    have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℝ (C z.1) z.2 ≠ 0 := cC.eventually_ne fun h => by
      obtain ⟨p, hp⟩ := hCs 1
      simp [h] at hp
    by_cases hS0 : S z₀.1 z₀.2 = 0
    · have hCR : Surjective ((fderiv ℝ (C z₀.1) z₀.2).prod (fderiv ℝ (R z₀.1) z₀.2)) :=
        fun ⟨a, b⟩ => by
        obtain ⟨p, hp⟩ :=
          hes hH0 hS0 (a / G z₀.1 z₀.2, (b + V z₀.1 z₀.2 * (a / G z₀.1 z₀.2)) / G z₀.1 z₀.2)
        simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
        refine ⟨p, ?_⟩
        simp only [ContinuousLinearMap.prod_apply, fC z₀.1 z₀.2 hz₀, fR z₀.1 z₀.2 hz₀, hH0,
          hS0, zero_smul,
          add_zero, zero_add, _root_.sub_apply, _root_.smul_apply,
          smul_eq_mul, hp.1, hp.2, Prod.mk.injEq]
        constructor <;> field_simp
        ring
      filter_upwards [h1, eventually_surjective_prod cC cR hCR] with z hz hz' _ _
      exact ⟨hz, fun _ => hz'⟩
    · have hR0 : ∀ᶠ z in 𝓝 z₀, R z.1 z.2 ≠ 0 := cR'.eventually_ne (by simp [hRdef, hH0, hG0, hS0])
      filter_upwards [h1, hR0] with z hz hz' _ _
      exact ⟨hz, fun h => absurd h hz'⟩
  -- near the sheet
  have hV₀ : V z₀.1 z₀.2 = 0 := by nlinarith [hnorm z₀.1 z₀.2 hz₀ hH₀, hU₀]
  have hUpos : ∀ᶠ z in 𝓝 z₀, (0 : ℝ) < U z.1 z.2 :=
    cU'.eventually (lt_mem_nhds (show (0 : ℝ) < U z₀.1 z₀.2 by rw [hU₀]; exact one_pos))
  -- where the height is positive the differential of `G` is a multiple of that of `V`
  have hkey : ∀ᶠ z in 𝓝 z₀, 0 < H z.1 z.2 → 0 < G z.1 z.2 → 0 < U z.1 z.2 ∧ V z.1 z.2 ≠ 0 ∧
      G z.1 z.2 = 2 * V z.1 z.2 * V z.1 z.2 / (1 + U z.1 z.2) ∧
        fderiv ℝ (G z.1) z.2 = (2 * V z.1 z.2 / U z.1 z.2) • fderiv ℝ (V z.1) z.2 := by
    filter_upwards [hUpos, hTmem] with z hu hz hh hg
    have hn := hnorm z.1 z.2 hz hh.le
    have hev : (fun w => U z.1 w ^ 2 + V z.1 w ^ 2) =ᶠ[𝓝 z.2] fun _ => (1 : ℝ) := by
      filter_upwards [hT.mem_nhds hz,
        ((hH z.1).continuousOn.continuousAt (hT.mem_nhds hz)).eventually (lt_mem_nhds hh)]
          with w hw hw'
      exact hnorm z.1 w hw hw'.le
    have hzero := (((dU z.1 z.2 hz).pow 2).add ((dV z.1 z.2 hz).pow 2)).fderiv.symm.trans
      (hev.fderiv_eq.trans (fderiv_const_apply 1))
    have hG' := (((dU z.1 z.2 hz).sub_const 1).pow 2).add ((dV z.1 z.2 hz).pow 2)
    refine ⟨hu, fun hv => ?_, ?_, ContinuousLinearMap.ext fun p => ?_⟩
    · have hu1 : U z.1 z.2 = 1 := by nlinarith [hn, hv, hu]
      simp [hGdef, hv, hu1] at hg
    · have : 1 + U z.1 z.2 ≠ 0 := by linarith
      rw [eq_div_iff this]
      simp only [hGdef]
      nlinarith [hn]
    · have h' := DFunLike.congr_fun hzero p
      simp only [Nat.add_one_sub_one, pow_one, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h'
      rw [show fderiv ℝ (G z.1) z.2 = _ from hG'.fderiv]
      simp only [Nat.add_one_sub_one, pow_one, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (U z.1 z.2 - 1) * h'
  by_cases hH0 : H z₀.1 z₀.2 = 0
  swap
  · -- inside the sheet
    have hpos : 0 < H z₀.1 z₀.2 := hH₀.lt_of_ne' hH0
    obtain ⟨p, hp⟩ := hs hU₀ 1
    have hc : ContinuousAt (fun z => 2 * V z.1 z.2 / (1 + U z.1 z.2) * fderiv ℝ (H z.1) z.2 p +
        2 * H z.1 z.2 / U z.1 z.2 * fderiv ℝ (V z.1) z.2 p) z₀ :=
      (((continuousAt_const.mul cV').div (continuousAt_const.add cU') (by norm_num [hU₀])).mul
        (cH.clm_apply continuousAt_const)).add
        (((continuousAt_const.mul cH').div cU' (by simp [hU₀])).mul
          (cV.clm_apply continuousAt_const))
    have hb : ContinuousAt (fun z => 2 * V z.1 z.2 / (1 + U z.1 z.2) * S z.1 z.2 - H z.1 z.2) z₀ :=
      (((continuousAt_const.mul cV').div (continuousAt_const.add cU') (by norm_num [hU₀])).mul
        cS').sub cH'
    filter_upwards [hc.eventually_ne (show _ ≠ (0 : ℝ) by simp [hU₀, hV₀, hp, hH0]),
      hb.eventually_ne (show _ ≠ (0 : ℝ) by simp [hV₀, hH0]), hkey,
        hTmem] with z hz hzb hk hzT hh hg
    obtain ⟨hu, hv, hGe, hdG⟩ := hk hh hg
    have hu' : 1 + U z.1 z.2 ≠ 0 := by linarith
    refine ⟨fun h0' => hz ?_, fun h => absurd h ?_⟩
    · have h' := DFunLike.congr_fun h0' p
      rw [fC z.1 z.2 hzT, hdG] at h'
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        _root_.zero_apply] at h'
      refine (mul_eq_zero.1 (?_ : V z.1 z.2 * _ = 0)).resolve_left hv
      rw [hGe] at h'
      linear_combination h'
    · show G z.1 z.2 * S z.1 z.2 - H z.1 z.2 * V z.1 z.2 ≠ 0
      rw [hGe, show 2 * V z.1 z.2 * V z.1 z.2 / (1 + U z.1 z.2) * S z.1 z.2 - H z.1 z.2
        * V z.1 z.2 =
        V z.1 z.2 * (2 * V z.1 z.2 / (1 + U z.1 z.2) * S z.1 z.2 - H z.1 z.2) by ring]
      exact mul_ne_zero hv hzb
  -- at the rim
  have hHV := eventually_surjective_prod cH cV (her hH0 hU₀)
  have h1 : ∀ᶠ z in 𝓝 z₀, 0 < H z.1 z.2 → 0 < G z.1 z.2 → fderiv ℝ (C z.1) z.2 ≠ 0 := by
    filter_upwards [hHV, hkey, hTmem] with z hz hk hzT hh hg h0'
    obtain ⟨hu, hv, hGe, hdG⟩ := hk hh hg
    obtain ⟨p, hp⟩ := hz (1, 0)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
    have h' := DFunLike.congr_fun h0' p
    simp [fC z.1 z.2 hzT, hdG, hp.1, hp.2] at h'
    exact hg.ne' h'
  by_cases hS0 : S z₀.1 z₀.2 = 0
  · have h3 : ∀ᶠ z in 𝓝 z₀,
        Surjective
          ((fderiv ℝ (H z.1) z.2).prod ((fderiv ℝ (S z.1) z.2).prod (fderiv ℝ (V z.1) z.2))) := by
      set L : X × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
        fun z => (fderiv ℝ (H z.1) z.2).prod ((fderiv ℝ (S z.1) z.2).prod (fderiv ℝ (V z.1) z.2))
      have hLc : ContinuousAt L z₀ := by
        refine continuousAt_clm_apply.2 fun p => ?_
        exact (cH.clm_apply continuousAt_const).prodMk
          ((cS.clm_apply continuousAt_const).prodMk (cV.clm_apply continuousAt_const))
      have hbij : Bijective (L z₀) :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L z₀).toLinearMap)
          (by simp)).2 (hrs hH0 hU₀ hS0), hrs hH0 hU₀ hS0⟩
      have hmem := hLc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds
        (⟨ContinuousLinearEquiv.ofBijective (L z₀) (LinearMap.ker_eq_bot.2 hbij.1)
          (LinearMap.range_eq_top.2 hbij.2), rfl⟩ : L z₀ ∈ range _))
      exact hmem.mono fun z ⟨e, he'⟩ => show Surjective (L z) by rw [← he']; exact e.surjective
    filter_upwards [h1, h3, hkey, hTmem] with z hz1 hz hk hzT hh hg
    obtain ⟨hu, hv, hGe, hdG⟩ := hk hh hg
    have hgz : G z.1 z.2 ≠ 0 := hg.ne'
    refine ⟨hz1 hh hg, fun _ ⟨a, b⟩ => ?_⟩
    obtain ⟨p, hp⟩ := hz (a / G z.1 z.2, (b + V z.1 z.2 * (a / G z.1 z.2)) / G z.1 z.2, 0)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
    refine ⟨p, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq]
    rw [show fderiv ℝ (fun w => G z.1 w * H z.1 w) z.2 = _ from fC z.1 z.2 hzT,
      show fderiv ℝ (fun w => G z.1 w * S z.1 w - H z.1 w * V z.1 w) z.2 = _
        from fR z.1 z.2 hzT, hdG]
    simp only [_root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hp.1, hp.2.1, hp.2.2, mul_zero, add_zero,
      zero_add]
    constructor <;> field_simp
    ring
  · obtain ⟨p, hp⟩ := her hH0 hU₀ (1, 0)
    obtain ⟨q, hq⟩ := her hH0 hU₀ (0, 1)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp hq
    set A : X × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z => fderiv ℝ (H z.1) z.2 + (2 * S z.1 z.2 / U z.1 z.2) • fderiv ℝ (V z.1) z.2 with hAdef
    set B : X × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z => (2 * V z.1 z.2 / (1 + U z.1 z.2)) • fderiv ℝ (S z.1) z.2 +
        (2 * S z.1 z.2 / (U z.1 z.2 * (1 + U z.1 z.2))) • fderiv ℝ (V z.1) z.2 - fderiv ℝ (H z.1)
          z.2 with hBdef
    have hA : ContinuousAt A z₀ :=
      cH.add (((continuousAt_const.mul cS').div cU' (by simp [hU₀])).smul cV)
    have hB : ContinuousAt B z₀ :=
      ((((continuousAt_const.mul cV').div (continuousAt_const.add cU') (by norm_num [hU₀])).smul
        cS).add (((continuousAt_const.mul cS').div (cU'.mul (continuousAt_const.add cU'))
          (by norm_num [hU₀])).smul cV)).sub cH
    have hAB : Surjective ((A z₀).prod (B z₀)) := surjective_prod_of_minor (p := p) (q := q) (by
      simp only [hAdef, hBdef, _root_.add_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul, hp.1, hp.2, hq.1, hq.2, hU₀, hV₀]
      ring_nf
      simpa using hS0)
    filter_upwards [h1, eventually_surjective_prod hA hB hAB, hkey, hTmem] with z hz1 hz hk hzT hh
      hg
    obtain ⟨hu, hv, hGe, hdG⟩ := hk hh hg
    have hgz : G z.1 z.2 ≠ 0 := hg.ne'
    refine ⟨hz1 hh hg, fun hzero ⟨a, b⟩ => ?_⟩
    obtain ⟨r, hr⟩ := hz (a / G z.1 z.2, b / V z.1 z.2)
    simp only [hAdef, hBdef, ContinuousLinearMap.prod_apply, Prod.mk.injEq,
      _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul] at hr
    have hu' : 1 + U z.1 z.2 ≠ 0 := by linarith
    have hh' : H z.1 z.2 = 2 * V z.1 z.2 / (1 + U z.1 z.2) * S z.1 z.2 := by
      have : G z.1 z.2 * S z.1 z.2 = H z.1 z.2 * V z.1 z.2 := sub_eq_zero.1 hzero
      rw [hGe] at this
      field_simp at this ⊢
      nlinarith [this]
    refine ⟨r, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq]
    rw [show fderiv ℝ (fun w => G z.1 w * H z.1 w) z.2 = _ from fC z.1 z.2 hzT,
      show fderiv ℝ (fun w => G z.1 w * S z.1 w - H z.1 w * V z.1 w) z.2 = _
        from fR z.1 z.2 hzT, hdG]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [← mul_div_cancel₀ a hgz, ← hr.1, ← mul_div_cancel₀ b hv, ← hr.2, hh', hGe]
    constructor <;> field_simp
    ring

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {φ : N → ℂ}

/-- The cut height is continuous. -/
theorem continuous_cutHeight (hφ : Continuous φ) (ε : ℝ) :
    Continuous (P.cutHeight φ ε) :=
  (((Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul P.continuous_height).sub
    continuous_const)

/-- The gauge is smooth. -/
theorem contMDiff_cutGauge (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutGauge φ) := by
  have h : cutGauge φ = (fun z : ℂ => (z.re - 1) * (z.re - 1) + z.im * z.im) ∘ φ :=
    funext fun x => by
    simp [cutGauge, Complex.normSq_apply]
  rw [h]
  exact ((((Complex.reCLM.contDiff.sub contDiff_const).mul
    (Complex.reCLM.contDiff.sub contDiff_const)).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).contMDiff).comp hφ

/-- The cut height is smooth. -/
theorem contMDiff_cutHeight (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (ε : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ ε) :=
  ((contMDiff_cutGauge hφ).mul P.isCompactSide.contMDiff).sub contMDiff_const

/-- The suture function of the cut is smooth. -/
theorem contMDiff_cutSign (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutSign φ) :=
  ((contMDiff_cutGauge hφ).mul P.contMDiff_sign).sub
    (P.isCompactSide.contMDiff.mul (Complex.imCLM.contDiff.contMDiff.comp hφ))

end Piece

section Chart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Surjectivity of a differential, read in a chart. -/
theorem surjective_mfderiv_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : N) {F : N → V} {y : N} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source)
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F y) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F y) ↔
      Surjective (fderiv ℝ (F ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin 3)) x₀ y)) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have he : e.symm.MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) :=
    (mdifferentiable_chart x₀).symm
  have hey : e y ∈ e.symm.source := e.map_source hy
  have hc := mfderiv_comp (e y) (by rwa [e.left_inv hy] : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F
    (e.symm (e y))) (he.mdifferentiableAt hey)
  rw [mfderiv_eq_fderiv, e.left_inv hy] at hc
  rw [hc]
  exact ⟨fun h => h.comp (he.mfderiv_bijective hey).2, fun h t => let ⟨_, hq⟩ := h t; ⟨_, hq⟩⟩

/-- For functions to the line, to be onto is to be non-zero. -/
private theorem surjective_of_ne_zero {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (h : A ≠ 0) :
    Surjective A := fun t => by
  obtain ⟨p, hp⟩ : ∃ p, A p ≠ 0 := by
    by_contra! hall
    exact h (ContinuousLinearMap.ext hall)
  exact ⟨(t / A p) • p, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp]⟩

/-- Near a point where two functions are jointly submersive they are so. -/
theorem eventually_surjective_mfderiv_prod {f g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    ∀ᶠ y in 𝓝 x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, g z)) y) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hsm : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := fun hf => contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)))
  have hcont : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousAt (fderiv ℝ (f ∘ e.symm)) (e x) := fun hf =>
    ((hsm hf).continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds (e.map_source hxe))
  have hpair : ∀ z ∈ e.target, fderiv ℝ ((fun z => (f z, g z)) ∘ e.symm) z =
      (fderiv ℝ (f ∘ e.symm) z).prod (fderiv ℝ (g ∘ e.symm) z) := fun z hz =>
    (((hsm hf).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).fderiv_prodMk
      (((hsm hg).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
  have hmd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, g z)) y :=
    fun y => (hf.prodMk_space hg y).mdifferentiableAt (by simp)
  have h0 := (surjective_mfderiv_iff x hxe (hmd x)).1 h
  rw [hpair _ (e.map_source hxe)] at h0
  filter_upwards [(e.continuousAt hxe).eventually
    (eventually_surjective_prod (hcont hf) (hcont hg) h0), e.open_source.mem_nhds hxe] with y hy hye
  refine (surjective_mfderiv_iff x hye (hmd y)).2 ?_
  rwa [hpair _ (e.map_source hye)]

variable {P : Piece N} {φ : N → ℂ}

/-- The slices of a map smooth in a parameter are continuous with their derivatives, read in a
chart. -/
private theorem continuousAt_slice_chart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × N → W} (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ F) (L : W →L[ℝ] ℝ) {I : Set ℝ}
      (s : I) {x : N}
    {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).target) :
    ContinuousAt (fun z : I × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (fun w => L (F ((z.1 : ℝ), (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm w))) z.2)
      (s, y) ∧
    ContinuousAt (fun z : I × EuclideanSpace ℝ (Fin 3) =>
      L (F ((z.1 : ℝ), (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm z.2))) (s, y) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  set T : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := univ ×ˢ e.target
  have hT : IsOpen T := isOpen_univ.prod e.open_target
  set f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun z => L (F (z.1, e.symm z.2))
  have hf : ContDiffOn ℝ ∞ f T := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact L.contDiff.contMDiff.comp_contMDiffOn (hF.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x)).comp contDiff_snd.contMDiff.contMDiffOn
          fun z hz => hz.2)))
  have hc : ContinuousAt (fun z : I × EuclideanSpace ℝ (Fin 3) => ((z.1 : ℝ), z.2)) (s, y) :=
    (by fun_prop : Continuous fun z : I × EuclideanSpace ℝ (Fin 3) => ((z.1 : ℝ), z.2)).continuousAt
  refine ⟨?_, (hf.continuousOn.continuousAt (hT.mem_nhds ⟨trivial, hy⟩)).comp_of_eq hc rfl⟩
  have h1 := (((hf.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
    (hT.mem_nhds ⟨trivial, hy⟩)).comp_of_eq hc rfl).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
  refine h1.congr ?_
  filter_upwards [continuousAt_snd.eventually (e.open_target.mem_nhds hy)] with z hz
  exact (((hf.contDiffAt (hT.mem_nhds (x := ((z.1 : ℝ), z.2)) ⟨trivial, hz⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp z.2
      ((hasFDerivAt_const (z.1 : ℝ) z.2).prodMk (hasFDerivAt_id z.2))).fderiv.symm

/-- Near a point of the edge or the sheet the rounded cuts are regular and their sutures
transversal, uniformly in the sheets of a smooth family. -/
private theorem eventually_regular {P : ℝ → Piece N} {Φ : ℝ → N → ℂ} {I : Set ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).height p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).sign p.2)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2)
    (hs : ∀ s ∈ I, (P s).IsSheet (Φ s)) {s₀ : I} {x : N} (hx : 0 ≤ (P s₀).height x)
    (h0 : (P s₀).height x = 0 ∨ Φ s₀ x = 1) :
    ∀ᶠ p in 𝓝 (s₀, x), 0 < (P p.1).height p.2 → 0 < Piece.cutGauge (Φ p.1) p.2 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
          ((P p.1).cutHeight (Φ p.1) (Piece.cutGauge (Φ p.1) p.2 * (P p.1).height p.2)) p.2 ≠ 0 ∧
      ((P p.1).cutSign (Φ p.1) p.2 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => ((P p.1).cutHeight (Φ p.1) (Piece.cutGauge (Φ p.1) p.2 * (P p.1).height p.2) z,
          (P p.1).cutSign (Φ p.1) z)) p.2)) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x with hedef
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hsm : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    fun hf => contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)))
  have hU : ∀ s : I, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Φ s y).re := fun s =>
    Complex.reCLM.contDiff.contMDiff.comp (hs s s.2).contMDiff
  have hV : ∀ s : I, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Φ s y).im := fun s =>
    Complex.imCLM.contDiff.contMDiff.comp (hs s s.2).contMDiff
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f y :=
    fun hf y => (hf y).mdifferentiableAt (by simp)
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ z ∈ e.target,
      DifferentiableAt ℝ (f ∘ e.symm) z := fun hf z hz =>
    ((hsm hf).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hex : e.symm (e x) = x := e.left_inv hxe
  have hone : (Φ s₀ x).re = 1 → Φ s₀ x = 1 := fun h => by
    have hn := (hs s₀ s₀.2).norm_eq_one x hx
    have h2 : (Φ s₀ x).re * (Φ s₀ x).re + (Φ s₀ x).im * (Φ s₀ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    exact Complex.ext h (mul_self_eq_zero.1 (by rw [h] at h2; linarith))
  have key := eventually_regular_cut (H := fun (s : I) => (P s).height ∘ e.symm)
    (S := fun (s : I) => (P s).sign ∘ e.symm)
    (U := fun (s : I) z => (Φ s (e.symm z)).re) (V := fun (s : I) z => (Φ s (e.symm z)).im)
    e.open_target (fun s => hsm (P s).isCompactSide.contMDiff)
    (fun s => hsm (P s).contMDiff_sign)
    (fun s => hsm (hU s)) (fun s => hsm (hV s))
    (fun s z _ hz => by
      have hn := (hs s s.2).norm_eq_one _ hz
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow])
    (z₀ := (s₀, e x))
    (continuousAt_slice_chart hH (.id ℝ ℝ) s₀ (e.map_source hxe)).1
    (continuousAt_slice_chart hH (.id ℝ ℝ) s₀ (e.map_source hxe)).2
    (continuousAt_slice_chart hS (.id ℝ ℝ) s₀ (e.map_source hxe)).1
    (continuousAt_slice_chart hS (.id ℝ ℝ) s₀ (e.map_source hxe)).2
    (continuousAt_slice_chart hΦ Complex.reCLM s₀ (e.map_source hxe)).1
    (continuousAt_slice_chart hΦ Complex.reCLM s₀ (e.map_source hxe)).2
    (continuousAt_slice_chart hΦ Complex.imCLM s₀ (e.map_source hxe)).1
    (continuousAt_slice_chart hΦ Complex.imCLM s₀ (e.map_source hxe)).2
    (e.map_source hxe) (by simpa [hex] using hx)
    (by simpa [hex] using h0.imp_right fun h => by rw [h, Complex.one_re]) ?_ ?_ ?_ ?_ ?_
  · have hc : ContinuousAt (fun p : I × N => (p.1, e p.2)) (s₀, x) :=
      continuousAt_fst.prodMk ((e.continuousAt hxe).comp_of_eq continuousAt_snd rfl)
    filter_upwards [hc.eventually key, continuousAt_snd.eventually (e.open_source.mem_nhds hxe)]
      with ⟨s, y⟩ hy hye hh hg
    have hey : e y ∈ e.target := e.map_source hye
    have hyy : e.symm (e y) = y := e.left_inv hye
    have hC : fderiv ℝ
      (((P s).cutHeight (Φ s) (Piece.cutGauge (Φ s) y * (P s).height y)) ∘ e.symm) (e y) =
        fderiv ℝ (fun w => ((((Φ s) (e.symm w)).re - 1) ^ 2 + ((Φ s) (e.symm w)).im ^ 2) *
          (P s).height (e.symm w)) (e y) := by
      rw [show (P s).cutHeight (Φ s) (Piece.cutGauge (Φ s) y * (P s).height y) ∘ e.symm = fun w =>
        ((((Φ s) (e.symm w)).re - 1) ^ 2 + ((Φ s) (e.symm w)).im ^ 2) * (P s).height (e.symm w) -
          Piece.cutGauge (Φ s) y * (P s).height y from funext fun w => by
            simp [Piece.cutHeight, Piece.cutGauge, Complex.normSq_apply, sq], fderiv_sub_const]
    have hR : fderiv ℝ ((P s).cutSign (Φ s) ∘ e.symm) (e y) =
        fderiv ℝ (fun w => ((((Φ s) (e.symm w)).re - 1) ^ 2 + ((Φ s) (e.symm w)).im ^ 2) *
          (P s).sign (e.symm w) - (P s).height (e.symm w) * ((Φ s) (e.symm w)).im) (e y) := by
      refine congrArg (fun f => fderiv ℝ f (e y)) (funext fun w => ?_)
      simp [Piece.cutSign, Piece.cutGauge, Complex.normSq_apply, sq]
    obtain ⟨h1, h2⟩ := hy (by simpa [hyy] using hh)
      (by simpa [hyy, Piece.cutGauge, Complex.normSq_apply, sq] using hg)
    have hc := Piece.contMDiff_cutHeight (P := P s) (hs s s.2).contMDiff
      (Piece.cutGauge (Φ s) y * (P s).height y)
    have hsg := Piece.contMDiff_cutSign (P := P s) (hs s s.2).contMDiff
    refine ⟨fun hd0 => ?_, fun hzero => ?_⟩
    · obtain ⟨p, hp⟩ := (surjective_mfderiv_iff x hye (hmd hc y)).2
        (hC ▸ surjective_of_ne_zero h1) 1
      rw [hd0] at hp
      exact zero_ne_one (show (0 : ℝ) = 1 from hp)
    · refine (surjective_mfderiv_iff x hye (hmd (hc.prodMk_space hsg) y)).2 ?_
      rw [show (fun z => ((P s).cutHeight (Φ s) (Piece.cutGauge (Φ s) y * (P s).height y) z,
        (P s).cutSign (Φ s) z)) ∘
          e.symm = fun w =>
            (((P s).cutHeight (Φ s) (Piece.cutGauge (Φ s) y * (P s).height y) ∘ e.symm) w,
            ((P s).cutSign (Φ s) ∘ e.symm) w) from rfl,
              (hd hc _ hey).fderiv_prodMk (hd hsg _ hey), hC, hR]
      exact h2 (by simpa [hyy, Piece.cutSign, Piece.cutGauge, Complex.normSq_apply, sq]
        using hzero)
  all_goals intro a
  · refine (surjective_mfderiv_iff x hxe (hmd (P s₀).isCompactSide.contMDiff x)).1 ?_
    refine surjective_of_ne_zero ((P s₀).isCompactSide.regular x ?_)
    simpa [hex] using a
  · intro b
    rw [← (hd (P s₀).isCompactSide.contMDiff _ (e.map_source hxe)).fderiv_prodMk
      (hd (P s₀).contMDiff_sign _ (e.map_source hxe))]
    exact (surjective_mfderiv_iff x hxe (hmd ((P s₀).isCompactSide.contMDiff.prodMk_space
      (P s₀).contMDiff_sign) x)).1 ((P s₀).transverse x (by simpa [hex] using a)
        (by simp [show (P s₀).sign x = 0 by simpa [hex] using b]))
  · exact (surjective_mfderiv_iff x hxe (hmd (hV s₀) x)).1
      (surjective_of_ne_zero ((hs s₀ s₀.2).regular x hx (hone (by simpa [hex] using a))))
  · intro b
    have hH := hd (P s₀).isCompactSide.contMDiff _ (e.map_source hxe)
    show Surjective ((fderiv ℝ ((P s₀).height ∘ e.symm) (e x)).prod
      (fderiv ℝ ((fun y => (Φ s₀ y).im) ∘ e.symm) (e x)))
    rw [← hH.fderiv_prodMk (hd (hV s₀) _ (e.map_source hxe))]
    exact (surjective_mfderiv_iff x hxe
      (hmd ((P s₀).isCompactSide.contMDiff.prodMk_space (hV s₀)) x)).1
      ((hs s₀ s₀.2).transverse x (by simpa [hex] using a) (hone (by simpa [hex] using b)))
  · intro b c
    have hH := hd (P s₀).isCompactSide.contMDiff _ (e.map_source hxe)
    have hS := hd (P s₀).contMDiff_sign _ (e.map_source hxe)
    have hV' := hd (hV s₀) _ (e.map_source hxe)
    show Surjective ((fderiv ℝ ((P s₀).height ∘ e.symm) (e x)).prod
      ((fderiv ℝ ((P s₀).sign ∘ e.symm)
      (e x)).prod (fderiv ℝ ((fun y => (Φ s₀ y).im) ∘ e.symm) (e x))))
    rw [← hS.fderiv_prodMk hV', ← hH.fderiv_prodMk (hS.prodMk hV')]
    exact (surjective_mfderiv_iff x hxe (hmd ((P s₀).isCompactSide.contMDiff.prodMk_space
      ((P s₀).contMDiff_sign.prodMk_space (hV s₀))) x)).1
        ((hs s₀ s₀.2).transverse_sutures x (by simpa [hex] using a)
        (by simpa [hex] using c) (hone (by simpa [hex] using b)))

end Chart

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N) {φ : N → ℂ}

/-- The cut misses the edge and the sheet. -/
theorem cutHeight_nonneg_subset {ε : ℝ} (hε : 0 < ε) :
    {x | 0 ≤ P.cutHeight φ ε x} ⊆ {x | 0 < P.height x} \ P.sheet φ := fun x hx => by
  have h : 0 < cutGauge φ x * P.height x :=
    hε.trans_le (sub_nonneg.1 (show 0 ≤ cutGauge φ x * P.height x - ε from hx))
  refine ⟨pos_of_mul_pos_right h (Complex.normSq_nonneg _), fun hs => ?_⟩
  simp [cutGauge, hs.2] at h

variable {P}

/-- Smaller widths are admissible. -/
theorem IsAdmissibleWidth.mono {ε δ : ℝ} (h : P.IsAdmissibleWidth φ ε) (hδ : δ ∈ Ioc 0 ε) :
    P.IsAdmissibleWidth φ δ :=
  ⟨hδ.1, fun γ hγ => h.2 γ ⟨hγ.1, hγ.2.trans hδ.2⟩⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- The sheets of a smooth family over a compact set of parameters have one admissible width, as
small as we like. -/
theorem exists_isAdmissibleWidth_family [T2Space N] {P : ℝ → Piece N} {Φ : ℝ → N → ℂ} {I : Set ℝ}
    (hI : IsCompact I) {L : Set N} (hL : IsCompact L) (hPL : ∀ s ∈ I, (P s).side ⊆ L)
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).height p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).sign p.2)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2)
    (hs : ∀ s ∈ I, (P s).IsSheet (Φ s)) {η : ℝ} (hη : 0 < η) :
    ∃ ε ≤ η, 0 < ε ∧ ∀ s ∈ I, (P s).IsAdmissibleWidth (Φ s) ε := by
  set W : Set (I × N) := interior {p | 0 < (P p.1).height p.2 → 0 < cutGauge (Φ p.1) p.2 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((P p.1).cutHeight (Φ p.1)
      (cutGauge (Φ p.1) p.2 * (P p.1).height p.2)) p.2 ≠ 0 ∧
      ((P p.1).cutSign (Φ p.1) p.2 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z =>
        ((P p.1).cutHeight (Φ p.1) (cutGauge (Φ p.1) p.2 * (P p.1).height p.2) z,
          (P p.1).cutSign (Φ p.1) z)) p.2))}
  set u : I × N → ℝ := fun p => cutGauge (Φ p.1) p.2 * (P p.1).height p.2
  have hu : Continuous u := by
    have h1 : Continuous fun p : I × N => Φ p.1 p.2 :=
      hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact ((Complex.continuous_normSq.comp (h1.sub continuous_const)).mul
      (hH.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have hPc : IsCompact {p : I × N | p.2 ∈ (P p.1).side} :=
    (isCompact_univ.prod hL).of_isClosed_subset (isClosed_le continuous_const (hH.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      fun p hp => ⟨trivial, hPL _ p.1.2 hp⟩
  have hzero : ∀ p ∈ {p : I × N | p.2 ∈ (P p.1).side} \ W, 0 < u p := fun p hp => by
    refine (mul_nonneg (Complex.normSq_nonneg _) hp.1).lt_of_ne' fun h0 => hp.2 ?_
    refine mem_interior_iff_mem_nhds.2 (eventually_regular hH hS hΦ hs hp.1 ?_)
    rcases mul_eq_zero.1 h0 with h | h
    exacts [.inr (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)), .inl h]
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ p ∈ {p : I × N | p.2 ∈ (P p.1).side} \ W, m ≤ u p := by
    rcases ({p : I × N | p.2 ∈ (P p.1).side} \ W).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => absurd (he ▸ hp) (notMem_empty p)⟩
    obtain ⟨p, hp, hle⟩ := (hPc.diff
      isOpen_interior).exists_isMinOn hne hu.continuousOn
    exact ⟨_, hzero p hp, fun q hq => hle hq⟩
  refine ⟨min η (m / 2), min_le_left _ _, lt_min hη (half_pos hm),
    fun s hsI => ⟨lt_min hη (half_pos hm), fun δ hδ => ?_⟩⟩
  have hW : ∀ x, (P s).cutHeight (Φ s) δ x = 0 → 0 < (P s).height x ∧ 0 < cutGauge (Φ s) x ∧
      δ = cutGauge (Φ s) x * (P s).height x ∧ ((⟨s, hsI⟩, x) : I × N) ∈ W := fun x hx => by
    have he : cutGauge (Φ s) x * (P s).height x = δ := sub_eq_zero.1 hx
    have hh :=
      ((P s).cutHeight_nonneg_subset hδ.1 (show 0 ≤ (P s).cutHeight (Φ s) δ x from hx.ge)).1
    refine ⟨hh, pos_of_mul_pos_left (he ▸ hδ.1) hh.le, he.symm, by_contra fun hxW => ?_⟩
    have := hmin (⟨s, hsI⟩, x) ⟨show 0 ≤ (P s).height x from le_of_lt hh, hxW⟩
    simp only [u] at this
    linarith [hδ.2, min_le_right η (m / 2)]
  refine ⟨⟨contMDiff_cutHeight (hs s hsI).contMDiff δ, fun x hx => ?_, ?_⟩, fun x hx hx' => ?_⟩
  · obtain ⟨hh, hg, he, hxW⟩ := hW x hx
    rw [he]
    exact (interior_subset hxW hh hg).1
  · exact (P s).isCompact_side.of_isClosed_subset
      (isClosed_le continuous_const (continuous_cutHeight (hs s hsI).contMDiff.continuous δ))
      fun x hx => show 0 ≤ (P s).height x from le_of_lt ((P s).cutHeight_nonneg_subset hδ.1 hx).1
  · obtain ⟨hh, hg, he, hxW⟩ := hW x hx
    rw [he]
    exact (interior_subset hxW hh hg).2 hx'

/-- A sheet has admissible widths, as small as we like. -/
theorem IsSheet.exists_isAdmissibleWidth [T2Space N] (hφ : P.IsSheet φ) {η : ℝ} (hη : 0 < η) :
    ∃ ε ≤ η, P.IsAdmissibleWidth φ ε :=
  have ⟨ε, hε, _, h⟩ := exists_isAdmissibleWidth_family (P := fun _ => P) (Φ := fun _ => φ)
    (isCompact_singleton (x := (0 : ℝ))) P.isCompact_side (fun _ _ => subset_rfl)
    (P.isCompactSide.contMDiff.comp contMDiff_snd) (P.contMDiff_sign.comp contMDiff_snd)
    (hφ.contMDiff.comp contMDiff_snd) (fun _ _ => hφ) hη
  ⟨ε, hε, h 0 rfl⟩

/-- Below an admissible width every point of the piece is joined downwards to the edge or the
sheet. -/
theorem IsAdmissibleWidth.inter_nonempty [T2Space N] {ε : ℝ} (hφ : P.IsSheet φ)
    (h : P.IsAdmissibleWidth φ ε) {x : N} (hx : 0 ≤ P.height x) (hε : P.cutHeight φ ε x ≤ 0) :
    (connectedComponentIn {y | 0 ≤ P.height y ∧ P.cutHeight φ ε y ≤ 0} x ∩
      (P.edge ∪ P.sheet φ)).Nonempty := by
  set K := {y | 0 ≤ P.height y ∧ P.cutHeight φ ε y ≤ 0}
  set C := connectedComponentIn K x
  by_contra hne
  have hKc : IsCompact K := P.isCompact_side.inter_right
    (isClosed_le (continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const)
  have hC : IsCompact C := hKc.of_isClosed_subset (closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ⟨hx, hε⟩))
      (closure_minimal (connectedComponentIn_subset _ _) hKc.isClosed)))
    (connectedComponentIn_subset _ _)
  obtain ⟨y, hyC, hmin⟩ := hC.exists_isMinOn ⟨x, mem_connectedComponentIn ⟨hx, hε⟩⟩
    ((contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height).continuousOn
  obtain ⟨hy0, hyε⟩ : 0 ≤ P.height y ∧ P.cutHeight φ ε y ≤ 0 :=
    connectedComponentIn_subset K x hyC
  have hh : 0 < P.height y := hy0.lt_of_ne' fun h0 => hne ⟨y, hyC, .inl h0⟩
  have hg : 0 < cutGauge φ y := Complex.normSq_pos.2
    (sub_ne_zero.2 fun h1 => hne ⟨y, hyC, .inr ⟨hy0, h1⟩⟩)
  set δ := cutGauge φ y * P.height y
  have hδ : δ ∈ Ioc 0 ε := ⟨mul_pos hg hh, sub_nonpos.1 hyε⟩
  -- a short path from the least point along which the height of the cut falls
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  have hye : y ∈ e.source := mem_chart_source _ y
  have hc := contMDiff_cutHeight (P := P) hφ.contMDiff δ
  have hreg := (h.2 δ hδ).1.regular y (sub_self _)
  obtain ⟨p, hp⟩ := (surjective_mfderiv_iff y hye ((hc y).mdifferentiableAt (by simp))).1
    (surjective_of_ne_zero hreg) (-1)
  have hd : HasDerivAt (fun t : ℝ => P.cutHeight φ δ (e.symm (e y + t • p))) (-1) 0 := by
    have h1 : HasFDerivAt (P.cutHeight φ δ ∘ e.symm)
        (fderiv ℝ (P.cutHeight φ δ ∘ e.symm) (e y)) (e y + (0 : ℝ) • p) := by
      rw [zero_smul, add_zero]
      exact ((contMDiffOn_iff_contDiffOn.1 (hc.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hye))).differentiableAt (by simp) |>.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const p).const_add (e y))
    rw [one_smul, hp] at h2
    exact h2
  have hlim : ContinuousAt (fun t : ℝ => e.symm (e y + t • p)) 0 :=
    (e.continuousAt_symm (e.map_source hye)).comp_of_eq (by fun_prop) (by simp)
  have hfall : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.cutHeight φ δ (e.symm (e y + t • p)) < 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    filter_upwards [h1.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      self_mem_nhdsWithin] with t ht ht0
    have h0 : P.cutHeight φ δ (e.symm (e y + (0 : ℝ) • p)) = 0 := by
      rw [zero_smul, add_zero, e.left_inv hye]
      exact sub_self _
    rw [slope_def_field, sub_zero, h0, sub_zero] at ht
    exact (div_neg_iff.1 ht).resolve_left (fun hh' => absurd hh'.2 (not_lt.2 ht0.le)) |>.1
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < P.height (e.symm (e y + t • p)) :=
    (P.continuous_height.continuousAt.comp hlim).eventually
      (lt_mem_nhds (by simpa [e.left_inv hye] using hh))
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), e y + t • p ∈ e.target :=
    (by fun_prop : Continuous fun t : ℝ => e y + t • p).continuousAt.eventually
      (e.open_target.mem_nhds (by simpa using e.map_source hye))
  obtain ⟨r, hr0, hr⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hfall.and ((hpos.and hball).filter_mono nhdsWithin_le_nhds))
  set c : ℝ → N := fun t => e.symm (e y + t • p)
  have hc0 : c 0 = y := by simp [c, e.left_inv hye]
  have hcr : ∀ t ∈ Ico 0 r, c t ∈ K ∧ e y + t • p ∈ e.target ∧
      (0 < t → cutGauge φ (c t) * P.height (c t) < δ) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact ⟨hc0.symm ▸ ⟨hy0, hyε⟩, by simpa using e.map_source hye, fun h' => absurd h' (by simp)⟩
    obtain ⟨h1, h2, h3⟩ := hr ⟨ht0, ht.2⟩
    have h4 : cutGauge φ (c t) * P.height (c t) < δ := sub_neg.1 h1
    exact ⟨⟨h2.le, show cutGauge φ (c t) * P.height (c t) - ε ≤ 0 by linarith [hδ.2]⟩, h3,
      fun _ => h4⟩
  have hsub : c '' Ico 0 r ⊆ C := by
    rw [show C = connectedComponentIn K y from connectedComponentIn_eq hyC]
    refine (isPreconnected_Ico.image c ?_).subset_connectedComponentIn
      ⟨0, left_mem_Ico.2 hr0, hc0⟩ (image_subset_iff.2 fun t ht => (hcr t ht).1)
    exact e.continuousOn_symm.comp (by fun_prop) fun t ht => (hcr t ht).2.1
  have ht : r / 2 ∈ Ico 0 r := ⟨(half_pos hr0).le, half_lt_self hr0⟩
  exact ((hcr _ ht).2.2 (half_pos hr0)).not_ge (hmin (hsub (mem_image_of_mem c ht)))

end Piece

end Canon.Sutured

end
