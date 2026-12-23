import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-!
# Zeros of a function of two variables near a regular zero

Near a regular zero the zeros are a short curve, parametrised by any linear coordinate along whose
kernel the derivative does not vanish. In a region that near the zero is a half plane of that
coordinate, or everything, they are a short arc ending at the zero, or through it.

## Main results

* `Canon.exists_plane_zero_chart`
* `Canon.exists_plane_zero_arc`
-/

open Set Filter Topology

namespace Canon

/-- Near a regular zero the zeros of a function of two variables form a curve on which `lam` is
the parameter, for a linear form `lam ≠ 0` killing a vector on which the derivative is not zero. -/
theorem exists_plane_zero_chart {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {D lam : ℝ × ℝ →L[ℝ] ℝ} {e : ℝ × ℝ}
    (hg : HasStrictFDerivAt g D p) (hp : g p = 0) (hle : lam e = 0) (hDe : D e ≠ 0)
    (hlam : lam ≠ 0) :
    ∃ ε > 0, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ ∃ c : ℝ → ℝ × ℝ,
      ContinuousOn c (Ioo (-ε) ε) ∧ c 0 = p ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ U ∧ g (c t) = 0 ∧ lam (c t) = lam p + t) ∧
      ∀ q ∈ U, g q = 0 → lam q - lam p ∈ Ioo (-ε) ε ∧ c (lam q - lam p) = q := by
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ := D.prod lam
  have hcoord : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ), l v = v.1 * l (1, 0) + v.2 * l (0, 1) := by
    intro l v
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : D v = 0 := congrArg Prod.fst hv
    have h2 : lam v = 0 := congrArg Prod.snd hv
    rw [hcoord] at h1 h2 hle hDe
    have hc : e.1 * v.2 - e.2 * v.1 = 0 := by
      by_contra hne
      refine hlam (ContinuousLinearMap.ext fun w => ?_)
      have ha : lam (1, 0) * (e.1 * v.2 - e.2 * v.1) = 0 := by
        linear_combination v.2 * hle - e.2 * h2
      have hb : lam (0, 1) * (e.1 * v.2 - e.2 * v.1) = 0 := by
        linear_combination e.1 * h2 - v.1 * hle
      rw [hcoord, (mul_eq_zero.1 ha).resolve_right hne, (mul_eq_zero.1 hb).resolve_right hne]
      simp
    have hx : v.1 * (e.1 * D (1, 0) + e.2 * D (0, 1)) = 0 := by
      linear_combination e.1 * h1 - D (0, 1) * hc
    have hy : v.2 * (e.1 * D (1, 0) + e.2 * D (0, 1)) = 0 := by
      linear_combination e.2 * h1 + D (1, 0) * hc
    exact Prod.ext ((mul_eq_zero.1 hx).resolve_right hDe) ((mul_eq_zero.1 hy).resolve_right hDe)
  let T' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  have hT : HasStrictFDerivAt (fun q => (g q, lam q)) (T' : ℝ × ℝ →L[ℝ] ℝ × ℝ) p :=
    (hg.prodMk lam.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let H := hT.toOpenPartialHomeomorph _
  have hH : ∀ q, H q = (g q, lam q) := fun q => rfl
  have hsrc : p ∈ H.source := hT.mem_toOpenPartialHomeomorph_source
  have htgt : ((0 : ℝ), lam p + 0) ∈ H.target := by
    rw [add_zero, ← hp, ← hH]
    exact H.map_source hsrc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((continuousAt_const.prodMk (continuousAt_const.add continuousAt_id) :
      ContinuousAt (fun t : ℝ => ((0 : ℝ), lam p + t)) 0).preimage_mem_nhds
      (H.open_target.mem_nhds htgt))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨ε, hε, H.source ∩ (fun q => lam q - lam p) ⁻¹' Ioo (-ε) ε,
    H.open_source.inter (isOpen_Ioo.preimage (by fun_prop)),
    ⟨hsrc, by simp [hε]⟩, fun t => H.symm (0, lam p + t),
    H.continuousOn_symm.comp (by fun_prop) hball, ?_, fun t ht => ?_, fun q hq hq0 => ⟨hq.2, ?_⟩⟩
  · show H.symm (0, lam p + 0) = p
    rw [add_zero, ← hp, ← hH, H.left_inv hsrc]
  · have h := H.right_inv (show ((0 : ℝ), lam p + t) ∈ H.target from hball ht)
    rw [hH, Prod.mk.injEq] at h
    refine ⟨⟨H.map_target (hball ht), ?_⟩, h.1, h.2⟩
    show lam (H.symm (0, lam p + t)) - lam p ∈ Ioo (-ε) ε
    rwa [h.2, add_sub_cancel_left]
  · show H.symm (0, lam p + (lam q - lam p)) = q
    rw [add_sub_cancel, ← hq0, ← hH, H.left_inv hq.1]

/-- Let near a regular zero `p` a region `S` be given by `lo * δ ≤ lam q - lam p`, for `lo` zero or
minus one. Then the zeros in `S` near `p` are a short arc, which `lam` parametrises. -/
theorem exists_plane_zero_arc {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {D lam : ℝ × ℝ →L[ℝ] ℝ} {e : ℝ × ℝ}
    (hg : HasStrictFDerivAt g D p) (hp : g p = 0) (hle : lam e = 0) (hDe : D e ≠ 0)
    (hlam : lam ≠ 0) {S V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p ∈ V) {lo : ℝ} (hlo : -1 ≤ lo)
    (hlo0 : lo ≤ 0) (hS : ∀ δ > 0, ∀ q ∈ V, |lam q - lam p| ≤ δ →
      (q ∈ S ↔ lo * δ ≤ lam q - lam p)) :
    ∃ (G : ℝ → ↥{q | q ∈ S ∧ g q = 0}) (δ : ℝ), 0 < δ ∧ Continuous G ∧ InjOn G (Icc lo 1) ∧
      (G 0).1 = p ∧ IsOpen (G '' {t | t ∈ Ioo (-1 : ℝ) 1 ∧ lo ≤ t}) ∧
      ∀ t ∈ Icc lo 1, (G t).1 ∈ V ∧ lam (G t).1 - lam p = δ * t := by
  obtain ⟨ε, hε, U, hU, hpU, c, hc, hc0, hct, hcU⟩ :=
    exists_plane_zero_chart hg hp hle hDe hlam
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1 ((hc.continuousAt
    (Ioo_mem_nhds (by linarith) hε)).preimage_mem_nhds (hV.mem_nhds (hc0.symm ▸ hpV)))
  set δ := min ε η / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by rw [hδ]; linarith [min_le_left ε η]
  have hδη : δ < η := by rw [hδ]; linarith [min_le_right ε η]
  have hmem : ∀ t ∈ Icc lo 1, δ * t ∈ Ioo (-ε) ε ∧ c (δ * t) ∈ V ∧ |δ * t| ≤ δ := by
    intro t ht
    have habs : |δ * t| ≤ δ := abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    exact ⟨abs_lt.1 (habs.trans_lt hδε),
      hηV (by simpa [Metric.mem_ball] using habs.trans_lt hδη), habs⟩
  have hl1 : lo ≤ 1 := by linarith
  have hin : ∀ t : Icc lo 1, c (δ * t.1) ∈ S ∧ g (c (δ * t.1)) = 0 := fun t => by
    obtain ⟨h1, h2, h3⟩ := hmem t.1 t.2
    obtain ⟨-, h5, h6⟩ := hct _ h1
    refine ⟨(hS δ hδ0 _ h2 (by rwa [h6, add_sub_cancel_left])).2 ?_, h5⟩
    rw [h6, add_sub_cancel_left]
    nlinarith [t.2.1]
  let G : ℝ → ↥{q | q ∈ S ∧ g q = 0} := fun t => ⟨_, hin (projIcc lo 1 hl1 t)⟩
  have hG : ∀ t ∈ Icc lo 1, (G t).1 = c (δ * t) := fun t ht => by
    simp [G, projIcc_of_mem hl1 ht]
  have hlamG : ∀ t ∈ Icc lo 1, lam (G t).1 - lam p = δ * t := fun t ht => by
    rw [hG t ht, (hct _ (hmem t ht).1).2.2, add_sub_cancel_left]
  have hGc : Continuous G := Continuous.subtype_mk (hc.comp_continuous
    (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))
    fun t => (hmem _ (projIcc lo 1 hl1 t).2).1) _
  refine ⟨G, δ, hδ0, hGc, fun s hs t ht hst => ?_, ?_, ?_,
    fun t ht => ⟨hG t ht ▸ (hmem t ht).2.1, hlamG t ht⟩⟩
  · have := hlamG s hs
    rw [hst, hlamG t ht] at this
    exact (mul_left_cancel₀ hδ0.ne' this).symm
  · rw [hG 0 ⟨hlo0, zero_le_one⟩, mul_zero, hc0]
  · have himage : G '' {t | t ∈ Ioo (-1 : ℝ) 1 ∧ lo ≤ t} = (fun z => z.1) ⁻¹'
        (U ∩ V ∩ {q | |lam q - lam p| < δ}) := by
      ext z
      constructor
      · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
        have ht' : t ∈ Icc lo 1 := ⟨hlt, ht.2.le⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show (G t).1 ∈ U
          rw [hG t ht']
          exact (hct _ (hmem t ht').1).1
        · show (G t).1 ∈ V
          rw [hG t ht']
          exact (hmem t ht').2.1
        · show |lam (G t).1 - lam p| < δ
          rw [hlamG t ht', abs_mul, abs_of_pos hδ0]
          exact mul_lt_of_lt_one_right hδ0 (abs_lt.2 ⟨ht.1, ht.2⟩)
      · rintro ⟨⟨hzU, hzV⟩, hzδ : |lam z.1 - lam p| < δ⟩
        obtain ⟨-, hz⟩ := hcU _ hzU z.2.2
        have hlo' := (hS δ hδ0 _ hzV hzδ.le).1 z.2.1
        obtain ⟨hz1, hz2⟩ := abs_lt.1 hzδ
        have hloS : lo ≤ (lam z.1 - lam p) / δ := (le_div_iff₀ hδ0).2 hlo'
        refine ⟨(lam z.1 - lam p) / δ, ⟨⟨(lt_div_iff₀ hδ0).2 (by linarith),
          (div_lt_one hδ0).2 hz2⟩, hloS⟩, Subtype.ext ?_⟩
        rw [hG _ ⟨hloS, ((div_lt_one hδ0).2 hz2).le⟩, mul_div_cancel₀ _ hδ0.ne', hz]
    rw [himage]
    exact ((hU.inter hV).inter (isOpen_lt (by fun_prop) continuous_const)).preimage
      continuous_subtype_val

end Canon
