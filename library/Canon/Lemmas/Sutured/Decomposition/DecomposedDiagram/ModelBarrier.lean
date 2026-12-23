/-
A height in the complement of an adapted surface that is infinite at it.
-/
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PieceCurves
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The barrier at an adapted surface

In a product neighbourhood the second coordinate increases along the field at the interior points
of an adapted surface.  Adding a cut off multiple of its negative inverse to a large multiple of
the height, made infinite at the extreme levels, gives a function that increases along the field
in the complement and is infinite at a given compact part of the surface, with the sign of the
side.

## Main definitions and results

* `Sutured.heightStretch`: the height made infinite at `±1`.
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_tubeHeight`: the coordinate.
* `Sutured.BalancedDiagram.exists_barrier`: the function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

/-- A height in `(-1, 1)` stretched to the line. -/
def heightStretch (r : ℝ) : ℝ := r / (1 - r ^ 2)

theorem one_sub_sq_pos {r : ℝ} (h : |r| < 1) : 0 < 1 - r ^ 2 := by
  nlinarith [sq_abs r, abs_nonneg r]

theorem hasDerivAt_heightStretch {r : ℝ} (h : |r| < 1) :
    HasDerivAt heightStretch ((1 + r ^ 2) / (1 - r ^ 2) ^ 2) r := by
  refine ((hasDerivAt_id r).fun_div ((hasDerivAt_pow 2 r).const_sub 1)
    (one_sub_sq_pos h).ne').congr_deriv ?_
  simp only [id]
  ring

theorem contDiffAt_heightStretch {r : ℝ} (h : |r| < 1) : ContDiffAt ℝ ∞ heightStretch r :=
  contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_id.pow 2)) (one_sub_sq_pos h).ne'

theorem strictMonoOn_heightStretch : StrictMonoOn heightStretch (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun r hr =>
    (hasDerivAt_heightStretch (abs_lt.2 hr)).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ioo] at hr
  rw [(hasDerivAt_heightStretch (abs_lt.2 hr)).deriv]
  exact div_pos (by positivity) (pow_pos (one_sub_sq_pos (abs_lt.2 hr)) 2)

theorem heightStretch_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < heightStretch r :=
  div_pos h0 (one_sub_sq_pos (abs_lt.2 ⟨by linarith, h1⟩))

theorem heightStretch_neg (r : ℝ) : heightStretch (-r) = -heightStretch r := by
  simp [heightStretch, neg_div]

/-- The stretched height is infinite at the top. -/
theorem tendsto_heightStretch : Tendsto heightStretch (𝓝[<] 1) atTop := by
  have h0 : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => 1 - r ^ 2 := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
      exact one_sub_sq_pos (abs_lt.2 hr)
  exact (tendsto_id.mono_right nhdsWithin_le_nhds).pos_mul_atTop one_pos
    (tendsto_inv_nhdsGT_zero.comp h0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- Through an interior point runs an integral curve of the field. -/
theorem exists_curve_through (D : BalancedDiagram γ) {x : M} (hx : x ∈ (𝓡∂ 3).interior M) :
    ∃ c : ℝ → M, c 0 = x ∧ IsMIntegralCurveAt c D.field 0 := by
  have hgl := D.isGradientLike
  obtain ⟨s, hs0, hs1⟩ := exists_between (D.abs_height_lt_one_of_interior hx)
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  refine ⟨fun r => Θ r x, hΘ.map_zero x, ?_⟩
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), |D.height (Θ r x)| < s := by
    refine ((hgl.2.1.continuous.comp (hΘ.continuous_orbit x)).abs.tendsto 0).eventually
      (eventually_lt_nhds ?_)
    rw [Function.comp_apply, hΘ.map_zero]
    exact hs0
  filter_upwards [hnear] with r hr
  rw [← hvw _ hr.le]
  exact hΘ.isMIntegralCurve x r

/-- The derivative of a function along the field is its derivative along an integral curve. -/
theorem hasDerivAt_along {g : M → ℝ} {x : M} {c : ℝ → M} (hc : c 0 = x)
    (hcx : IsMIntegralCurveAt c D.field 0) (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g x) :
    HasDerivAt (g ∘ c) (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x (D.field x)) 0 := by
  subst hc
  exact Manifold.hasDerivAt_comp_of_hasMFDerivAt hg hcx.hasMFDerivAt

/-- The derivative along the field of a function smooth on an open set is continuous there. -/
theorem continuousOn_mfderiv_field (D : BalancedDiagram γ) {U : Set M} (hU : IsOpen U) {g : M → ℝ}
    (hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g U) :
    ContinuousOn (fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x (D.field x))) U := by
  have h2 := (hg.contMDiffOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp
    D.isGradientLike.1.contMDiffOn fun x hx => hx
  refine (((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
    h2).continuousOn).congr fun x hx => ?_
  show _ = mfderivWithin (𝓡∂ 3) 𝓘(ℝ, ℝ) g U x (D.field x)
  rw [mfderivWithin_of_isOpen hU hx]

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- **The normal coordinate** increases along the field near the interior points of the
surface. -/
theorem exists_tubeHeight :
    ∃ (O : Set M) (u : M → ℝ), IsOpen O ∧ O ⊆ (𝓡∂ 3).interior M ∧
      S.carrier ∩ (𝓡∂ 3).interior M ⊆ O ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u O ∧
      ∀ x ∈ O, (u x = 0 ↔ x ∈ S.carrier) ∧
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x (D.field x)) := by
  rcases isEmpty_or_nonempty S.Surface with hS | hS
  · refine ⟨∅, fun _ => 0, isOpen_empty, empty_subset _, ?_, contMDiffOn_const,
      fun x hx => hx.elim⟩
    rintro x ⟨⟨p, -, rfl⟩, -⟩
    exact hS.elim p.1
  have htube := S.isDecomposingTube
  set W : Set M := range S.tube ∩ (𝓡∂ 3).interior M
  have hWo : IsOpen W :=
    htube.2.1.isOpen_range.inter ((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp))
  set u : M → ℝ := fun x => (invFun S.tube x).2
  have hu0 : ∀ p, u (S.tube p) = p.2 := fun p =>
    congrArg Prod.snd (leftInverse_invFun htube.2.1.injective p)
  have hus : ∀ x ∈ W, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u x := by
    rintro _ ⟨⟨p, rfl⟩, hi⟩
    have hp : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint p := by
      show p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S.Surface × ℝ)
      rw [ModelWithCorners.interior_prod]
      refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
      rw [← ModelWithCorners.compl_boundary]
      intro hb
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi ((htube.2.2.2.1 p).2 hb)
    have hd := Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hp hi univ_mem
      htube.1.contMDiffOn (htube.2.2.1 p)
    refine (contMDiffAt_snd.comp _ hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
    exact (congrArg u (hy : S.tube (hd.localInverse y) = y)).symm.trans (hu0 _)
  have hcont := D.continuousOn_mfderiv_field hWo fun x hx => (hus x hx).contMDiffWithinAt
  refine ⟨W ∩ (fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x (D.field x))) ⁻¹' Ioi 0, u,
    hcont.isOpen_inter_preimage hWo isOpen_Ioi, fun x hx => hx.1.2, ?_,
    fun x hx => (hus x hx.1).contMDiffWithinAt, fun x ⟨⟨⟨p, hp⟩, _⟩, hx⟩ => ⟨?_, hx⟩⟩
  · rintro y ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hi⟩
    refine ⟨⟨mem_range_self _, hi⟩, ?_⟩
    obtain ⟨q, hq, s, hqs⟩ := ha.exists_trajectory _ ⟨⟨(x, 0), rfl, rfl⟩, hi⟩
    obtain ⟨a, hpos, hav⟩ := ha.positive x q hq s hqs hi
    have hsnd : u ∘ S.tube = Prod.snd := funext hu0
    have hd1 := mfderiv_comp (x, (0 : ℝ))
      ((hus _ ⟨mem_range_self _, hi⟩).mdifferentiableAt (by simp))
      ((htube.1 (x, 0)).mdifferentiableAt (by simp))
    rw [hsnd, mfderiv_snd] at hd1
    have h2 : (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u (S.tube (x, 0))
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a)) :=
      congrArg (fun L => L a) hd1
    rw [hav] at h2
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u _ _)
    rw [← h2]
    exact hpos
  · subst hp
    rw [hu0]
    refine ⟨fun h => ⟨p, h, rfl⟩, ?_⟩
    rintro ⟨p', hp', he⟩
    rw [← htube.2.1.injective he]
    exact hp'

end IsAdaptedTo

/-- **The barrier.**  Near a compact part of the surface a multiple of minus the inverse of the
normal coordinate is added to a large multiple of the stretched height. -/
theorem exists_barrier {O : Set M} {u : M → ℝ} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 3).interior M)
    (hu : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u O)
    (huO : ∀ x ∈ O, (u x = 0 ↔ x ∈ S.carrier) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x (D.field x)))
    {S₀ : Set M} (hS₀ : IsCompact S₀) (hS₀O : S₀ ⊆ O ∩ S.carrier) :
    ∃ (G : M → ℝ) (Λ : ℝ), 0 < Λ ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G ((𝓡∂ 3).interior M \ S.carrier) ∧
      (∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, D.field x ≠ 0 →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x (D.field x))) ∧
      (∀ x, D.field x = 0 → G x = Λ * heightStretch (D.height x)) ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, ∀ᶠ y in 𝓝 x, G y = Λ * heightStretch (D.height y)) ∧
      (∀ x ∈ O, u x < 0 → Λ * heightStretch (D.height x) ≤ G x) ∧
      (∀ x ∈ O, 0 < u x → G x ≤ Λ * heightStretch (D.height x)) ∧
      ∀ y ∈ S₀, ∀ C : ℝ, ∀ᶠ x in 𝓝 y, (u x < 0 → C < G x) ∧ (0 < u x → G x < -C) := by
  classical
  have hgl := D.isGradientLike
  -- a cut-off supported in the neighbourhood
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨T, hT, hS₀T, hTO⟩ := exists_compact_between hS₀ hO fun x hx => (hS₀O hx).1
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3) (n := ⊤)
    hS₀.isClosed hS₀T
  have hθs : ∀ x, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ θ x := fun x => θ.contMDiff x
  have hθT : ∀ x ∉ T, ∀ᶠ y in 𝓝 x, θ y = 0 := fun x hx =>
    (hT.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => hθ0 y hy
  have hint : ∀ x ∈ O, |D.height x| < 1 := fun x hx => D.abs_height_lt_one_of_interior (hOi hx)
  have hwO : ∀ x ∈ O, D.field x ≠ 0 := fun x hx h0 => (huO x hx).2.ne' <| by
    rw [h0]
    exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x).map_zero
  set φ' : ℝ → ℝ := fun r => (1 + r ^ 2) / (1 - r ^ 2) ^ 2
  set df : M → ℝ := fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (D.field x))
  set dθ : M → ℝ := fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) θ x (D.field x))
  set du : M → ℝ := fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x (D.field x))
  have hdf : ∀ x, D.field x ≠ 0 → |D.height x| < 1 → 0 < φ' (D.height x) * df x := fun x hx hx1 =>
    mul_pos (div_pos (by positivity) (pow_pos (one_sub_sq_pos hx1) 2))
      (hgl.mfderiv_pos hx hx1.ne)
  -- the multiple
  obtain ⟨Λ, hΛ, hΛT⟩ : ∃ Λ > 0, ∀ x ∈ T, dθ x ^ 2 / du x < Λ * (φ' (D.height x) * df x) := by
    have hfc := hgl.2.1.continuous.continuousOn (s := T)
    have hdfc : ContinuousOn df T :=
      (D.continuousOn_mfderiv_field isOpen_univ hgl.2.1.contMDiffOn).mono (subset_univ _)
    have hdθc : ContinuousOn dθ T :=
      (D.continuousOn_mfderiv_field isOpen_univ θ.contMDiff.contMDiffOn).mono (subset_univ _)
    have hduc : ContinuousOn du T := (D.continuousOn_mfderiv_field hO hu).mono hTO
    have hden : ContinuousOn (fun x => φ' (D.height x) * df x) T :=
      (((continuousOn_const.add (hfc.pow 2))).div ((continuousOn_const.sub (hfc.pow 2)).pow 2)
        fun x hx => (pow_pos (one_sub_sq_pos (hint x (hTO hx))) 2).ne').mul hdfc
    have hq : ContinuousOn (fun x => dθ x ^ 2 / du x / (φ' (D.height x) * df x)) T :=
      ((hdθc.pow 2).div hduc fun x hx => (huO x (hTO hx)).2.ne').div hden
        fun x hx => (hdf x (hwO x (hTO hx)) (hint x (hTO hx))).ne'
    obtain ⟨B, hB⟩ := (hT.image_of_continuousOn hq).bddAbove
    refine ⟨|B| + 1, by positivity, fun x hx => ?_⟩
    rw [← div_lt_iff₀ (hdf x (hwO x (hTO hx)) (hint x (hTO hx)))]
    exact (hB ⟨x, hx, rfl⟩).trans_lt (by linarith [le_abs_self B])
  set G : M → ℝ := fun x => Λ * heightStretch (D.height x) + θ x ^ 2 * -(u x)⁻¹ with hG
  have hG0 : ∀ x, θ x = 0 → G x = Λ * heightStretch (D.height x) := fun x hx => by simp [hG, hx]
  have hune : ∀ x ∈ O, x ∉ S.carrier → u x ≠ 0 := fun x hx hxS h0 => hxS ((huO x hx).1.1 h0)
  have hbase : ∀ x ∈ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => Λ * heightStretch (D.height y)) x := fun x hx =>
    contMDiffAt_const.mul
      ((contDiffAt_heightStretch (D.abs_height_lt_one_of_interior hx)).contMDiffAt.comp x
        (hgl.2.1 x))
  have hGs : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G x := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact (hbase x hx.1).add (((hθs x).pow 2).mul
        (((hu.contMDiffAt (hO.mem_nhds (hTO hxT))).inv₀ (hune x (hTO hxT) hx.2)).neg))
    · exact (hbase x hx.1).congr_of_eventuallyEq ((hθT x hxT).mono hG0)
  refine ⟨G, Λ, hΛ, fun x hx => (hGs x hx).contMDiffWithinAt, fun x hx hw => ?_, fun x hx => ?_,
    fun x hx => (hθT x fun hxT => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (hOi (hTO hxT)) hx).mono hG0,
    fun x _ hux => le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (neg_nonneg.2 (inv_lt_zero.2 hux).le)),
    fun x _ hux => add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (neg_nonpos.2 (inv_pos.2 hux).le)),
    fun y hy B => ?_⟩
  · obtain ⟨c, hc0, hc⟩ := D.exists_curve_through hx.1
    have hf1 := D.abs_height_lt_one_of_interior hx.1
    have hGd := hasDerivAt_along hc0 hc ((hGs x hx).mdifferentiableAt (by simp))
    have hfd := hasDerivAt_along hc0 hc ((hgl.2.1 x).mdifferentiableAt (by simp))
    have hbd : HasDerivAt (fun r => Λ * heightStretch (D.height (c r)))
        (Λ * (φ' (D.height x) * df x)) 0 := by
      refine (HasDerivAt.comp (h₂ := heightStretch) (h := D.height ∘ c) (0 : ℝ) ?_ hfd).const_mul Λ
      rw [Function.comp_apply, hc0]
      exact hasDerivAt_heightStretch hf1
    by_cases hxT : x ∈ T
    · have hu' := hune x (hTO hxT) hx.2
      have hud := hasDerivAt_along hc0 hc
        ((hu.contMDiffAt (hO.mem_nhds (hTO hxT))).mdifferentiableAt (by simp))
      have hθd := hasDerivAt_along hc0 hc ((hθs x).mdifferentiableAt (by simp))
      have h := hGd.unique (hbd.fun_add ((hθd.fun_pow 2).fun_mul
        (((hud.fun_inv (by rwa [Function.comp_apply, hc0]))).fun_neg)))
      simp only [Function.comp_apply, hc0, Nat.add_one_sub_one, pow_one] at h
      rw [h]
      have hdu : 0 < du x := (huO x (hTO hxT)).2
      have key : -(dθ x ^ 2 / du x) ≤
          ((2 : ℕ) : ℝ) * θ x * dθ x * -(u x)⁻¹ + θ x ^ 2 * -(-du x / u x ^ 2) := by
        have hsq : 0 ≤ (θ x * du x / u x - dθ x) ^ 2 / du x := div_nonneg (sq_nonneg _) hdu.le
        have he : (θ x * du x / u x - dθ x) ^ 2 / du x = dθ x ^ 2 / du x +
            (((2 : ℕ) : ℝ) * θ x * dθ x * -(u x)⁻¹ + θ x ^ 2 * -(-du x / u x ^ 2)) := by
          field_simp
          push_cast
          ring
        linarith
      have := hΛT x hxT
      show 0 < Λ * (φ' (D.height x) * df x) +
        (((2 : ℕ) : ℝ) * θ x * dθ x * -(u x)⁻¹ + θ x ^ 2 * -(-du x / u x ^ 2))
      linarith
    · rw [hGd.unique (hbd.congr_of_eventuallyEq ((hc.continuousAt.tendsto.eventually
        (hc0.symm ▸ hθT x hxT)).mono fun r hr => hG0 _ hr))]
      exact mul_pos hΛ (hdf x hw hf1)
  · by_cases hxT : x ∈ T
    · exact absurd hx (hwO x (hTO hxT))
    · exact hG0 x (hθT x hxT).self_of_nhds
  · have hyO : y ∈ O := (hS₀O hy).1
    have hu0 : Tendsto u (𝓝 y) (𝓝 0) :=
      (huO y hyO).1.2 (hS₀O hy).2 ▸ (hu.continuousOn.continuousAt (hO.mem_nhds hyO)).tendsto
    set m := |Λ * heightStretch (D.height y)| + 1
    have hm : ∀ᶠ x in 𝓝 y, |Λ * heightStretch (D.height x)| < m :=
      ((hbase y (hOi hyO)).continuousAt.abs.tendsto).eventually
        (eventually_lt_nhds (lt_add_one _))
    set K := |B| + m + 1
    have hK : 0 < K := by positivity
    filter_upwards [hm, (hθ1.filter_mono (nhds_le_nhdsSet hy)),
      hu0.eventually (Metric.ball_mem_nhds 0 (inv_pos.2 hK))] with x hxm hθx hux
    rw [dist_zero_right, Real.norm_eq_abs] at hux
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : K < -(u x)⁻¹ := by
        rw [← inv_neg, lt_inv_comm₀ hK (neg_pos.2 h)]
        exact (abs_of_neg h) ▸ hux
      simp only [hG, hθx, one_pow, one_mul]
      linarith [(abs_lt.1 hxm).1, le_abs_self B]
    · have : K < (u x)⁻¹ := by
        rw [lt_inv_comm₀ hK h]
        exact (abs_of_pos h) ▸ hux
      simp only [hG, hθx, one_pow, one_mul]
      linarith [(abs_lt.1 hxm).2, le_abs_self B, neg_abs_le B]

end BalancedDiagram

end Sutured
