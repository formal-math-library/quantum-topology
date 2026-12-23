/-
Straightening the collar of a lasagna diagram.
-/
import Canon.Models.LasagnaBall.Radial
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Lasagna.UnitBall.LinkField
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening the collar of a diagram

Let a smooth map be the identity on the unit sphere, push outwards there, and send the surface of
a lasagna diagram near the sphere, with its framing, to the scaled points and framing vectors of
the output link.  Then an isotopy of the closed ball, which agrees with the map near the sphere at
time `1`, carries the diagram to a straight one: near the sphere the image of the surface lies in
the cone over the link, and it is all of it because it is closed in the cone and, by the inverse
function theorem, open.

## Main results

* `Lasagna.exists_contDiff_glue`: local maps glued by a partition of unity.
* `Lasagna.exists_isBallIsotopy_of_germ`: the isotopy.
* `Lasagna.Diagram.cone_subset_carrier`: a surface in a cone near the sphere fills it.
* `Lasagna.Diagram.exists_isStraight_image_of_germ`: the straightened diagram.
* `Lasagna.Diagram.exists_isStraight_image_of_local`: straightening from local maps.
* `Lasagna.Diagram.exists_isStraight_image`: every diagram can be made straight.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Gluing.**  Local maps on a finite open cover have a smooth average: where they agree it
has their value, and its differential there is the average of theirs. -/
theorem exists_contDiff_glue {κ : Type*} [Fintype κ] {O : κ → Set E} (hO : ∀ i, IsOpen (O i))
    (hcov : ∀ x, ∃ i, x ∈ O i) {g : κ → E → F} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (O i)) :
    ∃ f : E → F, ContDiff ℝ ∞ f ∧ ∀ x, ∃ w : κ → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, x ∉ O i → w i = 0) ∧ ∑ i, w i = 1 ∧
      ∀ c, (∀ i, x ∈ O i → g i x = c) →
        f x = c ∧ ∀ v, fderiv ℝ f x v = ∑ i, w i • fderiv ℝ (g i) x v := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ O hO
    fun x _ => mem_iUnion.2 (hcov x)
  have hρd : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (ρ i).contMDiff.contDiff
  have hzero : ∀ i, ∀ x ∉ O i, ρ i =ᶠ[𝓝 x] 0 := fun i x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hρ i h)
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hterm : ∀ i, ContDiff ℝ ∞ fun x => ρ i x • g i x := fun i =>
    contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ O i
      · exact (hρd i).contDiffAt.smul ((hg i).contDiffAt ((hO i).mem_nhds hx))
      · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
          ((hzero i x hx).mono fun y hy => by simp [hy])
  refine ⟨fun x => ∑ i, ρ i x • g i x, ContDiff.sum fun i _ => hterm i, fun x => ⟨fun i => ρ i x,
    fun i => ρ.nonneg i x, fun i hx => (hzero i x hx).self_of_nhds, hsum x, fun c hc => ?_⟩⟩
  have hval : ∀ i, ρ i x • g i x = ρ i x • c := fun i => by
    by_cases hx : x ∈ O i
    · rw [hc i hx]
    · simp [(hzero i x hx).self_of_nhds]
  refine ⟨by simp only [hval, ← Finset.sum_smul, hsum, one_smul], fun v => ?_⟩
  have hd : ∀ i, fderiv ℝ (fun y => ρ i y • g i y) x v =
      ρ i x • fderiv ℝ (g i) x v + fderiv ℝ (ρ i) x v • c := fun i => by
    by_cases hx : x ∈ O i
    · have h := ((hρd i).differentiable (by simp) x).hasFDerivAt.fun_smul
        (((hg i).contDiffAt ((hO i).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      rw [h.fderiv]
      simp [hc i hx]
    · have e : (fun y => ρ i y • g i y) =ᶠ[𝓝 x] 0 :=
        (hzero i x hx).mono fun y hy => by simp [hy]
      rw [e.fderiv_eq, (hzero i x hx).fderiv_eq, (hzero i x hx).self_of_nhds]
      simp [Pi.zero_def]
  have hDsum : ∑ i, fderiv ℝ (ρ i) x v = 0 := by
    rw [← sum_apply, ← fderiv_fun_sum fun i _ =>
      (hρd i).differentiable (by simp) x]
    simp [hsum]
  rw [fderiv_fun_sum fun i _ => (hterm i).differentiable (by simp) x,
    sum_apply]
  simp only [hd, Finset.sum_add_distrib, ← Finset.sum_smul, hDsum, zero_smul, add_zero]

/-- If near a point an immersion `γ` takes values in the image of an immersion `κ` of a space of
the same dimension, then near the point the image of `κ` is in the image of `γ`. -/
theorem eventually_mem_range_of_factor [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hdim : finrank ℝ G = finrank ℝ E)
    {κ : E → F} {κ' : E →L[ℝ] F} {b₀ : E} (hκ : HasStrictFDerivAt κ κ' b₀) (hκ' : Injective κ')
    {γ : G → F} {γ' : G →L[ℝ] F} {u₀ : G} (hγ : HasStrictFDerivAt γ γ' u₀) (hγ' : Injective γ')
    (h0 : γ u₀ = κ b₀) (hfac : ∀ B ∈ 𝓝 b₀, ∀ᶠ u in 𝓝 u₀, γ u ∈ κ '' B) :
    ∀ᶠ b in 𝓝 b₀, κ b ∈ range γ := by
  have hcE : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcG : CompleteSpace G := FiniteDimensional.complete ℝ G
  obtain ⟨P₀, hP₀⟩ := κ'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hκ')
  let P : F →L[ℝ] E := LinearMap.toContinuousLinearMap P₀
  have hPκ : P.comp κ' = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hP₀ v
  have hh : HasStrictFDerivAt (fun b => P (κ b))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) b₀ :=
    (P.hasStrictFDerivAt.comp b₀ hκ).congr_fderiv (hPκ.trans (by ext; rfl))
  let π : F → E := fun y => hh.localInverse _ _ _ (P y)
  have hπ : ∀ᶠ b in 𝓝 b₀, π (κ b) = b := hh.eventually_left_inverse
  have hψ0 : π (γ u₀) = b₀ := by rw [h0]; exact hπ.self_of_nhds
  have hπd : HasStrictFDerivAt π P (γ u₀) := by
    rw [h0]
    refine (hh.to_localInverse.comp (κ b₀) P.hasStrictFDerivAt).congr_fderiv ?_
    ext; rfl
  have hψ : HasStrictFDerivAt (π ∘ γ) (P.comp γ') u₀ := hπd.comp u₀ hγ
  have hev : ∀ᶠ u in 𝓝 u₀, γ u = κ (π (γ u)) := by
    filter_upwards [hfac _ hπ] with u ⟨b, hb, hbu⟩
    rw [← hbu, show π (κ b) = b from hb]
  have hγeq : γ' = κ'.comp (P.comp γ') := by
    refine hγ.hasFDerivAt.unique (HasFDerivAt.congr_of_eventuallyEq ?_ hev)
    have hκd : HasFDerivAt κ κ' ((π ∘ γ) u₀) := by
      show HasFDerivAt κ κ' (π (γ u₀))
      rw [hψ0]
      exact hκ.hasFDerivAt
    exact hκd.comp u₀ hψ.hasFDerivAt
  have hinj : Injective (P.comp γ') := fun v w e => hγ' <| by
    rw [hγeq]
    exact congrArg κ' e
  have hsurj : (P.comp γ').range = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj)
  have hmap := hψ.map_nhds_eq_of_surj hsurj
  have hmem : (π ∘ γ) '' {u | γ u = κ (π (γ u))} ∈ 𝓝 ((π ∘ γ) u₀) :=
    hmap ▸ image_mem_map hev
  rw [show (π ∘ γ) u₀ = b₀ from hψ0] at hmem
  filter_upwards [hmem] with b hb
  obtain ⟨u, hu, rfl⟩ := hb
  exact ⟨u, hu⟩

end General

/-- A map that is the identity on the unit sphere fixes its tangent vectors. -/
theorem fderiv_eq_self_of_fix_sphere {g : E4 → E4} {x : E4} (hd : DifferentiableAt ℝ g x)
    (hfix : ∀ y ∈ sphere (0 : E4) 1, g y = y) (hx : ‖x‖ = 1) {v : E4} (hv : ⟪x, v⟫ = 0) :
    fderiv ℝ g x v = v := by
  have hne : ∀ t : ℝ, x + t • v ≠ 0 := fun t h => by
    have h' := congrArg (fun z => ⟪x, z⟫) h
    simp [inner_add_right, real_inner_smul_right, hv, hx] at h'
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hsq : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) 0 0 := by
    simpa [hv] using hline.norm_sq
  have hnorm : HasDerivAt (fun t : ℝ => ‖x + t • v‖) 0 0 := by
    have h := hsq.sqrt (by simp [hx])
    simpa using h
  have hc : HasDerivAt (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) v 0 := by
    have h := (hnorm.inv (by simp [hx])).smul hline
    simpa [hx, Pi.smul_def', Pi.inv_apply] using h
  have hmem : ∀ t : ℝ, ‖x + t • v‖⁻¹ • (x + t • v) ∈ sphere (0 : E4) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne t))
  have h1 : HasDerivAt (fun t : ℝ => g (‖x + t • v‖⁻¹ • (x + t • v))) (fderiv ℝ g x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [hx])
  exact h1.unique (hc.congr_of_eventuallyEq (Eventually.of_forall fun t => hfix _ (hmem t)))

/-- **The isotopy of a germ.**  A smooth map that is the identity on the unit sphere and pushes
outwards there agrees near the sphere with the end of an isotopy of the closed ball. -/
theorem exists_isBallIsotopy_of_germ {g : E4 → E4} (hg : ContDiff ℝ ∞ g)
    (hfix : ∀ y ∈ sphere (0 : E4) 1, g y = y)
    (hpos : ∀ y ∈ sphere (0 : E4) 1, 0 < ⟪y, fderiv ℝ g y y⟫) :
    ∃ f : ℝ → E4 → E4, IsBallIsotopy f ∧ ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), f 1 y = g y := by
  let φ : ℝ → E4 → E4 := fun s x => x + s • (g x - x)
  have hφ : ContDiff ℝ ∞ (uncurry φ) :=
    contDiff_snd.add (contDiff_fst.smul ((hg.comp contDiff_snd).sub contDiff_snd))
  have hφfix : ∀ s, ∀ y ∈ sphere (0 : E4) 1, φ s y = y := fun s y hy => by simp [φ, hfix y hy]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ sphere (0 : E4) 1, Bijective (fderiv ℝ (φ s) y) := by
    intro s hs y hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have hdg : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
    have hd : HasFDerivAt (φ s) (ContinuousLinearMap.id ℝ E4 +
        s • (fderiv ℝ g y - ContinuousLinearMap.id ℝ E4)) y :=
      (hasFDerivAt_id y).add ((hdg.hasFDerivAt.sub (hasFDerivAt_id y)).const_smul s)
    rw [hd.fderiv]
    have hi : Injective (ContinuousLinearMap.id ℝ E4 +
        s • (fderiv ℝ g y - ContinuousLinearMap.id ℝ E4)) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      simp only [add_apply, ContinuousLinearMap.coe_id', _root_.id_eq, smul_apply, sub_apply] at hu
      set v := u - ⟪y, u⟫ • y with hv
      have hyv : ⟪y, v⟫ = 0 := by
        simp [hv, inner_sub_right, real_inner_smul_right, hy1]
      have hgv := fderiv_eq_self_of_fix_sphere hdg hfix hy1 hyv
      rw [hv, map_sub, map_smul] at hgv
      have hgu : fderiv ℝ g y u - u = ⟪y, u⟫ • fderiv ℝ g y y - ⟪y, u⟫ • y :=
        sub_eq_sub_iff_sub_eq_sub.1 hgv
      rw [hgu] at hu
      have h := congrArg (fun z => ⟪y, z⟫) hu
      simp only [inner_add_right, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hy1, inner_zero_right, one_pow, mul_one] at h
      have hc : 0 < 1 - s + s * ⟪y, fderiv ℝ g y y⟫ := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp
        · nlinarith [hs.2, mul_pos hs0 (hpos y hy)]
      have ha : ⟪y, u⟫ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hc.ne'
        linear_combination h
      simpa [ha] using hu
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_sphere (0 : E4) 1) isOpen_univ (subset_univ _) (O := ball 0 2) (V := ∅)
    hφ.contDiffOn (fun y _ => by simp [φ]) isOpen_ball isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s _ x hx y hy h => by rwa [hφfix s x hx, hφfix s y hy] at h) hder
    (fun s _ y hy => Or.inl (by rw [hφfix s y hy]; exact sphere_subset_ball (by norm_num) hy))
  have hsphere : ∀ t, ∀ y ∈ sphere (0 : E4) 1, Θ t y = y := fun t y hy => by
    rw [hag.self_of_nhdsSet y hy t, hφfix _ y hy]
  have hmaps : ∀ {Ξ : ℝ → E4 → E4}, Manifold.IsSupportedFamily (ball (0 : E4) 2) Ξ →
      (∀ t, ∀ y ∈ sphere (0 : E4) 1, Ξ t y = y) →
      ∀ t, MapsTo (Ξ t) (closedBall 0 1) (closedBall 0 1) := by
    intro Ξ hΞ hfixΞ t x hx
    by_contra hne
    simp only [mem_closedBall_zero_iff, not_le] at hne
    have hc : Continuous fun s => ‖Ξ s x‖ :=
      (hΞ.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
    have h0 : ‖Ξ 0 x‖ ≤ 1 := by
      rw [hΞ.2.1 x]
      exact mem_closedBall_zero_iff.1 hx
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc ⟨h0, hne.le⟩
    have hy : Ξ s x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 hs
    have hxy : Ξ s x = x := (hΞ.bijective s).1 (hfixΞ s _ hy)
    rw [hxy] at hy
    rw [hfixΞ t x hy, mem_sphere_zero_iff_norm.1 hy] at hne
    exact lt_irrefl _ hne
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨Θ, ⟨hΘ.1, hΘ.2.1, hsphere, fun t => ⟨hmaps hΘ hsphere t,
    (hΘ.bijective t).1.injOn, fun y hy => ⟨Θ' t y, hmaps hΘ' ?_ t hy, (hinv t y).2⟩⟩,
    fun t x _ => hΘ.bijective_fderiv t x⟩, ?_⟩
  · intro t y hy
    conv_lhs => rw [← hsphere t y hy]
    exact (hinv t y).1
  · filter_upwards [hag] with y hy
    rw [hy 1, hτ1]
    simp [φ]

/-- Near a point of the cone over finitely many disjoint closed curves of the sphere, the cone is
the image of a neighbourhood of the parameters. -/
theorem eventually_mem_image_cone {n : ℕ} {c : Fin n → ℝ → E4}
    (hc : ∀ j, RadialDiagram.IsRegularCurve (c j))
    (hinj : ∀ j k s t, c j s = c k t → j = k ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi))
    (i : Fin n) {b₀ : ℝ × ℝ} (hb₀ : 0 < b₀.2) {B : Set (ℝ × ℝ)} (hB : B ∈ 𝓝 b₀) :
    ∀ᶠ y in 𝓝 (b₀.2 • c i b₀.1), (∃ j s, y = ‖y‖ • c j s) →
      y ∈ (fun b : ℝ × ℝ => b.2 • c i b.1) '' B := by
  obtain ⟨δ, hδ, hBδ⟩ := Metric.mem_nhds_iff.1 hB
  set θ₀ := b₀.1
  set p₀ := c i θ₀
  let P : Set (Fin n × ℝ) :=
    (univ ×ˢ Icc (θ₀ - Real.pi) (θ₀ + Real.pi)) \ ({i} ×ˢ ball θ₀ δ)
  have hP : IsCompact P := (isCompact_univ.prod isCompact_Icc).diff
    ((isOpen_discrete _).prod isOpen_ball)
  have hu : Continuous fun q : Fin n × ℝ => c q.1 q.2 :=
    continuous_prod_of_discrete_left.2 fun j => (hc j).contDiff.continuous
  have hK : IsClosed ((fun q : Fin n × ℝ => c q.1 q.2) '' P) := (hP.image hu).isClosed
  have hp₀ : p₀ ∉ (fun q : Fin n × ℝ => c q.1 q.2) '' P := by
    rintro ⟨⟨j, s⟩, ⟨⟨-, hs⟩, hns⟩, e⟩
    obtain ⟨rfl, m, hm⟩ := hinj j i s θ₀ e
    simp only [mem_Icc] at hs
    have hm0 : m = 0 := by
      have h1 : |(m : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hm, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have h2 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hns ⟨rfl, hm ▸ mem_ball_self hδ⟩
  have hnorm : ‖b₀.2 • p₀‖ = b₀.2 := by
    rw [norm_smul, (hc i).norm_eq, mul_one, Real.norm_of_nonneg hb₀.le]
  have hne : b₀.2 • p₀ ≠ 0 := fun h => hb₀.ne' (by rw [← hnorm, h, norm_zero])
  have hdir : ContinuousAt (fun y : E4 => ‖y‖⁻¹ • y) (b₀.2 • p₀) :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hne)).smul continuousAt_id
  have e1 : ∀ᶠ y in 𝓝 (b₀.2 • p₀), ‖y‖⁻¹ • y ∉ (fun q : Fin n × ℝ => c q.1 q.2) '' P := by
    refine hdir.eventually (hK.isOpen_compl.mem_nhds ?_)
    show ‖b₀.2 • p₀‖⁻¹ • b₀.2 • p₀ ∈ _
    rw [hnorm, inv_smul_smul₀ hb₀.ne']
    exact hp₀
  have e2 : ∀ᶠ y in 𝓝 (b₀.2 • p₀), ‖y‖ ∈ ball b₀.2 δ :=
    continuous_norm.continuousAt.eventually (isOpen_ball.mem_nhds
      (by show ‖b₀.2 • p₀‖ ∈ _; rw [hnorm]; exact mem_ball_self hδ))
  have e3 : ∀ᶠ y in 𝓝 (b₀.2 • p₀), y ≠ 0 := eventually_ne_nhds hne
  filter_upwards [e1, e2, e3] with y hy hy' hy0
  rintro ⟨j, s, he⟩
  obtain ⟨s', hs', hss⟩ := (hc j).periodic.exists_mem_Ico Real.two_pi_pos s (θ₀ - Real.pi)
  have hdiry : ‖y‖⁻¹ • y = c j s' := by
    rw [← hss]
    conv_lhs => arg 2; rw [he]
    rw [inv_smul_smul₀ (norm_ne_zero_iff.2 hy0)]
  by_cases hmem : (j, s') ∈ ({i} : Set (Fin n)) ×ˢ ball θ₀ δ
  · obtain ⟨rfl, hs⟩ := hmem
    refine ⟨(s', ‖y‖), hBδ ?_, ?_⟩
    · rw [← Prod.mk.eta (p := b₀), ← ball_prod_same]
      exact ⟨hs, hy'⟩
    · show ‖y‖ • c j s' = y
      rw [← hdiry, smul_inv_smul₀ (norm_ne_zero_iff.2 hy0)]
  · refine absurd ⟨(j, s'), ⟨⟨trivial, ?_⟩, hmem⟩, hdiry.symm⟩ hy
    exact ⟨hs'.1, by linarith [hs'.2]⟩

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **A surface in a cone fills it.**  If outside the radius `a₀` the surface of a diagram lies in
the cone over the output link and the inner balls lie within this radius, then for `a₀ < a` it
contains the whole cone. -/
theorem cone_subset_carrier (D : Diagram L T) {a₀ a : ℝ} (h0 : 0 < a₀) (h1 : a₀ < 1)
    (ha : a₀ < a)
    (hb : ∀ i, (D.ball i).image ⊆ closedBall 0 a₀)
    (hcone : ∀ x ∈ D.surface.carrier, a₀ < ‖x‖ → ∃ p ∈ T.carrier, x = ‖x‖ • (p : E4)) :
    T.cone a ⊆ D.surface.carrier := by
  obtain ⟨n, c, N, hc, -, -, -, hinj, -, hcar, -⟩ := RadialDiagram.exists_curves T
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, hjinj, hjd, -, -, -, hScar, hSbd, -, -⟩ :=
    D.surface.exists_parametrization'
  have hclosed : IsClosed D.surface.carrier := hScar ▸ (isCompact_range hj.continuous).isClosed
  have hTsub : Subtype.val '' T.carrier ⊆ D.surface.carrier :=
    D.crosses_standard'.1.symm.subset.trans inter_subset_left
  have hcmem : ∀ i t, c i t ∈ Subtype.val '' T.carrier := fun i t => hcar ▸ ⟨i, t, rfl⟩
  have hcone' : ∀ u, a₀ < ‖j u‖ → ∃ k s, j u = ‖j u‖ • c k s := fun u hu => by
    obtain ⟨p, hp, e⟩ := hcone (j u) (hScar ▸ mem_range_self u) hu
    obtain ⟨k, s, hks⟩ := (Set.ext_iff.1 hcar p).1 ⟨p, hp, rfl⟩
    exact ⟨k, s, by rw [← hks]; exact e⟩
  have hbdry : ∀ u, a₀ < ‖j u‖ → ((𝓡∂ 2).IsBoundaryPoint u ↔ ‖j u‖ = 1) := by
    intro u hu
    constructor
    · intro hub
      have : j u ∈ D.surface.boundary := hSbd ▸ mem_image_of_mem j hub
      rw [D.boundary_eq'] at this
      rcases this with ⟨p, -, e⟩ | h
      · rw [← e]
        exact mem_sphere_zero_iff_norm.1 p.2
      · obtain ⟨i, p, -, e⟩ := mem_iUnion.1 h
        have := mem_closedBall_zero_iff.1 (hb i (⟨p, sphere_subset_closedBall p.2, e⟩ :
          j u ∈ (D.ball i).image))
        linarith
    · intro hu1
      have : j u ∈ D.surface.boundary := by
        rw [D.boundary_eq']
        left
        rw [← D.crosses_standard'.1]
        exact ⟨hScar ▸ mem_range_self u, ⟨j u, mem_sphere_zero_iff_norm.2 hu1⟩, rfl⟩
      rw [hSbd] at this
      obtain ⟨u', hu', e⟩ := this
      exact hjinj e ▸ hu'
  have key : ∀ i θ, ∀ t ∈ Ioo a₀ 1, t • c i θ ∈ D.surface.carrier := by
    intro i
    let κ : ℝ × ℝ → E4 := fun b => b.2 • c i b.1
    let strip : Set (ℝ × ℝ) := univ ×ˢ Ioo a₀ 1
    have hκc : Continuous κ := continuous_snd.smul ((hc i).contDiff.continuous.comp continuous_fst)
    have hκn : ∀ b : ℝ × ℝ, 0 < b.2 → ‖κ b‖ = b.2 := fun b hb => by
      show ‖b.2 • c i b.1‖ = b.2
      rw [norm_smul, (hc i).norm_eq, mul_one, Real.norm_of_nonneg hb.le]
    let W₁ : Set (ℝ × ℝ) := interior {b | κ b ∈ D.surface.carrier}
    let W₂ : Set (ℝ × ℝ) := (κ ⁻¹' D.surface.carrier)ᶜ
    have hW : ∀ b ∈ strip, κ b ∈ D.surface.carrier → b ∈ W₁ := by
      rintro b ⟨-, hb1, hb2⟩ hmem
      rw [hScar] at hmem
      obtain ⟨u₀, hu₀⟩ := hmem
      have hn0 : ‖j u₀‖ = b.2 := by rw [hu₀, hκn b (h0.trans hb1)]
      have hint : (𝓡∂ 2).IsInteriorPoint u₀ := by
        rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
          hbdry u₀ (hn0.symm ▸ hb1), hn0]
        exact hb2.ne
      set e := extChartAt (𝓡∂ 2) u₀
      have hx₀ : range (𝓡∂ 2) ∈ 𝓝 (e u₀) := mem_interior_iff_mem_nhds.1 hint
      let γ : EuclideanSpace ℝ (Fin 2) → E4 := j ∘ e.symm
      have hγ : ContDiffAt ℝ ∞ γ (e u₀) := by
        have h := (contMDiffAt_iff.1 (hj u₀)).2
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
        exact h.contDiffAt hx₀
      have hγd : HasFDerivAt γ (mfderiv (𝓡∂ 2) (𝓡 4) j u₀) (e u₀) := by
        have h := ((hj u₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp] at h
        exact h.hasFDerivAt hx₀
      have hγ0 : γ (e u₀) = κ b := by
        show j (e.symm (e u₀)) = κ b
        rw [e.left_inv (mem_extChartAt_source u₀), hu₀]
      have hκs : HasStrictFDerivAt κ (fderiv ℝ κ b) b :=
        (contDiff_snd.smul ((hc i).contDiff.comp contDiff_fst)).contDiffAt.hasStrictFDerivAt
          (by simp)
      have hκd : Injective (fderiv ℝ κ b) := by
        have h : HasFDerivAt κ _ b := (hasFDerivAt_snd (𝕜 := ℝ) (p := b)).fun_smul
          (((hc i).contDiff.differentiable (by simp) b.1).hasDerivAt.hasFDerivAt.comp b
            (hasFDerivAt_fst (𝕜 := ℝ) (p := b)))
        rw [h.fderiv, injective_iff_map_eq_zero]
        rintro ⟨α, β⟩ hv
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.toSpanSingleton_apply] at hv
        have hβ : β = 0 := by
          have h' := congrArg (fun z => ⟪c i b.1, z⟫) hv
          simpa [inner_add_right, real_inner_smul_right, (hc i).inner_deriv, (hc i).norm_eq]
            using h'
        have hα : α = 0 := by
          simpa [hβ, (hc i).deriv_ne, (h0.trans hb1).ne'] using hv
        exact Prod.ext hα hβ
      have hev := eventually_mem_range_of_factor (by simp) hκs hκd
        (hγ.hasStrictFDerivAt' hγd (by simp)) (hjd u₀) hγ0 fun B hB => by
          have hnear := eventually_mem_image_cone hc hinj i (h0.trans hb1) hB
          have hlim : Tendsto γ (𝓝 (e u₀)) (𝓝 (κ b)) := hγ0 ▸ hγ.continuousAt
          have hbig : ∀ᶠ y in 𝓝 (κ b), a₀ < ‖y‖ := continuous_norm.continuousAt.eventually
            (lt_mem_nhds (by show a₀ < ‖κ b‖; rw [hκn b (h0.trans hb1)]; exact hb1))
          filter_upwards [hlim.eventually (hnear.and hbig)] with u hu
          exact hu.1 (hcone' _ hu.2)
      refine mem_interior_iff_mem_nhds.2 (hev.mono fun z hz => ?_)
      show κ z ∈ D.surface.carrier
      rw [hScar]
      exact range_comp_subset_range _ _ hz
    have hW₂ : IsOpen W₂ := (hclosed.preimage hκc).isOpen_compl
    have hne : (strip ∩ W₁).Nonempty := by
      obtain ⟨u₁, hu₁⟩ : c i 0 ∈ range j := hScar ▸ hTsub (hcmem i 0)
      have h10 : κ (0, 1) = c i 0 := one_smul ℝ _
      have hnear := eventually_mem_image_cone hc hinj i (b₀ := (0, 1)) one_pos
        (B := univ ×ˢ Ioi 0) ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, one_pos⟩)
      have hbig : ∀ᶠ y in 𝓝 (κ (0, 1)), a₀ < ‖y‖ := continuous_norm.continuousAt.eventually
        (lt_mem_nhds (by show a₀ < ‖κ (0, 1)‖; rw [hκn _ one_pos]; exact h1))
      have hlim : Tendsto j (𝓝 u₁) (𝓝 (κ (0, 1))) := by
        rw [h10, ← hu₁]
        exact hj.continuous.continuousAt
      obtain ⟨u, ⟨hu, hua⟩, hui⟩ := mem_closure_iff_nhds.1
        ((𝓡∂ 2).dense_interior u₁) _ (hlim.eventually (hnear.and hbig))
      obtain ⟨b, ⟨-, hb⟩, hbu⟩ := hu (hcone' u hua)
      have hbn : ‖j u‖ = b.2 := hbu ▸ hκn b hb
      have hu1 : ‖j u‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (D.carrier_subset' (hScar ▸ mem_range_self u))
      have hlt : ‖j u‖ < 1 := lt_of_le_of_ne hu1 fun h =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint u).1 hui ((hbdry u hua).2 h)
      have hbdom : b ∈ strip := ⟨trivial, by rw [← hbn]; exact ⟨hua, hlt⟩⟩
      exact ⟨b, hbdom, hW b hbdom (hScar ▸ ⟨u, hbu.symm⟩)⟩
    have hsub : strip ⊆ W₁ := by
      refine (isPreconnected_univ.prod isPreconnected_Ioo).subset_left_of_subset_union
        isOpen_interior hW₂ ?_ (fun b hb => ?_) hne
      · exact disjoint_left.2 fun b hb hb' => hb' (interior_subset hb :)
      · by_cases h : κ b ∈ D.surface.carrier
        · exact Or.inl (hW b hb h)
        · exact Or.inr h
    exact fun θ t ht =>
      (interior_subset (hsub (⟨trivial, ht⟩ : ((θ, t) : ℝ × ℝ) ∈ strip)) :)
  rintro _ ⟨p, hp, t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [one_smul]
    exact hTsub ⟨p, hp, rfl⟩
  · obtain ⟨i, θ, e⟩ := (Set.ext_iff.1 hcar p).1 ⟨p, hp, rfl⟩
    rw [e]
    exact key i θ t ⟨ha.trans_le ht.1, ht1⟩

/-- **Straightening along a germ.**  If a smooth map is the identity on the sphere, pushes
outwards there and near the output link sends the surface with its framing to the scaled framing
vectors of the link, then an isotopy of the ball makes the diagram straight. -/
theorem exists_isStraight_image_of_germ (D : Diagram L T) {g : E4 → E4} (hg : ContDiff ℝ ∞ g)
    (hfix : ∀ y ∈ sphere (0 : E4) 1, g y = y)
    (hpos : ∀ y ∈ sphere (0 : E4) 1, 0 < ⟪y, fderiv ℝ g y y⟫) {Ω : Set E4} (hΩ : IsOpen Ω)
    (hTΩ : Subtype.val '' T.carrier ⊆ Ω)
    (hgv : ∀ v ∈ D.surface.normal, v.proj ∈ Ω → ∃ w ∈ T.framing,
      g v.proj = ‖v.proj‖ • (w.proj : E4) ∧ fderiv ℝ g v.proj v.2 = ‖v.proj‖ • sphereVec w) :
    ∃ (f : ℝ → E4 → E4) (D' : Diagram L T) (a : ℝ),
      IsBallIsotopy f ∧ D'.IsStraight a ∧
        IsImageUnder (f 1) D.ball D.surface D'.ball D'.surface := by
  obtain ⟨f, hf, hev⟩ := exists_isBallIsotopy_of_germ hg hfix hpos
  obtain ⟨W₀, hW₀, hSW₀, hfg⟩ := eventually_nhdsSet_iff_exists.1 hev
  obtain ⟨D', himg, -⟩ := hf.exists_image_diagram 1 D
  refine ⟨f, D', ?_⟩
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, -, -, hν, hνp, -, hScar, -, -, hSn⟩ :=
    D.surface.exists_parametrization'
  have hcompact : IsCompact D.surface.carrier := hScar ▸ isCompact_range hj.continuous
  have hnor : ∀ x ∈ D.surface.carrier, ∃ v ∈ D.surface.normal, v.proj = x := fun x hx => by
    rw [hScar] at hx
    obtain ⟨u, rfl⟩ := hx
    exact ⟨ν u, hSn ▸ mem_range_self u, hνp u⟩
  have hprojv : ∀ v ∈ D.surface.normal, v.proj ∈ D.surface.carrier :=
    fun v hv => D.surface.proj_mem_carrier_of_mem_normal hv
  have hTS : D.surface.carrier ∩ sphere (0 : E4) 1 ⊆ Subtype.val '' T.carrier := fun x hx => by
    have h := D.crosses_standard'.1
    rw [show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe] at h
    exact h ▸ hx
  -- the radius
  let K₁ : Set E4 := f 1 '' (D.surface.carrier \ (Ω ∩ W₀))
  have hK₁ : IsClosed K₁ := ((hcompact.diff (hΩ.inter hW₀)).image
    (hf.contDiff_apply 1).continuous).isClosed
  have hK₁ball : K₁ ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x, ⟨hx, hxn⟩, rfl⟩
    refine hf.mapsTo_ball 1 (mem_ball_zero_iff.2 (lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 (D.carrier_subset' hx)) fun h => hxn ?_))
    have hs : x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 h
    exact ⟨hTΩ (hTS ⟨hx, hs⟩), hSW₀ hs⟩
  have hBc : IsClosed (⋃ i, (D'.ball i).image) := isClosed_iUnion_of_finite fun i => by
    obtain ⟨V, -, hV, hsm, -⟩ := (D'.ball i).exists_open'
    exact ((isCompact_closedBall 0 1).image_of_continuousOn (hsm.continuousOn.mono hV)).isClosed
  obtain ⟨a₀, ⟨ha₀, ha₁⟩, ha⟩ := exists_pos_lt_subset_ball one_pos (hK₁.union hBc)
    (union_subset hK₁ball (iUnion_subset D'.image_subset'))
  have hball : ∀ i, (D'.ball i).image ⊆ closedBall 0 a₀ := fun i =>
    ((subset_iUnion (fun i => (D'.ball i).image) i).trans subset_union_right).trans
      (ha.trans ball_subset_closedBall)
  -- the framing vectors of the image
  have hframe : ∀ v ∈ D.surface.normal, a₀ < ‖f 1 v.proj‖ → ∃ w ∈ T.framing,
      tangentMap (𝓡 4) (𝓡 4) (f 1) v = ⟨‖f 1 v.proj‖ • (w.proj : E4), ‖f 1 v.proj‖ • sphereVec w⟩ ∧
      ‖f 1 v.proj‖ ≤ 1 ∧ f 1 v.proj = ‖f 1 v.proj‖ • (w.proj : E4) := by
    intro v hv hlt
    have hin : v.proj ∈ Ω ∩ W₀ := by
      by_contra hn
      have h := mem_ball_zero_iff.1 (ha (Or.inl (mem_image_of_mem (f 1) ⟨hprojv v hv, hn⟩)))
      linarith
    obtain ⟨w, hw, e1, e2⟩ := hgv v hv hin.1
    have heq : f 1 =ᶠ[𝓝 v.proj] g := Filter.eventually_of_mem (hW₀.mem_nhds hin.2) hfg
    have hn : ‖f 1 v.proj‖ = ‖v.proj‖ := by
      rw [heq.self_of_nhds, e1, norm_smul, mem_sphere_zero_iff_norm.1 w.proj.2, mul_one, norm_norm]
    refine ⟨w, hw, ?_, ?_, by rw [hn, heq.self_of_nhds, e1]⟩
    · rw [hn]
      refine Bundle.TotalSpace.ext (heq.self_of_nhds.trans e1) (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) (f 1) v.proj v.2 = ‖v.proj‖ • sphereVec w
      rw [mfderiv_eq_fderiv, heq.fderiv_eq]
      exact e2
    · rw [hn]
      exact mem_closedBall_zero_iff.1 (D.carrier_subset' (hprojv v hv))
  have hcone : ∀ y ∈ D'.surface.carrier, a₀ < ‖y‖ → ∃ p ∈ T.carrier, y = ‖y‖ • (p : E4) := by
    rw [← himg.2.1]
    rintro _ ⟨x, hx, rfl⟩ hlt
    obtain ⟨v, hv, rfl⟩ := hnor x hx
    obtain ⟨w, hw, -, -, e⟩ := hframe v hv hlt
    obtain ⟨n, K, ν', -, -, hp, -, htan, hF⟩ := T.exists_parametrization'
    rw [hF] at hw
    obtain ⟨i, t, rfl⟩ := hw
    refine ⟨(ν' i t).proj, ?_, e⟩
    rw [OrientedFramedLink.carrier, htan, hp]
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have ha_mid : a₀ < (a₀ + 1) / 2 ∧ (a₀ + 1) / 2 < 1 := ⟨by linarith, by linarith⟩
  have hfill := D'.cone_subset_carrier ha₀ ha₁ ha_mid.1 hball hcone
  refine ⟨(a₀ + 1) / 2, hf, ⟨by linarith, ha_mid.2, ?_, ?_, fun i =>
    (hball i).trans (closedBall_subset_closedBall ha_mid.1.le)⟩, himg⟩
  · refine subset_antisymm ?_ fun y hy => ⟨hfill hy, ?_⟩
    · rintro y ⟨hy, hya⟩
      obtain ⟨p, hp, e⟩ := hcone y hy (ha_mid.1.trans_le hya)
      exact ⟨p, hp, ‖y‖, ⟨hya, mem_closedBall_zero_iff.1 (D'.carrier_subset' hy)⟩, e⟩
    · obtain ⟨p, -, t, ht, rfl⟩ := hy
      show _ ≤ ‖t • (p : E4)‖
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
        Real.norm_of_nonneg (by linarith [ht.1])]
      exact ht.1
  · rw [← himg.2.2.2]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨v, hv, rfl⟩, hva⟩
      obtain ⟨w, hw, e, hle, -⟩ := hframe v hv (ha_mid.1.trans_le hva)
      exact ⟨w, hw, _, ⟨hva, hle⟩, e⟩
    · rintro _ ⟨w, hw, t, ht, rfl⟩
      have ht0 : 0 < t := by linarith [ht.1]
      have hn : ‖t • (w.proj : E4)‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 w.proj.2, mul_one, Real.norm_of_nonneg ht0.le]
      refine ⟨?_, ?_⟩
      · obtain ⟨n, c, N, hc, hN, -, -, hinj, -, -, hfra⟩ := RadialDiagram.exists_curves T
        obtain ⟨i, s, hs⟩ := (Set.ext_iff.1 hfra _).1 ⟨w, hw, rfl⟩
        have hwc : w.proj ∈ T.carrier := by
          obtain ⟨m, K, ν', -, -, hp, -, htan, hF⟩ := T.exists_parametrization'
          rw [hF] at hw
          obtain ⟨k, r, rfl⟩ := hw
          rw [OrientedFramedLink.carrier, htan, hp]
          exact ⟨_, ⟨k, r, 1, one_pos, rfl⟩, rfl⟩
        have hy := hfill ⟨w.proj, hwc, t, ht, rfl⟩
        rw [← himg.2.1] at hy
        obtain ⟨x, hx, hfx⟩ := hy
        obtain ⟨v, hv, rfl⟩ := hnor x hx
        have hnx : ‖f 1 v.proj‖ = t := by rw [hfx, hn]
        obtain ⟨w', hw', e, -, ep⟩ := hframe v hv (by rw [hnx]; linarith [ht.1])
        rw [hnx] at e ep
        refine ⟨v, hv, e.trans ?_⟩
        obtain ⟨i', s', hs'⟩ := (Set.ext_iff.1 hfra _).1 ⟨w', hw', rfl⟩
        obtain ⟨hp, hq⟩ := Prod.ext_iff.1 hs
        obtain ⟨hp', hq'⟩ := Prod.ext_iff.1 hs'
        have hpp : (w'.proj : E4) = w.proj := smul_right_injective E4 ht0.ne' (ep.symm.trans hfx)
        obtain ⟨rfl, m, hm⟩ := hinj i' i s' s (hp'.symm.trans (hpp.trans hp))
        have hper : N i' s' = N i' s := by
          rw [show s' = s + m * (2 * Real.pi) by linarith, (hN i').int_mul m s]
        have hqq : sphereVec w' = sphereVec w := (hq'.trans hper).trans hq.symm
        rw [hpp, hqq]
      · show _ ≤ ‖t • (w.proj : E4)‖
        rw [hn]
        exact ht.1

/-- **Straightening from local maps.**  If every point of the output link has a neighbourhood
with a map which is the identity on the sphere, pushes outwards there and sends the surface with
its framing to the scaled values of a field of the link, then an isotopy of the ball makes the
diagram straight: the local maps are glued to a germ. -/
theorem exists_isStraight_image_of_local (D : Diagram L T) {U : Set E4} {R V : E4 → E4}
    (hU : IsOpen U) (hTU : Subtype.val '' T.carrier ⊆ U)
    (hval : ∀ x ∈ U, ∃ v ∈ T.framing, R x = (v.proj : E4) ∧ V x = sphereVec v)
    (hloc : ∀ q ∈ Subtype.val '' T.carrier, ∃ (O : Set E4) (G : E4 → E4), IsOpen O ∧ q ∈ O ∧
      ContDiffOn ℝ ∞ G O ∧ (∀ x ∈ O ∩ sphere (0 : E4) 1, G x = x) ∧
      (∀ x ∈ O ∩ sphere (0 : E4) 1, 0 < ⟪x, fderiv ℝ G x x⟫) ∧
      (∀ x ∈ O ∩ D.surface.carrier, G x = ‖x‖ • R (‖x‖⁻¹ • x)) ∧
      ∀ v ∈ D.surface.normal, v.proj ∈ O →
        fderiv ℝ G v.proj v.2 = ‖v.proj‖ • V (‖v.proj‖⁻¹ • v.proj)) :
    ∃ (f : ℝ → E4 → E4) (D' : Diagram L T) (a : ℝ),
      IsBallIsotopy f ∧ D'.IsStraight a ∧
        IsImageUnder (f 1) D.ball D.surface D'.ball D'.surface := by
  choose! O G hO hqO hG hGfix hGpos hGval hGder using hloc
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, -, -, -, -, -, hScar, -, -, -⟩ :=
    D.surface.exists_parametrization'
  have hC : IsCompact (Subtype.val '' T.carrier : Set E4) := by
    have h := D.crosses_standard'.1
    rw [show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe] at h
    exact h ▸ (hScar ▸ isCompact_range hj.continuous).inter_right isClosed_sphere
  obtain ⟨t, htC, ht, hcover⟩ := hC.elim_finite_subcover_image (c := O) hO
    fun q hq => mem_biUnion hq (hqO q hq)
  have : Fintype t := ht.fintype
  obtain ⟨N, hN, hCN, hNU⟩ :=
    exists_compact_between hC (isOpen_biUnion fun q hq => hO q (htC hq)) hcover
  let O' : Option t → Set E4 := fun o => o.elim Nᶜ fun q => O q
  let G' : Option t → E4 → E4 := fun o => o.elim (fun x => x) fun q => G q
  have hO' : ∀ o, IsOpen (O' o) := by
    rintro (_ | q)
    · exact hN.isClosed.isOpen_compl
    · exact hO q (htC q.2)
  have hcov : ∀ x, ∃ o, x ∈ O' o := fun x => by
    by_cases hx : x ∈ N
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hNU hx)
      exact ⟨some ⟨q, hq⟩, hxq⟩
    · exact ⟨none, hx⟩
  have hG' : ∀ o, ContDiffOn ℝ ∞ (G' o) (O' o) := by
    rintro (_ | q)
    · exact contDiffOn_id
    · exact hG q (htC q.2)
  obtain ⟨g, hg, hgw⟩ := exists_contDiff_glue hO' hcov hG'
  have hfixO : ∀ x ∈ sphere (0 : E4) 1, ∀ o, x ∈ O' o → G' o x = x := by
    rintro x hx (_ | q) hxo
    · rfl
    · exact hGfix q (htC q.2) x ⟨hxo, hx⟩
  have hposO : ∀ x ∈ sphere (0 : E4) 1, ∀ o, x ∈ O' o → 0 < ⟪x, fderiv ℝ (G' o) x x⟫ := by
    rintro x hx (_ | q) hxo
    · simp [G', mem_sphere_zero_iff_norm.1 hx]
    · exact hGpos q (htC q.2) x ⟨hxo, hx⟩
  have hunit : ContinuousOn (fun y : E4 => ‖y‖⁻¹ • y) {0}ᶜ := fun y hy =>
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul
      continuousAt_id).continuousWithinAt
  refine D.exists_isStraight_image_of_germ hg (fun x hx => ?_) (fun x hx => ?_)
    (Ω := interior N ∩ ({0}ᶜ ∩ (fun y : E4 => ‖y‖⁻¹ • y) ⁻¹' U))
    (isOpen_interior.inter (hunit.isOpen_inter_preimage isOpen_compl_singleton hU))
    (fun x hx => ?_) fun v hv hvΩ => ?_
  · obtain ⟨w, -, -, -, hw⟩ := hgw x
    exact (hw x (hfixO x hx)).1
  · obtain ⟨w, hw0, hwz, hw1, hw⟩ := hgw x
    rw [(hw x (hfixO x hx)).2 x, inner_sum]
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    refine Finset.sum_pos' (fun o' _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩
    · rw [real_inner_smul_right]
      by_cases h : x ∈ O' o'
      · exact mul_nonneg (hw0 o') (hposO x hx o' h).le
      · simp [hwz o' h]
    · rw [real_inner_smul_right]
      exact mul_pos ((hw0 o).lt_of_ne ho.symm)
        (hposO x hx o (by_contra fun h => ho (hwz o h)))
  · have hx' := hx
    obtain ⟨p, -, rfl⟩ := hx
    have hp : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    refine ⟨hCN hx', fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hp
      exact zero_ne_one hp
    · show ‖(p : E4)‖⁻¹ • (p : E4) ∈ U
      rw [hp, inv_one, one_smul]
      exact hTU hx'
  · obtain ⟨hvN, -, hvU⟩ := hvΩ
    obtain ⟨u, hu, hR, hV⟩ := hval _ hvU
    obtain ⟨w, -, hwz, hw1, hw⟩ := hgw v.proj
    have hact : ∀ o, v.proj ∈ O' o → G' o v.proj = ‖v.proj‖ • (u.proj : E4) ∧
        fderiv ℝ (G' o) v.proj v.2 = ‖v.proj‖ • sphereVec u := by
      rintro (_ | q) hvo
      · exact absurd (interior_subset hvN) hvo
      · exact ⟨(hGval q (htC q.2) _ ⟨hvo, D.surface.proj_mem_carrier_of_mem_normal hv⟩).trans
          (congrArg _ hR), (hGder q (htC q.2) v hv hvo).trans (congrArg _ hV)⟩
    refine ⟨u, hu, (hw _ fun o ho => (hact o ho).1).1, ?_⟩
    rw [(hw _ fun o ho => (hact o ho).1).2 v.2]
    have e : ∀ o, w o • fderiv ℝ (G' o) v.proj v.2 = w o • (‖v.proj‖ • sphereVec u) := fun o => by
      by_cases h : v.proj ∈ O' o
      · rw [(hact o h).2]
      · simp [hwz o h]
    rw [Finset.sum_congr rfl fun o _ => e o, ← Finset.sum_smul, hw1, one_smul]

/-- **Straightening.**  An isotopy of the closed ball carries every diagram to a straight one. -/
theorem exists_isStraight_image (D : Diagram L T) :
    ∃ (f : ℝ → E4 → E4) (D' : Diagram L T) (a : ℝ),
      IsBallIsotopy f ∧ D'.IsStraight a ∧
        IsImageUnder (f 1) D.ball D.surface D'.ball D'.surface := by
  obtain ⟨U, R, V, hU, hTU, hR, hV, hval, hfix⟩ := T.exists_linkField
  exact D.exists_isStraight_image_of_local hU hTU hval fun q hq =>
    D.exists_local_straightening hU hTU hR hV hval hfix hq

end Diagram

end Lasagna

end
