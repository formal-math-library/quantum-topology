import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfTangentField
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Regular levels of a surface in space-time

Over times at which a compact surface in space-time is nowhere horizontal, and is oriented by a
horizontal tangent field, its levels are links that run along the field, unique up to isotopy. The
surface may be any family of curves in space indexed by one real parameter, and need only be cut
out over those times, so that a time at which the surface ends is allowed.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Over the times in `I` the set `T` is cut out by two equations with horizontal differential of
full rank, and `V` is horizontal, tangent to `T` and nowhere zero on it. -/
structure IsLevelField (T : Set SpaceTime) (I : Set ℝ) (V : SpaceTime → Space) : Prop where
  /-- The field is smooth. -/
  smooth : ContDiff ℝ ∞ V
  /-- The equations, to which the field is tangent. -/
  exists_equation : ∀ p ∈ T, p.2 ∈ I → ∃ (N : Set SpaceTime) (q : SpaceTime → ℝ × ℝ),
    IsOpen N ∧ p ∈ N ∧ ContDiffOn ℝ ∞ q N ∧ (∀ x ∈ N, x.2 ∈ I → (x ∈ T ↔ q x = 0)) ∧
    ∀ x ∈ N, Surjective (fun v : Space => fderiv ℝ q x (v, 0)) ∧
      (x ∈ T → x.2 ∈ I → fderiv ℝ q x (V x, 0) = 0)
  /-- The field does not vanish. -/
  ne_zero : ∀ p ∈ T, p.2 ∈ I → V p ≠ 0

/-- The link `L` is the level of `T` at the time `t`, running along the field `V`. -/
def IsLevelLink (T : Set SpaceTime) (V : SpaceTime → Space) (t : ℝ) (L : Link) : Prop :=
  L.image = {x | (x, t) ∈ T} ∧
    ∀ i s, ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) s = r • V (L.curve i s, t)

variable {T : Set SpaceTime} {I : Set ℝ} {V : SpaceTime → Space}

/-- Two links of one level differ by a numbering and by changes of parameter. -/
lemma IsLevelLink.exists_reparam {t : ℝ} {L L' : Link} (h : IsLevelLink T V t L)
    (h' : IsLevelLink T V t L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → CircleReparam),
      ∀ i s, L.curve i s = L'.curve (e i) ((g i).toFun s) := by
  refine Link.exists_reparam_of_image_eq_of_direction (h.1.trans h'.1.symm) fun i => ?_
  have hmem : L.curve i 0 ∈ L'.image :=
    h'.1.symm ▸ h.1 ▸ mem_iUnion.2 ⟨i, (0 : ℝ), rfl⟩
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 hmem
  obtain ⟨r, hr, hd⟩ := h.2 i 0
  obtain ⟨r', hr', hd'⟩ := h'.2 j s
  refine ⟨0, j, s, hs.symm, r / r', div_pos hr hr', ?_⟩
  rw [hd, hd', hs, smul_smul, div_mul_cancel₀ r hr'.ne']

/-- A surjection of space onto the plane killing a non-zero vector kills only its multiples. -/
lemma exists_smul_of_ker {A : Space →ₗ[ℝ] ℝ × ℝ} (hA : Surjective A) {v w : Space} (hv : v ≠ 0)
    (hAv : A v = 0) (hAw : A w = 0) : ∃ c : ℝ, w = c • v := by
  have hdim : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hA, finrank_top, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self] at this
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hAv⟩ : LinearMap.ker A)
    (fun h => hv (Subtype.ext_iff.1 h))).1 hdim ⟨w, hAw⟩
  exact ⟨c, (Subtype.ext_iff.1 hc).symm⟩

namespace IsLevelField

variable (h : IsLevelField T I V)
include h

/-- At a level, horizontal vectors are pinned down by the equations and one coordinate along a
vector not orthogonal to the field. -/
lemma bijective_horizontal {x : SpaceTime} (hxT : x ∈ T) (hxI : x.2 ∈ I) {q : SpaceTime → ℝ × ℝ}
    (hs : Surjective (fun v : Space => fderiv ℝ q x (v, 0))) (ht : fderiv ℝ q x (V x, 0) = 0)
    {w : Space}
    (hw : ⟪w, V x⟫ ≠ 0) {v : Space} (hv : fderiv ℝ q x (v, 0) = 0) (hwv : ⟪w, v⟫ = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_of_ker
    (A := ((fderiv ℝ q x).comp (ContinuousLinearMap.inl ℝ Space ℝ)).toLinearMap) hs
    (h.ne_zero x hxT hxI) ht hv
  rw [real_inner_smul_right, mul_eq_zero, or_iff_left hw] at hwv
  simp [hwv]

/-- The level at a time of `I` is a link along the field. -/
theorem exists_levelLink (hT : IsCompact T) {t : ℝ} (ht : t ∈ I) :
    ∃ L : Link, IsLevelLink T V t L := by
  set S : Set Space := {x | (x, t) ∈ T}
  have hS : IsCompact S := (hT.image continuous_fst).of_isClosed_subset
    (hT.isClosed.preimage (continuous_id.prodMk continuous_const)) fun x hx => ⟨_, hx, rfl⟩
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.exists_pos_norm_le
  let f : ContDiffBump (0 : Space) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hf : ∀ x ∈ S, f x = 1 := fun x hx =>
    f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith [hSR x hx]))
  have hV : ContDiff ℝ ∞ fun x => f x • V (x, t) :=
    f.contDiff.smul (h.smooth.comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨L, hL, hd⟩ := Link.exists_of_tangentField hS hV (f.hasCompactSupport.smul_right)
    (fun x hx => by rw [hf x hx, one_smul]; exact h.ne_zero _ hx ht) fun x hx => by
    obtain ⟨N, q, hN, hxN, hq, hTq, hdq⟩ := h.exists_equation _ hx ht
    have hN' : IsOpen {y : Space | (y, t) ∈ N} :=
      hN.preimage (continuous_id.prodMk continuous_const)
    let g : Space → ℝ × (ℝ × ℝ) := fun y => (⟪V (x, t), y⟫, q (y, t))
    have hg : ContDiffOn ℝ ∞ g {y : Space | (y, t) ∈ N} :=
      (contDiff_const.inner ℝ contDiff_id).contDiffOn.prodMk
        (hq.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hy)
    have hgd : ∀ y : Space, (y, t) ∈ N → HasFDerivAt g ((innerSL ℝ (V (x, t))).prod
        ((fderiv ℝ q (y, t)).comp (ContinuousLinearMap.inl ℝ Space ℝ))) y := fun y hy =>
      (innerSL ℝ (V (x, t))).hasFDerivAt.prodMk
        (((hq.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y
          (hasFDerivAt_prodMk_left y t))
    have hinj : Injective (fderiv ℝ g x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [(hgd x hxN).fderiv] at hv
      exact h.bijective_horizontal hx ht (hdq _ hxN).1 ((hdq _ hxN).2 hx ht)
        (w := V (x, t)) (by simpa using h.ne_zero _ hx ht) (congrArg Prod.snd hv)
        (congrArg Prod.fst hv)
    obtain ⟨ψ, hxψ, hψN, heq, h1, h2⟩ := exists_smoothChart hN' hg hxN ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ g x).toLinearMap)
        (by simp)).1 hinj⟩
    refine ⟨ψ, hxψ, h1, h2, fun y hy => ?_, fun y hy hyS => ?_⟩
    · rw [heq hy]
      exact hTq _ (hψN hy) ht
    · have hd : fderiv ℝ ψ y = fderiv ℝ g y :=
        (show ψ =ᶠ[𝓝 y] g from
          eventually_of_mem (ψ.open_source.mem_nhds hy) fun z hz => heq hz).fderiv_eq
      rw [hd, (hgd y (hψN hy)).fderiv, hf y hyS, one_smul]
      exact (hdq _ (hψN hy)).2 hyS ht
  refine ⟨L, hL, fun i s => ?_⟩
  obtain ⟨r, hr, hrd⟩ := hd i s
  have hmem : L.curve i s ∈ S := hL ▸ mem_iUnion.2 ⟨i, s, rfl⟩
  exact ⟨r, hr, by rw [hrd, hf _ hmem, one_smul]⟩

end IsLevelField

end Canon
