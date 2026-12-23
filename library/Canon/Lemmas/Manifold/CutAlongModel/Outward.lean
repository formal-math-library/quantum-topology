/-
The outward vectors on the new boundary of a cut manifold.
-/
import Canon.Lemmas.Manifold.CutAlongModel.OfBicollar
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.OutwardOfNegative

/-!
# The new boundary of a cut manifold

A manifold is cut along a hypersurface with a bicollar.  On the two copies of the hypersurface the
outward vectors go to opposite sides of it.

## Main results

* `Manifold.exists_mfderiv_of_isOutwardPointing`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace n) X] {EY HY Y : Type*} [NormedAddCommGroup EY]
  [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace HY Y] {B : Y × ℝ → X}

/-- The level of the bicollar is a smooth function on the manifold. -/
theorem exists_level (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B) :
    ∃ f : X → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ q, f (B q) = lineLevel q.2) ∧
      ∀ x ∉ range B, f x = 1 := by
  have h : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : Y × ℝ => lineLevel q.2 - 1 :=
    (contDiff_lineLevel.sub contDiff_const).contMDiff.comp contMDiff_snd
  refine ⟨fun x => extend B (fun q => lineLevel q.2 - 1) 0 x + 1,
    (contMDiff_extend_zero hB hinj h (isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
      fun q hq => ?_).add contMDiff_const, fun q => ?_, fun x hx => ?_⟩
  · rw [lineLevel_of_two_le, sub_self]
    by_contra! h2
    exact hq ⟨mem_univ _, (abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
  · show extend B _ (0 : X → ℝ) (B q) + 1 = _
    rw [hinj.extend_apply, sub_add_cancel]
  · show extend B _ (0 : X → ℝ) x + 1 = _
    rw [extend_apply' _ _ _ hx, Pi.zero_apply, zero_add]

/-- **The outward vectors on the new boundary.**  Over the end `s` of the bicollar they go across
the hypersurface in the direction of `-s`. -/
theorem exists_mfderiv_of_isOutwardPointing
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B)
    [ChartedSpace (EuclideanHalfSpace n) (bicollarCompl B)]
    (hval : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (Subtype.val : bicollarCompl B → X))
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : bicollarCompl B → X) x))
    {x : bicollarCompl B} {v : TangentSpace (𝓡∂ n) x} (hv : IsOutwardPointing (𝓡∂ n) x v) {y : Y}
    {s : ℝ} (hs : |s| = 1) (hxs : (x : X) = B (y, s)) :
    ∃ (u : EY) (a : ℝ), 0 < a ∧
      (mfderiv (𝓡∂ n) (𝓡∂ n) (bicollarMap B lineFold ∘ Subtype.val) x v :
        EuclideanSpace ℝ (Fin n)) =
          mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, (0 : ℝ)) (u, -(s * a)) := by
  obtain ⟨x, hxK⟩ := x
  obtain rfl : x = B (y, s) := hxs
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨f, hf, hfB, hf1⟩ := exists_level hB hinj
  have hL : deriv lineFold s = s * deriv lineLevel s := by
    rw [deriv_lineFold, lineLevel_of_abs_eq hs, zero_add]
  -- the differentials of the level
  have hd : ∀ (w : TangentSpace (𝓡∂ n) (⟨_, hxK⟩ : bicollarCompl B)) (q : EY × ℝ),
      mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, s) q =
        mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : bicollarCompl B → X) ⟨_, hxK⟩ w →
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (f ∘ Subtype.val : bicollarCompl B → ℝ) ⟨_, hxK⟩ w =
        q.2 * deriv lineLevel s := fun w q hq => by
    have h1 := mfderiv_comp_apply (I' := 𝓡∂ n) (⟨_, hxK⟩ : bicollarCompl B)
      (hf.mdifferentiableAt hn) (hval.mdifferentiableAt hn) w
    have h2 := mfderiv_comp_apply (I' := 𝓡∂ n) (y, s) (hf.mdifferentiableAt hn)
      ((hB _).mdifferentiableAt hn) q
    have h3 := (contDiff_lineLevel.differentiable (by simp)
      s).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp (y, s)
        (hasMFDerivAt_snd (I := J) (I' := 𝓘(ℝ, ℝ)) (y, s))
    rw [show f ∘ B = lineLevel ∘ Prod.snd from funext hfB, h3.mfderiv] at h2
    rw [h1, ← hq, ← h2]
    rfl
  obtain ⟨⟨u, b⟩, hub⟩ := ((hB (y, s)).mfderivToContinuousLinearEquiv hn).surjective
    (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : bicollarCompl B → X) ⟨_, hxK⟩ v)
  refine ⟨u, -(b * deriv lineLevel s), ?_, ?_⟩
  · have hf0 : ∀ z : bicollarCompl B, f (B (y, s)) ≤ f z := fun ⟨z, hz⟩ => by
      rw [hfB, lineLevel_of_abs_eq hs]
      by_cases hr : z ∈ range B
      · obtain ⟨q, rfl⟩ := hr
        rw [hfB]
        exact lineLevel_nonneg ((apply_mem_bicollarCompl hinj).1 hz)
      · rw [hf1 z hr]
        exact zero_le_one
    have h := (isOutwardPointing_iff_mfderiv_neg hv.1
      ((hf.comp hval).mdifferentiableAt hn) hf0 (fun h => ?_) v).1 hv
    · exact neg_pos.2 (hd v (u, b) hub ▸ h)
    · obtain ⟨w, hw⟩ := (hbij ⟨_, hxK⟩).2
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, s) ((0 : EY), (1 : ℝ)))
      have h1 := hd w _ hw.symm
      rw [h, one_mul] at h1
      have h2 := deriv_lineFold_pos hs.ge
      rw [hL, ← h1] at h2
      exact lt_irrefl _ ((mul_zero s).symm ▸ h2)
  · have hsm : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (bicollarMap B lineFold) :=
      contMDiff_bicollarMap hB hinj contDiff_lineFold fun _ => lineFold_of_two_le
    have h1 := mfderiv_comp_apply (I' := 𝓡∂ n) (⟨_, hxK⟩ : bicollarCompl B)
      (hsm.mdifferentiableAt hn) (hval.mdifferentiableAt hn) v
    have h2 := mfderiv_comp_apply (I' := 𝓡∂ n) (y, s) (hsm.mdifferentiableAt hn)
      ((hB _).mdifferentiableAt hn) (u, b)
    have h3 : HasMFDerivAt (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, lineFold s)
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, (0 : ℝ))) := by
      rw [(lineFold_eq_zero_iff hs.ge).2 hs]
      exact ((hB _).mdifferentiableAt hn).hasMFDerivAt
    have h5 :=
      (contDiff_lineFold.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h4 := h3.comp (y, s) (HasMFDerivAt.prodMap (p := (y, s)) (hasMFDerivAt_id (I := J) y) h5)
    rw [bicollarMap_comp hinj, h4.mfderiv] at h2
    refine h1.trans ((congrArg _ hub.symm).trans (h2.symm.trans ?_))
    refine congrArg (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, (0 : ℝ))) (Prod.ext
      (DFunLike.congr_fun (mfderiv_id (I := J) (x := y)) u) ?_)
    refine (DFunLike.congr_fun h5.mfderiv _).trans ?_
    show b * deriv lineFold s = -(s * -(b * deriv lineLevel s))
    rw [hL]
    ring

end Manifold

end
