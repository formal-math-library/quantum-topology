import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# A crossing carried into the cylinder of a twist

An ambient isotopy carries a neighbourhood of a self-crossing of a link onto the cylinder of a
full twist, so that the two branches become the straight strands through it, with no other part
of the link. The second branch may run through the cylinder either way.

## Main definitions

* `Canon.CrossingModel.window`: the coordinates that the isotopy undoes.

## Main results

* `Canon.CrossingModel.exists_ball`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The linear part of the passage from the cylinder to the slab at a crossing, the second branch
running upwards for `σ = 1` and downwards for `σ = -1`. -/
def slabLinear (σ m : ℤ) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin
    !![0, -(σ * m : ℝ) / 8, (σ : ℝ) / 32; 3, 0, 0; 0, (m : ℝ) / 8, 1 / 32]).toContinuousLinearMap

/-- The passage from the cylinder to the slab at a crossing. -/
def toSlab (σ m : ℤ) (p : E) : E := slabLinear σ m p + !₂[0, 3 / 2, 0]

/-- The coordinates at a self-crossing, read in the cylinder. -/
def window (M : Link) (i : Fin M.numComponents) (t₀ u₀ c : ℝ) (σ m : ℤ) (p : E) : E :=
  M.crossingLift i i t₀ u₀ c (toSlab σ m p)

lemma toSlab_apply (σ m : ℤ) (p : E) : toSlab σ m p =
    !₂[σ * (p 2 / 32 - m * p 1 / 8), 3 * p 0 + 3 / 2, p 2 / 32 + m * p 1 / 8] := by
  ext j
  fin_cases j <;>
    simp [toSlab, slabLinear, Matrix.toLpLin_apply, Fin.sum_univ_three, dotProduct] <;> ring

lemma contDiff_toSlab (σ m : ℤ) : ContDiff ℝ ∞ (toSlab σ m) :=
  (slabLinear σ m).contDiff.add contDiff_const

lemma det_slabLinear (σ m : ℤ) :
    LinearMap.det (slabLinear σ m).toLinearMap = 3 * (σ * m) / 128 := by
  show LinearMap.det (Matrix.toEuclideanLin _) = _
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  simp
  ring

lemma toSlab_injective {σ m : ℤ} (hσ : σ = 1 ∨ σ = -1) (hm : m = 1 ∨ m = -1) :
    Injective (toSlab σ m) := fun p q h => by
  rw [toSlab_apply, toSlab_apply] at h
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  simp at h0 h1 h2
  ext j
  fin_cases j <;> rcases hm with rfl | rfl <;> rcases hσ with rfl | rfl <;>
    simp at h0 h2 ⊢ <;> linarith

lemma toSlab_mem_crossingSlab {σ m : ℤ} (hσ : σ = 1 ∨ σ = -1) (hm : m = 1 ∨ m = -1) {p : E}
    (hp : ∀ j, |p j| < 6) : toSlab σ m p ∈ Link.crossingSlab := by
  have h0 := abs_lt.1 (hp 0); have h1 := abs_lt.1 (hp 1); have h2 := abs_lt.1 (hp 2)
  simp only [Link.crossingSlab, mem_ofPred_eq, toSlab_apply, abs_lt]
  rcases hm with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp <;> (repeat' constructor) <;>
    linarith

/-- A smooth injective immersion of space, positive at the origin, is after an ambient isotopy
the identity on a compact set. -/
lemma exists_ambientIsotopy_eqOn {φ : E → E} (hs : ContDiff ℝ ∞ φ) (hinj : Injective φ)
    (hd : ∀ p, Injective (fderiv ℝ φ p)) (hpos : 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap)
    {B : Set E} (hB : IsCompact B) : ∃ ψ : AmbientIsotopy, ∀ p ∈ B, ψ.toFun 1 (φ p) = p := by
  refine exists_ambientIsotopy_eqOn_id
    (Skein.isPositiveEmbedding_of_isOrientationPreserving hs.contMDiff hinj fun q =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hs.contMDiff y).of_le (by simp)) (fun y _ => ?_) (mem_univ 0) ?_
        (mem_univ q)) hB
  · rw [show differential (𝓡 3) (𝓡 3) φ y = fderiv ℝ φ y from
      Skein.Closure.differential_eq_fderiv _ _]
    exact ⟨hd y, LinearMap.surjective_of_injective (f := (fderiv ℝ φ y).toLinearMap) (hd y)⟩
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [Skein.Closure.differential_eq_fderiv]
    exact hpos

variable {M : Link} {i : Fin M.numComponents} {t₀ u₀ c : ℝ}

/-- The cylinder of radius one and half height two. -/
def cylinder : Set E := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ 2}

lemma isCompact_cylinder : IsCompact cylinder := by
  refine Metric.isCompact_of_isClosed_isBounded
    (IsClosed.inter (s₁ := {p : E | p 0 ^ 2 + p 1 ^ 2 ≤ 1}) (s₂ := {p : E | |p 2| ≤ 2})
      (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := 3)).subset fun p hp => ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have := sq_le_sq.2 (hp.2.trans (le_abs_self (2 : ℝ)))
  nlinarith [hp.1]

lemma abs_le_two_of_mem_cylinder {p : E} (hp : p ∈ cylinder) (j : Fin 3) : |p j| ≤ 2 := by
  fin_cases j
  · show |p 0| ≤ 2
    exact abs_le_of_sq_le_sq (by nlinarith [hp.1, sq_nonneg (p 1)]) (by norm_num)
  · show |p 1| ≤ 2
    exact abs_le_of_sq_le_sq (by nlinarith [hp.1, sq_nonneg (p 0)]) (by norm_num)
  · exact hp.2

/-- In one of the two handednesses an ambient isotopy undoes the coordinates at a self-crossing
on the cylinder. -/
theorem exists_ball (h : M.IsCrossingChart i i t₀ u₀ c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (m : ℤ) (_ : m = 1 ∨ m = -1) (ψ : AmbientIsotopy),
      ∀ p ∈ cylinder, ψ.toFun 1 (window M i t₀ u₀ c σ m p) = p := by
  set d := LinearMap.det (fderiv ℝ (M.crossingLift i i t₀ u₀ c) !₂[0, 3 / 2, 0]).toLinearMap
  have hd0 : d ≠ 0 := by
    intro e
    exact (LinearMap.bot_lt_ker_of_det_eq_zero e).ne' (LinearMap.ker_eq_bot.2
      (h.immersed _ (by simp [Link.crossingSlab]; norm_num)))
  obtain ⟨m, hm, hmd⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ 0 < d * (σ * m) := by
    rcases hd0.lt_or_gt with hl | hl <;> rcases hσ with rfl | rfl
    exacts [⟨-1, .inr rfl, by simpa using hl⟩, ⟨1, .inl rfl, by simpa using hl⟩,
      ⟨1, .inl rfl, by simpa using hl⟩, ⟨-1, .inr rfl, by simpa using hl⟩]
  set g : E → E := fun p => Skein.boxMap 2 2 ((1 / 2 : ℝ) • p)
  have hgs : ContDiff ℝ ∞ g :=
    (Skein.contDiff_boxMap 2 2).comp (contDiff_id.const_smul (1 / 2 : ℝ))
  have hgb : ∀ p j, |g p j| < 6 := fun p j => by
    have := Skein.abs_boxMap_lt (two_ne_zero (α := ℝ)) two_ne_zero ((1 / 2 : ℝ) • p)
    norm_num at this
    fin_cases j
    exacts [this.1, this.2.1, this.2.2]
  have hgid : ∀ p : E, (∀ j, |p j| ≤ 2) → g p = p := fun p hp => by
    have hq : ∀ j, |(2 : ℝ)⁻¹ * p j| ≤ 1 := fun j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith [hp j]
    ext j
    fin_cases j <;> simp [g, Skein.boxMap, Skein.Torus.squash_eq_self (hq 0),
      Skein.Torus.squash_eq_self (hq 1), Skein.Torus.squash_eq_self (hq 2)]
  set φ : E → E := fun p => window M i t₀ u₀ c σ m (g p)
  have hφs : ContDiff ℝ ∞ φ :=
    Link.contDiff_crossingLift.comp ((contDiff_toSlab σ m).comp hgs)
  have hslab : ∀ p, toSlab σ m (g p) ∈ Link.crossingSlab := fun p =>
    toSlab_mem_crossingSlab hσ hm (hgb p)
  have hchain : ∀ p, fderiv ℝ φ p = (fderiv ℝ (M.crossingLift i i t₀ u₀ c) (toSlab σ m (g p))).comp
      ((slabLinear σ m).comp (fderiv ℝ g p)) := fun p =>
    ((Link.contDiff_crossingLift.differentiable (by simp) _).hasFDerivAt.comp p
      (((slabLinear σ m).hasFDerivAt.add_const _).comp p
        (hgs.differentiable (by simp) p).hasFDerivAt)).fderiv
  have hLinj : Injective (slabLinear σ m) := fun p q e =>
    toSlab_injective hσ hm (by simp [toSlab, e])
  have hgd : ∀ p, Injective (fderiv ℝ g p) := fun p v w e => by
    have hd : HasFDerivAt g ((fderiv ℝ (Skein.boxMap 2 2) ((1 / 2 : ℝ) • p)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) p :=
      ((Skein.contDiff_boxMap 2 2).differentiable (by simp) _).hasFDerivAt.comp p
        ((hasFDerivAt_id p).const_smul (1 / 2 : ℝ))
    rw [hd.fderiv] at e
    exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((Skein.bijective_fderiv_boxMap two_ne_zero two_ne_zero _).1 e)
  have hφi : Injective φ := fun p q e => by
    exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (Skein.injective_boxMap two_ne_zero two_ne_zero
        (toSlab_injective hσ hm (h.injOn (hslab p) (hslab q) e)))
  have hφd : ∀ p, Injective (fderiv ℝ φ p) := fun p => by
    rw [hchain]
    exact (h.immersed _ (hslab p)).comp (hLinj.comp (hgd p))
  have hpos : 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap := by
    have he : g =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) two_pos] with p hp
      exact hgid p fun j =>
        (PiLp.norm_apply_le p j).trans (mem_ball_zero_iff.1 hp).le
    rw [hchain, he.fderiv_eq, he.self_of_nhds, fderiv_id, ContinuousLinearMap.comp_id]
    show 0 < LinearMap.det ((fderiv ℝ _ (toSlab σ m 0)).toLinearMap ∘ₗ (slabLinear σ m).toLinearMap)
    rw [LinearMap.det_comp, det_slabLinear,
      show toSlab σ m (0 : E) = !₂[0, 3 / 2, 0] by simp [toSlab]]
    show 0 < d * (3 * (σ * m) / 128)
    nlinarith
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn hφs hφi hφd hpos isCompact_cylinder
  refine ⟨m, hm, ψ, fun p hp => ?_⟩
  have := hψ p hp
  rwa [show φ p = window M i t₀ u₀ c σ m p by
    simp only [φ, hgid p (abs_le_two_of_mem_cylinder hp)]] at this

end Canon.CrossingModel
