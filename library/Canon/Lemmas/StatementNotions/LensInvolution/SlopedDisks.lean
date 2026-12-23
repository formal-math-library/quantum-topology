/-
Disks in the torus of two angles between two straight circles of different slopes.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Disks in the torus between two straight circles

A circle `a x + b y = c` of the torus of two angles, with integers `a` and `b`, lifts to parallel
lines of the plane.  A Whitney disk between two such circles of different slopes lifts to a disk
with its boundary on two lines, so its two ends are one point.  A holomorphic one is constant: the
product of the distances from the two lines has no maximum on an open set.

## Main results

* `StatementNotions.LensInvolution.eq_of_isWhitneyDisk`: the ends of a disk are equal.
* `StatementNotions.LensInvolution.eq_const_of_slopedCircle`: a holomorphic disk is constant.
-/

open scoped Manifold ContDiff Real Topology
open Complex Metric Set

namespace StatementNotions.LensInvolution

open HeegaardFloer AngleTorus ModelDisk TorusDisk

/-- **A holomorphic function on the disk with boundary values on two lines is constant.** -/
theorem exists_eq_of_mem_lines {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) {a b c d : ℝ} (h : a * d - b * c ≠ 0) {p : ℂ}
    (hb : ∀ z, ‖z‖ = 1 → a * (g z - p).re + b * (g z - p).im = 0 ∨
      c * (g z - p).re + d * (g z - p).im = 0) : ∃ q, EqOn g (fun _ => q) (closedBall 0 1) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨q, hq⟩ | hopen
  · exact ⟨q, EqOn.of_subset_closure hq hg continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge⟩
  exfalso
  have hU := hopen _ subset_rfl isOpen_ball
  set A : ℂ → ℝ := fun w => a * (w - p).re + b * (w - p).im with hA
  set B : ℂ → ℝ := fun w => c * (w - p).re + d * (w - p).im with hB
  have hF : Continuous fun w => |A w * B w| := by fun_prop
  -- a point of the image off both lines
  obtain ⟨w, ⟨z₀, hz₀, rfl⟩, hw⟩ : ∃ w ∈ g '' ball 0 1, 0 < |A w * B w| := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, g 0 + ε • (⟨d - b, a - c⟩ : ℂ) ∈ g '' ball 0 1 := by
      refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
        (hU.mem_nhds ?_))
      rw [zero_smul, add_zero]
      exact mem_image_of_mem g (mem_ball_self one_pos)
    have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
        ε ∈ ({-A (g 0) / (a * d - b * c), -B (g 0) / (a * d - b * c)} : Set ℝ)ᶜ :=
      Filter.Eventually.filter_mono (nhdsNE_le_cofinite 0) (toFinite _).compl_mem_cofinite
    obtain ⟨ε, e1, e2⟩ := (h1.and h2).exists
    refine ⟨_, e1, abs_pos.2 (mul_ne_zero (fun e => e2 (Or.inl ((eq_div_iff h).2 ?_)))
      fun e => e2 (Or.inr ((eq_div_iff h).2 ?_)))⟩
    · simp only [hA, sub_re, add_re, smul_re, sub_im, add_im, smul_im, smul_eq_mul] at e ⊢
      linear_combination e
    · simp only [hB, sub_re, add_re, smul_re, sub_im, add_im, smul_im, smul_eq_mul] at e ⊢
      linear_combination e
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    (hF.comp_continuousOn hg)
  have hpos : 0 < |A (g z) * B (g z)| := hw.trans_le (hmax (ball_subset_closedBall hz₀))
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hpos.ne' ?_)
    rcases hb z e with e | e
    · rw [show A (g z) = 0 from e, zero_mul, abs_zero]
    · rw [show B (g z) = 0 from e, mul_zero, abs_zero]
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, g z + ε • (g z - p) ∈ g '' ball 0 1 := by
    refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
      (hU.mem_nhds ?_))
    simpa using mem_image_of_mem g hzb
  obtain ⟨ε, ⟨z', hz', e⟩, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  have h4 : |A (g z') * B (g z')| ≤ |A (g z) * B (g z)| := hmax (ball_subset_closedBall hz')
  have h5 : A (g z') * B (g z') = (1 + ε) ^ 2 * (A (g z) * B (g z)) := by
    rw [e]
    simp only [hA, hB, sub_re, add_re, smul_re, sub_im, add_im, smul_im, smul_eq_mul]
    ring
  rw [h5, abs_mul, abs_of_pos (by positivity)] at h4
  have hε' : (0 : ℝ) < ε := hε
  nlinarith [mul_pos hε' hpos, mul_pos (mul_pos hε' hε') hpos]

/-- The circle `a x + b y = c` of the torus of two angles, `s = exp (i c)`. -/
def slopedCircle (a b : ℤ) (s : Circle) : Set AngleTorus := {p | p.1 ^ a * p.2 ^ b = s}

variable {a b c d : ℤ} {s t : Circle} {x y : AngleTorus} {u : C(closedBall (0 : ℂ) 1, AngleTorus)}

/-- A Whitney disk between two such circles lifts to a disk with its boundary on two lines. -/
theorem exists_lift_of_slopedCircle
    (hu : IsWhitneyDisk (slopedCircle a b s) (slopedCircle c d t) x y u) :
    ∃ (v : C(closedBall (0 : ℂ) 1, ℂ)) (p : ℂ), (∀ z, proj (v z) = u z) ∧ proj p = x ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
        a * (v z - p).re + b * (v z - p).im = 0) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
        c * (v z - p).re + d * (v z - p).im = 0 := by
  obtain ⟨h1, -, h3, h4⟩ := hu
  set z₀ : closedBall (0 : ℂ) 1 := circlePt (-(π / 2)) with hz₀
  have hu₀ : u z₀ = x := h1 z₀ coe_circlePt_neg_pi_div_two
  obtain ⟨p, hp⟩ : ∃ p, proj p = u z₀ := ⟨⟨((u z₀).1 : ℂ).arg, ((u z₀).2 : ℂ).arg⟩,
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  obtain ⟨v, hv₀, hv⟩ := exists_lift u z₀ p hp
  -- the angle of a character along the disk
  have key : ∀ (m n : ℤ) (r : Circle) (t₀ t₁ : ℝ), (∀ θ ∈ Icc t₀ t₁, u (circlePt θ) ∈
      slopedCircle m n r) → ∀ θ ∈ Icc t₀ t₁, ∀ θ' ∈ Icc t₀ t₁,
        m * (v (circlePt θ)).re + n * (v (circlePt θ)).im =
          m * (v (circlePt θ')).re + n * (v (circlePt θ')).im := fun m n r t₀ t₁ hr θ hθ θ' hθ' =>
    apply_circlePt_eq ⟨fun z => m * (v z).re + n * (v z).im, by fun_prop⟩ (c := r)
      (fun θ hθ => by
        have e := hr θ hθ
        rw [← hv] at e
        rw [← show (proj (v (circlePt θ))).1 ^ m * (proj (v (circlePt θ))).2 ^ n = r from e]
        simp [proj, AngleTorus.mk, Circle.exp_add]) hθ hθ'
  refine ⟨v, p, hv, hp.trans hu₀, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
    have := key a b s (-(π / 2)) (π / 2) (fun θ hθ => h3 _ (norm_circlePt θ) (by
      rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hθ)) θ hθ _
        ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rw [← hz₀, hv₀] at this
    simp only [sub_re, sub_im]
    linarith
  · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
    have := key c d t (π / 2) (3 * π / 2) (fun θ hθ => h4 _ (norm_circlePt θ) (by
      rw [re_circlePt]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))) θ hθ _
        ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [circlePt_three_pi_div_two, ← hz₀, hv₀] at this
    simp only [sub_re, sub_im]
    linarith

/-- Two lines of different slopes have one common point. -/
theorem eq_of_lines (h : a * d - b * c ≠ 0) {w p : ℂ} (h1 : a * (w - p).re + b * (w - p).im = 0)
    (h2 : c * (w - p).re + d * (w - p).im = 0) : w = p := by
  have h' : (a * d - b * c : ℝ) ≠ 0 := by exact_mod_cast h
  refine sub_eq_zero.1 (Complex.ext ((mul_eq_zero.1 ?_).resolve_left h')
    ((mul_eq_zero.1 ?_).resolve_left h'))
  · linear_combination d * h1 - b * h2
  · linear_combination a * h2 - c * h1

/-- **The ends of a disk between circles of different slopes are equal.** -/
theorem eq_of_isWhitneyDisk (h : a * d - b * c ≠ 0)
    (hu : IsWhitneyDisk (slopedCircle a b s) (slopedCircle c d t) x y u) : x = y := by
  obtain ⟨v, p, hv, rfl, h1, h2⟩ := exists_lift_of_slopedCircle hu
  have hn := norm_circlePt (π / 2)
  have hre : (circlePt (π / 2) : ℂ).re = 0 := by rw [coe_circlePt_pi_div_two, I_re]
  rw [← hu.2.1 _ coe_circlePt_pi_div_two, ← hv, eq_of_lines h (h1 _ hn hre.ge) (h2 _ hn hre.le)]

/-- **A holomorphic disk between circles of different slopes is constant.** -/
theorem eq_const_of_slopedCircle
    {J : ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∀ (s : ℝ) (p : AngleTorus) (w : ℂ), J s p w = I * w) (h : a * d - b * c ≠ 0)
    (hu : IsWhitneyDisk (slopedCircle a b s) (slopedCircle c d t) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, ℂ) J u) : u = ContinuousMap.const _ x := by
  obtain ⟨v, p, hv, rfl, h1, h2⟩ := exists_lift_of_slopedCircle hu
  obtain ⟨q, hq⟩ := exists_eq_of_mem_lines (PlaneModel.continuousOn_diskExtension v)
    ((isHolomorphicDisk_iff hJ hv).1 hh) (a := a) (b := b) (c := c) (d := d) (p := p)
    (by exact_mod_cast h) fun z hz => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [PlaneModel.diskExtension_of_mem v hz']
      exact (le_total 0 z.re).imp (h1 ⟨z, hz'⟩ hz) (h2 ⟨z, hz'⟩ hz)
  have hq' : ∀ z, v z = q := fun z =>
    (PlaneModel.diskExtension_of_mem v z.2).symm.trans (hq z.2)
  ext z : 1
  rw [ContinuousMap.const_apply, ← hu.1 _ coe_circlePt_neg_pi_div_two, ← hv, ← hv, hq', hq']

/-- A holomorphic map carries holomorphic disks to holomorphic disks. -/
theorem isHolomorphicDisk_comp_of_contMDiff {E F X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X]
    [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y] {f : C(X, Y)}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, E)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E)) u) :
    IsHolomorphicDisk 𝓘(ℝ, F)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F)) (f.comp u) := by
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f :=
    fun x => ⟨(hf x).1, ((hf x).2.restrict_scalars ℝ).of_le le_top⟩
  have hext : diskExtension (f.comp u) = f ∘ diskExtension u :=
    funext (MaslovTransport.diskExtension_comp _ u)
  refine ⟨hext ▸ hr.comp_contMDiffOn hu.1, fun z hz => ?_⟩
  have h := (hf.mdifferentiable (by simp) (diskExtension u z)).hasMFDerivAt
  set D : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f (diskExtension u z)
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) (diskExtension u z) f) D
      (range 𝓘(ℂ, E)) (extChartAt 𝓘(ℂ, E) (diskExtension u z) (diskExtension u z)) := h.2
  have hR : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (diskExtension u z) (D.restrictScalars ℝ) :=
    ⟨h.1, h2.restrictScalars ℝ⟩
  rw [hext, mfderiv_comp z hR.mdifferentiableAt
    ((hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)), hR.mfderiv]
  exact (congrArg D (hu.2 z hz)).trans (D.map_smul I _)

/-- The point of the torus in its first symmetric product. -/
noncomputable def coordinate : C(SymmetricProductSpace AngleTorus 1, AngleTorus) :=
  ⟨fun x => TorusModel.symmDiffeomorph.symm x 0,
    (continuous_apply 0).comp TorusModel.symmDiffeomorph.symm.continuous⟩

/-- The coordinate of a tuple. -/
theorem coordinate_mk (p : Fin 1 → AngleTorus) : coordinate (SymmetricProductSpace.mk p) = p 0 :=
  congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0

/-- A point of the first symmetric product is given by its coordinate. -/
theorem mk_coordinate (x : SymmetricProductSpace AngleTorus 1) :
    SymmetricProductSpace.mk (fun _ => coordinate x) = x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  rw [coordinate_mk]
  exact congrArg _ (funext fun i => congrArg p (Subsingleton.elim 0 i))

section Symmetric

variable {α β : Fin 1 → Set AngleTorus} {x y : SymmetricProductSpace AngleTorus 1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}

/-- A disk of the first symmetric product as one of the torus. -/
theorem isWhitneyDisk_coordinate (hα : α 0 ⊆ slopedCircle a b s) (hβ : β 0 ⊆ slopedCircle c d t)
    (hu : IsWhitneyDisk (torus α) (torus β) x y u) :
    IsWhitneyDisk (slopedCircle a b s) (slopedCircle c d t) (coordinate x) (coordinate y)
      (coordinate.comp u) := by
  have h : ∀ {γ : Fin 1 → Set AngleTorus} {A : Set AngleTorus}, γ 0 ⊆ A → ∀ q ∈ torus γ,
      coordinate q ∈ A := by
    rintro γ A hA _ ⟨p, hp, rfl⟩
    exact (coordinate_mk p).symm ▸ hA (hp 0)
  exact ⟨fun z hz => congrArg coordinate (hu.1 z hz), fun z hz => congrArg coordinate (hu.2.1 z hz),
    fun z hz hre => h hα _ (hu.2.2.1 z hz hre), fun z hz hre => h hβ _ (hu.2.2.2 z hz hre)⟩

/-- The ends of a disk of the first symmetric product are equal. -/
theorem eq_of_isWhitneyDisk_symmetric (h : a * d - b * c ≠ 0) (hα : α 0 ⊆ slopedCircle a b s)
    (hβ : β 0 ⊆ slopedCircle c d t) (hu : IsWhitneyDisk (torus α) (torus β) x y u) : x = y := by
  rw [← mk_coordinate x, eq_of_isWhitneyDisk h (isWhitneyDisk_coordinate hα hβ hu), mk_coordinate]

/-- A holomorphic disk of the first symmetric product is constant. -/
theorem eq_const_of_symmetric (h : a * d - b * c ≠ 0) (hα : α 0 ⊆ slopedCircle a b s)
    (hβ : β 0 ⊆ slopedCircle c d t) (hu : IsWhitneyDisk (torus α) (torus β) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) u) :
    u = ContinuousMap.const _ x := by
  have hc := eq_const_of_slopedCircle (fun _ _ _ => rfl) h (isWhitneyDisk_coordinate hα hβ hu)
    (isHolomorphicDisk_comp_of_contMDiff
      (TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff) hh)
  ext z : 1
  rw [ContinuousMap.const_apply, ← mk_coordinate (u z), ← mk_coordinate x]
  exact congrArg (fun p => SymmetricProductSpace.mk fun _ => p) (DFunLike.congr_fun hc z)

end Symmetric

end StatementNotions.LensInvolution
