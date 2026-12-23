import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The meridian discs of a tube in a collared sphere

A collared sphere that contains an open meridian disc of a tube pulls the disc back to a chart of
the round sphere. The chart is made positively oriented by a reflection of the disc, which gives
the sign of the fat vertex.

## Main definitions

* `Canon.PropertyR.chartDet`: the orientation of a map of the plane into the round sphere.
* `Canon.PropertyR.mirror`: the identity or the reflection of the plane.

## Main results

* `Canon.PropertyR.exists_positiveChart`
* `Canon.PropertyR.exists_tubeDiscChart`
-/

noncomputable section

open Set Filter Function Metric Module Matrix Topology
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate

namespace Canon.PropertyR

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The orientation of a map of the plane into the round sphere: the volume spanned by the
position and the two partial derivatives. -/
def chartDet (g : ℂ → Sphere2) (w : ℂ) : ℝ :=
  Link.frameDet (g w).1 (fderiv ℝ (fun z => (g z).1) w 1)
    (fderiv ℝ (fun z => (g z).1) w Complex.I)

/-- The identity for `true`, complex conjugation for `false`. -/
def mirror (s : Bool) : ℂ ≃L[ℝ] ℂ :=
  if s then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

@[simp] theorem mirror_true (w : ℂ) : mirror true w = w := rfl

@[simp] theorem mirror_false (w : ℂ) : mirror false w = conj w := rfl

@[simp] theorem mirror_mirror (s : Bool) (w : ℂ) : mirror s (mirror s w) = w := by
  cases s <;> simp

variable {g : ℂ → Sphere2}

theorem inner_fderiv_sphere {w : ℂ} (hg : DifferentiableAt ℝ (fun z => (g z).1) w) (v : ℂ) :
    ⟪(g w).1, fderiv ℝ (fun z => (g z).1) w v⟫ = 0 := by
  have h1 := hg.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun z => ‖(g z).1‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) w :=
    (hasFDerivAt_const (1 : ℝ) w).congr_of_eventuallyEq
      (.of_forall fun z => by simp [norm_eq_of_mem_sphere (g z)])
  have h3 := DFunLike.congr_fun (h1.unique h2) v
  simpa using h3

theorem chartDet_ne_zero {w : ℂ} (hg : DifferentiableAt ℝ (fun z => (g z).1) w)
    (hi : Injective (fderiv ℝ (fun z => (g z).1) w)) : chartDet g w ≠ 0 := by
  intro h0
  unfold chartDet Link.frameDet at h0
  obtain ⟨a, ha, hzero⟩ := exists_vecMul_eq_zero_iff.2 h0
  set d := fderiv ℝ (fun z => (g z).1) w with hd
  have hsum : a 0 • (g w).1 + d ((a 1 : ℂ) + a 2 * Complex.I) = 0 := by
    have : d ((a 1 : ℂ) + a 2 * Complex.I) = a 1 • d 1 + a 2 • d Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]; simp [Complex.real_smul]
    rw [this]
    ext j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc, ← hd] using congrFun hzero j
  have h := congrArg (fun x => ⟪(g w).1, x⟫) hsum
  simp only [inner_add_right, inner_smul_right, inner_zero_right, hd, inner_fderiv_sphere hg,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (g w)] at h
  have ha0 : a 0 = 0 := by simpa using h
  rw [ha0, zero_smul, zero_add, ← map_zero d] at hsum
  have hz := hi hsum
  refine ha (funext fun i => ?_)
  fin_cases i
  exacts [ha0, by simpa using congrArg Complex.re hz, by simpa using congrArg Complex.im hz]

theorem continuousOn_chartDet {R : ℝ} (hg : ContDiffOn ℝ ∞ (fun z => (g z).1) (ball 0 R)) :
    ContinuousOn (chartDet g) (ball 0 R) := by
  have hd := hg.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h : ∀ v : ℂ,
      ContinuousOn (fun w => (fderiv ℝ (fun z => (g z).1) w v).ofLp) (ball 0 R) := fun v =>
    (PiLp.continuous_ofLp 2 _).comp_continuousOn (hd.clm_apply continuousOn_const)
  rw [continuousOn_iff_continuous_domRestrict]
  unfold chartDet Link.frameDet
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  fin_cases i
  exacts [(continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp hg.continuousOn.domRestrict),
    (continuous_apply j).comp (h 1).domRestrict,
    (continuous_apply j).comp (h Complex.I).domRestrict]

theorem chartDet_comp_conj {w : ℂ}
    (hg : DifferentiableAt ℝ (fun z => (g z).1) (conj w)) :
    chartDet (fun z => g (conj z)) w = -chartDet g (conj w) := by
  have h : fderiv ℝ (fun z => (g (conj z)).1) w =
      (fderiv ℝ (fun z => (g z).1) (conj w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (hg.hasFDerivAt.comp w (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).fderiv
  simp only [chartDet, Link.frameDet, h, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

variable {R : ℝ}

@[simp] theorem norm_mirror (s : Bool) (w : ℂ) : ‖mirror s w‖ = ‖w‖ := by
  cases s <;> simp

theorem mapsTo_mirror (s : Bool) : MapsTo (mirror s) (ball (0 : ℂ) R) (ball 0 R) := fun w h => by
  simpa using h

/-- An immersion of a disc into the sphere keeps the orientation after a reflection or none. -/
theorem exists_mirror (hR : 0 < R) (hg : ContDiffOn ℝ ∞ (fun z => (g z).1) (ball 0 R))
    (hi : ∀ w ∈ ball 0 R, Injective (fderiv ℝ (fun z => (g z).1) w)) :
    ∃ s : Bool, ∀ w ∈ ball 0 R, 0 < chartDet (g ∘ mirror s) w := by
  have hd : ∀ w ∈ ball 0 R, DifferentiableAt ℝ (fun z => (g z).1) w := fun w hw =>
    (hg.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hpre : IsPreconnected (chartDet g '' ball 0 R) :=
    (convex_ball 0 R).isPreconnected.image _ (continuousOn_chartDet hg)
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hne : ∀ w ∈ ball 0 R, chartDet g w ≠ 0 := fun w hw => chartDet_ne_zero (hd w hw) (hi w hw)
  rcases lt_or_gt_of_ne (hne 0 h0) with h | h
  · refine ⟨false, fun w hw => ?_⟩
    have hw' : conj w ∈ ball (0 : ℂ) R := mapsTo_mirror false hw
    rw [show g ∘ mirror false = fun z => g (conj z) from rfl,
      chartDet_comp_conj (hd _ hw'), neg_pos]
    by_contra! hn
    obtain ⟨x, hxR, hx⟩ :=
      hpre.ordConnected.out (mem_image_of_mem _ h0) (mem_image_of_mem _ hw') ⟨h.le, hn⟩
    exact hne x hxR hx
  · refine ⟨true, fun w hw => ?_⟩
    show 0 < chartDet g w
    by_contra! hn
    obtain ⟨x, hxR, hx⟩ :=
      hpre.ordConnected.out (mem_image_of_mem _ hw) (mem_image_of_mem _ h0) ⟨hn, h.le⟩
    exact hne x hxR hx

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {c : Sphere2 × ℝ → N}

/-- An injectively immersed disc in a collared sphere is a positive chart of the round sphere,
after a reflection or none. -/
theorem exists_positiveChart (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) (hR : 0 < R) {g : ℂ → N}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g (ball 0 R)) (hgi : InjOn g (ball 0 R))
    (hg' : ∀ w ∈ ball 0 R, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w))
    (hgS : MapsTo g (ball 0 R) (range fun x => c (x, 0))) :
    ∃ (s : Bool) (χ : ℂ → Sphere2), ContDiffOn ℝ ∞ (fun w => (χ w).1) (ball 0 R) ∧
      InjOn χ (ball 0 R) ∧ (∀ w ∈ ball 0 R, 0 < chartDet χ w) ∧
      ∀ w ∈ ball 0 R, c (χ (mirror s w), 0) = g w := by
  classical
  choose! χ hχ using fun w (hw : w ∈ ball (0 : ℂ) R) => hgS hw
  have hnhds : ∀ w ∈ ball (0 : ℂ) R, ball 0 R ∈ 𝓝 w := fun w hw => isOpen_ball.mem_nhds hw
  have hev : ∀ w ∈ ball (0 : ℂ) R, c ∘ (fun z => (χ z, (0 : ℝ))) =ᶠ[𝓝 w] g := fun w hw =>
    eventually_of_mem (hnhds w hw) hχ
  have hlift : ∀ w ∈ ball (0 : ℂ) R,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun z => (χ z, (0 : ℝ))) w := fun w hw => by
    have hgw : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ g w := hg.contMDiffAt (hnhds w hw)
    refine (hcd _).contMDiffAt_of_comp_o ?_ (hgw.congr_of_eventuallyEq (hev w hw))
    exact hc.isEmbedding.isInducing.continuousAt_iff.2
      (hgw.continuousAt.congr (hev w hw).symm)
  have hsm : ∀ w ∈ ball (0 : ℂ) R, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ w := fun w hw =>
    contMDiffAt_fst.comp w (hlift w hw)
  have hF : ContDiffOn ℝ ∞ (fun w => (χ w).1) (ball 0 R) := fun w hw =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere _).comp w (hsm w hw))).contDiffWithinAt
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : ∀ w ∈ ball (0 : ℂ) R, Injective (fderiv ℝ (fun z => (χ z).1) w) := fun w hw => by
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w =
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (χ w, 0)).comp
          ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ w).prod 0) := by
      have hp : mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ)) (fun z => (χ z, (0 : ℝ))) w =
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ w).prod 0 := by
        rw [mfderiv_prodMk ((hsm w hw).mdifferentiableAt hne) mdifferentiableAt_const,
          mfderiv_const]
        rfl
      rw [← (hev w hw).mfderiv_eq, ← hp]
      exact mfderiv_comp w (hcd.mdifferentiable hne _) ((hlift w hw).mdifferentiableAt hne)
    have hin : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ w) := fun a b hab => hg' w hw (by
      rw [h1]
      exact congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (χ w, 0)) (Prod.ext hab rfl))
    have h2 : fderiv ℝ (fun z => (χ z).1) w =
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) (χ w)).comp
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ w) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp w ((contMDiff_coe_sphere (χ w)).mdifferentiableAt one_ne_zero)
        ((hsm w hw).mdifferentiableAt hne)
    have hval : Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) (χ w)) := by
      convert! injective_mvfderiv_subtypeVal_sphere (χ w)
    rw [h2]
    exact hval.comp hin
  obtain ⟨s, hs⟩ := exists_mirror hR hF hi
  have hinj : InjOn χ (ball 0 R) := fun a ha b hb hab =>
    hgi ha hb (by rw [← hχ a ha, ← hχ b hb, hab])
  exact ⟨s, χ ∘ mirror s, hF.comp (mirror s).contDiff.contDiffOn (mapsTo_mirror s),
    hinj.comp (mirror s).injective.injOn (mapsTo_mirror s), hs, fun w _ => by simp [*]⟩

/-- The meridian disc of a tube at a point where it lies in a collared sphere, as a positive chart
of the disc of radius two: the reflection is the sign of the fat vertex. -/
theorem exists_tubeDiscChart (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) {σ : Circle × ℂ → N}
    (hσ : Injective σ) (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) {u : Circle}
    (hu : ∀ w : ℂ, ‖w‖ < 1 → σ (u, w) ∈ range fun x => c (x, 0)) :
    ∃ (s : Bool) (χ : ℂ → Sphere2), ContDiffOn ℝ ∞ (fun w => (χ w).1) (ball 0 2) ∧
      InjOn χ (ball 0 2) ∧ (∀ w ∈ ball 0 2, 0 < chartDet χ w) ∧
      ∀ w ∈ ball 0 2, c (χ (mirror s w), 0) = σ (u, w / 2) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let half : ℂ →L[ℝ] ℂ := (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hhalf : ∀ w, half w = w / 2 := fun w => by simp [half, Complex.real_smul, div_eq_inv_mul]
  have hj : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun w : ℂ => (u, half w) :=
    contMDiff_const.prodMk half.contMDiff
  have hgi : Injective fun w => σ (u, half w) := fun a b h => by
    simpa [hhalf] using (Prod.ext_iff.1 (hσ h)).2
  simp only [← hhalf]
  refine exists_positiveChart hc hcd two_pos (hσd.contMDiff.comp hj).contMDiffOn hgi.injOn
    (fun w _ => ?_) fun w hw => hu _ ?_
  · show Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (σ ∘ fun w => (u, half w)) w)
    rw [mfderiv_comp w (hσd.mdifferentiable hne _) (hj.mdifferentiable hne w)]
    refine ((hσd _).mfderivToContinuousLinearEquiv hne).injective.comp ?_
    have hp : mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun z : ℂ => (u, half z)) w =
        (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod half := by
      rw [mfderiv_prodMk mdifferentiableAt_const (half.contMDiff.mdifferentiable hne w),
        mfderiv_const, mfderiv_eq_fderiv, half.fderiv]
      rfl
    rw [hp]
    have hinj : Injective half := fun a b h => by simpa [hhalf] using h
    exact fun a b h => hinj (congrArg Prod.snd h)
  · rw [hhalf, norm_div, Complex.norm_ofNat, div_lt_one two_pos]
    exact mem_ball_zero_iff.1 hw

end Canon.PropertyR
