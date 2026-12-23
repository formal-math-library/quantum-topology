/-
A sphere through the core of a trace generates the second homology.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Spheres through the core of a trace

A map of the 2-sphere into a trace which is the core of the handle on the upper hemisphere, read
by stereographic projection, and lies in the ball on the lower one, is surjective on second
homology.  For collapsing the ball to a point and the handle to the sphere gives a left inverse
up to homotopy, and both groups are infinite cyclic.

## Main results

* `TopologicalFour.surjective_of_leftInverse`: the algebra.
* `TopologicalFour.surjective_homologyTwo_of_coreHemisphere`: the sphere.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology Set Function

noncomputable section

namespace TopologicalFour

/-- A map between infinite cyclic groups with a left inverse is surjective. -/
theorem surjective_of_leftInverse {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (a : M ≃+ ℤ) (b : N ≃+ ℤ) (f : M →+ N) (g : N →+ M) (h : ∀ x, g (f x) = x) :
    Surjective f := by
  set u : ℤ →+ ℤ := b.toAddMonoidHom.comp (f.comp a.symm.toAddMonoidHom) with hu
  set v : ℤ →+ ℤ := a.toAddMonoidHom.comp (g.comp b.symm.toAddMonoidHom) with hv
  have huv : v (u 1) = 1 := by
    show a (g (b.symm (b (f (a.symm 1))))) = 1
    rw [AddEquiv.symm_apply_apply, h, AddEquiv.apply_symm_apply]
  have hvmul : v (u 1) = u 1 * v 1 := by
    conv_lhs => rw [show u 1 = u 1 • (1 : ℤ) by simp]
    rw [map_zsmul, smul_eq_mul]
  have hunit : u 1 * v 1 = 1 := hvmul ▸ huv
  intro y
  refine ⟨a.symm (b y * v 1), b.injective ?_⟩
  show u (b y * v 1) = b y
  have h1 : u (b y * v 1) = (b y * v 1) * u 1 := by
    conv_lhs => rw [show b y * v 1 = (b y * v 1) • (1 : ℤ) by simp]
    rw [map_zsmul, smul_eq_mul]
  rw [h1, mul_assoc, mul_comm (v 1), hunit, mul_one]

/-- The 2-sphere in three-space. -/
abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The south pole. -/
def southPole : S2 :=
  ⟨!₂[0, 0, -1], mem_sphere_zero_iff_norm.2 (by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])⟩

/-- The closed disc onto the sphere, its edge to the south pole. -/
def discToSphere (z : closedBall (0 : ℂ) 1) : S2 :=
  ⟨!₂[2 * Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) * (z : ℂ).re,
      2 * Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) * (z : ℂ).im, 1 - 2 * ‖(z : ℂ)‖ ^ 2],
    mem_sphere_zero_iff_norm.2 (by
      have h1 : ‖(z : ℂ)‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
      have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Complex.normSq_apply] at h2
      have hs := Real.sq_sqrt (sub_nonneg.2 h1)
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [sq_abs, mul_pow]
      linear_combination (4 * (z : ℂ).re * (z : ℂ).re + 4 * (z : ℂ).im * (z : ℂ).im) * hs
        + 4 * (1 - ‖(z : ℂ)‖ ^ 2) * h2)⟩

/-- `discToSphere` is continuous. -/
theorem continuous_discToSphere : Continuous discToSphere := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The edge of the disc goes to the south pole. -/
theorem discToSphere_of_norm_eq {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    discToSphere z = southPole := by
  refine Subtype.ext ?_
  simp [discToSphere, southPole, hz]
  norm_num

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- The collapse of the trace onto the sphere. -/
def collapse : C(Kirby.Trace (Kirby.attachingMap T), S2) where
  toFun := Quot.lift (Sum.elim (fun _ => southPole) fun q => discToSphere q.2.1) (by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact (discToSphere_of_norm_eq a.norm_coe).symm)
  continuous_toFun := continuous_coinduced_dom.2
    (continuous_const.sumElim (continuous_discToSphere.comp (continuous_fst.comp continuous_snd)))

/-- The ball collapses to the south pole. -/
theorem collapse_ball (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    collapse (Kirby.Trace.ball (Kirby.attachingMap T) p) = southPole :=
  rfl

/-- The handle collapses by its first coordinate. -/
theorem collapse_handle (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    collapse (Kirby.Trace.handle (Kirby.attachingMap T) 0 q) = discToSphere q.1 :=
  rfl

/-- The stereographic coordinate from the south pole. -/
def upperCoord (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((1 + x 2)⁻¹ : ℝ) • (⟨x 0, x 1⟩ : ℂ)

/-- On the upper hemisphere the coordinate lies in the closed disc. -/
theorem norm_upperCoord_le {x : S2} (hx : 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2) :
    ‖upperCoord x‖ ≤ 1 := by
  have h1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [upperCoord, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by linarith), mul_one, ← Real.sqrt_sq (by linarith : 0 ≤ 1 +
      (x : EuclideanSpace ℝ (Fin 3)) 2), Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_mk]
  nlinarith

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The collapse of a map with the core as upper hemisphere is nowhere antipodal. -/
theorem collapse_comp_add_ne_zero (G : Kirby.TraceGluing T W) (e : S2 → W)
    (hup : ∀ x : S2, 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2 →
      e x = G.handle (upperCoord x, 0))
    (hlow : ∀ x : S2, (x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 →
      e x ∈ G.ball '' closedBall 0 1) (x : S2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (collapse (G.toHomeomorph.symm (e x)) : EuclideanSpace ℝ (Fin 3)) +
      t • (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h0
  have hn1 := mem_sphere_zero_iff_norm.1 x.2
  have h1 : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn1
    simpa [sq_abs] using hn1
  have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  rcases le_total ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with hx | hx
  · obtain ⟨p, hp, hpe⟩ := hlow x hx
    rw [← hpe, G.ball_eq ⟨p, hp⟩, Homeomorph.symm_apply_apply,
      collapse_ball] at c0 c1 c2
    simp [southPole] at c0 c1 c2
    rcases eq_or_ne t 0 with rfl | ht0
    · simp at c2
    · simp [ht0] at c0 c1
      rw [c0, c1] at h1
      nlinarith [ht.1, ht.2]
  · rw [hup x hx, G.handle_eq (⟨upperCoord x, mem_closedBall_zero_iff.2 (norm_upperCoord_le hx)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), Homeomorph.symm_apply_apply,
      collapse_handle] at c0 c1 c2
    simp [discToSphere] at c0 c1 c2
    set s := Real.sqrt (1 - ‖upperCoord (x : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
    set l := (1 + (x : EuclideanSpace ℝ (Fin 3)) 2)⁻¹ with hl
    have hl0 : 0 < l := inv_pos.2 (by linarith)
    have hre : (upperCoord (x : EuclideanSpace ℝ (Fin 3))).re =
        l * (x : EuclideanSpace ℝ (Fin 3)) 0 := by rw [upperCoord, Complex.smul_re]; rfl
    have him : (upperCoord (x : EuclideanSpace ℝ (Fin 3))).im =
        l * (x : EuclideanSpace ℝ (Fin 3)) 1 := by rw [upperCoord, Complex.smul_im]; rfl
    rw [hre] at c0
    rw [him] at c1
    have hk : 0 ≤ (1 - t) * (2 * s) * l :=
      mul_nonneg (mul_nonneg (by linarith [ht.2]) (mul_nonneg two_pos.le (Real.sqrt_nonneg _)))
        hl0.le
    rcases eq_or_ne ((1 - t) * (2 * s) * l + t) 0 with hz | hz
    · obtain ⟨hk0, ht0⟩ : (1 - t) * (2 * s) * l = 0 ∧ t = 0 := ⟨by linarith [ht.1], by
        linarith [ht.1]⟩
      subst ht0
      have hs0 : s = 0 := by simpa [hl0.ne'] using hk0
      have := (Real.sqrt_eq_zero').1 hs0
      simp at c2
      nlinarith
    · have e0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 :=
        (mul_eq_zero.1 (by linarith [c0] :
          ((1 - t) * (2 * s) * l + t) * (x : EuclideanSpace ℝ (Fin 3)) 0 = 0)).resolve_left hz
      have e1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
        (mul_eq_zero.1 (by linarith [c1] :
          ((1 - t) * (2 * s) * l + t) * (x : EuclideanSpace ℝ (Fin 3)) 1 = 0)).resolve_left hz
      have hu : upperCoord (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
        apply Complex.ext <;> simp [hre, him, e0, e1]
      rw [e0, e1] at h1
      rw [hu] at c2
      have e2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by nlinarith
      simp [e2] at c2

/-- **A sphere through the core generates the second homology.** -/
theorem surjective_homologyTwo_of_coreHemisphere [IsManifold (𝓡∂ 4) ∞ W]
    (G : Kirby.TraceGluing T W)
    (hW : Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] ℤ)) (e : C(S2, W))
    (hup : ∀ x : S2, 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2 →
      e x = G.handle (upperCoord x, 0))
    (hlow : ∀ x : S2, (x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 →
      e x ∈ G.ball '' closedBall 0 1) :
    Surjective ((singularHomologyB ℤ 2).map (TopCat.ofHom e)) := by
  let ψ : C(W, S2) := collapse.comp ⟨G.toHomeomorph.symm, G.toHomeomorph.symm.continuous⟩
  have hne := collapse_comp_add_ne_zero G e hup hlow
  let F : unitInterval × S2 → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - (q.1 : ℝ)) • (ψ (e q.2) : EuclideanSpace ℝ (Fin 3)) +
      (q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin 3))
  have hF : Continuous F := by fun_prop
  have hF0 : ∀ q, F q ≠ 0 := fun q => hne q.2 q.1 q.1.2
  have hhom : (ψ.comp e).Homotopic (ContinuousMap.id S2) := ⟨{
    toFun := fun q => ⟨‖F q‖⁻¹ • F q, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hF0 q))])⟩
    continuous_toFun := ((hF.norm.inv₀ fun q => norm_ne_zero_iff.2 (hF0 q)).smul hF).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by
      have := mem_sphere_zero_iff_norm.1 (ψ (e x)).2
      simp [F, this])
    map_one_left := fun x => Subtype.ext (by
      have := mem_sphere_zero_iff_norm.1 x.2
      simp [F, this]) }⟩
  obtain ⟨a⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  obtain ⟨b⟩ := hW
  have hid : (singularHomologyB ℤ 2).map (TopCat.ofHom e) ≫
      (singularHomologyB ℤ 2).map (TopCat.ofHom ψ) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (singularHomologyFunctor_map_eq_of_homotopic _ 2 hhom).trans (CategoryTheory.Functor.map_id _ _)
  exact surjective_of_leftInverse
    (a.toAddEquiv.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toAddEquiv) b.toAddEquiv
    ((singularHomologyB ℤ 2).map (TopCat.ofHom e)).hom.toAddMonoidHom
    ((singularHomologyB ℤ 2).map (TopCat.ofHom ψ)).hom.toAddMonoidHom
    fun x => congrArg (fun m => m.hom x) hid

end TopologicalFour
