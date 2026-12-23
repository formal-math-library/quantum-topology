/-
The torus diagram of slopes 0, ∞, 1 is not diffeomorphic to its mirror image.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Trisection.Moves
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Order.IntermediateValue

/-!
# The mirror image of the torus diagram

An orientation-reversing diffeomorphism of the torus which keeps each of the geodesics of slopes
`0`, `∞`, `1` runs along each of them in a direction that is the same at all its points.  At the
three crossings the products of two of these three signs would all be negative, which cannot be.

* `Trisection.TorusDiagram.not_isDiffeomorphic_mirror`: it is not diffeomorphic to the diagram.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.TorusDiagram

open Manifold

/-- A linear form that is constant modulo `ℤ` on the geodesic of colour `c`. -/
def normal (c : Fin 3) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 1, EuclideanSpace.proj 0,
    EuclideanSpace.proj 1 - EuclideanSpace.proj 0] c

/-- The points of a geodesic lie in one coset of `ℤ` for its linear form. -/
theorem exists_normal_eq (c : Fin 3) {x : EuclideanSpace ℝ (Fin 2)}
    (h : FlatTorus.proj x ∈ range (curves c 0)) :
    ∃ m : ℤ, normal c x = ![0, 0, 1 / 2] c + m := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  simp only [curves, TorusCurves.curves_exp] at hu
  obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 hu 0
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hu 1
  have hpi := Real.pi_ne_zero
  fin_cases c
  · refine ⟨n, ?_⟩
    simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id, normal] at hn ⊢
    linarith
  · refine ⟨m, ?_⟩
    simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id, normal] at hm ⊢
    linarith
  · refine ⟨n - m, ?_⟩
    simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id, normal] at hm hn ⊢
    field_simp at hm hn
    have h0 : π * (2 * (x.ofLp 1 - x.ofLp 0) - 1 - 2 * ((n : ℝ) - m)) = 0 := by
      linear_combination hn - hm
    linarith [(mul_eq_zero.1 h0).resolve_left hpi]

/-- A differentiable path on a geodesic has its velocity along the geodesic. -/
theorem normal_mfderiv_eq_zero (c : Fin 3) {f : ℝ → FlatTorus 2} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ) (𝓡 2) f t) (h : ∀ s, f s ∈ range (curves c 0)) :
    normal c (mfderiv 𝓘(ℝ) (𝓡 2) f t (1 : ℝ)) = 0 := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡 2) (f t) ∘ f
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡 2) f t
  have hw : HasFDerivWithinAt g D univ t := by
    have hw := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq] at hw
    exact hw
  have hg : HasDerivAt g (D 1) t := (hw.hasFDerivAt univ_mem).hasDerivAt
  have hsrc : ∀ᶠ s in 𝓝 t, f s ∈ (extChartAt (𝓡 2) (f t)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hnear : ∀ᶠ s in 𝓝 t, |normal c (g s) - normal c (g t)| < 1 := by
    have h0 : ContinuousAt (fun s => normal c (g s)) t :=
      (normal c).continuous.continuousAt.comp hg.continuousAt
    simpa [Real.dist_eq] using h0.eventually (Metric.ball_mem_nhds _ one_pos)
  have hconst : (fun s => normal c (g s)) =ᶠ[𝓝 t] fun _ => normal c (g t) := by
    filter_upwards [hsrc, hnear] with s hs hsn
    obtain ⟨m, hm⟩ := exists_normal_eq c (x := g s) (by
      rw [show FlatTorus.proj (g s) = f s from FlatTorus.proj_extChartAt (f t) hs]
      exact h s)
    obtain ⟨n, hn⟩ := exists_normal_eq c (x := g t) (by
      rw [show FlatTorus.proj (g t) = f t from
        FlatTorus.proj_extChartAt (f t) (mem_extChartAt_source _)]
      exact h t)
    rw [hm, hn, add_sub_add_left_eq_sub, ← Int.cast_sub, ← Int.cast_abs] at hsn
    have : |m - n| < 1 := by exact_mod_cast hsn
    rw [hm, hn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
  exact ((normal c).hasFDerivAt.comp_hasDerivAt t hg).unique
    ((hasDerivAt_const t _).congr_of_eventuallyEq hconst)

/-- The determinant of two vectors of the plane. -/
def cross (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - v 1 * w 0

variable {φ : FlatTorus 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ FlatTorus 2}

/-- The differential of a diffeomorphism of the torus, read in the plane. -/
def diff (φ : FlatTorus 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ FlatTorus 2) (q : FlatTorus 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡 2) φ q

/-- Where orientation is reversed, the differential is injective and has negative determinant. -/
theorem injective_diff_and_cross_neg
    (hφ : (FlatTorus.orientation 2).Preserves (-FlatTorus.orientation 2) φ) (q : FlatTorus 2) :
    Function.Injective (diff φ q) ∧
      cross (diff φ q !₂[1, 0]) (diff φ q !₂[0, 1]) < 0 := by
  obtain ⟨A, hA, hmap⟩ := (Orientation.preserves_iff _ _ _).1 hφ q
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hL : ∀ v, L v = diff φ q v := hA
  have hinj : Function.Injective (diff φ q) := fun v w h => L.injective (by rw [hL, hL, h])
  refine ⟨hinj, ?_⟩
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 :=
    (_root_.Orientation.map_eq_neg_iff_det_neg ((_root_.Manifold.Orientation.euclidean 2).toFun 0)
      L (Fintype.card_fin _)).1 hmap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two] at hdet
  have e0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = !₂[1, 0] := by
    ext i; fin_cases i <;> simp
  have e1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = !₂[0, 1] := by
    ext i; fin_cases i <;> simp
  simpa [LinearMap.toMatrix_apply, hL, e0, e1, cross, mul_comm] using hdet

/-- The velocity of the image of the geodesic of colour `c` at the angle `t`. -/
def imageVelocity (φ : FlatTorus 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ FlatTorus 2) (c : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  diff φ (curves c 0 (Circle.exp t)) !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2]

theorem imageVelocity_eq (c : Fin 3) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun s => φ (curves c 0 (Circle.exp s))) t (1 : ℝ) =
      (2 * π)⁻¹ • imageVelocity φ c t := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun s => curves c 0 (Circle.exp s)) t := by
    simp only [TorusCurves.curves_exp]
    exact (TorusCurves.contMDiff_proj_path _ _ c).mdifferentiable (by simp) t
  have h := mfderiv_comp_apply t (g := φ) (φ.mdifferentiable (by simp) _) hd (1 : ℝ)
  rw [TorusCurves.mfderiv_curves, TorusCurves.vel_id] at h
  exact h.trans (map_smul (diff φ _) _ _)

/-- A diffeomorphism that keeps a geodesic moves it with a velocity along it of constant sign. -/
theorem exists_velocity_sign
    (hφ : (FlatTorus.orientation 2).Preserves (-FlatTorus.orientation 2) φ)
    (hsys : ∀ c, φ '' range (curves c 0) = range (curves c 0)) (c : Fin 3) :
    ∃ a : ℝ → ℝ, (∀ t, imageVelocity φ c t =
        a t • !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2]) ∧ ∀ s t, 0 < a s * a t := by
  set f : ℝ → FlatTorus 2 := fun s => φ (curves c 0 (Circle.exp s))
  have hf : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ f := by
    simp only [f, TorusCurves.curves_exp]
    exact φ.contMDiff.comp (TorusCurves.contMDiff_proj_path _ _ c)
  have hcont : Continuous (imageVelocity φ c) := by
    have h1 : Continuous fun t : ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm (t, (1 : ℝ))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp (by fun_prop)
    have h2 := FlatTorus.continuous_tangentBundle_snd.comp
      ((hf.continuous_tangentMap (by simp)).comp h1)
    have h3 : (fun t => (2 * π) • mfderiv 𝓘(ℝ) (𝓡 2) f t (1 : ℝ)) = imageVelocity φ c := by
      funext t
      rw [imageVelocity_eq]
      exact smul_inv_smul₀ (by positivity) _
    rw [← h3]
    exact h2.const_smul (2 * π)
  have hline : ∀ t, normal c (imageVelocity φ c t) = 0 := fun t => by
    have h := normal_mfderiv_eq_zero c (hf.mdifferentiable (by simp) t) fun s =>
      hsys c ▸ mem_image_of_mem φ (mem_range_self _)
    rw [imageVelocity_eq, map_smul, smul_eq_zero] at h
    exact h.resolve_left (by positivity)
  let k : Fin 2 := ![0, 1, 0] c
  refine ⟨fun t => imageVelocity φ c t k, ?_, ?_⟩
  · intro t
    have h := hline t
    ext i
    fin_cases c <;> fin_cases i <;> simp [normal, k, TorusCurves.dir] at h ⊢ <;> linarith
  intro s t
  have hne : ∀ r, imageVelocity φ c r k ≠ 0 := fun r h0 => by
    have hz : imageVelocity φ c r = 0 := by
      have h := hline r
      ext i
      fin_cases c <;> fin_cases i <;> simp [normal, k] at h h0 ⊢ <;> linarith
    have hv := (injective_diff_and_cross_neg hφ _).1 (hz.trans (map_zero _).symm)
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v k) hv
    fin_cases c <;> simp [k, TorusCurves.dir] at h'
  have hk : Continuous fun r => imageVelocity φ c r k :=
    (EuclideanSpace.proj k).continuous.comp hcont
  by_contra hle
  have hlt := lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero (hne s) (hne t))
  rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ s)
      hk.continuousOn ⟨h2.le, h1.le⟩
    exact hne r hr
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t)
      hk.continuousOn ⟨h1.le, h2.le⟩
    exact hne r hr

/-- The torus diagram is not diffeomorphic to its mirror image. -/
theorem not_isDiffeomorphic_mirror : ¬ IsDiffeomorphic diagram mirror := by
  rintro ⟨φ, hφ, hsys⟩
  have hU : ∀ c, diagram.system c = range (curves c 0) := fun c => by
    ext x
    exact mem_iUnion.trans ⟨fun ⟨i, h⟩ => Subsingleton.elim (α := Fin 1) i 0 ▸ h,
      fun h => ⟨(0 : Fin 1), h⟩⟩
  have hsys' : ∀ c, φ '' range (curves c 0) = range (curves c 0) := fun c => by
    have h : φ '' diagram.system c = diagram.system c := hsys c
    rw [hU c] at h
    exact h
  choose a ha hpos using exists_velocity_sign (φ := φ) hφ hsys'
  have e := fun s t => TorusCurves.curves_eq_iff TorusCurves.Shear.id π (0 : Fin 1) 0 s t
  have q01 : curves 0 0 (Circle.exp 0) = curves 1 0 (Circle.exp 0) :=
    (e _ _).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩
  have q12 : curves 1 0 (Circle.exp π) = curves 2 0 (Circle.exp 0) :=
    (e _ _).2.1.2 ⟨rfl, Circle.exp_zero⟩
  have q20 : curves 2 0 (Circle.exp π) = curves 0 0 (Circle.exp π) :=
    (e _ _).2.2.2 ⟨TorusCurves.exp_pi_inv.symm, TorusCurves.exp_pi_inv.symm⟩
  have hd : !₂[(1 : ℝ), 1] = !₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  have hneg := fun q => (injective_diff_and_cross_neg (φ := φ) hφ q).2
  have a00 := ha 0 0
  have a10 := ha 1 0
  have a0π := ha 0 π
  have a2π := ha 2 π
  have a1π := ha 1 π
  have a20 := ha 2 0
  simp only [imageVelocity, q01] at a00 a10
  simp only [imageVelocity, q20] at a0π a2π
  simp only [imageVelocity, q12] at a1π a20
  simp [TorusCurves.dir, -Circle.exp_zero] at a00 a10 a0π a2π a1π a20
  rw [hd, map_add] at a2π a20
  have n01 : a 0 0 * a 1 0 < 0 := by
    have := hneg (curves 1 0 (Circle.exp 0))
    rw [a00, a10] at this
    simpa [cross] using this
  have n02 : a 0 π * a 2 π < 0 := by
    have := hneg (curves 0 0 (Circle.exp π))
    rw [a0π, eq_sub_of_add_eq' a2π, a0π] at this
    simpa [cross] using this
  have n12 : a 1 π * a 2 0 < 0 := by
    have := hneg (curves 2 0 (Circle.exp 0))
    rw [a1π, eq_sub_of_add_eq a20, a1π] at this
    simpa [cross, mul_comm] using this
  have p : 0 < (a 0 0 * a 0 π) * (a 1 0 * a 1 π) * (a 2 π * a 2 0) :=
    mul_pos (mul_pos (hpos 0 _ _) (hpos 1 _ _)) (hpos 2 _ _)
  have n : (a 0 0 * a 1 0) * (a 0 π * a 2 π) * (a 1 π * a 2 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n01 n02) n12
  linarith [show (a 0 0 * a 0 π) * (a 1 0 * a 1 π) * (a 2 π * a 2 0) =
    (a 0 0 * a 1 0) * (a 0 π * a 2 π) * (a 1 π * a 2 0) by ring]

end Trisection.TorusDiagram
