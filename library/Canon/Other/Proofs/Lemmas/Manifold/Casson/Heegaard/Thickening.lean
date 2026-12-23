import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Thickening an embedded punctured torus in space

A map to space of the torus less a small disc that is, in angle coordinates, an injective
immersion extends along the vector product of its partial derivatives to a thickened surface of
genus one, which keeps off any closed set that the surface misses.

## Main results

* `Canon.CassonHeegaard.exists_isThickSurface_of_surface`
-/

noncomputable section

open Set Filter Function Topology Module Real
open Canon.GaussIntegral
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Angle coordinates on the torus. -/
def expPair (a : ℝ × ℝ) : Circle × Circle := (Circle.exp a.1, Circle.exp a.2)

theorem continuous_expPair : Continuous expPair := by unfold expPair; fun_prop

theorem isOpenMap_expPair : IsOpenMap expPair :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap

theorem expPair_add {a d : ℝ × ℝ} (hd : expPair d = expPair 0) : expPair (a + d) = expPair a := by
  simp only [expPair, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero, Circle.exp_zero] at hd ⊢
  simp [Circle.exp_add, hd.1, hd.2]

/-- The vector product of the two partial derivatives of a surface. -/
def surfaceNormal (F : ℝ × ℝ → E) (a : ℝ × ℝ) : E :=
  frameCompletion (fderiv ℝ F a (1, 0)) (fderiv ℝ F a (0, 1))

/-- Angle coordinates on a surface and the multiple of its normal vector. -/
def normalCoord (F : Circle × Circle → E) (v : E) : E :=
  F (expPair (v 0, v 1)) + v 2 • surfaceNormal (F ∘ expPair) (v 0, v 1)

/-- The surface pushed along its normal vector. -/
def normalPush (F : Circle × Circle → E) (p : (Circle × Circle) × ℝ) : E :=
  normalCoord F !₂[(p.1.1 : ℂ).arg, (p.1.2 : ℂ).arg, p.2]

variable {F : Circle × Circle → E} {U : Set (Circle × Circle)}

theorem surfaceNormal_congr {a b : ℝ × ℝ} (h : expPair a = expPair b) :
    surfaceNormal (F ∘ expPair) a = surfaceNormal (F ∘ expPair) b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_sub_cancel a b).symm⟩
  have hd : expPair d = expPair 0 := by
    simp only [expPair, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Circle.exp_add,
      left_eq_mul, Prod.fst_zero, Prod.snd_zero, Circle.exp_zero] at h ⊢
    exact h
  have : fderiv ℝ (F ∘ expPair) a = fderiv ℝ (F ∘ expPair) (a + d) := by
    rw [← fderiv_comp_add_right d]
    simp only [comp_apply, expPair_add hd]
    rfl
  rw [surfaceNormal, surfaceNormal, this]

theorem normalPush_thickCoord (v : E) : normalPush F (thickCoord v) = normalCoord F v := by
  have h : expPair ((Circle.exp (v 0) : ℂ).arg, (Circle.exp (v 1) : ℂ).arg) =
      expPair (v 0, v 1) := by simp only [expPair, Circle.exp_arg]
  have h' := surfaceNormal_congr (F := F) h
  simp only [normalPush, normalCoord, thickCoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [h, h']

theorem fderiv_normalCoord_congr {v w : E} (h : thickCoord v = thickCoord w) :
    fderiv ℝ (normalCoord F) v = fderiv ℝ (normalCoord F) w := by
  rw [show w = v + (w - v) from (add_sub_cancel _ _).symm, ← fderiv_comp_add_right]
  congr 1
  funext y
  rw [← normalPush_thickCoord, ← normalPush_thickCoord]
  congr 1
  simp only [thickCoord, Prod.mk.injEq] at h
  simp [thickCoord, Circle.exp_add, Circle.exp_sub, h]

/-- Local coordinates about a point of the thickened torus. -/
private def localLift (p q : (Circle × Circle) × ℝ) : E :=
  !₂[((q.1.1 * p.1.1⁻¹ : Circle) : ℂ).arg + (p.1.1 : ℂ).arg,
    ((q.1.2 * p.1.2⁻¹ : Circle) : ℂ).arg + (p.1.2 : ℂ).arg, q.2]

private theorem thickCoord_localLift (p q : (Circle × Circle) × ℝ) :
    thickCoord (localLift p q) = q := by
  simp only [localLift, thickCoord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Circle.exp_add, Circle.exp_arg,
    inv_mul_cancel_right]

private theorem contMDiffAt_arg_coe (z₀ : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => ((z * z₀⁻¹ : Circle) : ℂ).arg) z₀ := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => ((z * z₀⁻¹ : Circle) : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_id.mul contMDiff_const)
  have h2 : ContDiffAt ℝ ∞ Complex.arg (((z₀ * z₀⁻¹ : Circle)) : ℂ) := by
    have : (Complex.arg) = fun z => Complex.imCLM (Complex.log z) :=
      funext fun z => (Complex.log_im z).symm
    rw [this]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (by simp [Complex.one_mem_slitPlane])).restrict_scalars ℝ)
  exact h2.contMDiffAt.comp z₀ h1.contMDiffAt

private theorem contMDiffAt_localLift (p : (Circle × Circle) × ℝ) :
    ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (localLift p) p := by
  have h0 : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ =>
        ((q.1.1 * p.1.1⁻¹ : Circle) : ℂ).arg + (p.1.1 : ℂ).arg) p :=
    ((contMDiffAt_arg_coe p.1.1).comp p (f := fun q : (Circle × Circle) × ℝ => q.1.1)
      (contMDiff_fst.comp contMDiff_fst).contMDiffAt).add contMDiffAt_const
  have h1 : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ =>
        ((q.1.2 * p.1.2⁻¹ : Circle) : ℂ).arg + (p.1.2 : ℂ).arg) p :=
    ((contMDiffAt_arg_coe p.1.2).comp p (f := fun q : (Circle × Circle) × ℝ => q.1.2)
      (contMDiff_snd.comp contMDiff_fst).contMDiffAt).add contMDiffAt_const
  let mk : ℝ × ℝ × ℝ → E := fun x => !₂[x.1, x.2.1, x.2.2]
  have hmk : ContDiff ℝ ∞ mk := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [mk] <;> fun_prop
  exact hmk.contMDiff.contMDiffAt.comp p (f := fun q : (Circle × Circle) × ℝ =>
      (((q.1.1 * p.1.1⁻¹ : Circle) : ℂ).arg + (p.1.1 : ℂ).arg,
        ((q.1.2 * p.1.2⁻¹ : Circle) : ℂ).arg + (p.1.2 : ℂ).arg, q.2))
    (h0.prodMk_space (h1.prodMk_space (contMDiff_snd (I := (𝓡 1).prod (𝓡 1))).contMDiffAt))

variable (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ (F ∘ expPair) (expPair ⁻¹' U))
include hU hs

theorem contDiffAt_surfaceNormal {a : ℝ × ℝ} (ha : expPair a ∈ U) :
    ContDiffAt ℝ ∞ (surfaceNormal (F ∘ expPair)) a := by
  have hd : ∀ w, ContDiffAt ℝ ∞ (fun b => fderiv ℝ (F ∘ expPair) b w) a := fun w =>
    ((hs.contDiffAt ((hU.preimage continuous_expPair).mem_nhds ha)).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiffAt_const
  refine contDiffAt_euclidean.2 fun j => ?_
  have hx := contDiffAt_euclidean.1 (hd (1, 0))
  have hy := contDiffAt_euclidean.1 (hd (0, 1))
  fin_cases j <;> simp [surfaceNormal, frameCompletion]
  exacts [((hx 1).mul (hy 2)).sub ((hx 2).mul (hy 1)),
    ((hx 2).mul (hy 0)).sub ((hx 0).mul (hy 2)), ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))]

theorem contDiffAt_normalCoord {v : E} (hv : expPair (v 0, v 1) ∈ U) :
    ContDiffAt ℝ ∞ (normalCoord F) v := by
  have hF : ContDiffAt ℝ ∞ (F ∘ expPair) (v 0, v 1) :=
    hs.contDiffAt ((hU.preimage continuous_expPair).mem_nhds hv)
  have hN := contDiffAt_surfaceNormal hU hs hv
  have hp : ContDiffAt ℝ ∞ (fun w : E => (w 0, w 1)) v :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).contDiff).contDiffAt
  exact (hF.comp v hp).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).smul (hN.comp v hp))

omit hU hs in
private theorem normalPush_eventuallyEq (p : (Circle × Circle) × ℝ) :
    normalPush F =ᶠ[𝓝 p] normalCoord F ∘ localLift p :=
  .of_forall fun q => by
    conv_lhs => rw [← thickCoord_localLift p q]
    exact normalPush_thickCoord _

theorem contMDiffAt_normalPush {p : (Circle × Circle) × ℝ} (hp : p.1 ∈ U) :
    ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (normalPush F) p := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (normalPush_eventuallyEq p)
  refine (contDiffAt_normalCoord hU hs ?_).contMDiffAt.comp p (contMDiffAt_localLift p)
  have := congrArg Prod.fst (thickCoord_localLift p p)
  simp only [thickCoord] at this
  simpa only [expPair, this] using hp

/-- At height zero the determinant of the coordinates is the square of the normal vector. -/
theorem det_fderiv_normalCoord_pos {a : ℝ × ℝ} (ha : expPair a ∈ U)
    (hd : Injective (fderiv ℝ (F ∘ expPair) a)) :
    0 < (fderiv ℝ (normalCoord F) !₂[a.1, a.2, 0]).det := by
  set v : E := !₂[a.1, a.2, 0]
  have hv : (v 0, v 1) = a := by simp [v]
  set L := fderiv ℝ (F ∘ expPair) a
  set N := surfaceNormal (F ∘ expPair) a with hN
  have hG : ∀ w : E, fderiv ℝ (normalCoord F) v w = L (w 0, w 1) + w 2 • N := by
    intro w
    let P := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
    have hGd := (contDiffAt_normalCoord hU hs (v := v) (by rwa [hv])).differentiableAt
      (by simp)
    have hl : HasDerivAt (fun r : ℝ => v + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have e1 := hGd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hF : HasFDerivAt (F ∘ expPair) L (P v) := by
      rw [show P v = a from hv]
      exact ((hs.contDiffAt ((hU.preimage continuous_expPair).mem_nhds ha)).differentiableAt
        (by simp)).hasFDerivAt
    have e2 := hF.comp_hasDerivAt_of_eq (0 : ℝ)
      (P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl) (by simp)
    have e3 : HasDerivAt (fun r : ℝ => (v + r • w) 2 •
        surfaceNormal (F ∘ expPair) ((v + r • w) 0, (v + r • w) 1)) (w 2 • N) 0 := by
      have hp : HasDerivAt (fun r : ℝ => ((v + r • w) 0, (v + r • w) 1)) (P w) 0 :=
        P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      have hn := ((contDiffAt_surfaceNormal hU hs ha).differentiableAt (by simp)).hasFDerivAt
      have h1 := hn.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp [v])
      have h2 : HasDerivAt (fun r : ℝ => (v + r • w) 2) (w 2) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      simpa [v, hN] using h2.fun_smul h1
    exact e1.unique (e2.add e3)
  have h0 := hG (EuclideanSpace.single 0 1)
  have h1 := hG (EuclideanSpace.single 1 1)
  have h2 := hG (EuclideanSpace.single 2 1)
  simp [Prod.mk_zero_zero] at h0 h1 h2
  have e := triple_map (fderiv ℝ (normalCoord F) v) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  rw [h0, h1, h2, show triple (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1) = 1 by simp [triple_def], mul_one] at e
  rw [← e, show N = frameCompletion (L (1, 0)) (L (0, 1)) by simp only [hN, L, surfaceNormal]]
  refine triple_frameCompletion_pos (fun h => ?_) fun c h => ?_
  · simpa using hd (h.trans L.map_zero.symm)
  · rw [← map_smul] at h
    simpa using congrArg Prod.snd (hd h)

/-- The normal push squeezed along the line is positive where the coordinates are. -/
private theorem isPositiveFrame_normalPush {η : ℝ} (hη : 0 < η) (v : E)
    (hv : expPair (v 0, v 1) ∈ U)
    (hdet : 0 < (fderiv ℝ (normalCoord F) !₂[v 0, v 1, η * Real.arctan (v 2)]).det) :
    IsPositiveFrame ((standardOrientation 3).orient
        (normalPush F ((thickCoord v).1, η * Real.arctan (thickCoord v).2))) fun i =>
      differential (𝓡 3) (𝓡 3) ((fun p => normalPush F (p.1, η * Real.arctan p.2)) ∘ thickCoord) v
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
  set S : E → E := fun w => !₂[w 0, w 1, η * Real.arctan (w 2)]
  have hS : ∀ w, HasFDerivAt S ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single 0 (1 : ℝ)) + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single 1 (1 : ℝ)) + ((η * (1 / (1 + w 2 ^ 2))) •
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))) w := by
    intro w
    refine (hasStrictFDerivAt_euclidean.2 fun j => ?_).hasFDerivAt
    fin_cases j
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasStrictFDerivAt (x := w)).congr_fderiv
        ?_ |>.congr_of_eventuallyEq (.of_forall fun x => by simp [S])
      ext x; simp
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasStrictFDerivAt (x := w)).congr_fderiv
        ?_ |>.congr_of_eventuallyEq (.of_forall fun x => by simp [S])
      ext x; simp
    · refine ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasStrictFDerivAt (x := w)).arctan
        ).const_mul η).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun x => by simp [S])
      ext x; simp [mul_assoc]
  have hcomp : (fun p => normalPush F (p.1, η * Real.arctan p.2)) ∘ thickCoord =
      normalCoord F ∘ S := funext fun w => by
    simp only [comp_apply, ← normalPush_thickCoord]
    simp [thickCoord, S]
  have hSv : expPair ((S v) 0, (S v) 1) ∈ U := by simpa [S] using hv
  have hf : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      ((fun p => normalPush F (p.1, η * Real.arctan p.2)) ∘ thickCoord) v := by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hgd := ((contDiffAt_normalCoord hU hs hSv).differentiableAt (by simp)).hasFDerivAt
    show 0 < LinearMap.det (mfderiv (𝓡 3) (𝓡 3) _ v).toLinearMap
    set T : E →L[ℝ] E := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ)) + ((η * (1 / (1 + v 2 ^ 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))
    have key : 0 < ((fderiv ℝ (normalCoord F) (S v)).comp T).det := by
      show 0 < LinearMap.det ((fderiv ℝ (normalCoord F) (S v)).toLinearMap ∘ₗ T.toLinearMap)
      rw [LinearMap.det_comp]
      refine mul_pos hdet ?_
      show 0 < T.det
      have e := triple_map T (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1)
      rw [show triple (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) = 1 by simp [triple_def], mul_one] at e
      rw [← e]
      simp [T, triple_def]
      positivity
    rw [hcomp, mfderiv_eq_fderiv, (hgd.comp v (hS v)).fderiv]
    exact key
  exact isPositiveFrame_differential_single hf

/-- An injective immersion of the torus less a small disc thickens to a surface of genus one
which keeps off a closed set that the immersion misses. -/
theorem exists_isThickSurface_of_surface
    (hKU : (expPair '' {a | a.1 ^ 2 + a.2 ^ 2 < 1})ᶜ ⊆ U)
    (hd : ∀ a, expPair a ∈ U → Injective (fderiv ℝ (F ∘ expPair) a))
    (hinj : InjOn F U) {C : Set E} (hC : IsClosed C) (hav : ∀ q ∈ U, F q ∉ C) :
    ∃ e, IsThickSurface (standardOrientation 3) (F '' (expPair '' {a | a.1 ^ 2 + a.2 ^ 2 = 4})) e ∧
      ∀ p ∈ thickDomain, e p ∉ C := by
  set K : Set (Circle × Circle) := (expPair '' {a | a.1 ^ 2 + a.2 ^ 2 < 1})ᶜ
  have hK : IsCompact K :=
    (isOpenMap_expPair _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact
  set W : Set ((Circle × Circle) × ℝ) := {p | p.1 ∈ U ∧ normalPush F p ∉ C ∧
    0 < (fderiv ℝ (normalCoord F) !₂[(p.1.1 : ℂ).arg, (p.1.2 : ℂ).arg, p.2]).det}
  have hmem : ∀ p : (Circle × Circle) × ℝ,
      expPair ((localLift p p) 0, (localLift p p) 1) = p.1 := fun p => by
    simpa [thickCoord, expPair] using congrArg Prod.fst (thickCoord_localLift p p)
  have hzero : ∀ q : Circle × Circle, normalPush F (q, 0) = F q := fun q => by
    simp [normalPush, normalCoord, expPair, Circle.exp_arg]
  -- near the surface the coordinates are injective, positive and off the closed set
  have hloc : ∀ p ∈ K ×ˢ ({0} : Set ℝ), ∃ u ∈ 𝓝 p, InjOn (normalPush F) u ∧
      ∀ q ∈ u, q.1 ∈ U ∧ normalPush F q ∉ C ∧
        0 < (fderiv ℝ (normalCoord F) (localLift p q)).det := by
    rintro ⟨q, r⟩ ⟨hq, rfl⟩
    set p : (Circle × Circle) × ℝ := (q, 0)
    set v := localLift p p
    have hvU : expPair (v 0, v 1) ∈ U := by rw [hmem]; exact hKU hq
    have hv2 : v = !₂[v 0, v 1, 0] := by
      ext j; fin_cases j <;> simp [v, localLift, p]
    have hpos : 0 < (fderiv ℝ (normalCoord F) v).det := by
      rw [hv2]
      exact det_fderiv_normalCoord_pos hU hs (a := (v 0, v 1)) hvU (hd _ hvU)
    have hsm := contDiffAt_normalCoord hU hs hvU
    let T := fderiv ℝ (normalCoord F) v
    have hbij : Bijective T := by
      have hu : IsUnit (LinearMap.det T.toLinearMap) := isUnit_iff_ne_zero.2 hpos.ne'
      exact ((LinearMap.equivOfDetNeZero _ hpos.ne').bijective)
    have hst : HasStrictFDerivAt (normalCoord F)
        ((LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv : E →L[ℝ] E) v :=
      (hsm.hasStrictFDerivAt (by simp)).congr_fderiv (by ext x; simp [T])
    set P := hst.toOpenPartialHomeomorph (normalCoord F)
    have hlc : ContinuousAt (localLift p) p := (contMDiffAt_localLift p).continuousAt
    have hdet : ContinuousAt (fun w => (fderiv ℝ (normalCoord F) w).det) v :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (hsm.fderiv_right (m := ∞) (by simp)).continuousAt
    have hc : ContinuousAt (normalPush F) p :=
      (contMDiffAt_normalPush hU hs (hKU hq)).continuousAt
    have hev : ∀ᶠ x in 𝓝 p, localLift p x ∈ P.source ∧ x.1 ∈ U ∧ normalPush F x ∉ C ∧
        0 < (fderiv ℝ (normalCoord F) (localLift p x)).det :=
      (hlc.eventually_mem (P.open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source)).and <|
        ((continuous_fst.tendsto p).eventually (hU.mem_nhds (hKU hq))).and <|
        (hc.eventually_mem (hC.isOpen_compl.mem_nhds (by
          show normalPush F p ∉ C
          rw [hzero]; exact hav _ (hKU hq)))).and
        (hlc.eventually (hdet.eventually (lt_mem_nhds hpos)))
    refine ⟨_, hev, fun x hx y hy e => ?_, fun x hx => ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩⟩
    have e' : P (localLift p x) = P (localLift p y) := by
      show normalCoord F _ = normalCoord F _
      rwa [← normalPush_thickCoord, ← normalPush_thickCoord, thickCoord_localLift,
        thickCoord_localLift]
    have := congrArg thickCoord (P.injOn hx.1 hy.1 e')
    rwa [thickCoord_localLift, thickCoord_localLift] at this
  obtain ⟨V, hV, hVinj⟩ := (show InjOn (normalPush F) (K ×ˢ {0}) by
    rintro ⟨q, _⟩ ⟨hq, rfl⟩ ⟨q', _⟩ ⟨hq', rfl⟩ e
    rw [hzero, hzero] at e
    exact Prod.ext (hinj (hKU hq) (hKU hq') e) rfl).exists_mem_nhdsSet (hK.prod isCompact_singleton)
    (fun p hp => (contMDiffAt_normalPush hU hs (hKU hp.1)).continuousAt)
    fun p hp => (hloc p hp).imp fun u hu => ⟨hu.1, hu.2.1⟩
  have hW : W ∈ 𝓝ˢ (K ×ˢ ({0} : Set ℝ)) := mem_nhdsSet_iff_forall.2 fun p hp => by
    obtain ⟨u, hu, -, hu'⟩ := hloc p hp
    refine mem_of_superset hu fun x hx => ⟨(hu' x hx).1, (hu' x hx).2.1, ?_⟩
    have e' : fderiv ℝ (normalCoord F) (localLift p x) =
        fderiv ℝ (normalCoord F) !₂[(x.1.1 : ℂ).arg, (x.1.2 : ℂ).arg, x.2] :=
      fderiv_normalCoord_congr ((thickCoord_localLift p x).trans
        (by simp only [thickCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Circle.exp_arg]))
    rw [← e']
    exact (hu' x hx).2.2
  obtain ⟨O, hO, hKO, hOV⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hV hW)
  obtain ⟨u, t, -, ht, hKu, h0t, hut⟩ := generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 ht 0 (h0t rfl)
  set η := δ / 2
  have hη : 0 < η := half_pos hδ
  have hin : ∀ p ∈ thickDomain, (p.1, η * Real.arctan p.2) ∈ V ∩ W := fun p hp => by
    refine hOV (hut ⟨hKu fun ⟨a, ha, e⟩ => hp ⟨a, (show a.1 ^ 2 + a.2 ^ 2 ≤ 1 from le_of_lt ha), e⟩,
      hδt ?_⟩)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    have h1 : |Real.arctan p.2| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan p.2, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_le_four]⟩
    calc η * |Real.arctan p.2| < η * 2 := mul_lt_mul_of_pos_left h1 hη
      _ = δ := by simp [η]
  refine ⟨fun p => normalPush F (p.1, η * Real.arctan p.2), ⟨?_, ?_, fun v hv => ?_, ?_⟩,
    fun p hp => (hin p hp).2.2.1⟩
  · intro p hp q hq e
    have := hVinj (hin p hp).1 (hin q hq).1 e
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hη.ne', or_false] at this
    exact Prod.ext this.1 (Real.arctan_injective this.2)
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_normalPush hU hs (hin p hp).2.1).comp p
      (f := fun p : (Circle × Circle) × ℝ => (p.1, η * Real.arctan p.2)) ?_
    exact contMDiffAt_fst.prodMk
      (((contDiff_const.mul Real.contDiff_arctan).contMDiff).comp contMDiff_snd).contMDiffAt
  · obtain ⟨hvU, -, hvd⟩ := (hin _ hv).2
    refine ⟨finrank_euclideanSpace_fin, isPositiveFrame_normalPush hU hs hη v ?_ ?_⟩
    · simpa only [thickCoord, expPair] using hvU
    · rwa [fderiv_normalCoord_congr (w := !₂[((thickCoord v).1.1 : ℂ).arg,
        ((thickCoord v).1.2 : ℂ).arg, η * Real.arctan (thickCoord v).2])
        (by simp only [thickCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Circle.exp_arg])]
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨_, ⟨((2 : ℝ) * Real.cos t, (2 : ℝ) * Real.sin t), ?_, rfl⟩, ?_⟩
      · show ((2 : ℝ) * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 4
        linear_combination 4 * Real.sin_sq_add_cos_sq t
      · simp [hzero, expPair]
    · rintro ⟨_, ⟨⟨x, y⟩, ha, rfl⟩, rfl⟩
      refine ⟨_, ⟨(⟨x, y⟩ : ℂ).arg, rfl⟩, ?_⟩
      have hn : ‖(⟨x, y⟩ : ℂ)‖ = 2 := by
        have ha' : x ^ 2 + y ^ 2 = 4 := ha
        rw [Complex.norm_def, Complex.normSq_mk, show x * x + y * y = 2 ^ 2 by linarith,
          Real.sqrt_sq (by norm_num)]
      have h1 := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
      have h2 := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
      simp only [hn] at h1 h2
      simp [hzero, expPair, h1, h2]

end Canon.CassonHeegaard

end
