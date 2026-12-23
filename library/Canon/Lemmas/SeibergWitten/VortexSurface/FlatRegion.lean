/-
The Seiberg-Witten equations on a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Regions with a flat frame

Near a flat line of the large field a three-manifold has coordinates `t`, `z` on a part of `ℝ × ℂ`
in which an orthonormal frame is constant. If the direction of the spinors is constant too, the
Seiberg-Witten equations are those of flat space: the connection and the spinor are a variation of
the zero field.

## Main definition

* `SeibergWitten.VortexSurface.IsFlatRegion`: the coordinates.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.pathHessian_eq`: the linearised equations.
* `SeibergWitten.VortexSurface.IsFlatRegion.pathError_eq`: the equations for a path of connections
  and spinors.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- In the coordinates `f` on the open set `D` the orthonormal frame `e` is constant: the first
coordinate runs along the unit vector `v`, and the complex plane is spanned by `m` and `v × m`. -/
structure IsFlatRegion (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v m : Fin 3 → ℝ)
    (D : Set (ℝ × ℂ)) (f : ℝ × ℂ → Y) : Prop where
  isOpen : IsOpen D
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f D
  dotProduct_line : v ⬝ᵥ v = 1
  dotProduct_plane : m ⬝ᵥ m = 1
  dotProduct_eq_zero : v ⬝ᵥ m = 0
  mfderiv_apply (p : ℝ × ℂ) (hp : p ∈ D) (q : ℝ × ℂ) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p q =
    ∑ k, (q.1 • v + q.2.re • m + q.2.im • (v ⨯₃ m)) k • e k (f p)

namespace IsFlatRegion

section Coordinates

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {p : ℝ × ℂ} (hf : IsFlatRegion e v m D f)
include hf

/-- The vectors `v`, `m` and `v × m` are an orthonormal basis. -/
theorem sum_mul_eq (i j : Fin 3) :
    v i * v j + m i * m j + (v ⨯₃ m) i * (v ⨯₃ m) j = if i = j then 1 else 0 := by
  have h2 := hf.dotProduct_line
  have h3 := hf.dotProduct_plane
  have h4 := hf.dotProduct_eq_zero
  have h4' : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, h4]
  have h5 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
    rw [cross_dot_cross, h2, h3, h4, h4']
    norm_num
  have h6 : v ⬝ᵥ (v ⨯₃ m) = 0 := dot_self_cross v m
  have h7 : m ⬝ᵥ (v ⨯₃ m) = 0 := dot_cross_self v m
  have h6' : (v ⨯₃ m) ⬝ᵥ v = 0 := by rw [dotProduct_comm, h6]
  have h7' : (v ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm, h7]
  let M : Fin 3 → Fin 3 → ℝ := ![v, m, v ⨯₃ m]
  have h8 : Matrix.of M * (Matrix.of M).transpose = 1 := by
    ext i j
    change M i ⬝ᵥ M j = _
    fin_cases i <;> fin_cases j
    exacts [h2, h4, h6, h4', h3, h7, h6', h7', h5]
  have h9 : ((Matrix.of M).transpose * Matrix.of M) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [mul_eq_one_comm.1 h8]
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h9
  exact h9

/-- The coordinates of the `k`-th vector of the frame. -/
theorem mfderiv_frame (hp : p ∈ D) (k : Fin 3) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p (v k, (⟨m k, (v ⨯₃ m) k⟩ : ℂ)) = e k (f p) := by
  rw [hf.mfderiv_apply p hp]
  have h1 (l : Fin 3) : (v k • v + m k • m + (v ⨯₃ m) k • (v ⨯₃ m)) l =
      if l = k then 1 else 0 := by
    rw [← hf.sum_mul_eq l k]
    simp
    ring
  simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (hp : p ∈ D)
include hp

/-- The coordinates are smooth. -/
theorem contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p :=
  hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hp)

/-- Derivatives in the coordinates. -/
theorem frameDeriv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Y → W}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) g (f p)) (k : Fin 3) :
    frameDeriv e k g (f p) =
      fderiv ℝ (fun p => g (f p)) p (v k, (⟨m k, (v ⨯₃ m) k⟩ : ℂ)) := by
  have h := mfderiv_comp p hg ((hf.contMDiffAt hp).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  unfold frameDeriv
  rw [← hf.mfderiv_frame hp k]
  exact (congrArg (fun L : ℝ × ℂ →L[ℝ] W => L _) h).symm

end Coordinates

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {v m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {p : ℝ × ℂ} (hf : IsFlatRegion e v m D f) (hp : p ∈ D)
include hf hp

include he in
/-- The coordinates are local diffeomorphisms. -/
theorem isInvertible_mfderiv : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p).IsInvertible := by
  set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p with hL
  have hs : Function.Surjective L := by
    refine (LinearMap.range_eq_top (f := L.toLinearMap)).1 (top_le_iff.1 ?_)
    refine (he.toBasisAt (Set.mem_univ (f p))).span_eq.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨_, (hf.mfderiv_frame hp k).trans
      (IsLocalFrameOn.toBasisAt_coe he (Set.mem_univ _) k).symm⟩
  have hd : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).2 hs
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- The frame has no structure functions. -/
theorem structureFunction_eq_zero (i j k : Fin 3) : structureFunction he i j k (f p) = 0 := by
  have hpull : ∀ k, VectorField.mpullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (e k) =ᶠ[𝓝 p]
      fun _ => ((v k, (⟨m k, (v ⨯₃ m) k⟩ : ℂ)) : ℝ × ℂ) := fun k => by
    filter_upwards [hf.isOpen.mem_nhds hp] with p' hp'
    rw [VectorField.mpullback_apply, ← hf.mfderiv_frame hp' k]
    exact (hf.isInvertible_mfderiv (he := he) hp').inverse_apply_self _
  have hd : ∀ m, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun y => (⟨y, e m y⟩ : TangentBundle (𝓡 3) Y)) (f p) := fun m =>
    ((he.contMDiffAt isOpen_univ (Set.mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) Y := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h := VectorField.mpullback_mlieBracket (hd i) (hd j) (hf.contMDiffAt hp)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [(hpull i).mlieBracket_vectorField_eq (hpull j), VectorField.mpullback_apply] at h
  have h' : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℂ)
      (fun _ => ((v i, (⟨m i, (v ⨯₃ m) i⟩ : ℂ)) : ℝ × ℂ))
      (fun _ => ((v j, (⟨m j, (v ⨯₃ m) j⟩ : ℂ)) : ℝ × ℂ)) p = 0 := by
    refine ((congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ)
      (V := fun _ : ℝ × ℂ => ((v i, (⟨m i, (v ⨯₃ m) i⟩ : ℂ)) : ℝ × ℂ))
      (W := fun _ : ℝ × ℂ => ((v j, (⟨m j, (v ⨯₃ m) j⟩ : ℂ)) : ℝ × ℂ)) (s := Set.univ)) p).trans
        (congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (E := ℝ × ℂ)) p)).trans ?_
    simp only [VectorField.lieBracket, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
    rfl
  rw [h'] at h
  have h2 := (hf.isInvertible_mfderiv (he := he) hp).self_apply_inverse
    (VectorField.mlieBracket (𝓡 3) (e i) (e j) (f p))
  rw [structureFunction, ← h2, h, map_zero, map_zero]

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ D, direction he u (f q) = n)
include hu hn

/-- The direction of the spinors is constant. -/
theorem frameDeriv_direction (k : Fin 3) : frameDeriv e k (direction he u) (f p) = 0 := by
  have h : (fun q => direction he u (f q)) =ᶠ[𝓝 p] fun _ => n := by
    filter_upwards [hf.isOpen.mem_nhds hp] with q hq using hn q hq
  rw [hf.frameDeriv_apply hp (hu.mdifferentiableAt (by simp)), h.fderiv_eq, fderiv_const_apply]
  rfl

/-- There are no terms of order zero. -/
theorem sliceTerm_eq_zero (V : SpinorPair) : sliceTerm u 0 he (f p) V = 0 := by
  have h1 : sliceTerm u 0 he (f p) V =
      tripleValue (linearizationSymbol he u (f p) 0 0 (valueTriple V, 0)) := by
    change tripleValue (linearizationSymbol he u (f p) ((2 : ℝ) • 0) 0 (valueTriple V, 0)) = _
    rw [smul_zero]
  have h2 (k : Fin 3) : frameDeriv e k (fun y => imQ (direction he u y)) (f p) = 0 := by
    refine (frameDeriv_clm_apply e k imQCLM (hu.mdifferentiableAt (by simp))).trans ?_
    rw [hf.frameDeriv_direction hp hu hn, map_zero]
  have h3 (k : Fin 3) : spinCoeff he k (f p) = 0 := by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hf.structureFunction_eq_zero hp]
  rw [h1]
  refine pair_ext ?_ ?_
  · ext <;> simp [linearizationSymbol, linearizationForm, linearizationFunction,
      tripleValue_apply, valueTriple_apply, hf.structureFunction_eq_zero hp, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK, frameDivergence, quadraticPolar_im, spinorInner, spinorSMul, clifford]
  · ext <;> simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, h3, h2,
      tripleValue_apply, valueTriple_apply, spinorSMul, clifford]

omit hp in
/-- **The linearised equations** are those of flat space. -/
theorem pathHessian_eq {s : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {b z : ℂ}
    (hb : (b.im, z) ∈ D) (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun q : ℝ × Y => V q.1 q.2) (b.re, f (b.im, z))) :
    pathHessian he u s A φ V b.re (f (b.im, z)) =
      flatHessian s v n 1 (imQ m) (fun z => A b.re (f (b.im, z))) (fun z => φ b.re (f (b.im, z)))
        (fun b z => V b.re (f (b.im, z))) b z := by
  -- the field in the coordinates
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => V q.1 (f q.2)) (b.re, b.im, z) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun q : ℝ × ℝ × ℂ => (q.1, f q.2)) (b.re, b.im, z) :=
      differentiableAt_fst.mdifferentiableAt.prodMk
        (((hf.contMDiffAt hb).mdifferentiableAt (by simp)).comp (b.re, b.im, z)
          differentiableAt_snd.mdifferentiableAt)
    exact (hV.comp (b.re, b.im, z) h2).differentiableAt
  set L := fderiv ℝ (fun q : ℝ × ℝ × ℂ => V q.1 (f q.2)) (b.re, b.im, z) with hL
  have h2 (k : Fin 3) : frameDeriv e k (V b.re) (f (b.im, z)) =
      v k • L (0, 1, 0) + m k • L (0, 0, 1) + (v ⨯₃ m) k • L (0, 0, I) := by
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, SpinorPair) (V b.re) (f (b.im, z)) :=
      hV.comp (f (b.im, z)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h4 : HasFDerivAt (fun p => V b.re (f p)) _ (b.im, z) := h1.hasFDerivAt.comp (b.im, z)
      (f := fun p => (b.re, p)) (hasFDerivAt_prodMk_right b.re (b.im, z))
    rw [hf.frameDeriv_apply hb h3, h4.fderiv, ← map_smul, ← map_smul, ← map_smul, ← map_add,
      ← map_add]
    refine congrArg L (Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))) <;> simp
  have h3 : deriv (fun t => V t (f (b.im, z))) b.re = L (1, 0, 0) := by
    have h4 := h1.hasFDerivAt.comp_hasDerivAt b.re (f := fun t => (t, b.im, z))
      ((hasDerivAt_id b.re).prodMk (hasDerivAt_const b.re (b.im, z)))
    exact h4.deriv
  have h4 (β : ℂ) : fderiv ℝ (fun b : ℂ => V b.re (f (b.im, z))) b β = L (β.re, β.im, 0) := by
    have h5 := h1.hasFDerivAt.comp b (f := fun b : ℂ => (b.re, b.im, z))
      (reCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.prodMk (hasFDerivAt_const z b)))
    exact congrArg (fun L : ℂ →L[ℝ] SpinorPair => L β) h5.fderiv
  have h5 (ζ : ℂ) : fderiv ℝ (fun z : ℂ => V b.re (f (b.im, z))) z ζ = L (0, 0, ζ) := by
    have h6 := h1.hasFDerivAt.comp z (f := fun z : ℂ => (b.re, b.im, z))
      ((hasFDerivAt_const b.re z).prodMk ((hasFDerivAt_const b.im z).prodMk (hasFDerivAt_id z)))
    exact congrArg (fun L : ℂ →L[ℝ] SpinorPair => L ζ) h6.fderiv
  have h6 (v : Fin 3 → ℝ) (X : SpinorPair) : pathSymbol s (imQ v) X =
      v 0 • pathSymbol s (unit 1) X + v 1 • pathSymbol s (unit 2) X +
        v 2 • pathSymbol s (unit 3) X := by
    have h7 : imQ v = v 0 • unit 1 + v 1 • unit 2 + v 2 • unit 3 := by
      have h8 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
      rw [h8]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [← symbolBilin_apply, h7, map_add, map_smul, add_apply, smul_apply]
  have h7 : pathDeriv e V b.re (f (b.im, z)) (unit 0) = L (1, 0, 0) := by
    rw [← h3]
    simp [pathDeriv, unit]
  have h8 : imQ v * imQ m = imQ (v ⨯₃ m) := by
    rw [imQ_mul_imQ_eq, hf.dotProduct_eq_zero]
    simp
  have h9 : pathDeriv e V b.re (f (b.im, z)) (unit 1) = _ := (by simp [pathDeriv, unit] :
    _ = frameDeriv e 0 (V b.re) (f (b.im, z))).trans (h2 0)
  have h10 : pathDeriv e V b.re (f (b.im, z)) (unit 2) = _ := (by simp [pathDeriv, unit] :
    _ = frameDeriv e 1 (V b.re) (f (b.im, z))).trans (h2 1)
  have h11 : pathDeriv e V b.re (f (b.im, z)) (unit 3) = _ := (by simp [pathDeriv, unit] :
    _ = frameDeriv e 2 (V b.re) (f (b.im, z))).trans (h2 2)
  have h12 (c : ℍ[ℝ]) (x y z : ℝ) (X X' X'' : SpinorPair) :
      pathSymbol s c (x • X + y • X' + z • X'') =
        x • pathSymbol s c X + y • pathSymbol s c X' + z • pathSymbol s c X'' := by
    simp only [← symbolBilin_apply, map_add, map_smul]
  rw [pathHessian, hf.sliceTerm_eq_zero hb hu hn, add_zero, hn _ hb, flatHessian, Fin.sum_univ_four,
    h4, h4, h5, h5, mul_one, h8, h6 v, h6 m, h6 (v ⨯₃ m), h7, h9, h10, h11, h12, h12, h12]
  simp only [one_re, one_im, I_re, I_im]
  rw [show (unit 0 : ℍ[ℝ]) = 1 from rfl]
  congr 1
  module

/-- The error of the zero field. -/
theorem pathError_zero (r : ℝ → Y → Fin 3 → ℝ) (t : ℝ) :
    pathError he u r 0 0 t (f p) = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (r t (f p)), 0) := by
  have h0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : Fin 3) :
      frameDeriv e k (fun _ : Y => (0 : W)) (f p) = 0 := by
    rw [frameDeriv, mfderiv_const]
    rfl
  have h1 (k : Fin 3) := hf.frameDeriv_direction hp hu hn k
  have h2 : pathCurvature he u 0 t (f p) = 0 := by
    have h4 : imPart (0 : ℍ[ℝ]) = 0 := by ext k; fin_cases k <;> simp [imPart]
    have h3 (k : Fin 3) : starCurvature he u (fun _ => 0) (f p) k = 0 := by
      simp [starCurvature, curvature, h1, h0, hf.structureFunction_eq_zero hp]
    simp only [pathCurvature, Pi.zero_apply, h4, h3, Quaternion.re_zero, h0, deriv_const]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h3 : pathDirac he u 0 0 t (f p) = 0 := by
    have h4 (i : Fin 3) : frameDeriv e i (0 : Y → ℍ[ℝ]) (f p) = 0 := h0 i
    simp [pathDirac, dirac, spinorDeriv, h4, clifford]
  rw [pathError, h2, h3]
  simp

omit hp hu in
/-- **The Seiberg-Witten equations** are those of flat space. -/
theorem pathError_eq (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {r : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {b z : ℂ} (hb : (b.im, z) ∈ D) {V : ℂ → ℂ → SpinorPair}
    (hV : V = fun b z => WithLp.toLp 2
      (-(1 / 2 : ℝ) • star (A b.re (f (b.im, z))), φ b.re (f (b.im, z)))) {E : SpinorPair}
    (hE : E = flatHessian 1 v n 1 (imQ m) 0 0 V b z + pathQuadratic n (V b z) (V b z) +
      WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (r b.re (f (b.im, z))), 0)) :
    pathError he u r A φ b.re (f (b.im, z)) = WithLp.toLp 2 (E.fst.im, E.snd) := by
  have hn1 := contMDiff_direction he u hu hu0
  let U : ℝ → Y → SpinorPair := fun t y => WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A t y), φ t y)
  have hA1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => -(1 / 2 : ℝ) • star (A p.1 p.2) :=
    (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (contMDiff_star_quaternion hA)
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (hA1.prodMk_space hφ)
  have h1 := pathError_add (he := he) (A := 0) (φ := 0) (V := U) hu hu0 contMDiff_const
    contMDiff_const hU r b.re (f (b.im, z)) (E := E) (by
      rw [hE, hf.pathError_zero hb hn1 hn, hf.pathHessian_eq hn1 hn hb
        (hU.mdifferentiableAt (by simp)), hn _ hb, hV]
      exact (add_comm _ _).trans (add_assoc _ _ _).symm)
  rw [← h1]
  congr 1
  · funext t y
    simp [U, two_mul]
    module
  · funext t y
    simp [U]

end IsFlatRegion

end SeibergWitten.VortexSurface
