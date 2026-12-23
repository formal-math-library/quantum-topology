/-
Monopoles on a long neck which is flat up to a rotation of the frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets

/-!
# Necks in a rotated frame

Over a region flat up to a rotation about the last field the turned frame has the same base gauge
field: the angular velocity of the rotation is vertical and the direction horizontal.  So a
configuration is read in the turned frame by rotating spinor and one-form, and a smooth monopole
pulls back along coordinates of a turned neck to a flat one, to which the decay along necks
applies.

## Main definitions

* `SeibergWitten.Cylinder.flatReading`: a configuration in the turned frame.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.seibergWittenAt_flatReading`: the equations.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.pullback`: the pulled back monopole.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.unitaryField_eq_gauge`: the gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold TopologicalSpace MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- A configuration read in the frame turned so that the first field is along `u`. -/
def flatReading (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (rotQ (axisTurn (direction he u x)) (w x).1, axisTurn (direction he u x) *ᵥ (w x).2)

/-- A rotation keeps the norm of a spinor. -/
theorem norm_sq_rotQ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (q : ℍ[ℝ]) :
    ‖rotQ A q‖ ^ 2 = ‖q‖ ^ 2 := by
  have hdot := dotProduct_mulVec_mulVec (mul_eq_one_comm.1 hA) (imVec q) (imVec q)
  simp only [← Quaternion.normSq_eq_norm_mul_self, pow_two, Quaternion.normSq_def']
  simp only [dotProduct, Fin.sum_univ_three] at hdot
  simp only [rotQ]
  simp [imVec] at hdot ⊢
  linarith

/-- Over a region flat up to rotation the reading keeps the norm of the spinor. -/
theorem IsRotatedFlatRegion.norm_sq_flatReading (h : IsRotatedFlatRegion he u U)
    (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) {x : M} (hx : x ∈ U) :
    ‖(flatReading he u w x).1‖ ^ 2 = ‖(w x).1‖ ^ 2 :=
  norm_sq_rotQ (axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)).1 _

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

namespace IsRotatedFlatRegion

variable (h : IsRotatedFlatRegion he u U)
include h

omit [BoundarylessManifold I M] in
/-- The turned frame has the same base gauge field. -/
theorem frameRotationForm_opensFlatFrame (k : Fin 3) (x : h.opens) :
    frameRotationForm (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u)
      (opensField h.opens u) k x = 0 := by
  set R : Fin 3 → h.opens → Fin 3 → ℝ := fun i z => frameMatrix
    (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) z i
  have hR : ∀ j z, R j z = axisTurn (direction he u z) j := fun j z => by
    simp only [R, h.frameMatrix_opensFlatFrame]
  have hsm : ∀ j, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R j) := fun j => contMDiff_pi_space.2 fun l =>
    contMDiff_frameMatrix (isLocalFrameOn_opensFrame he h.opens) h.isLocalFrameOn_opensFlatFrame j l
  have hd : ∀ j l, (∀ z : h.opens, R j z l = (Pi.single 2 1 : Fin 3 → ℝ) j) →
      frameDeriv (opensFrame h.opens e) k (R j) x l = 0 := fun j l hc => by
    have h1 := frameDeriv_clm_apply (opensFrame h.opens e) k
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
      ((hsm j).mdifferentiableAt (by simp) (x := x))
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h1, show (fun z => R j z l) = fun _ => (Pi.single 2 1 : Fin 3 → ℝ) j from funext hc,
      frameDeriv_fun_const]
  have hd2 : ∀ j, frameDeriv (opensFrame h.opens e) k (R j) x 2 = 0 := fun j => hd j 2 fun z => by
    rw [hR]
    fin_cases j <;> simp [axisTurn]
  have hd20 := hd 2 0
  have hd21 := hd 2 1
  have h20 : frameDeriv (opensFrame h.opens e) k (R 2) x = 0 := by
    have hc : R 2 = fun _ => (Pi.single 2 1 : Fin 3 → ℝ) := funext fun z => funext fun l => by
      rw [hR]
      fin_cases l <;> simp [axisTurn]
    rw [hc, frameDeriv_fun_const]
  have hR2 : ∀ j, j ≠ 2 → R j x 2 = 0 := fun j hj => by
    rw [hR]
    fin_cases j <;> simp [axisTurn] at hj ⊢
  have hn : direction (isLocalFrameOn_opensFrame he h.opens) (opensField h.opens u) x 2 = 0 := by
    rw [direction_opens (he := he)]
    exact h.direction_two x x.2
  simp only [frameRotationForm, angularVelocity, dotProduct, Fin.sum_univ_three, crossProduct,
    LinearMap.mk₂_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  show _ = (0 : ℝ)
  simp [R] at hd2 hR2 h20 ⊢
  simp [hd2, hR2 0, hR2 1, h20, hn]

omit [BoundarylessManifold I M] in
/-- The reading in the turned frame is that of the rotation of configurations. -/
theorem flatReading_eq (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : h.opens) :
    (rotQ (frameMatrix (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) x)
        (w x).1,
      fun m => ∑ n, frameMatrix (isLocalFrameOn_opensFrame he h.opens)
        (opensFlatFrame h.opens he u) x m n * ((w x).2 n -
          frameRotationForm (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u)
            (opensField h.opens u) n x)) = flatReading he u w x := by
  simp only [h.frameMatrix_opensFlatFrame, h.frameRotationForm_opensFlatFrame, sub_zero]
  rfl

variable (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
  (hu0 : ∀ x, u x ≠ 0)
include hu hu0

omit [BoundarylessManifold I M] in
/-- The reading of a smooth configuration is smooth. -/
theorem contMDiffOn_flatReading {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (flatReading he u w) U := fun x hx => by
  refine ((contMDiffAt_subtype_iff (U := h.opens) (x := ⟨x, hx⟩)
    (f := flatReading he u w)).1 ?_).contMDiffWithinAt
  refine (contMDiffAt_rotatedConfiguration (isLocalFrameOn_opensFrame he h.opens)
    h.isLocalFrameOn_opensFlatFrame (Manifold.contMDiff_opens_vectorField hu) (fun y => hu0 y)
    (w := fun y : h.opens => w y) ((contMDiffAt_subtype_iff (U := h.opens) (x := ⟨x, hx⟩)).2
      (hw.contMDiffAt (h.isOpen.mem_nhds hx)))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (h.flatReading_eq w y).symm)

/-- **The equations read in the turned frame**: along coordinates whose fields are the turned
ones the value of the equations of flat space is the turned value. -/
theorem seibergWittenAt_flatReading {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    {y : Fin 3 → ℝ} (hy : y ∈ O) (hη₀ : ∀ k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      η (Φ y) ![flatField he u (k + 1) (Φ y), flatField he u (k + 2) (Φ y)]) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
        (flatReading he u w (Φ y),
          fun i => fderiv ℝ (fun z => flatReading he u w (Φ z)) y (Pi.single i 1)) =
      (rotQ (axisTurn (direction he u (Φ y)))
          (seibergWittenAt he u η (Φ y) (w (Φ y), fun i => frameDeriv e i w (Φ y))).1,
        axisTurn (direction he u (Φ y)) *ᵥ
          (seibergWittenAt he u η (Φ y) (w (Φ y), fun i => frameDeriv e i w (Φ y))).2) := by
  have hrd := h.contMDiffOn_flatReading hu hu0 hw
  set x : h.opens := ⟨Φ y, hΦU hy⟩ with hx
  have hrdx : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) (flatReading he u w) (x : M) :=
    (hrd.contMDiffAt (h.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
  have hres : ∀ {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (g : Fin 3 → (z : h.opens) → TangentSpace I z),
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) f (x : M) → ∀ i,
      frameDeriv g i (fun z : h.opens => f z) x =
        mfderiv I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) f (x : M) (g i x : E) := fun {f} g hf i => by
    rw [frameDeriv, show (fun z : h.opens => f z) = f ∘ Subtype.val from rfl,
      mfderiv_comp x hf ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      mfderiv_opens_subtype_val]
    rfl
  have hd : ∀ i, fderiv ℝ (fun z => flatReading he u w (Φ z)) y (Pi.single i 1) =
      frameDeriv (opensFlatFrame h.opens he u) i (fun z : h.opens => flatReading he u w z) x :=
    fun i => by
    rw [hres _ hrdx, ← mfderiv_eq_fderiv,
      show (fun z => flatReading he u w (Φ z)) = flatReading he u w ∘ Φ from rfl,
      mfderiv_comp y hrdx ((hΦ.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt
        (by simp))]
    exact congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) (flatReading he u w) (Φ y))
      (hΦd y hy i)
  simp only [hd]
  rw [← seibergWittenAt_of_isFlatRegion h.isFlatRegion_opensFlatFrame (mem_univ x)
    (η := fun z : h.opens => η z) fun k => hη₀ k]
  have hwx : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (fun z : h.opens => w z) x :=
    (contMDiffAt_subtype_iff (U := h.opens)).2 (hw.contMDiffAt (h.isOpen.mem_nhds x.2))
  have hjet : ((flatReading he u w (Φ y),
      fun i => frameDeriv (opensFlatFrame h.opens he u) i
        (fun z : h.opens => flatReading he u w z) x) :
      (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
      rotatedJet (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u)
        (opensField h.opens u) x (w x, fun i => frameDeriv e i w x) := by
    refine Prod.ext ((h.flatReading_eq w x).symm) (funext fun i => ?_)
    show frameDeriv (opensFlatFrame h.opens he u) i (fun z : h.opens => flatReading he u w z) x = _
    refine ((congrArg (fun F : h.opens → ℍ[ℝ] × (Fin 3 → ℝ) =>
        frameDeriv (opensFlatFrame h.opens he u) i F x)
      (funext fun z : h.opens => (h.flatReading_eq w z).symm)).trans
      (frameDeriv_rotatedConfiguration (isLocalFrameOn_opensFrame he h.opens)
        h.isLocalFrameOn_opensFlatFrame h.rotation_opensFlatFrame.1 (u := opensField h.opens u)
        (Manifold.contMDiff_opens_vectorField hu) (fun z => hu0 z) hwx i)).trans ?_
    simp only [hres _ ((hw.contMDiffAt (h.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp))]
    rfl
  rw [hjet, h.seibergWittenAt_flat hu hu0 η x]

/-- **The pulled back monopole**: a smooth monopole, read in the turned frame along coordinates
whose fields are the turned ones, is one of flat space. -/
theorem pullback {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : ∀ y ∈ O, ∀ k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      η (Φ y) ![flatField he u (k + 1) (Φ y), flatField he u (k + 2) (Φ y)])
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    (hsol : ∀ x ∈ U, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0) :
    ContDiffOn ℝ ∞ (fun y => flatReading he u w (Φ y)) O ∧ ∀ y ∈ O,
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
        (flatReading he u w (Φ y),
          fun i => fderiv ℝ (fun z => flatReading he u w (Φ z)) y (Pi.single i 1)) = 0 := by
  refine ⟨((h.contMDiffOn_flatReading hu hu0 hw).comp hΦ hΦU).contDiffOn, fun y hy => ?_⟩
  rw [h.seibergWittenAt_flatReading hu hu0 hO hΦ hΦU hΦd hw hy (hη₀ y hy), hsol _ (hΦU hy)]
  simp [rotQ_zero]

omit [BoundarylessManifold I M] in
/-- **The gauge transformation**: the field in the unitary gauge is the reading of the image of
the monopole under the gauge transformation by the phase of its reading. -/
theorem unitaryField_eq_gauge {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) (r : ℝ)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    {y : Fin 3 → ℝ} (hy : y ∈ O) (hy0 : alphaSq (flatReading he u w (Φ y)).1 ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => unitaryPhase (flatReading he u w x).1) (Φ y) ∧
      ((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r (fun z => (flatReading he u w (Φ z)).1)
          (fun z => (flatReading he u w (Φ z)).2) y).1 =
        rotQ (axisTurn (direction he u (Φ y))) (spinorSMul (direction he u (Φ y))
          (unitaryPhase (flatReading he u w (Φ y)).1)⁻¹ (w (Φ y)).1) ∧
      (unitaryField r (fun z => (flatReading he u w (Φ z)).1)
          (fun z => (flatReading he u w (Φ z)).2) y).2 =
        axisTurn (direction he u (Φ y)) *ᵥ fun i => (w (Φ y)).2 i +
          2 * ((unitaryPhase (flatReading he u w (Φ y)).1)⁻¹ *
            frameDeriv e i (fun x => unitaryPhase (flatReading he u w x).1) (Φ y)).im := by
  have hrd : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (flatReading he u w x).1) (Φ y) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp (Φ y)
      ((h.contMDiffOn_flatReading hu hu0 hw).contMDiffAt (h.isOpen.mem_nhds (hΦU hy)))
  have hγ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => unitaryPhase (flatReading he u w x).1) (Φ y) :=
    (contDiffAt_unitaryPhase hy0).contMDiffAt.comp (Φ y) hrd
  have hΦy := hΦ.contMDiffAt (hO.mem_nhds hy)
  obtain ⟨h1, h2⟩ := Cylinder.unitaryField_eq_gauge r
    (ψ := fun z => (flatReading he u w (Φ z)).1) (fun z => (flatReading he u w (Φ z)).2)
    ((contMDiffAt_iff_contDiffAt.1 (hrd.comp y hΦy)).differentiableAt (by simp)) hy0
  have hx := hΦU hy
  obtain ⟨hA, hdet⟩ := axisTurn_orthogonal (h.direction_two _ hx) (h.sum_direction_sq _ hx)
  refine ⟨hγ, ?_, funext fun i => (h2 i).trans ?_⟩
  · rw [rotQ_spinorSMul hA hdet, axisTurn_mulVec (h.direction_two _ hx) (h.sum_direction_sq _ hx)]
    exact h1
  set Z := unitaryPhase (flatReading he u w (Φ y)).1
  set D : Fin 3 → ℂ := fun k =>
    frameDeriv e k (fun x => unitaryPhase (flatReading he u w x).1) (Φ y)
  have hD : fderiv ℝ (fun z => unitaryPhase (flatReading he u w (Φ z)).1) y (Pi.single i 1) =
      ∑ k, axisTurn (direction he u (Φ y)) i k • D k := by
    rw [← mfderiv_eq_fderiv, show (fun z => unitaryPhase (flatReading he u w (Φ z)).1) =
      (fun x => unitaryPhase (flatReading he u w x).1) ∘ Φ from rfl,
      mfderiv_comp y (hγ.mdifferentiableAt (by simp)) (hΦy.mdifferentiableAt (by simp))]
    refine (congrArg (mfderiv I 𝓘(ℝ, ℂ) (fun x => unitaryPhase (flatReading he u w x).1) (Φ y))
      (hΦd y hy i)).trans ?_
    simp only [flatField, map_sum, map_smul]
    rfl
  rw [hD]
  simp only [D, flatReading, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

end IsRotatedFlatRegion

end SeibergWitten.Cylinder
