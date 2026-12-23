/-
Regions which are flat after a rotation of the frame about its last field.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.FlatEstimate
import Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame

/-!
# Regions flat up to a rotation

A frame of a closed manifold cannot be the coordinate frame near a separating torus, but it can be
a rotation of it about the field across.  A region is flat up to rotation when the direction of
`u` there lies in the plane of the first two fields, does not change along the last, and the
turned fields `u / |u|`, its quarter turn and the last field commute.  On the region, as a
manifold of its own, the turned fields form a flat frame, and the equations and their
linearisation go over by the rotation.

## Main definitions

* `SeibergWitten.Cylinder.IsRotatedFlatRegion`: regions flat up to rotation.
* `SeibergWitten.Cylinder.opensFrame`, `SeibergWitten.Cylinder.opensFlatFrame`: the two frames of
  the region.

## Main results

* `SeibergWitten.Cylinder.IsFlatRegion.isRotatedFlatRegion`: flat regions qualify.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.isFlatRegion_opensFlatFrame`: the turned frame is
  flat.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.seibergWittenAt_flat`,
  `SeibergWitten.Cylinder.IsRotatedFlatRegion.linearizationSymbol_flatFrame`: the transport.
-/

open scoped Manifold ContDiff Topology Matrix
open Set TopologicalSpace Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The rotation about the third axis which takes the first axis to `n`, for a horizontal unit
vector `n`. -/
def axisTurn (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![n 0, n 1, 0; -n 1, n 0, 0; 0, 0, 1]

theorem axisTurn_orthogonal {n : Fin 3 → ℝ} (h2 : n 2 = 0) (h : ∑ i, n i ^ 2 = 1) :
    axisTurn n * (axisTurn n)ᵀ = 1 ∧ (axisTurn n).det = 1 := by
  rw [Fin.sum_univ_three, h2] at h
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  · simp [axisTurn, Matrix.det_fin_three]
    linarith

theorem axisTurn_mulVec {n : Fin 3 → ℝ} (h2 : n 2 = 0) (h : ∑ i, n i ^ 2 = 1) :
    axisTurn n *ᵥ n = Pi.single 0 1 := by
  rw [Fin.sum_univ_three, h2] at h
  ext i
  fin_cases i <;> simp [axisTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2] <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- The fields of the frame turned about the last so that the first is along `u`. -/
def flatField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (i : Fin 3)
    (x : M) : TangentSpace I x :=
  ∑ k, axisTurn (direction he u x) i k • e k x

/-- A region which is flat up to a rotation about the last field, constant along that field. -/
structure IsRotatedFlatRegion (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (U : Set M) : Prop where
  /-- It is open. -/
  isOpen : IsOpen U
  /-- The direction is smooth there. -/
  contMDiffOn_direction : ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) U
  /-- It is horizontal. -/
  direction_two : ∀ x ∈ U, direction he u x 2 = 0
  /-- It is a unit vector. -/
  sum_direction_sq : ∀ x ∈ U, ∑ i, direction he u x i ^ 2 = 1
  /-- It is constant along the last field. -/
  frameDeriv_direction : ∀ x ∈ U, frameDeriv e 2 (direction he u) x = 0
  /-- The turned fields commute. -/
  mlieBracket_flatField : ∀ x ∈ U, ∀ i j,
    VectorField.mlieBracket I (flatField he u i) (flatField he u j) x = 0

/-- The last field is not turned. -/
theorem flatField_two (x : M) : flatField he u 2 x = e 2 x := by
  simp [flatField, axisTurn, Fin.sum_univ_three]

/-- A flat region is flat up to rotation. -/
theorem IsFlatRegion.isRotatedFlatRegion (h : IsFlatRegion he u U) :
    IsRotatedFlatRegion he u U := by
  have hev : ∀ x ∈ U, direction he u =ᶠ[𝓝 x] fun _ => Pi.single 0 1 := fun x hx =>
    eventually_of_mem (h.isOpen.mem_nhds hx) h.direction_eq
  refine ⟨h.isOpen, fun x hx => (contMDiffAt_const.congr_of_eventuallyEq
    (hev x hx)).contMDiffWithinAt, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx i j => ?_⟩
  · simp [h.direction_eq x hx]
  · simp [h.direction_eq x hx, Fin.sum_univ_three]
  · unfold frameDeriv
    rw [(hev x hx).mfderiv_eq, mfderiv_const]
    rfl
  · have hf : ∀ i, flatField he u i =ᶠ[𝓝 x] e i := fun i => by
      filter_upwards [hev x hx] with y hy
      simp only [flatField, hy]
      fin_cases i <;> simp [axisTurn, Fin.sum_univ_three] <;> rfl
    rw [(hf i).mlieBracket_vectorField_eq (hf j),
      he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ x)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show he.coeff l x (VectorField.mlieBracket I (e i) (e j) x) = 0 from
      h.structureFunction_eq x hx i j l, zero_smul]

/-- The frame read on an open set. -/
def opensFrame (S : Opens M) (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3) (x : S) :
    TangentSpace I x :=
  (e i (x : M) : E)

/-- A field read on an open set. -/
def opensField (S : Opens M) (u : (x : M) → TangentSpace I x) (x : S) : TangentSpace I x :=
  (u (x : M) : E)

/-- The turned frame read on an open set. -/
def opensFlatFrame (S : Opens M) (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (i : Fin 3) (x : S) : TangentSpace I x :=
  ∑ k, axisTurn (direction he u (x : M)) i k • opensFrame S e k x

variable [FiniteDimensional ℝ E] {S : Opens M}

theorem isLocalFrameOn_opensFrame (he : IsLocalFrameOn I E ∞ e univ) (S : Opens M) :
    IsLocalFrameOn I E ∞ (opensFrame S e) univ := by
  have h := Manifold.isLocalFrameOn_opens (S := S) he (a := fun _ _ => (1 : ℝ))
    (fun _ => contMDiff_const) fun _ _ => one_ne_zero
  simp only [one_smul] at h
  exact h

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The inclusion of the open set identifies the frames. -/
theorem exists_identification_opensFrame (e : Fin 3 → (x : M) → TangentSpace I x) [Nonempty S] :
    ∃ j : OpenPartialHomeomorph S M, ⇑j = Subtype.val ∧ j.source = univ ∧
      IsFrameIdentification (opensFrame S e) e j := by
  obtain ⟨j, hj, hsrc, -, hid⟩ := Manifold.exists_identification_opens (S := S) (e := e)
    (e' := opensFrame S e) S.isOpen Subset.rfl fun x _ i => rfl
  refine ⟨j, hj, ?_, hid⟩
  rw [hsrc]
  exact eq_univ_of_forall fun x => x.2

omit [FiniteDimensional ℝ E] in
/-- The direction on an open set is the direction. -/
theorem direction_opens {he' : IsLocalFrameOn I E ∞ (opensFrame S e) univ} (x : S) :
    direction he' (opensField S u) x = direction he u x := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨j, hj, hsrc, -, hid⟩ := Manifold.exists_identification_opens (S := S) (e := e)
    (e' := opensFrame S e) S.isOpen Subset.rfl fun x _ i => rfl
  have h := direction_eq_of_identification (he := he) (he' := he') hid (u := u)
    (u' := opensField S u) (x := x) (by rw [hsrc]; exact x.2) (by
      rw [hj, mfderiv_opens_subtype_val]
      rfl)
  rwa [hj] at h

/-- **The Seiberg-Witten map on an open set** is that of the manifold. -/
theorem seibergWittenAt_opens {he' : IsLocalFrameOn I E ∞ (opensFrame S e) univ}
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : S)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he' (opensField S u) (fun y : S => η y) x J =
      seibergWittenAt he u η x J := by
  have : Nonempty S := ⟨x⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨j, hj, hsrc, hid⟩ := exists_identification_opensFrame (S := S) e
  have hx : x ∈ j.source := hsrc ▸ mem_univ x
  have hjx : j x = (x : M) := by rw [hj]
  have hS : ∀ i k l, structureFunction he' i k l x = structureFunction he i k l x := fun i k l => by
    rw [hid.structureFunction_eq (he := he) (he' := he') hx, hjx]
  have hspin : ∀ i, spinCoeff he' i x = spinCoeff he i x := fun i => by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have hdir : direction he' (opensField S u) = direction he u ∘ j := funext fun y => by
    rw [Function.comp_apply, direction_opens (he := he), hj]
  have hdd : ∀ i, frameDeriv (opensFrame S e) i (direction he' (opensField S u)) x =
      frameDeriv e i (direction he u) x := fun i => by
    rw [hdir, hid.frameDeriv_comp hx i (by rwa [hjx]), hjx]
  have hdq : ∀ i, frameDeriv (opensFrame S e) i (fun y => imQ (direction he' (opensField S u) y)) x =
      frameDeriv e i (fun y => imQ (direction he u y)) x := fun i => by
    have hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) (j x) := by
      rw [hjx]
      exact (imQCLM.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp (x : M) hd
    rw [show (fun y => imQ (direction he' (opensField S u) y)) =
      (fun y => imQ (direction he u y)) ∘ j by funext y; rw [hdir]; rfl,
      hid.frameDeriv_comp hx i hq, hjx]
  have hη : ∀ k, ![opensFrame S e (k + 1) x, opensFrame S e (k + 2) x] =
      ![(e (k + 1) (x : M) : E), e (k + 2) (x : M)] := fun k => rfl
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, dirac, spinorDeriv, hspin, hdq]
    simp only [direction_opens (he := he)]
  · simp only [seibergWittenAt, curvature, hS, hdd, direction_opens (he := he)]
    rfl

namespace IsRotatedFlatRegion

variable (h : IsRotatedFlatRegion he u U)
include h

/-- The open set of the region. -/
def opens : Opens M := ⟨U, h.isOpen⟩

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_axisTurn (i k : Fin 3) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => axisTurn (direction he u x) i k) U := by
  have hd : ∀ m, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => direction he u x m) U :=
    contMDiffOn_pi_space.1 h.contMDiffOn_direction
  fin_cases i <;> fin_cases k <;> simp [axisTurn] <;>
    first | exact contMDiffOn_const | exact hd _ | exact (hd _).neg

theorem isLocalFrameOn_opensFlatFrame :
    IsLocalFrameOn I E ∞ (opensFlatFrame h.opens he u) univ :=
  isLocalFrameOn_sum_smul (isLocalFrameOn_opensFrame he h.opens)
    (P := fun x : h.opens => axisTurn (direction he u x))
    (fun i k x => (contMDiffAt_subtype_iff (U := h.opens) (f := fun y => axisTurn (direction he u y) i k)).2
      ((h.contMDiffOn_axisTurn i k).contMDiffAt (h.isOpen.mem_nhds x.2)))
    fun x => by
      rw [(axisTurn_orthogonal (h.direction_two _ x.2) (h.sum_direction_sq _ x.2)).2]
      exact isUnit_one

theorem frameMatrix_opensFlatFrame (x : h.opens) :
    frameMatrix (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) x =
      axisTurn (direction he u x) :=
  frameMatrix_eq_of_forall_eq_sum_smul _ fun _ => rfl

theorem rotation_opensFlatFrame :
    (∀ x, frameMatrix (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) x *
      (frameMatrix (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) x)ᵀ = 1) ∧
      ∀ x, (frameMatrix (isLocalFrameOn_opensFrame he h.opens)
        (opensFlatFrame h.opens he u) x).det = 1 := by
  refine ⟨fun x => ?_, fun x => ?_⟩ <;> rw [h.frameMatrix_opensFlatFrame x]
  exacts [(axisTurn_orthogonal (h.direction_two _ x.2) (h.sum_direction_sq _ x.2)).1,
    (axisTurn_orthogonal (h.direction_two _ x.2) (h.sum_direction_sq _ x.2)).2]

/-- In the turned frame `u` is along the first field. -/
theorem direction_opensFlatFrame (x : h.opens) :
    direction h.isLocalFrameOn_opensFlatFrame (opensField h.opens u) x = Pi.single 0 1 := by
  rw [direction_eq_mulVec (isLocalFrameOn_opensFrame he h.opens) h.isLocalFrameOn_opensFlatFrame
    (h.rotation_opensFlatFrame.1 x), h.frameMatrix_opensFlatFrame, direction_opens (he := he)]
  exact axisTurn_mulVec (h.direction_two _ x.2) (h.sum_direction_sq _ x.2)

/-- The turned frame has no structure functions. -/
theorem structureFunction_opensFlatFrame [BoundarylessManifold I M] (i j k : Fin 3)
    (x : h.opens) : structureFunction h.isLocalFrameOn_opensFlatFrame i j k x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : ∀ y : h.opens, (mfderiv I I (Subtype.val : h.opens → M) y).IsInvertible := fun y => by
    rw [mfderiv_opens_subtype_val]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hpull : ∀ m, VectorField.mpullback I I (Subtype.val : h.opens → M) (flatField he u m) =
      opensFlatFrame h.opens he u m := fun m => funext fun y => by
    rw [VectorField.mpullback_apply, mfderiv_opens_subtype_val]
    exact congrFun (congrArg DFunLike.coe ContinuousLinearMap.inverse_id) _
  have hd : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, flatField he u m y⟩ : TangentBundle I M)) (x : M) := fun m => by
    have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, flatField he u m y⟩ : TangentBundle I M)) U :=
      ContMDiffOn.sum_section fun k _ =>
        (h.contMDiffOn_axisTurn m k).smul_section ((he.contMDiffOn k).mono (subset_univ U))
    exact (hs.contMDiffAt (h.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : IsManifold I (minSmoothness ℝ 2) h.opens := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hb := VectorField.mpullback_mlieBracket (hd i) (hd j) (contMDiff_subtype_val x)
    (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hpull, hpull, VectorField.mpullback_apply, h.mlieBracket_flatField (x : M) x.2, map_zero] at hb
  unfold structureFunction
  rw [← hb, map_zero]

/-- **The turned frame is flat.** -/
theorem isFlatRegion_opensFlatFrame [BoundarylessManifold I M] :
    IsFlatRegion h.isLocalFrameOn_opensFlatFrame (opensField h.opens u) univ where
  isOpen := isOpen_univ
  structureFunction_eq x _ i j k := h.structureFunction_opensFlatFrame i j k x
  direction_eq x _ := h.direction_opensFlatFrame x

variable [BoundarylessManifold I M]
  (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The equations go over to the turned frame** by the rotation of jets. -/
theorem seibergWittenAt_flat (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : h.opens)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt h.isLocalFrameOn_opensFlatFrame (opensField h.opens u)
        (fun y : h.opens => η y) x
        (rotatedJet (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u)
          (opensField h.opens u) x J) =
      (rotQ (axisTurn (direction he u x)) (seibergWittenAt he u η x J).1,
        axisTurn (direction he u x) *ᵥ (seibergWittenAt he u η x J).2) := by
  have hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : h.opens => (⟨y, opensField h.opens u y⟩ : TangentBundle I h.opens)) :=
    Manifold.contMDiff_opens_vectorField hu
  refine (seibergWittenAt_rotatedJet (isLocalFrameOn_opensFrame he h.opens)
    h.isLocalFrameOn_opensFlatFrame h.rotation_opensFlatFrame.1
    h.rotation_opensFlatFrame.2 hu' (fun y => hu0 y) _ x J).trans ?_
  rw [h.frameMatrix_opensFlatFrame]
  have hs := seibergWittenAt_opens (he := he) (u := u) (he' := isLocalFrameOn_opensFrame he h.opens) η x
    ((h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)) J
  exact congrArg (fun z : ℍ[ℝ] × (Fin 3 → ℝ) => (rotQ (axisTurn (direction he u x)) z.1,
    axisTurn (direction he u x) *ᵥ z.2)) hs

/-- **So do their linearisations.** -/
theorem linearizationSymbol_flatFrame [T2Space M] [SecondCountableTopology M] (x : h.opens) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol h.isLocalFrameOn_opensFlatFrame (opensField h.opens u) x
        (rotQ (axisTurn (direction he u x)) ψ)
        (fun m => ∑ n, axisTurn (direction he u x) m n *
          (a n - frameRotationForm (isLocalFrameOn_opensFrame he h.opens)
            (opensFlatFrame h.opens he u) (opensField h.opens u) n x))
        (rotatedTripleJet (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u) x J) =
      rotTriple (axisTurn (direction he u x)) (linearizationSymbol he u x ψ a J) := by
  have : Nonempty h.opens := ⟨x⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace h.opens := borel h.opens
  have : BorelSpace h.opens := ⟨rfl⟩
  have : LocallyCompactSpace h.opens := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨j, hj, hsrc, hid⟩ := exists_identification_opensFrame (S := h.opens) e
  have hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : h.opens => (⟨y, opensField h.opens u y⟩ : TangentBundle I h.opens)) :=
    Manifold.contMDiff_opens_vectorField hu
  have hdir : ∀ y ∈ j.source, direction (isLocalFrameOn_opensFrame he h.opens)
      (opensField h.opens u) y = direction he u (j y) := fun y _ => by
    rw [direction_opens (he := he), hj]
  have hsym := linearizationSymbol_of_identification (he := he)
    (he' := isLocalFrameOn_opensFrame he h.opens) (u' := opensField h.opens u) hid ⟨hu, hu0⟩ hdir
    (x := x) (hsrc ▸ mem_univ x) ψ a J
  have hrot := linearizationSymbol_rotatedTripleJet (isLocalFrameOn_opensFrame he h.opens)
    h.isLocalFrameOn_opensFlatFrame h.rotation_opensFlatFrame.1 h.rotation_opensFlatFrame.2
    hu' (fun y => hu0 y) x ψ a J
  rw [h.frameMatrix_opensFlatFrame, hsym] at hrot
  rw [hj] at hrot
  exact hrot

end IsRotatedFlatRegion

end SeibergWitten.Cylinder
