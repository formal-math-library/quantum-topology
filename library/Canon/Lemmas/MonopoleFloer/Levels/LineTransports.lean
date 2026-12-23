/-
Moving cylinders of near lines have isomorphic spin-c structures.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Signs.SlightTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebraMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotationPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Ends

/-!
# Near lines

Two lines of times between the same ends give two moving cylinders.  If all times are near to one
time, the frames of the second cylinder in terms of those of the first one are near to the identity.
Such a matrix is the product of a rotation near to the identity, which acts on the spinors too, and
a positive one, which changes the metric.  So the spin-c structures of all lines between the two are
isomorphic to that of the first one for other metrics.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_transports`: the isomorphisms.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot PropertyP

/-- The matrices, as a normed space. -/
private abbrev Entries : Type := Fin 3 → Fin 3 → ℝ

section Rotations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : M → Matrix (Fin 3) (Fin 3) ℝ} {x : M}

private theorem contMDiffAt_cylinderTurn (h : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => S y i j) x)
    (i j : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => cylinderTurn (S y) i j) x := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [contMDiffAt_const, contMDiffAt_const, contMDiffAt_const, h i j]

private theorem cylinderTurn_one : cylinderTurn (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]

private theorem cylinderTurn_mul (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    cylinderTurn R * cylinderTurn Q = cylinderTurn (R * Q) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cylinderTurn_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 4 → ℝ) :
    cylinderTurn R *ᵥ v = Fin.cons (v 0) (R *ᵥ Fin.tail v) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), Fin.tail]

private theorem posDef_cylinderTurn {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R.PosDef) :
    (cylinderTurn R).PosDef := by
  have h1 : (cylinderTurn R)ᵀ = cylinderTurn R := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    exacts [rfl, rfl, rfl, h.isHermitian.apply i j]
  refine .of_dotProduct_mulVec_pos (by simpa [Matrix.IsHermitian] using h1) fun v hv => ?_
  have h2 : star v ⬝ᵥ cylinderTurn R *ᵥ v = v 0 * v 0 + Fin.tail v ⬝ᵥ R *ᵥ Fin.tail v := by
    rw [cylinderTurn_mulVec]
    exact Fin.sum_univ_succ _
  rw [h2]
  by_cases h3 : Fin.tail v = 0
  · have h4 : v 0 ≠ 0 := fun h4 => hv (by
      rw [← Fin.cons_self_tail v, h3, h4]
      exact funext (Fin.cases rfl fun _ => rfl))
    rw [h3]
    simpa using h4
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (h.dotProduct_mulVec_pos h3)

/-- Near the identity, **the rotations of a slice have smooth lifts** to the unit quaternions. -/
private theorem exists_lift : ∃ (D : Set Entries) (c : Entries → ℍ[ℝ]), IsOpen D ∧
    Matrix.of.symm 1 ∈ D ∧ ContDiffOn ℝ ∞ c D ∧ c (Matrix.of.symm 1) = 1 ∧ ∀ B ∈ D,
      0 < (Matrix.of B).det ∧ ‖c B‖ = 1 ∧ ∀ p, quaternionTurn (cylinderTurn
        (rotationPart (Matrix.of B))) p = c B * p * star (c B) := by
  have hd : Continuous fun B : Entries => (Matrix.of B).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply i))
  set o : Entries := Matrix.of.symm 1 with ho
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hd) o (by
    show 0 < (1 : Matrix (Fin 3) (Fin 3) ℝ).det
    simp)
  have ho' := Metric.mem_ball_self (x := o) hε
  obtain ⟨g, hg, h2⟩ := exists_conj_of_map_mul (D := Metric.ball o ε) Metric.isOpen_ball
    (convex_ball _ _) (τ := fun B => quaternionRotation ⟨cylinderTurn (rotationPart (Matrix.of B)),
      cylinderTurn_mem (rotationPart_mem _)⟩) (fun B p q => by
        simp only [quaternionRotation_apply,
          PropertyP.quaternionTurn_mul (cylinderTurn_mem (rotationPart_mem _))]) fun p B hB => by
        simp only [quaternionRotation_apply]
        exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_quaternionTurn (contMDiffAt_cylinderTurn
          (contMDiffAt_rotationPart (fun i j => (contDiff_apply_apply ℝ ℝ i j).contMDiff B)
            (h1 hB))) p)).contDiffWithinAt
  simp only [quaternionRotation_apply] at h2
  have h3 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q⁻¹ = star q :=
    inv_eq_of_mul_eq_one_right (SingularInstanton.mul_star_of_norm_eq_one hq)
  refine ⟨_, fun B => star (g o) * g B, Metric.isOpen_ball, ho', contDiffOn_const.mul hg,
    star_mul_self_eq_one (h2 o ho').1, fun B hB => ⟨h1 hB, ?_, fun p => ?_⟩⟩
  · rw [norm_mul, norm_star, (h2 o ho').1, (h2 B hB).1, one_mul]
  · have h4 (p : ℍ[ℝ]) : p = g o * p * star (g o) := by
      rw [← h3 (h2 o ho').1, ← (h2 o ho').2, ho, Equiv.apply_symm_apply, rotationPart_eq_one .one,
        quaternionTurn_cylinderTurn (one_mem _)]
      ext <;> simp
    have h5 := star_mul_self_eq_one (h2 o ho').1
    have h6 := h4 (g B * p * star (g B))
    rw [(h2 B hB).2, h3 (h2 B hB).1, star_mul, star_star]
    calc g B * p * star (g B) = star (g o) * g o * (g B * p * star (g B)) * (star (g o) * g o) := by
          rw [h5, one_mul, mul_one]
      _ = star (g o) * (g o * (g B * p * star (g B)) * star (g o)) * g o := by simp only [mul_assoc]
      _ = _ := by
          rw [← h6]
          simp only [mul_assoc]

/-- Matrices near the identity have rotations near the identity. -/
private theorem preimage_mem_nhds {O : Set (Matrix (Fin 4) (Fin 4) ℝ)} (hO : O ∈ 𝓝 1) :
    {B : Entries | cylinderTurn (rotationPart (Matrix.of B)) ∈ O} ∈ 𝓝 (Matrix.of.symm 1) := by
  have h0 : 0 < (Matrix.of (Matrix.of.symm (1 : Matrix (Fin 3) (Fin 3) ℝ))).det := by simp
  have h1 : ContinuousAt (fun B : Entries => cylinderTurn (rotationPart (Matrix.of B)))
      (Matrix.of.symm 1) := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (contMDiffAt_cylinderTurn (contMDiffAt_rotationPart
      (fun i j => (contDiff_apply_apply ℝ ℝ i j).contMDiff _) h0) i j).continuousAt
  refine h1.preimage_mem_nhds ?_
  rwa [Equiv.apply_symm_apply, rotationPart_eq_one .one, cylinderTurn_one]

/-- Frames for another metric which are turned. -/
private theorem isIdentification_regauge [IsManifold I ∞ M] {T T' : MetricFrame I M 4}
    {G : T.Stretch} {A : SpinTurn M}
    (h : ∀ i x, ∑ j, (A.matrix x * G.toFun x) i j • T.frame j x = T'.frame i x) :
    T'.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) (.refl M) := by
  refine ⟨contMDiffOn_id, contMDiffOn_id, fun i x _ => ?_⟩
  show mfderiv I I id x (T'.frame i x) = ∑ l, A.matrix x i l • ∑ q, G.toFun x l q • T.frame q x
  rw [mfderiv_id, ← sum_mul_smul, h]
  rfl

/-- Smooth spinors on a cylinder. -/
private theorem isSmoothAt_toSpinor (D : SliceDatum) {Φ : ℝ → D.Slice → ℍ[ℝ]}
    (h : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => Φ p.1 p.2)
    (x : ℝ × D.Slice) : D.spinc.plus.IsSmoothAt (fun q =>
      toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (Φ q.1) q.2) x :=
  MetricBundle.IsSmooth.contMDiffAt ((isSmooth_cylinder_toSpinor D.isLocalFrameOn
    D.contMDiff_field D.field_ne_zero).2 h) (MetricFrame.mem_source_index _ x)

/-- The rotation of an isomorphism along the identity. -/
private theorem rotation_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M] {T T' : MetricFrame I M 4}
    {S' : SpincBundle T'} {S : SpincBundle T} {F : S'.Transport S} {A : SpinTurn M}
    (h : T'.IsIdentification ((T.stretch F.metric).regauge A.matrix A.mem A.measurable_matrix)
      (.refl M)) (hF : F.map = .refl M) : F.rotation.matrix = A.matrix := funext fun x =>
  (T.stretch F.metric).eq_of_sum_smul_frame_eq (x := x) fun i => by
    have h1 := F.isGlobalIso.mfderiv_frame i x (F.isGlobalIso.mem_source x)
    rw [hF] at h1
    exact h1.symm.trans (h.mfderiv_frame i x (mem_univ x))

end Rotations

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (P : DataPath Y V)

/-- The frames at one time in terms of those at another one. -/
private def turnAt (u v : V) (y : Y) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (P.isLocalFrameOn u) (P.frame v) y

private theorem contMDiff_turnAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {u v : M → V} {y : M → Y} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hy : ContMDiff I (𝓡 3) ∞ y) (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ fun m => P.turnAt (u m) (v m) (y m) i j := by
  have h1 (m : M) : P.turnAt (u m) (v m) (y m) =
      frameMatrix (P.isLocalFrameOn 0) (P.frame (v m)) (y m) *
        (frameMatrix (P.isLocalFrameOn 0) (P.frame (u m)) (y m))⁻¹ := by
    rw [← P.frameMatrix_mul 0 (u m) (v m), Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_det_frameMatrix _ (P.isLocalFrameOn _) _), Matrix.mul_one]
    rfl
  simp only [h1, Matrix.mul_apply]
  have h2 := SeibergWitten.contMDiff_inv_frameMatrix_family (P.isLocalFrameOn 0) P.isLocalFrameOn
    P.contMDiff_frame
  refine ContMDiff.sum fun k _ => ContMDiff.mul ?_ ?_
  · exact (P.contMDiff_frame i k).comp (f := fun m => (v m, y m)) (hv.prodMk hy)
  · exact (h2 k j).comp (f := fun m => (u m, y m)) (hu.prodMk hy)

private theorem turnAt_self (u : V) (y : Y) : P.turnAt u u y = 1 :=
  SeibergWitten.frameMatrix_self _ y

/-- At near times the frames are near. -/
private theorem exists_forall_turnAt_mem (t : V) {O : Set Entries} (hO : O ∈ 𝓝 (Matrix.of.symm 1)) :
    ∃ ρ > 0, ∀ u v, ‖u - t‖ ≤ ρ → ‖v - t‖ ≤ ρ → ∀ y, Matrix.of.symm (P.turnAt u v y) ∈ O := by
  have h1 : Continuous fun z : (V × V) × Y => Matrix.of.symm (P.turnAt z.1.1 z.1.2 z.2) :=
    continuous_pi fun i => continuous_pi fun j => (P.contMDiff_turnAt (contMDiff_fst.comp
      contMDiff_fst) (contMDiff_snd.comp contMDiff_fst) contMDiff_snd i j).continuous
  have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (t, t))
    (P := fun z (y : Y) => Matrix.of.symm (P.turnAt z.1 z.2 y) ∈ O) fun y _ =>
      h1.continuousAt.eventually (show O ∈ 𝓝 (Matrix.of.symm (P.turnAt t t y)) by
        rwa [P.turnAt_self])
  obtain ⟨ρ, hρ, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
  refine ⟨ρ, hρ, fun u v hu hv y => h3 (x := (u, v)) ?_ y (mem_univ y)⟩
  exact mem_closedBall_iff_norm.2 (max_le hu hv)

variable {s s' : V} (L L' : TimeLine s s') (h : L.bound = L'.bound)

/-- The frames of a line between two others in terms of those of the first one. -/
private def turnBetween (l : ℝ) (x : ℝ × Y) : Matrix (Fin 3) (Fin 3) ℝ :=
  P.turnAt (L.toFun x.1) ((L.between L' h l).toFun x.1) x.2

variable {L L' h} in
private theorem turnBetween_eq_one {l : ℝ} {x : ℝ × Y} (hx : L.toFun x.1 = L'.toFun x.1 ∨ l = 0) :
    P.turnBetween L L' h l x = 1 := by
  have h1 : (L.between L' h l).toFun x.1 = L.toFun x.1 := by
    show (1 - l) • L.toFun x.1 + l • L'.toFun x.1 = _
    rcases hx with hx | rfl
    · rw [← hx]
      module
    · module
  rw [turnBetween, h1, turnAt_self]

private theorem contMDiff_turnBetween (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : ℝ × (ℝ × Y) => P.turnBetween L L' h z.1 z.2 i j := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : ℝ × (ℝ × Y) => z.2.1 := contMDiff_fst.comp contMDiff_snd
  have h2 {L : TimeLine s s'} := L.contDiff.contMDiff.comp h1
  exact P.contMDiff_turnAt h2 (((contMDiff_const.sub contMDiff_fst).smul h2).add
    (contMDiff_fst.smul h2)) (contMDiff_snd.comp contMDiff_snd) i j

private theorem det_turnBetween_pos (l : ℝ) (x : ℝ × Y) : 0 < (P.turnBetween L L' h l x).det :=
  P.det_frameMatrix_pos _ _ _

private theorem contMDiff_rotation (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : ℝ × (ℝ × Y) => rotationPart (P.turnBetween L L' h z.1 z.2) i j := fun z =>
  contMDiffAt_rotationPart (fun i j => P.contMDiff_turnBetween L L' h i j z)
    (P.det_turnBetween_pos L L' h _ _) i j

private theorem contMDiff_stretch (i j : Fin 4) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞ fun z : ℝ × (ℝ × Y) => cylinderTurn
      ((rotationPart (P.turnBetween L L' h z.1 z.2))ᵀ * P.turnBetween L L' h z.1 z.2) i j :=
  fun z => contMDiffAt_cylinderTurn (fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContMDiff.sum (fun k _ => (P.contMDiff_rotation L L' h k i).mul
      (P.contMDiff_turnBetween L L' h k j)) z) i j

/-- The frames of a line between two others. -/
private theorem sum_smul_cylinderFrame_line (l : ℝ) (i : Fin 4) (x : ℝ × Y) :
    ∑ j, cylinderTurn (P.turnBetween L L' h l x) i j • cylinderFrame (P.frame (L.toFun x.1)) j x =
      cylinderFrame (P.frame ((L.between L' h l).toFun x.1)) i x := by
  refine (sum_smul_cylinderFrame _ _).trans ?_
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl (sum_frameMatrix_smul _ _ i _)) i
  show ∑ j, (0 : ℝ) • (P.frame (L.toFun x.1) j x.2 : EuclideanSpace ℝ (Fin 3)) = 0
  simp only [zero_smul, Finset.sum_const_zero]

variable [ConnectedSpace Y]

private theorem turn_lineFrame (k : (P.lineFrame L).Index) (x : ℝ × Y) :
    (P.lineFrame L).turn k x = 1 :=
  (congrArg cylinderTurn (sliceCover_turn _ _ _ k x.2)).trans cylinderTurn_one

/-- The metric of a line between two others. -/
private def stretchBetween (l : ℝ) : (P.lineFrame L).Stretch where
  toFun x := cylinderTurn ((rotationPart (P.turnBetween L L' h l x))ᵀ * P.turnBetween L L' h l x)
  det_pos x := (posDef_cylinderTurn (posDef_transpose_rotationPart_mul
    (P.det_turnBetween_pos L L' h l x))).det_pos
  contMDiffOn k i j := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
        fun x : ℝ × Y => (l, x) := contMDiff_const.prodMk contMDiff_id
    refine ((P.contMDiff_stretch L L' h i j).comp h1).contMDiffOn.congr fun x _ => ?_
    rw [turn_lineFrame, Matrix.transpose_one, one_mul, mul_one]
    rfl

variable {L L' h} in
private theorem stretchBetween_eq_one {l : ℝ} {x : ℝ × Y}
    (hx : L.toFun x.1 = L'.toFun x.1 ∨ l = 0) : (P.stretchBetween L L' h l).toFun x = 1 ∧
      cylinderTurn (rotationPart (P.turnBetween L L' h l x)) = 1 := by
  have h1 : (P.stretchBetween L L' h l).toFun x = cylinderTurn
    ((rotationPart (P.turnBetween L L' h l x))ᵀ * P.turnBetween L L' h l x) := rfl
  rw [h1, P.turnBetween_eq_one hx, rotationPart_eq_one .one, mul_one, Matrix.transpose_one,
    cylinderTurn_one]
  exact ⟨rfl, rfl⟩

private theorem isSmoothFamily_stretchBetween :
    MetricFrame.IsSmoothFamily (P.stretchBetween L L' h) := fun k i j =>
  (P.contMDiff_stretch L L' h i j).contMDiffOn.congr fun z _ => by
    rw [MetricFrame.Stretch.turned, turn_lineFrame, Matrix.transpose_one, one_mul, mul_one]
    rfl

private theorem frame_lineFrame (i : Fin 4) (x : ℝ × Y) :
    (P.lineFrame L).frame i x = cylinderFrame (P.frame (L.toFun x.1)) i x :=
  (P.comp L.contDiff).frame_stretchAt 0 i x

private theorem exists_isIso {D : Set Entries} {c : Entries → ℍ[ℝ]} (hD : IsOpen D)
    (hc : ContDiffOn ℝ ∞ c D) (hcD : ∀ B ∈ D, ‖c B‖ = 1 ∧ ∀ p, quaternionTurn (cylinderTurn
      (rotationPart (Matrix.of B))) p = c B * p * star (c B)) {l : ℝ}
    (hl : ∀ x, Matrix.of.symm (P.turnBetween L L' h l x) ∈ D) : ∃ A : SpinTurn (ℝ × Y),
      (∀ x, A.matrix x = cylinderTurn (rotationPart (P.turnBetween L L' h l x)) ∧
        (A.left x : ℍ[ℝ]) = c (Matrix.of.symm (P.turnBetween L L' h l x)) ∧ A.right x = A.left x) ∧
      (P.line (L.between L' h l)).IsIso (((P.line L).stretch (P.stretchBetween L L' h l)).regauge A)
        (.refl _) fun _ => ((1 : Circle) : ℂ) := by
  have h0 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      fun x : ℝ × Y => (l, x) := contMDiff_const.prodMk contMDiff_id
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x : ℝ × Y => c (Matrix.of.symm (P.turnBetween L L' h l x)) := fun x =>
    ContDiffAt.comp_contMDiffAt (f := fun x => Matrix.of.symm (P.turnBetween L L' h l x))
      (hc.contDiffAt (hD.mem_nhds (hl x))) (contMDiffAt_pi_space.2 fun i =>
        contMDiffAt_pi_space.2 fun j => (P.contMDiff_turnBetween L L' h i j).comp h0 x)
  have h2 (i j : Fin 4) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun x : ℝ × Y => cylinderTurn (rotationPart (P.turnBetween L L' h l x)) i j := fun x =>
    contMDiffAt_cylinderTurn (fun i j => (P.contMDiff_rotation L L' h i j).comp h0 x) i j
  have h3 (x : ℝ × Y) : c (Matrix.of.symm (P.turnBetween L L' h l x)) ∈ unitary ℍ[ℝ] :=
    Unitary.mem_iff.2 ⟨star_mul_self_eq_one (hcD _ (hl x)).1,
      SingularInstanton.mul_star_of_norm_eq_one (hcD _ (hl x)).1⟩
  borelize (ℝ × Y) ℍ[ℝ]
  refine ⟨⟨fun x => cylinderTurn (rotationPart (P.turnBetween L L' h l x)),
    fun x => cylinderTurn_mem (rotationPart_mem _), fun i j => (h2 i j).continuous.measurable,
    fun x => ⟨_, h3 x⟩, h1.continuous.measurable, fun x => ⟨_, h3 x⟩, h1.continuous.measurable,
    fun x v => ?_⟩, fun x => ⟨rfl, rfl, rfl⟩, ?_⟩
  · refine Eq.trans ?_ ((hcD _ (hl x)).2 (toQuaternion v))
    rw [quaternionTurn_cylinderTurn (rotationPart_mem _), cylinderTurn_mulVec]
    have h4 (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
        (R *ᵥ Fin.tail v) i = R i 0 * v 1 + R i 1 * v 2 + R i 2 * v 3 :=
      Fin.sum_univ_three fun j => R i j * Fin.tail v j
    exact Quaternion.ext _ _ rfl (h4 _ 0) (h4 _ 1) (h4 _ 2)
  let D₁ := (P.comp L.contDiff).datum 0
  let D₂ := (P.comp (L.between L' h l).contDiff).datum 0
  have h4 (x : ℝ × Y) : phase ((1 : Circle) : ℂ) (c (Matrix.of.symm (P.turnBetween L L' h l x)) *
      toSpinor D₁.isLocalFrameOn D₁.contMDiff_field D₁.field_ne_zero 1 x.2) =
        toSpinor D₂.isLocalFrameOn D₂.contMDiff_field D₂.field_ne_zero
          (fun y => c (Matrix.of.symm (P.turnBetween L L' h l (x.1, y)))) x.2 := by
    refine Eq.trans ?_ (congrFun (toSpinor_congr D₁.isLocalFrameOn D₂.isLocalFrameOn
      D₁.contMDiff_field D₁.field_ne_zero D₂.contMDiff_field D₂.field_ne_zero (funext fun y =>
        (direction_datum (P := P.comp (L.between L' h l).contDiff) 0 y).trans
          (direction_datum (P := P.comp L.contDiff) 0 y).symm) _) x.2).symm
    obtain ⟨r, -, hr⟩ :=
      exists_toSpinor_eq D₁.isLocalFrameOn D₁.contMDiff_field D₁.field_ne_zero x.2
    rw [Circle.coe_one, phase_one]
    exact (congrArg (_ * ·) ((hr 1).trans (one_mul _))).trans
      (hr fun y => c (Matrix.of.symm (P.turnBetween L L' h l (x.1, y)))).symm
  refine SpincBundle.isIso_of_forall (isIdentification_regauge fun i x => ?_)
    (fun x _ => (1 : Circle).norm_coe) fun x _ => ⟨fun x =>
      c (Matrix.of.symm (P.turnBetween L L' h l x)) *
        toSpinor D₁.isLocalFrameOn D₁.contMDiff_field D₁.field_ne_zero 1 x.2, ?_,
        .of_forall fun x => ?_, ?_⟩
  · have h5 : cylinderTurn (rotationPart (P.turnBetween L L' h l x)) *
        (P.stretchBetween L L' h l).toFun x = cylinderTurn (P.turnBetween L L' h l x) := by
      refine (cylinderTurn_mul _ _).trans (congrArg cylinderTurn ?_)
      rw [← mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (rotationPart_mem _)).1, one_mul]
    simp only [h5]
    refine Eq.trans ?_ ((P.sum_smul_cylinderFrame_line L L' h l i x).trans
      (P.frame_lineFrame _ i x).symm)
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (P.frame_lineFrame L j x)
  · refine (isSmoothAt_toSpinor D₁ (Φ := 1) contMDiff_const x).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
    show star (c (Matrix.of.symm (P.turnBetween L L' h l q))) * (c _ * _) = _
    rw [← mul_assoc, star_mul_self_eq_one (hcD _ (hl q)).1, one_mul]
    rfl
  · rw [norm_mul, (hcD _ (hl x)).1, norm_toSpinor, Pi.one_apply, norm_one, one_mul]
  · exact (isSmoothAt_toSpinor D₂ (Φ := fun τ y => c (Matrix.of.symm
      (P.turnBetween L L' h l (τ, y)))) h1 x).congr_of_eventuallyEq (.of_forall h4)

/-- **Lines with the same ends** have isomorphic spin-c structures, for near metrics. -/
theorem exists_transports (t : V) : ∃ ρ > 0, ∀ {s s'} (L L' : TimeLine s s')
    (h : L.bound = L'.bound), (∀ τ, ‖L.toFun τ - t‖ ≤ ρ) → (∀ τ, ‖L'.toFun τ - t‖ ≤ ρ) →
      ∃ (G : ℝ → (P.lineFrame L).Stretch) (R : ℝ → ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ),
        MetricFrame.IsSmoothFamily G ∧
        (∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
          fun z : ℝ × (ℝ × Y) => R z.1 z.2 i j) ∧ (∀ l x, ((G l).toFun x).PosDef) ∧
        (∀ l x, l = 0 ∨ L.bound < |x.1| → (G l).toFun x = 1 ∧ R l x = 1) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, ∃ F : (P.line (L.between L' h l)).Transport (P.line L),
          F.metric = G l ∧ F.rotation.matrix = R l ∧ F.rotation.IsSlight ∧ (∀ x, F.map x = x) ∧
          ∀ {q q'} (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
            (hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'),
            let W (M : TimeLine s s') := (P.comp M.contDiff).lineEnds (Q := P) rfl M.one_le_bound
              (fun τ hτ => congrArg P.frame (M.eq_left τ hτ))
              (fun τ hτ => congrArg P.frame (M.eq_right τ hτ)) hq hq'
            ∃ θ, F.IsFlat (W (L.between L' h l)) (W L) θ := by
  obtain ⟨D, c, hD, h1D, hc, hc1, hcD⟩ := exists_lift
  obtain ⟨O, hO, hOs⟩ := SpinTurn.exists_isSlight
  obtain ⟨ρ, hρ, h1⟩ := P.exists_forall_turnAt_mem t
    (Filter.inter_mem (hD.mem_nhds h1D) (preimage_mem_nhds hO))
  refine ⟨ρ, hρ, fun {s s'} L L' h hL hL' => ?_⟩
  have h3 {τ : ℝ} (hτ : L.bound < |τ|) : L.toFun τ = L'.toFun τ := by
    rcases lt_abs.1 hτ with h4 | h4
    · rw [L.eq_right τ h4, L'.eq_right τ (h ▸ h4)]
    · rw [L.eq_left τ (by linarith), L'.eq_left τ (by linarith)]
  refine ⟨P.stretchBetween L L' h,
    fun l x => cylinderTurn (rotationPart (P.turnBetween L L' h l x)),
    P.isSmoothFamily_stretchBetween L L' h, fun i j z => contMDiffAt_cylinderTurn
      (fun i j => P.contMDiff_rotation L L' h i j z) i j,
    fun l x => posDef_cylinderTurn (posDef_transpose_rotationPart_mul
      (P.det_turnBetween_pos L L' h l x)),
    fun l x hx => P.stretchBetween_eq_one (hx.symm.imp_left h3), fun l hl => ?_⟩
  have h4 (τ : ℝ) : ‖(L.between L' h l).toFun τ - t‖ ≤ ρ :=
    mem_closedBall_iff_norm.1 (convex_closedBall t ρ (mem_closedBall_iff_norm.2 (hL τ))
      (mem_closedBall_iff_norm.2 (hL' τ)) (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l))
  obtain ⟨A, hA, hAi⟩ := P.exists_isIso L L' h hD hc (fun B hB => (hcD B hB).2)
    fun x => (h1 _ _ (hL x.1) (h4 x.1) x.2).1
  let W (M : TimeLine s s') := (P.comp M.contDiff).lineEnds (Q := P) rfl M.one_le_bound
    (fun τ hτ => congrArg P.frame (M.eq_left τ hτ))
    (fun τ hτ => congrArg P.frame (M.eq_right τ hτ)) (P.isTame s) (P.isTame s')
  obtain ⟨F, hF, hFG, hF'⟩ := hAi.exists_isFlat (W' := W (L.between L' h l)) (W := W L)
    (fun x => posDef_cylinderTurn (posDef_transpose_rotationPart_mul
      (P.det_turnBetween_pos L L' h l x))) rfl rfl (fun k p hp => by rcases k with k | k <;> rfl)
    (fun x hx => by
      have h6 : L.bound < |x.1| := by
        obtain ⟨k, p, hp, rfl⟩ := (W L).isEndSystem.exists_map_eq hx
        rcases k with k | k
        · have h7 : 0 < -1 * p.1 := hp.2
          show _ < |p.1 + -1 * L.bound|
          exact lt_abs.2 (.inr (by linarith))
        · have h7 : 0 < 1 * p.1 := hp.2
          show _ < |p.1 + 1 * L.bound|
          exact lt_abs.2 (.inl (by linarith))
      have h7 := P.stretchBetween_eq_one (h := h) (l := l) (.inl (h3 h6))
      have h8 : A.left x = 1 := Subtype.ext ((hA x).2.1.trans (by
        rw [P.turnBetween_eq_one (.inl (h3 h6)), hc1]
        rfl))
      exact ⟨h7.1, (hA x).1.trans h7.2, h8, (hA x).2.2.trans h8⟩) (η := fun _ _ => 1)
        fun _ _ _ _ => rfl
  have hFR : F.rotation.matrix = fun x => cylinderTurn (rotationPart (P.turnBetween L L' h l x)) :=
    (rotation_eq (hFG ▸ hAi.toIsIdentification) hF).trans (funext fun x => (hA x).1)
  exact ⟨F, hFG, hFR, hOs fun x => hFR ▸ (h1 _ _ (hL x.1) (h4 x.1) x.2).2,
    fun x => by rw [hF]; rfl, fun hq hq' => ⟨fun _ _ => 1, {
      posDef := hF'.posDef
      map_eq := fun k p hp => by
        rcases k with k | k
        exacts [hF'.map_eq (.inl k) p hp, hF'.map_eq (.inr k) p hp]
      eq_one := hF'.eq_one
      contMDiff := fun k => contMDiff_const
      phase_eq := fun k τ y hτ => by
        rcases k with k | k
        exacts [hF'.phase_eq (.inl k) τ y hτ, hF'.phase_eq (.inr k) τ y hτ]
      form_eq := fun k τ y hτ => by
        rcases k with k | k
        exacts [hF'.form_eq (.inl k) τ y hτ, hF'.form_eq (.inr k) τ y hτ] }⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
