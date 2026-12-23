/-
The determinant of a framed oriented plane in its bases.
-/
import Canon.Lemmas.Manifold.P1Lift.FramedPlane
import Canon.Lemmas.FurtherTheorems.TangentialFibration.PlaneFamilies

/-!
# Framed oriented planes in their bases

A point of the space `FramedPlane`, an oriented plane `W` of `ℝ^∞` with a real-linear map
`W → ℂ³`, is given by any positive basis of `W` and the images of its vectors.  In any basis of `W`
the images have a real determinant different from zero, which is positive exactly for the positive
bases, and it is enough to know this for one basis.

## Main results

* `Manifold.P1Fibre.exists_det_of_basis`: the determinants of the images of two bases.
* `Manifold.P1Fibre.FramedPlane.exists_det`: the determinant of the images of a basis.
* `Manifold.P1Fibre.eq_framed`: a framed plane is given by a positive basis.
* `Manifold.P1Fibre.continuous_of_basis`: continuity of a family of framed planes.
* `Manifold.P1Fibre.continuous_eval`: the map depends continuously on the framed plane.
-/

open Module TopCat CobordismProgram.Theta

noncomputable section

namespace Manifold.P1Fibre

variable {A B : Matrix (Fin 3) (Fin 3) ℂ}

/-- The vectors of a basis of a subspace are independent. -/
theorem linearIndependent_coe {V ι : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}
    (b : Basis ι ℝ W) : LinearIndependent ℝ fun i => (b i : V) :=
  b.linearIndependent.map' W.subtype W.ker_subtype

section Bases

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {L : W →ₗ[ℝ] (Fin 3 → ℂ)}
  {b c : Basis (Fin 3) ℝ W}

/-- A change of the basis multiplies the determinant of its images by the determinant of the
change. -/
theorem det_eq_det_mul (hA : ∀ i j, A i j = L (b j) i) (hB : ∀ i j, B i j = L (c j) i) :
    B.det = A.det * (b.det c : ℝ) := by
  have h : B = A * (b.toMatrix c).map Complex.ofRealHom := by
    ext i j
    rw [hB, ← b.sum_toMatrix_smul_self c j, map_sum, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.smul_apply, hA, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.real_smul, mul_comm]
  rw [h, Matrix.det_mul, Basis.det_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Complex.ofRealHom_eq_coe]

/-- When the determinant of the images of one basis is real, different from zero and has the sign
of the basis, this holds for every basis. -/
theorem exists_det_of_basis {o : _root_.Orientation ℝ W (Fin 3)} {r : ℝ} (h0 : r ≠ 0)
    (hr : 0 < r ↔ b.orientation = o) (hA : ∀ i j, A i j = L (b j) i) (h : A.det = (r : ℂ))
    (hB : ∀ i j, B i j = L (c j) i) :
    ∃ s : ℝ, s ≠ 0 ∧ (0 < s ↔ c.orientation = o) ∧ B.det = (s : ℂ) := by
  have hu : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  refine ⟨r * b.det c, mul_ne_zero h0 hu, ?_, by
    rw [det_eq_det_mul hA hB, h, Complex.ofReal_mul]⟩
  rcases h0.lt_or_gt with hn | hp
  · have h1 : o = -b.orientation :=
      (b.orientation_ne_iff_eq_neg o).1 fun h2 => hn.not_gt (hr.2 h2.symm)
    rw [mul_pos_iff, h1, ← b.orientation_ne_iff_eq_neg, ne_comm, Ne,
      Basis.orientation_eq_iff_det_pos, not_lt, hu.le_iff_lt]
    simp [hn, hn.not_gt]
  · rw [mul_pos_iff_of_pos_left hp, ← Basis.orientation_eq_iff_det_pos, ← hr.1 hp, eq_comm]

end Bases

/-- The images of a basis of a framed plane have a real determinant different from zero, which is
positive exactly when the basis is positive. -/
theorem FramedPlane.exists_det (X : FramedPlane) {b : Basis (Fin 3) ℝ (subspace X.plane)}
    (hB : ∀ i j, B i j = X.map (b j) i) : ∃ r : ℝ, r ≠ 0 ∧
      (0 < r ↔ b.orientation (M := subspace X.plane) = orientation X.plane) ∧
      B.det = (r : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : Basis (Fin 3) ℝ (subspace X.plane),
    c.orientation (M := subspace X.plane) = orientation X.plane := X.plane.2.2
  obtain ⟨r, hr, h⟩ := X.det_mem c hc
  exact exists_det_of_basis (W := subspace X.plane) hr.ne' (iff_of_true hr hc)
    (fun _ _ => rfl) h hB

/-- A framed plane is given by a positive basis and the images of its vectors. -/
theorem eq_framed (X : FramedPlane) {b : Basis (Fin 3) ℝ (subspace X.plane)}
    (hb : b.orientation (M := subspace X.plane) = orientation X.plane) {w : Fin 3 → (ℕ →₀ ℝ)}
    (hw : LinearIndependent ℝ w) (h : ∀ j, w j = b j) {A : positiveMatrices}
    (hA : ∀ i j, A.1 i j = X.map (b j) i) : X = framed w hw A := by
  have hp : X.plane = orientedSpan w hw := by
    have h1 : X.plane = planeOf b := congrArg (Sigma.mk _) (Subtype.ext hb.symm)
    rw [h1]
    refine planeOf_eq_iff.2 ⟨1, by simp, fun j => ?_⟩
    refine (congrArg Subtype.val (Basis.span_apply hw j)).trans ?_
    simp [Matrix.one_apply, h]
  refine FramedPlane.eq_iff.2 ⟨hp, fun v hv hv' => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : Fin 3 → ℝ, v = ∑ j, c j • w j := by
    refine ⟨fun j => (spanBasis hw).repr ⟨v, hv'⟩ j, ?_⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_spanBasis] using
      (congrArg Subtype.val ((spanBasis hw).sum_repr ⟨v, hv'⟩)).symm
  have h2 : (⟨∑ j, c j • w j, hv⟩ : subspace X.plane) = ∑ j, c j • b j :=
    Subtype.ext (by simp [h])
  have h3 : (⟨∑ j, c j • w j, hv'⟩ : subspace (orientedSpan w hw)) = ∑ j, c j • spanBasis hw j :=
    Subtype.ext (by simp [coe_spanBasis])
  change X.map ⟨_, hv⟩ = frameMap hw A.1 ⟨_, hv'⟩
  rw [h2, h3, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, frameMap_spanBasis]
  exact congrArg _ (funext fun i => (hA i j).symm)

/-- **Continuity of families of framed planes**, tested on bases of the planes in one `ℝ^q`, which
need be neither orthonormal nor positive. -/
theorem continuous_of_basis {T : Type*} [TopologicalSpace T] {X : T → FramedPlane} {q : ℕ}
    (b : ∀ t, Basis (Fin 3) ℝ (subspace (X t).plane))
    (hq : ∀ t j m, q ≤ m → (b t j : ℕ →₀ ℝ) m = 0)
    (hb : ∀ j m, Continuous fun t => (b t j : ℕ →₀ ℝ) m)
    (hX : ∀ j, Continuous fun t => (X t).map (b t j)) : Continuous X := by
  obtain ⟨P, hP⟩ : ∃ P : T → Matrix (Fin 3) (Fin 3) ℂ, ∀ t i j, P t i j = (X t).map (b t j) i :=
    ⟨fun t => .of fun i j => (X t).map (b t j) i, fun _ _ _ => rfl⟩
  have hPc (i j : Fin 3) : Continuous fun t => P t i j := by
    simp only [hP]
    exact (continuous_apply i).comp (hX j)
  choose r h0 _ hr using fun t => (X t).exists_det (hP t)
  have hrc : Continuous r := by
    have h1 : Continuous fun t => (P t).det.re :=
      Complex.continuous_re.comp (continuous_matrix hPc).matrix_det
    simpa only [hr, Complex.ofReal_re] using h1
  let s (t : T) : Fin 3 → ℝˣ := ![Units.mk0 (r t) (h0 t), 1, 1]
  have hs (j : Fin 3) : Continuous fun t => (s t j : ℝ) := by
    fin_cases j
    · exact hrc
    · exact continuous_const
    · exact continuous_const
  obtain ⟨c, hc⟩ : ∃ c : ∀ t, Basis (Fin 3) ℝ (subspace (X t).plane),
      ∀ t j, c t j = (s t j : ℝ) • b t j :=
    ⟨fun t => (b t).unitsSMul (s t), fun t j => (b t).unitsSMul_apply j⟩
  let v (t : T) (j : Fin 3) : EuclideanSpace ℝ (Fin q) :=
    WithLp.toLp 2 fun m : Fin q => (s t j : ℝ) * (b t j : ℕ →₀ ℝ) m
  have hv : Continuous v := continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun m => (hs j).mul (hb j m))
  have hvb (t : T) (j : Fin 3) : finiteCoordinates q (v t j) = c t j := by
    ext m
    rw [finiteCoordinates_apply, hc]
    split
    · rfl
    · next h => exact (mul_eq_zero_of_right _ (hq t j m (not_lt.1 h))).symm
  have hvi (t : T) : LinearIndependent ℝ (v t) := by
    refine LinearIndependent.of_comp (finiteCoordinates q) ?_
    rw [show finiteCoordinates q ∘ v t = _ from funext (hvb t)]
    exact linearIndependent_coe (c t)
  let A (t : T) : Matrix (Fin 3) (Fin 3) ℂ :=
    .of fun i j => ((s t j : ℝ) : ℂ) * P t i j
  have hA (t : T) : (A t).det = ((r t * r t : ℝ) : ℂ) := by
    refine (Matrix.det_mul_row _ _).trans ?_
    rw [Complex.ofReal_mul, hr]
    simp [Fin.prod_univ_three, s]
  have hAX (t : T) (i j : Fin 3) : A t i j = (X t).map (c t j) i := by
    rw [hc, map_smul, Pi.smul_apply, Complex.real_smul, ← hP]
    rfl
  have hAp (t : T) : A t ∈ positiveMatrices := ⟨_, mul_self_pos.2 (h0 t), hA t⟩
  have hXt (t : T) : X t = framed (fun i => finiteCoordinates q (v t i))
      (independent_finiteCoordinates (hvi t)) ⟨A t, hAp t⟩ := by
    obtain ⟨r', -, h1, h2⟩ := (X t).exists_det (hAX t)
    refine eq_framed (X t) (h1.1 ?_) _ (hvb t) (hAX t)
    rw [← Complex.ofReal_injective ((hA t).symm.trans h2)]
    exact mul_self_pos.2 (h0 t)
  rw [funext hXt]
  exact continuous_framed hv hvi (Continuous.subtype_mk (continuous_matrix fun i j =>
    (Complex.continuous_ofReal.comp (hs j)).mul (hPc i j)) hAp)

/-- The image of the projection of a standard vector to a framed plane depends continuously on the
framed plane. -/
theorem continuous_map_projColumn (m : ℕ) : Continuous fun X : FramedPlane =>
    X.map ⟨projColumn X.plane.1 m, (projColumn_spec X.plane.1 m).1⟩ := by
  refine continuous_iff.2 fun q => ?_
  have h (p : Frames q × positiveMatrices) : (ofFrame q p).map
        ⟨projColumn (ofFrame q p).plane.1 m, (projColumn_spec (ofFrame q p).plane.1 m).1⟩ =
      ∑ j, finiteCoordinates q (p.1.1 j) m • p.2.1.col j := by
    have hw := independent_finiteCoordinates p.1.2.linearIndependent
    have h1 : (⟨projColumn (ofFrame q p).plane.1 m, (projColumn_spec (ofFrame q p).plane.1 m).1⟩ :
        subspace (ofFrame q p).plane) =
        ∑ j, finiteCoordinates q (p.1.1 j) m • spanBasis hw j := by
      refine Subtype.ext ((projColumn_plane p.1 m).trans ?_)
      simp [frameColumn, coe_spanBasis]
    rw [h1]
    change frameMap hw p.2.1 _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, frameMap_spanBasis]
  simp only [h]
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun p : Frames q × positiveMatrices => finiteCoordinates q (p.1.1 j) m := by
    simp only [finiteCoordinates_apply]
    split
    · exact (PiLp.continuous_apply 2 _ _).comp
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const
  have h2 : Continuous fun p : Frames q × positiveMatrices => p.2.1.col j :=
    continuous_pi fun i => (continuous_subtype_val.comp continuous_snd).matrix_elem i j
  exact h1.smul h2

/-- **Evaluation is continuous**: the image of a vector of the plane, given by its coordinates,
depends continuously on the framed plane and the vector. -/
theorem continuous_eval {T : Type*} [TopologicalSpace T] {X : T → FramedPlane} (hX : Continuous X)
    {v : T → ℕ →₀ ℝ} (hv : ∀ m, Continuous fun t => v t m)
    (h : ∀ t, v t ∈ subspace (X t).plane) : Continuous fun t => (X t).map ⟨v t, h t⟩ := by
  have hF : Continuous fun t => (orientedGrassmannianCover 3).hom (X t).plane :=
    (orientedGrassmannianCover 3).hom.continuous.comp (continuous_plane.comp hX)
  exact FurtherTheorems.TangentialFibration.continuous_map_of_span (ι := ℕ)
    (fun m n => (continuous_projColumn m n).comp hF) (fun _ => span_projColumn _)
    (fun m _ => (projColumn_spec _ m).1) (fun t => (X t).map)
    (fun m => (continuous_map_projColumn m).comp hX) hv h

end Manifold.P1Fibre
