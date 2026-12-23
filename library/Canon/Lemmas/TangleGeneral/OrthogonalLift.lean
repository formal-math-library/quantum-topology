import Canon.Lemmas.Analysis.InnerProductSpace.FramePath
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal

/-!
# Orthogonal lifts of paths of projections

A continuous path of orthogonal projections is carried from its end by a continuous path of
linear isometries, which ends at the identity.  The images of an orthonormal basis adapted to the
last projection are obtained by transporting it back along the path and along the complementary
path, and orthonormalising: as the two sorts of vectors are orthogonal, orthonormalisation does
not mix them.

## Main definitions

* `TangleGeneral.orthLift γ b t`: the isometry carrying the last projection to the one at `t`.

## Main results

* `TangleGeneral.orthLift_comp`: it carries the last projection to the one at the time.
* `TangleGeneral.orthLift_one`, `TangleGeneral.orthLift_const`: it ends at the identity, and is
  the identity along constant paths.
* `TangleGeneral.continuous_orthLift`: it is continuous in the time and a parameter of the path.
* `TangleGeneral.orthLift_apply_unit`: it carries the end of a path of fixed unit vectors along.
-/

open ContinuousLinearMap InnerProductSpace ProjectionPath unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {γ : I → V →L[ℝ] V}

/-- The transport from the end of a path back to the time `t`. -/
def backTransport (γ : I → V →L[ℝ] V) (t : I) : V →L[ℝ] V :=
  partialTransport (fun s ↦ γ (σ s)) (σ t)

/-- A transport starts by applying the first projection. -/
theorem transport_apply_start (hP : IsIdempotentElem (γ 0)) (v : V) :
    transport γ (γ 0 v) = transport γ v := by
  have h : ∀ i, step γ i (γ 0 v) = step γ i v := by
    intro i
    induction i with
    | zero => exact DFunLike.congr_fun hP v
    | succ i ih => exact congrArg (γ _) ih
  exact h _

/-- The transport back lands in the plane at the time. -/
theorem apply_backTransport (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t)) (t : I)
    (v : V) : γ t (backTransport γ t v) = backTransport γ t v := by
  have h := apply_partialTransport (γ := fun s ↦ γ (σ s)) (hγ.comp continuous_symm)
    (fun _ ↦ hP _) (σ t) v
  simpa only [backTransport, symm_symm] using! h

/-- The transport back kills what the last projection kills. -/
theorem backTransport_eq_zero_of_apply (hP : ∀ t, IsIdempotentElem (γ t)) (t : I) {v : V}
    (h : γ 1 v = 0) : backTransport γ t v = 0 := by
  rw [backTransport, partialTransport,
    ← transport_apply_start (γ := fun s ↦ γ (σ (σ t * s))) (hP _) v]
  simp [h]

/-- The transport back is injective on the last plane. -/
theorem backTransport_eq_zero (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t)) (t : I)
    {v : V} (hv : γ 1 v = v) (h : backTransport γ t v = 0) : v = 0 :=
  partialTransport_eq_zero (γ := fun s ↦ γ (σ s)) (hγ.comp continuous_symm) (fun _ ↦ hP _) (σ t)
    (by simpa using hv) h

/-- At the end the transport back is the last projection. -/
theorem backTransport_one (hP : ∀ t, IsIdempotentElem (γ t)) : backTransport γ 1 = γ 1 := by
  rw [backTransport, symm_one, partialTransport_zero fun _ ↦ hP _, symm_zero]

/-- Along a constant path the transport back is the projection. -/
theorem backTransport_const {P : V →L[ℝ] V} (hP : IsIdempotentElem P) (t : I) :
    backTransport (fun _ ↦ P) t = P :=
  transport_const hP

/-- The transport back is continuous in the time and a parameter of the path. -/
theorem continuous_backTransport {X : Type*} [TopologicalSpace X] {Γ : X → I → V →L[ℝ] V}
    (hΓ : Continuous ↿Γ) (hP : ∀ x t, IsIdempotentElem (Γ x t)) :
    Continuous fun p : X × I ↦ backTransport (Γ p.1) p.2 :=
  (continuous_partialTransport (Γ := fun x s ↦ Γ x (σ s))
    (hΓ.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd)))
    fun _ _ ↦ hP _ _).comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd))

variable {d : ℕ}

/-- The basis transported back along a path and along its complementary path. -/
def backFrame (γ : I → V →L[ℝ] V) (b : OrthonormalBasis (Fin d) ℝ V) (t : I) (i : Fin d) : V :=
  backTransport γ t (b i) + backTransport (fun s ↦ 1 - γ s) t (b i)

/-- The isometry carrying the last projection of a path to the one at `t`: it sends the basis to
the orthonormalised transported basis. -/
def orthLift (γ : I → V →L[ℝ] V) (b : OrthonormalBasis (Fin d) ℝ V) (t : I) : V →L[ℝ] V :=
  ∑ i, (innerSL ℝ (b i)).smulRight (gramSchmidtNormed ℝ (backFrame γ b t) i)

variable (b : OrthonormalBasis (Fin d) ℝ V)

/-- The lift on the basis. -/
theorem orthLift_apply_basis (t : I) (i : Fin d) :
    orthLift γ b t (b i) = gramSchmidtNormed ℝ (backFrame γ b t) i := by
  simp [orthLift, b.inner_eq_ite]

section

variable [CompleteSpace V] (hγ : Continuous γ) (hP : ∀ t, IsStarProjection (γ t))
  (hb : ∀ i, γ 1 (b i) = b i ∨ γ 1 (b i) = 0)

include hγ hP in
/-- A transported basis vector stays on its side of the projection. -/
theorem apply_backFrame (t : I) (i : Fin d) :
    (γ 1 (b i) = b i → γ t (backFrame γ b t i) = backFrame γ b t i) ∧
      (γ 1 (b i) = 0 → γ t (backFrame γ b t i) = 0) := by
  have hQ : ∀ s, IsIdempotentElem (1 - γ s) := fun s ↦ (hP s).1.one_sub
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [backFrame, backTransport_eq_zero_of_apply (γ := fun s ↦ 1 - γ s) hQ t (by simp [h]),
      add_zero, apply_backTransport hγ (fun s ↦ (hP s).1)]
  · rw [backFrame, backTransport_eq_zero_of_apply (fun s ↦ (hP s).1) t h, zero_add]
    have := apply_backTransport (γ := fun s ↦ 1 - γ s) (continuous_const.sub hγ) hQ t (b i)
    simpa [sub_eq_self] using this

include hγ hP in
/-- The transported basis is linearly independent. -/
theorem linearIndependent_backFrame (t : I) : LinearIndependent ℝ (backFrame γ b t) := by
  let F : V →L[ℝ] V := backTransport γ t + backTransport (fun s ↦ 1 - γ s) t
  have hQ : ∀ s, IsIdempotentElem (1 - γ s) := fun s ↦ (hP s).1.one_sub
  have hker : ∀ v, F v = 0 → v = 0 := by
    intro v hv
    have h1 := congrArg (γ t) hv
    rw [add_apply, map_add, apply_backTransport hγ (fun s ↦ (hP s).1), map_zero] at h1
    have h2 : γ t (backTransport (fun s ↦ 1 - γ s) t v) = 0 := by
      have := apply_backTransport (γ := fun s ↦ 1 - γ s) (continuous_const.sub hγ) hQ t v
      simpa [sub_eq_self] using this
    rw [h2, add_zero] at h1
    have h3 : backTransport (fun s ↦ 1 - γ s) t v = 0 := by
      simpa [F, h1] using hv
    have e : γ 1 (γ 1 v) = γ 1 v := DFunLike.congr_fun (hP 1).1 v
    have k1 : γ 1 v = 0 := by
      refine backTransport_eq_zero hγ (fun s ↦ (hP s).1) t e ?_
      rw [← sub_sub_cancel v (γ 1 v), map_sub, h1,
        backTransport_eq_zero_of_apply (fun s ↦ (hP s).1) t (by simp [e]), sub_zero]
    exact backTransport_eq_zero (γ := fun s ↦ 1 - γ s) (continuous_const.sub hγ) hQ t
      (by simp [k1]) h3
  have hF : backFrame γ b t = F.toLinearMap ∘ b.toBasis := funext fun i ↦ by
    simp [backFrame, F]
  rw [hF]
  exact b.toBasis.linearIndependent.map' F.toLinearMap (LinearMap.ker_eq_bot'.2 hker)

include hγ hP hb in
/-- Orthogonalisation keeps each vector on its side of the projection. -/
theorem apply_gramSchmidt_backFrame (t : I) (i : Fin d) :
    (γ 1 (b i) = b i → γ t (gramSchmidt ℝ (backFrame γ b t) i) =
      gramSchmidt ℝ (backFrame γ b t) i) ∧
    (γ 1 (b i) = 0 → γ t (gramSchmidt ℝ (backFrame γ b t) i) = 0) := by
  set f := backFrame γ b t
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs := (hP t).2.isSymmetric
    have key : gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
        (⟪gramSchmidt ℝ f j, f i⟫ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
      eq_sub_of_add_eq (by simpa using (gramSchmidt_def'' ℝ f i).symm)
    have hi : γ 1 (b i) = b i → γ t (f i) = f i := (apply_backFrame b hγ hP t i).1
    have hi' : γ 1 (b i) = 0 → γ t (f i) = 0 := (apply_backFrame b hγ hP t i).2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [key, map_sub, map_sum, hi h]
      refine congrArg (f i - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rcases hb j with hj' | hj'
      · rw [map_smul, (ih j (Finset.mem_Iio.1 hj)).1 hj']
      · have : ⟪gramSchmidt ℝ f j, f i⟫ = 0 := by
          rw [← hi h, ← hs.apply_clm, (ih j (Finset.mem_Iio.1 hj)).2 hj', inner_zero_left]
        simp [this]
    · rw [key, map_sub, map_sum, hi' h, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases hb j with hj' | hj'
      · have : ⟪gramSchmidt ℝ f j, f i⟫ = 0 := by
          rw [← (ih j (Finset.mem_Iio.1 hj)).1 hj', hs.apply_clm, hi' h, inner_zero_right]
        simp [this]
      · rw [map_smul, (ih j (Finset.mem_Iio.1 hj)).2 hj', smul_zero]

include hγ hP hb in
/-- **The lift carries the last projection to the one at the time.** -/
theorem orthLift_comp (t : I) : (orthLift γ b t).comp (γ 1) = (γ t).comp (orthLift γ b t) := by
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  obtain ⟨h1, h0⟩ := apply_gramSchmidt_backFrame b hγ hP hb t i
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, comp_apply,
    orthLift_apply_basis, gramSchmidtNormed_eq_inv_norm_smul, map_smul]
  rcases hb i with h | h
  · rw [h, orthLift_apply_basis, gramSchmidtNormed_eq_inv_norm_smul, h1 h]
  · rw [h, map_zero, h0 h, smul_zero]

include hγ hP in
/-- **The lift is an isometry.** -/
theorem inner_orthLift (t : I) (u v : V) : ⟪orthLift γ b t u, orthLift γ b t v⟫ = ⟪u, v⟫ := by
  have ho := gramSchmidtNormed_orthonormal (linearIndependent_backFrame b hγ hP t)
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, orthLift_apply_basis]
  rw [ho.inner_sum, b.orthonormal.inner_sum]

include hP in
/-- **The lift ends at the identity.** -/
theorem orthLift_one : orthLift γ b 1 = 1 := by
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  have hf : backFrame γ b 1 = b := funext fun j ↦ by
    rw [backFrame, backTransport_one (fun s ↦ (hP s).1),
      backTransport_one (γ := fun s ↦ 1 - γ s) fun s ↦ (hP s).1.one_sub]
    simp
  simp [orthLift_apply_basis, hf, gramSchmidtNormed_eq_inv_norm_smul,
    gramSchmidt_of_orthogonal ℝ b.orthonormal.2]

end

/-- Along a constant path the lift is the identity. -/
theorem orthLift_const {P : V →L[ℝ] V} (hP : IsIdempotentElem P) (t : I) :
    orthLift (fun _ ↦ P) b t = 1 := by
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  have hf : backFrame (fun _ ↦ P) b t = b := funext fun j ↦ by
    simp [backFrame, backTransport_const hP, backTransport_const hP.one_sub]
  simp [orthLift_apply_basis, hf, gramSchmidtNormed_eq_inv_norm_smul,
    gramSchmidt_of_orthogonal ℝ b.orthonormal.2]

/-- The lift is continuous in the time and a parameter of the path. -/
theorem continuous_orthLift [CompleteSpace V] {X : Type*} [TopologicalSpace X]
    {Γ : X → I → V →L[ℝ] V} (hΓ : Continuous ↿Γ) (hP : ∀ x t, IsStarProjection (Γ x t)) :
    Continuous fun p : X × I ↦ orthLift (Γ p.1) b p.2 := by
  have hc : ∀ x, Continuous (Γ x) := fun x ↦ hΓ.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous fun p : X × I ↦ backFrame (Γ p.1) b p.2 := continuous_pi fun i ↦
    ((continuous_backTransport hΓ fun x s ↦ (hP x s).1).clm_apply continuous_const).add
      ((continuous_backTransport (Γ := fun x s ↦ 1 - Γ x s) (continuous_const.sub hΓ)
        fun x s ↦ (hP x s).1.one_sub).clm_apply continuous_const)
  refine continuous_finsetSum _ fun i _ ↦
    ((ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b i))).continuous).comp ?_
  exact (continuousOn_gramSchmidtNormed_linearIndependent i).comp_continuous hf
    fun p ↦ linearIndependent_backFrame b (hc p.1) (hP p.1) p.2

/-- The lift carries the end of a path of unit vectors along, when the projections are those onto
the lines of the vectors. -/
theorem orthLift_apply_unit [CompleteSpace V] (hγ : Continuous γ)
    (hP : ∀ t, IsStarProjection (γ t)) (hb : ∀ i, γ 1 (b i) = b i ∨ γ 1 (b i) = 0) {w : I → V}
    (hw : Continuous w) (hn : ∀ t, ‖w t‖ = 1) (hl : ∀ t v, γ t v = ⟪w t, v⟫ • w t) (t : I) :
    orthLift γ b t (w 1) = w t := by
  set c := fun s : I ↦ ⟪w s, orthLift γ b s (w 1)⟫ with hcdef
  have hfix : γ 1 (w 1) = w 1 := by simp [hl, hn]
  have hR : ∀ s, orthLift γ b s (w 1) = c s • w s := fun s ↦ by
    have h := DFunLike.congr_fun (orthLift_comp b hγ hP hb s) (w 1)
    rw [comp_apply, comp_apply, hfix, hl] at h
    exact h
  have hlift : Continuous fun p : Unit × I ↦ orthLift γ b p.2 :=
    continuous_orthLift b (Γ := fun _ : Unit ↦ γ) (hγ.comp continuous_snd) fun _ ↦ hP
  have hι : Continuous fun s : I ↦ ((), s) := continuous_const.prodMk continuous_id
  have hlift' : Continuous fun s : I ↦ orthLift γ b s :=
    Continuous.comp (g := fun p : Unit × I ↦ orthLift γ b p.2) (f := fun s : I ↦ ((), s)) hlift hι
  have hc : Continuous c := hw.inner (hlift'.clm_apply continuous_const)
  have hsq : Set.MapsTo c Set.univ ({1, -1} : Set ℝ) := fun s _ ↦ by
    have h := inner_orthLift b hγ hP s (w 1) (w 1)
    rw [hR s, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, hn] at h
    exact mul_self_eq_one_iff.1 (by linarith)
  have h1 : c 1 = 1 := by simp [hcdef, orthLift_one b hP, hn]
  rw [hR, show c t = c 1 from isPreconnected_univ.constant_of_mapsTo
    (Set.toFinite _).isDiscrete hc.continuousOn hsq trivial trivial, h1, one_smul]

end TangleGeneral
