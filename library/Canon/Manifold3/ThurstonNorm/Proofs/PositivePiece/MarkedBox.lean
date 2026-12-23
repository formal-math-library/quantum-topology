/-
The crossing box with its middle fixed and the boundary over the boundary.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingBox
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Lemmas.CircleFibration.TransversePair

/-!
# The marked box of a transverse pair

The box about the crossing of a transverse pair can be read so that its middle is the crossing
itself. A point of the box lies on the boundary exactly when its middle does, since the shifts of
the box along the square are homeomorphisms.

## Main results

* `Homeomorph.mem_manifoldBoundary_iff_fst`
* `Circle.IsTransversePair.exists_marked_box`
-/

noncomputable section

open scoped Topology Manifold ContDiff Real
open Set Metric Filter

namespace Homeomorph

variable {n : ℕ} {M K : Type*} [TopologicalSpace M] [TopologicalSpace K] {r : ℝ}

/-- In a product of a space and an open square the boundary is a union of whole squares. -/
theorem mem_manifoldBoundary_iff_fst (e : M ≃ₜ K × ball (0 : ℝ × ℝ) r) (x y : M)
    (h : (e x).1 = (e y).1) :
    x ∈ Canon.manifoldBoundary n M ↔ y ∈ Canon.manifoldBoundary n M := by
  have hr : 0 < r := Metric.pos_of_mem_ball (e x).2.2
  let E : ℝ × ℝ ≃ₜ ball (0 : ℝ × ℝ) r :=
    ((OpenPartialHomeomorph.univBall (0 : ℝ × ℝ) r).toHomeomorphSourceTarget
      |> fun h => (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr
        (OpenPartialHomeomorph.univBall_source _ _).symm).trans (h.trans (Homeomorph.setCongr
        (OpenPartialHomeomorph.univBall_target _ hr)))))
  let T : M ≃ₜ M := e.trans (((Homeomorph.refl K).prodCongr
    ((E.symm.trans (Homeomorph.addRight (E.symm (e y).2 - E.symm (e x).2))).trans E)).trans e.symm)
  have hT : T x = y := e.injective (by
    simp [T, Prod.ext_iff, h])
  rw [← hT]
  exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff T.toOpenPartialHomeomorph
    (mem_univ x)

end Homeomorph

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- **The marked box**: a small tube about the crossing is the crossing times a square, the
coordinates being the turns, with the crossing as middle and the boundary over the boundary. -/
theorem IsTransversePair.exists_marked_box (h : IsTransversePair f g)
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < angularSpeed (𝓡∂ 3) f x (v x)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      IsOpen {x | ‖(Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))‖ < r} ∧
      ∃ e : {x | ‖(Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))‖ < r} ≃ₜ
          {x | f x = 1 ∧ g x = 1} × ball (0 : ℝ × ℝ) r,
        (∀ x, ((e x).2 : ℝ × ℝ) =
          (Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))) ∧
        (∀ x : {x | ‖(Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))‖ < r},
          (x : N) ∈ {x | f x = 1 ∧ g x = 1} → ((e x).1 : N) = x) ∧
        ∀ x : {x | ‖(Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))‖ < r},
          (x : N) ∈ Canon.manifoldBoundary 3 N ↔
          ((e x).1 : N) ∈ Canon.manifoldBoundary 3 N := by
  obtain ⟨r, hr, hr4, e₀, he₀⟩ := exists_crossing_box h.contMDiff_right h.contMDiff_left hv htan hfv
    fun x hg hf => by
      obtain ⟨X, hX0, hX, hX'⟩ := h.exists_pos_right x hg
      exact ⟨X, hX0, hX' hf, hX.ne'⟩
  have hswap : {x : N | g x = 1 ∧ f x = 1} = {x | f x = 1 ∧ g x = 1} := by
    ext x
    exact and_comm
  let C := {x : N | f x = 1 ∧ g x = 1}
  let U := {x : N | ‖(Complex.arg (g x) / (2 * π), -Complex.arg (f x) / (2 * π))‖ < r}
  let e₁ : U ≃ₜ C × ball (0 : ℝ × ℝ) r :=
    e₀.trans ((Homeomorph.setCongr hswap).prodCongr (Homeomorph.refl _))
  have hUo : IsOpen U := by
    have hπ := Real.pi_pos
    have heq : U = (fun x => f x) ⁻¹' {z : Circle | |Complex.arg z| < 2 * π * r} ∩
        (fun x => g x) ⁻¹' {z : Circle | |Complex.arg z| < 2 * π * r} := by
      ext x
      simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage, Prod.norm_def, max_lt_iff,
        Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.two_pi_pos,
        div_lt_iff₀ Real.two_pi_pos, mul_comm r]
      exact and_comm
    rw [heq]
    exact ((isOpen_setOf_abs_arg_lt (by nlinarith)).preimage f.continuous).inter
      ((isOpen_setOf_abs_arg_lt (by nlinarith)).preimage g.continuous)
  have hmid : ∀ x : U, ((e₁ x).2 : ℝ × ℝ) = 0 ↔ (x : N) ∈ C := fun x => by
    rw [show ((e₁ x).2 : ℝ × ℝ) = ((e₀ x).2 : ℝ × ℝ) from rfl]
    rw [he₀, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, neg_eq_zero,
      Real.two_pi_pos.ne', or_false]
    have harg : ∀ z : Circle, Complex.arg z = 0 ↔ z = 1 := fun z =>
      ⟨fun h0 => by rw [← exp_arg z, h0, exp_zero], fun h0 => by simp [h0]⟩
    rw [and_comm, harg, harg]
    rfl
  have hCU : C ⊆ U := fun x hx => by
    show ‖_‖ < r
    simp [hx.1, hx.2, hr]
  -- the permutation of the middle
  let σ : C ≃ₜ C :=
    { toFun := fun c => (e₁ ⟨c, hCU c.2⟩).1
      invFun := fun c => ⟨(e₁.symm (c, ⟨0, mem_ball_self hr⟩)).1,
        (hmid _).1 (by rw [e₁.apply_symm_apply])⟩
      left_inv := fun c => Subtype.ext (by
        show ((e₁.symm ((e₁ ⟨c, hCU c.2⟩).1, ⟨0, mem_ball_self hr⟩)) : N) = c
        rw [show (⟨0, mem_ball_self hr⟩ : ball (0 : ℝ × ℝ) r) = (e₁ ⟨c, hCU c.2⟩).2 from
          Subtype.ext ((hmid _).2 c.2).symm, Prod.mk.eta, e₁.symm_apply_apply])
      right_inv := fun c => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e := e₁.trans (σ.symm.prodCongr (Homeomorph.refl _))
  have hfix : ∀ x : U, (x : N) ∈ C → ((e x).1 : N) = x := fun x hx =>
    congrArg Subtype.val (σ.symm_apply_apply ⟨x, hx⟩)
  refine ⟨r, hr, hr4, hUo, e, he₀, hfix, fun x => ?_⟩
  have hemb := hUo.isOpenEmbedding_subtypeVal
  have : Nonempty U := ⟨x⟩
  have key : ∀ y : U, (y : N) ∈ Canon.manifoldBoundary 3 N ↔ y ∈ Canon.manifoldBoundary 3 U :=
    fun y => (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
      hemb.toOpenPartialHomeomorph (by simp)).symm
  exact ((key x).trans (e.mem_manifoldBoundary_iff_fst x ⟨(e x).1, hCU (e x).1.2⟩
    (Subtype.ext (hfix ⟨(e x).1, hCU (e x).1.2⟩ (e x).1.2).symm))).trans
    (key ⟨(e x).1, hCU (e x).1.2⟩).symm

end Circle
