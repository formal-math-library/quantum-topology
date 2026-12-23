/-
Lifts to the plane of maps of the boundary of the solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-!
# Lifts of maps of the boundary of the solid torus

The boundary of the solid torus is covered by the plane through the two exponentials.  A map of
the solid torus into itself that carries the boundary into itself lifts there to a map of the
plane that moves periods to periods by a triangular integral matrix, as meridians go to
meridians.

## Main results

* `Manifold3.exists_boundaryLift`: the lift with its matrix.
* `Manifold3.boundaryLift_zmul`: its effect on integral periods.
* `Manifold3.fibredSolidTorus_boundaryCoord_iff`: the model fibres in the plane.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Real

noncomputable section

namespace Manifold3

/-- The point of the boundary of the solid torus with two given angles. -/
def boundaryCoord (x : ℝ × ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨Circle.exp x.1, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, Circle.exp x.2)

/-- The angles give continuously varying points of the boundary. -/
theorem continuous_boundaryCoord : Continuous boundaryCoord :=
  ((continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst)).subtype_mk _).prodMk
    (Circle.exp.continuous.comp continuous_snd)

/-- The angles give points of the boundary. -/
theorem norm_boundaryCoord (x : ℝ × ℝ) : ‖((boundaryCoord x).1 : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- Every point of the boundary has a pair of angles. -/
theorem exists_boundaryCoord_eq {a : closedBall (0 : ℂ) 1 × Circle} (ha : ‖(a.1 : ℂ)‖ = 1) :
    ∃ x, boundaryCoord x = a := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨a.1, mem_sphere_zero_iff_norm.2 ha⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective a.2
  exact ⟨(s, t), Prod.ext (Subtype.ext (show (Circle.exp s : ℂ) = a.1 by rw [hs])) ht⟩

/-- Two pairs of angles give one point exactly when they differ by periods. -/
theorem boundaryCoord_eq_iff {x y : ℝ × ℝ} :
    boundaryCoord x = boundaryCoord y ↔
      ∃ i j : ℤ, x = (y.1 + i * (2 * π), y.2 + j * (2 * π)) := by
  simp only [boundaryCoord, Prod.ext_iff, Subtype.ext_iff, Circle.coe_inj, Circle.exp_eq_exp]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩, fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩

/-- A continuous real function with values among the periods is constant. -/
theorem eq_of_continuous_of_exp_eq_one {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : T → ℝ} (hf : Continuous f) (h : ∀ t, Circle.exp (f t) = 1) (s t : T) : f s = f t := by
  have hsub : range f ⊆ range fun n : ℤ => (n : ℝ) * (2 * π) := by
    rintro _ ⟨u, rfl⟩
    exact (Circle.exp_eq_one.1 (h u)).imp fun n hn => hn.symm
  exact ((countable_range _).mono hsub).isTotallyDisconnected _ subset_rfl
    (isPreconnected_range hf) (mem_range_self s) (mem_range_self t)

/-- Two lifts of maps of one connected space to the circle differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f g : T → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Circle.exp (f t) = Circle.exp (g t)) (s t : T) : f s - g s = f t - g t :=
  eq_of_continuous_of_exp_eq_one (hf.sub hg) (fun u => by simp [Circle.exp_sub, h u]) s t

/-- A map of a simply connected, locally path-connected space to the circle has a lift. -/
theorem exists_circleExp_lift {T : Type*} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] {f : T → Circle} (hf : Continuous f) :
    ∃ F : T → ℝ, Continuous F ∧ ∀ t, Circle.exp (F t) = f t := by
  have t₀ : T := Classical.arbitrary T
  obtain ⟨s, hs⟩ := Circle.exp_surjective (f t₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ t₀ s hs
  exact ⟨F, F.continuous, fun t => congrFun hF t⟩

/-- **The lift at the boundary.**  A map of the solid torus which carries the boundary into
itself lifts to the plane and moves the periods by a triangular integral matrix. -/
theorem exists_boundaryLift {f : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle}
    (hf : Continuous f) (hbd : ∀ a, ‖(a.1 : ℂ)‖ = 1 → ‖((f a).1 : ℂ)‖ = 1) :
    ∃ (H : ℝ × ℝ → ℝ × ℝ) (a b d : ℤ), Continuous H ∧
      (∀ x, f (boundaryCoord x) = boundaryCoord (H x)) ∧
      (∀ x, H (x.1 + 2 * π, x.2) = ((H x).1 + a * (2 * π), (H x).2)) ∧
      ∀ x, H (x.1, x.2 + 2 * π) = ((H x).1 + b * (2 * π), (H x).2 + d * (2 * π)) := by
  let u : ℝ × ℝ → Circle := fun x =>
    ⟨(f (boundaryCoord x)).1, mem_sphere_zero_iff_norm.2 (hbd _ (norm_boundaryCoord x))⟩
  have hu : Continuous u :=
    (continuous_subtype_val.comp
      (continuous_fst.comp (hf.comp continuous_boundaryCoord))).subtype_mk _
  obtain ⟨H₁, hH₁, hu₁⟩ := exists_circleExp_lift hu
  obtain ⟨H₂, hH₂, hu₂⟩ := exists_circleExp_lift
    (continuous_snd.comp (hf.comp continuous_boundaryCoord))
  have key : ∀ x, f (boundaryCoord x) = boundaryCoord (H₁ x, H₂ x) := fun x =>
    Prod.ext (Subtype.ext (congrArg Subtype.val (hu₁ x)).symm) (hu₂ x).symm
  -- a translation by a period moves a lift by a constant period
  have hper : ∀ s t : ℝ, boundaryCoord (s, t) = boundaryCoord 0 → ∃ i j : ℤ, ∀ x : ℝ × ℝ,
      H₁ (x.1 + s, x.2 + t) = H₁ x + i * (2 * π) ∧
        H₂ (x.1 + s, x.2 + t) = H₂ x + j * (2 * π) := by
    intro s t hst
    have hexp : Circle.exp s = 1 ∧ Circle.exp t = 1 := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hst
      exact ⟨Circle.ext ((congrArg Subtype.val h1).trans (by simp)), by simpa using h2⟩
    have hshift : ∀ x : ℝ × ℝ, boundaryCoord (x.1 + s, x.2 + t) = boundaryCoord x := fun x => by
      simp [boundaryCoord, Circle.exp_add, hexp.1, hexp.2]
    have h0 := key (0 + s, 0 + t)
    rw [hshift (0, 0), key] at h0
    obtain ⟨i, j, hij⟩ := boundaryCoord_eq_iff.1 h0.symm
    simp only [Prod.ext_iff] at hij
    refine ⟨i, j, fun x => ⟨?_, ?_⟩⟩
    · have := sub_eq_sub_of_exp_eq (hH₁.comp (by fun_prop : Continuous fun x : ℝ × ℝ =>
        (x.1 + s, x.2 + t))) hH₁ (fun y => by
          rw [Function.comp_apply, hu₁, hu₁]
          exact Subtype.ext (by simp only [u, hshift])) x (0, 0)
      simp only [Function.comp_apply] at this
      linarith [hij.1]
    · have := sub_eq_sub_of_exp_eq (hH₂.comp (by fun_prop : Continuous fun x : ℝ × ℝ =>
        (x.1 + s, x.2 + t))) hH₂ (fun y => by
          simp only [Function.comp_apply, hu₂, hshift]) x (0, 0)
      simp only [Function.comp_apply] at this
      linarith [hij.2]
  obtain ⟨a, c, hac⟩ := hper (2 * π) 0 (by simp [boundaryCoord])
  obtain ⟨b, d, hbd'⟩ := hper 0 (2 * π) (by simp [boundaryCoord])
  -- meridians go to meridians
  let cone : ℝ × ℝ → closedBall (0 : ℂ) 1 × Circle := fun y =>
    (⟨((projIcc (0 : ℝ) 1 zero_le_one y.1 : ℝ) : ℂ) * Circle.exp y.2, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one y.1).2.1]
      exact (projIcc (0 : ℝ) 1 zero_le_one y.1).2.2⟩, 1)
  have hcone : Continuous cone := by fun_prop
  have hcone1 : ∀ t, cone (1, t) = boundaryCoord (t, 0) := fun t => by
    simp [cone, boundaryCoord]
  obtain ⟨F, hF, hFe⟩ := exists_circleExp_lift (continuous_snd.comp (hf.comp hcone))
  have h1 : F (0, 2 * π) - F (0, 0) = F (1, 2 * π) - F (1, 0) :=
    sub_eq_sub_of_exp_eq (T := ℝ) (f := fun r => F (r, 2 * π)) (g := fun r => F (r, 0))
      (hF.comp (by fun_prop)) (hF.comp (by fun_prop)) (fun r => by simp [hFe, cone]) 0 1
  have h2 : F (0, 2 * π) = F (0, 0) :=
    eq_of_continuous_of_exp_eq_one (T := ℝ) (f := fun t => F (0, t) - F (0, 0))
      ((hF.comp (by fun_prop)).sub continuous_const) (fun t => by simp [Circle.exp_sub, hFe, cone])
      (2 * π) 0 |> fun h => by linarith
  have h3 : F (1, 2 * π) - H₂ (2 * π, 0) = F (1, 0) - H₂ (0, 0) :=
    sub_eq_sub_of_exp_eq (T := ℝ) (f := fun t => F (1, t)) (g := fun t => H₂ (t, 0))
      (hF.comp (by fun_prop)) (hH₂.comp (by fun_prop))
      (fun t => by simp [hFe, hu₂, hcone1]) (2 * π) 0
  have hc : (c : ℝ) = 0 := by
    have h4 : H₂ (2 * π, 0) = H₂ (0, 0) + c * (2 * π) := by simpa using (hac (0, 0)).2
    have h5 : (c : ℝ) * (2 * π) = 0 := by linarith
    simpa [pi_ne_zero] using h5
  refine ⟨fun x => (H₁ x, H₂ x), a, b, d, hH₁.prodMk hH₂, key, fun x => Prod.ext ?_ ?_,
    fun x => Prod.ext ?_ ?_⟩
  · simpa using (hac x).1
  · simpa [hc] using (hac x).2
  · simpa using (hbd' x).1
  · simpa using (hbd' x).2

/-- The effect of a lift on integral periods. -/
theorem boundaryLift_zmul {H : ℝ × ℝ → ℝ × ℝ} {a b d : ℤ}
    (h1 : ∀ x, H (x.1 + 2 * π, x.2) = ((H x).1 + a * (2 * π), (H x).2))
    (h2 : ∀ x, H (x.1, x.2 + 2 * π) = ((H x).1 + b * (2 * π), (H x).2 + d * (2 * π)))
    (i j : ℤ) (x : ℝ × ℝ) :
    H (x.1 + i * (2 * π), x.2 + j * (2 * π)) =
      ((H x).1 + (a * i + b * j : ℤ) * (2 * π), (H x).2 + (d * j : ℤ) * (2 * π)) := by
  let P : ℤ → ℤ → Prop := fun i j => ∀ x : ℝ × ℝ, H (x.1 + i * (2 * π), x.2 + j * (2 * π)) =
      ((H x).1 + (a * i + b * j : ℤ) * (2 * π), (H x).2 + (d * j : ℤ) * (2 * π))
  suffices h : ∀ i j, P i j from h i j x
  intro i
  induction i using Int.induction_on with
  | zero =>
    intro j
    induction j using Int.induction_on with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have h := h2 (x.1 + (0 : ℤ) * (2 * π), x.2 + (j : ℤ) * (2 * π))
      rw [ih x] at h
      convert h using 2 <;> push_cast <;> ring_nf
    | pred j ih =>
      intro x
      have h := h2 (x.1 + (0 : ℤ) * (2 * π), x.2 + (-(j : ℤ) - 1 : ℤ) * (2 * π))
      rw [show x.2 + (-(j : ℤ) - 1 : ℤ) * (2 * π) + 2 * π = x.2 + (-(j : ℤ) : ℤ) * (2 * π) by
        push_cast; ring, ih x, Prod.ext_iff] at h
      refine Prod.ext ?_ ?_ <;> push_cast at h ⊢ <;> [linarith [h.1]; linarith [h.2]]
  | succ i ih =>
    intro j x
    have h := h1 (x.1 + (i : ℤ) * (2 * π), x.2 + (j : ℤ) * (2 * π))
    rw [ih j x] at h
    convert h using 2 <;> push_cast <;> ring_nf
  | pred i ih =>
    intro j x
    have h := h1 (x.1 + (-(i : ℤ) - 1 : ℤ) * (2 * π), x.2 + (j : ℤ) * (2 * π))
    rw [show x.1 + (-(i : ℤ) - 1 : ℤ) * (2 * π) + 2 * π = x.1 + (-(i : ℤ) : ℤ) * (2 * π) by
      push_cast; ring, ih j x, Prod.ext_iff] at h
    refine Prod.ext ?_ ?_ <;> push_cast at h ⊢ <;> [linarith [h.1]; linarith [h.2]]

/-- In angles a fibre of the model is the preimage of one period of a linear function. -/
theorem fibredSolidTorus_boundaryCoord_iff {p α : ℤ} (hpα : IsCoprime p α) {x y : ℝ × ℝ} :
    (fibredSolidTorus p α).r (boundaryCoord x) (boundaryCoord y) ↔
      ∃ k : ℤ, α * (y.1 - x.1) - p * (y.2 - x.2) = k * (2 * π) := by
  rw [fibredSolidTorus_rel_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective θ
    have h : boundaryCoord y = boundaryCoord (p * τ + x.1, α * τ + x.2) := by
      rw [hθ]
      refine Prod.ext (Subtype.ext ?_) ?_ <;>
        simp [solidTorusAct, boundaryCoord, Circle.exp_add, Circle.exp_intCast_mul]
    obtain ⟨i, j, rfl⟩ := boundaryCoord_eq_iff.1 h
    exact ⟨α * i - p * j, by push_cast; ring⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, m, hnm⟩ := hpα
    have hnm' : (n : ℝ) * p + m * α = 1 := by exact_mod_cast hnm
    refine ⟨Circle.exp (n * (y.1 - x.1) + m * (y.2 - x.2)), ?_⟩
    have h : boundaryCoord y = boundaryCoord
        (p * (n * (y.1 - x.1) + m * (y.2 - x.2)) + x.1,
          α * (n * (y.1 - x.1) + m * (y.2 - x.2)) + x.2) :=
      boundaryCoord_eq_iff.2 ⟨m * k, -(n * k), Prod.ext
        (by push_cast; linear_combination (x.1 - y.1) * hnm' + (m : ℝ) * hk)
        (by push_cast; linear_combination (x.2 - y.2) * hnm' - (n : ℝ) * hk)⟩
    rw [h]
    refine Prod.ext (Subtype.ext ?_) ?_ <;>
      simp [solidTorusAct, boundaryCoord, Circle.exp_add, Circle.exp_intCast_mul]

end Manifold3
