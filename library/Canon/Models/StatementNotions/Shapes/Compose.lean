/-
The maps of diagrams with one ball, and their composites by shapes.
-/
import Canon.Models.LasagnaBall.Evaluate
import Canon.Models.StatementNotions.Shapes.Basic

/-!
# Maps of diagrams with one ball

A diagram with one ball gives a linear map between the homologies of all bidegrees.  If the
balls are centred and the shape of a third diagram is that of a first scaled into the ball of a
second, together with that of the second, then the maps compose.

## Main definitions and results

* `Lasagna.Theory.totalMap A D`: the map of a diagram with one ball.
* `Lasagna.Theory.totalMap_comp`: composition by shapes.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {K K' K'' : SphereLink}

/-- The map of a diagram with one ball on all bidegrees together. -/
def Theory.totalMap (A : Theory.{v} R N) (D : Diagram (fun _ : Unit => K) K') :
    (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (DirectSum.lof R (ℤ × ℤ) (fun p => A.space K' p) (D.surface.degree N fun _ => d)).comp
      ((A.evaluate D fun _ => d).toLinearMap (fun _ => 0) ())

/-- The map on a homogeneous label. -/
theorem Theory.totalMap_of (A : Theory.{v} R N) (D : Diagram (fun _ : Unit => K) K') (d : ℤ × ℤ)
    (x : A.space K d) :
    A.totalMap D (DirectSum.of (fun p => A.space K p) d x) =
      DirectSum.of (fun p => A.space K' p) (D.surface.degree N fun _ => d)
        (A.evaluate D (fun _ => d) fun _ => x) := by
  rw [Theory.totalMap, ← DirectSum.lof_eq_of R]
  refine (DirectSum.toModule_lof (M := fun p => A.space K p) R d x).trans ?_
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, ← DirectSum.lof_eq_of R]
  congr 2

/-- The ball of a diagram with one ball as the first of a family without others. -/
def Diagram.asOption (D : Diagram (fun _ : Unit => K) K') :
    Diagram (fun i : Option Empty => i.elim K fun e => e.elim) K' where
  ball _ := D.ball ()
  surface := D.surface
  disjoint' i j h := absurd (by cases i <;> cases j <;> first | rfl | contradiction) h
  inter_image' i := match i with
    | none => D.inter_image' ()
  crosses' i := match i with
    | none => D.crosses' ()
  image_subset' _ := D.image_subset' ()
  carrier_subset' := D.carrier_subset'
  crosses_standard' := D.crosses_standard'
  boundary_eq' := by
    rw [D.boundary_eq']
    refine congrArg (fun s : Set E4 => Ball.standard.sphereMap '' K'.carrier ∪ s) ?_
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => ⟨none, h⟩, fun ⟨i, h⟩ => match i, h with
      | none, h => ⟨(), h⟩⟩

/-- The ball of a diagram with one ball as the only one of the first of two families. -/
def Diagram.asSum (D : Diagram (fun _ : Unit => K) K') :
    Diagram (Sum.elim (fun _ : Unit => K) fun e : Empty => e.elim) K' where
  ball _ := D.ball ()
  surface := D.surface
  disjoint' i j h := absurd (by rcases i with _ | i <;> rcases j with _ | j <;>
    first | rfl | contradiction) h
  inter_image' i := match i with
    | .inl () => D.inter_image' ()
  crosses' i := match i with
    | .inl () => D.crosses' ()
  image_subset' _ := D.image_subset' ()
  carrier_subset' := D.carrier_subset'
  crosses_standard' := D.crosses_standard'
  boundary_eq' := by
    rw [D.boundary_eq']
    refine congrArg (fun s : Set E4 => Ball.standard.sphereMap '' K'.carrier ∪ s) ?_
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => ⟨.inl (), h⟩, fun ⟨i, h⟩ => match i, h with
      | .inl (), h => ⟨(), h⟩⟩

/-- Diagrams with one ball and the same surface and ball give the same value, whatever the name
of the ball. -/
theorem Theory.of_evaluate_eq_of_same (A : Theory.{v} R N) {ι : Type} [Fintype ι] [LinearOrder ι]
    [Subsingleton ι] {M : ι → SphereLink} (D : Diagram (fun _ : Unit => K) K') (E : Diagram M K')
    (e : Unit ≃ ι) (hM : ∀ i, M i = K) (hS : E.surface = D.surface)
    (hb : E.ball (e ()) = D.ball ()) (q : ℤ × ℤ) (y : A.space K q) {d : ι → ℤ × ℤ}
    {v : ∀ i, A.space (M i) (d i)} (hd : d (e ()) = q) (hv : HEq (v (e ())) y) :
    DirectSum.of (fun p => A.space K' p) (E.surface.degree N d) (A.evaluate E d v) =
      DirectSum.of (fun p => A.space K' p) (D.surface.degree N fun _ => q)
        (A.evaluate D (fun _ => q) fun _ => y) := by
  obtain rfl : M = fun _ => K := funext hM
  obtain rfl : d = fun _ => q :=
    funext fun i => (congrArg d (Subsingleton.elim i (e ()))).trans hd
  have hG : IsCarriedTo (Diffeomorph.refl (𝓡 4) E4 ∞) e
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) D.ball (fun _ => K) D.surface
      E.ball (fun _ => K) E.surface :=
    ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hb], fun i p => by simp [hb],
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => K.isMappedTo_refl⟩
  have key := A.evaluate_natural' D E (Diffeomorph.refl (𝓡 4) E4 ∞) e
    (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
    (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) hG
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp) (fun _ => rfl)
    (Manifold.Orientation.preserves_diffeomorph_refl _) K'.isMappedTo_refl
    (fun _ => q) (fun _ => q) (fun _ => y) v fun i => by
      rw [A.transport_refl', ← eq_of_heq hv, Subsingleton.elim (e i) (e ())]
  erw [A.transport_refl'] at key
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}

/-- If the balls are centred and the shapes fit, the third diagram is the first inserted into the
second. -/
theorem Shape.isInsertion {D₁ : Diagram (fun _ : Unit => K) K'}
    {D₂ : Diagram (fun _ : Unit => K') K''} {D : Diagram (fun _ : Unit => K) K''} {r₁ r₂ r : ℝ}
    (h₁ : ∀ x, (D₁.ball ()).toFun x = r₁ • x) (h₂ : ∀ x, (D₂.ball ()).toFun x = r₂ • x)
    (h : ∀ x, (D.ball ()).toFun x = r • x) (hr : r = r₁ * r₂) {S₁ S₂ S : Shape m}
    (hS₁ : D₁.surface.HasShape T S₁) (hS₂ : D₂.surface.HasShape T S₂)
    (hS : D.surface.HasShape T S) (hs : S = S₂ ∪ Shape.scale r₂ S₁) :
    IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface D.asSum.ball D.asSum.surface :=
  ⟨fun j p _ => (h p).trans (by rw [hr, h₁, Diagram.asOption, h₂, smul_smul, mul_comm]),
    fun j => j.elim, Shape.isUnionAlong (φ := D₂.asOption.ball none) h₂ hS₂ hS₁ hS hs⟩

/-- **Composition by shapes.** -/
theorem Theory.totalMap_comp (A : Theory.{v} R N) (D₁ : Diagram (fun _ : Unit => K) K')
    (D₂ : Diagram (fun _ : Unit => K') K'') (D : Diagram (fun _ : Unit => K) K'') {r₁ r₂ : ℝ}
    (h₁ : ∀ x, (D₁.ball ()).toFun x = r₁ • x) (h₂ : ∀ x, (D₂.ball ()).toFun x = r₂ • x)
    (h : ∀ x, (D.ball ()).toFun x = (r₁ * r₂) • x) {S₁ S₂ S : Shape m}
    (hS₁ : D₁.surface.HasShape T S₁) (hS₂ : D₂.surface.HasShape T S₂)
    (hS : D.surface.HasShape T S) (hs : S = S₂ ∪ Shape.scale r₂ S₁) :
    A.totalMap D = A.totalMap D₂ ∘ₗ A.totalMap D₁ := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalMap_of]
  have hins := Shape.isInsertion h₁ h₂ h rfl hS₁ hS₂ hS hs
  have key := A.evaluate_comp' D₁ D₂.asOption D.asSum hins (fun _ => d)
    (fun e : Empty => e.elim) (fun _ => x) fun e => e.elim
  let _ := sumOrder Unit Empty
  let _ := optionOrder Empty
  have : Subsingleton (Unit ⊕ Empty) := (Equiv.sumEmpty Unit Empty).subsingleton
  have : Subsingleton (Option Empty) := (Equiv.ofUnique (Option Empty) Unit).subsingleton
  rw [A.of_evaluate_eq_of_same D D.asSum (Equiv.sumEmpty Unit Empty).symm
      (fun i => match i with | .inl () => rfl) rfl rfl d x rfl HEq.rfl,
    A.of_evaluate_eq_of_same D₂ D₂.asOption (Equiv.ofUnique Unit (Option Empty))
      (fun i => match i with | none => rfl) rfl rfl (D₁.surface.degree N fun _ => d)
      (A.evaluate D₁ (fun _ => d) fun _ => x) rfl HEq.rfl] at key
  exact key

end Lasagna

end
