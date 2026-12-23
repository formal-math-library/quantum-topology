/-
Events of the shadows of a family of core systems over a fibred manifold: cusps, tangencies,
triple points.
-/
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Events of the shadows of a family of core systems

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `C u` a family
of systems of curves of `M`.  At most times the shadows of the curves on `F` are regular.  This
file gives the three events at which a generic family fails to be so, read in the base chart
`e` of a fibre chart, in the form of `Diagram.IsCuspTime`, `Diagram.IsTangencyTime` and
`Diagram.IsTripleTime` for families of closed plane curves.

## Main definitions

* `Skein.Fibred.IsCuspEvent`, `Skein.Fibred.IsTangencyEvent`, `Skein.Fibred.IsTripleEvent`: at
  one time the shadows have one nondegenerate cusp, tangency or triple point and are regular
  otherwise.
* `Skein.Fibred.cuspSign`: the sign of a cusp event.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- At the time `c` the shadows of the family `C` of systems of curves have a **nondegenerate
cusp** at the parameter `s₀` of the `i`-th curve, and are regular otherwise.  Read in the chart
`e` of the base: the velocity of the shadow vanishes at `s₀`; the derivative of the velocity in
the time direction and the acceleration are linearly independent there, and so are the
acceleration and the third derivative; no other parameter point has the same shadow; and over
the complement of the shadow of the cusp the shadows are regular. -/
structure IsCuspEvent (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (C : ℝ → Fin n → ℝ → M)
    (c : ℝ) (i : Fin n) (s₀ : ℝ) : Prop where
  /-- The shadow of the cusp lies in the domain of the chart. -/
  mem_source : p (C c i s₀) ∈ e.source
  /-- The velocity of the shadow vanishes at the cusp. -/
  deriv_eq_zero : deriv (fun s => e (p (C c i s))) s₀ = 0
  /-- The time derivative of the velocity and the acceleration are independent at the cusp. -/
  planeDet_time : planeDet (deriv (fun u => deriv (fun s => e (p (C u i s))) s₀) c)
    (iteratedDeriv 2 (fun s => e (p (C c i s))) s₀) ≠ 0
  /-- The acceleration and the third derivative are independent at the cusp. -/
  planeDet_cusp : planeDet (iteratedDeriv 2 (fun s => e (p (C c i s))) s₀)
    (iteratedDeriv 3 (fun s => e (p (C c i s))) s₀) ≠ 0
  /-- No other parameter point has the shadow of the cusp. -/
  eq_of_proj_eq : ∀ j s, p (C c j s) = p (C c i s₀) → j = i ∧ ∃ k : ℤ, s = s₀ + k
  /-- Away from the cusp the shadows are regular. -/
  isRegularOver : IsRegularOver o p (C c) {p (C c i s₀)}ᶜ

/-- At the time `c` the shadows of the family `C` of systems of curves have a **nondegenerate
tangency** between the branches through the parameter `s₁` of the `i`-th curve and the parameter
`s₂` of the `j`-th curve, and are regular otherwise.  The two parameter points are different and
have the same shadow; read in the chart `e` of the base, the two velocities are parallel, and
the map sending a time and two parameters to the difference of the two shadows and the
determinant of the two velocities has injective derivative there; no third parameter point has
this shadow; the shadows are immersed; and over the complement of the point of tangency they are
regular. -/
structure IsTangencyEvent (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (C : ℝ → Fin n → ℝ → M)
    (c : ℝ) (i j : Fin n) (s₁ s₂ : ℝ) : Prop where
  /-- The point of tangency lies in the domain of the chart. -/
  mem_source : p (C c i s₁) ∈ e.source
  /-- The two parameter points are different. -/
  ne : ¬ (i = j ∧ ∃ k : ℤ, s₂ = s₁ + k)
  /-- The two branches meet. -/
  proj_eq : p (C c i s₁) = p (C c j s₂)
  /-- The two branches are tangent. -/
  planeDet_eq_zero : planeDet (deriv (fun s => e (p (C c i s))) s₁)
    (deriv (fun s => e (p (C c j s))) s₂) = 0
  /-- The tangency is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
    (e (p (C x.1 i x.2.1)) - e (p (C x.1 j x.2.2)),
      planeDet (deriv (fun s => e (p (C x.1 i s))) x.2.1)
        (deriv (fun s => e (p (C x.1 j s))) x.2.2))) (c, s₁, s₂))
  /-- No third parameter point has the shadow of the point of tangency. -/
  eq_of_proj_eq : ∀ k s, p (C c k s) = p (C c i s₁) →
    (k = i ∧ ∃ m : ℤ, s = s₁ + m) ∨ (k = j ∧ ∃ m : ℤ, s = s₂ + m)
  /-- The shadows are immersed, in every fibre chart. -/
  immersed : ∀ e' ψ', IsFibreChart o p e' ψ' → ∀ k s, p (C c k s) ∈ e'.source →
    deriv (fun s => e' (p (C c k s))) s ≠ 0
  /-- Away from the point of tangency the shadows are regular. -/
  isRegularOver : IsRegularOver o p (C c) {p (C c i s₁)}ᶜ

/-- At the time `c` the shadows of the family `C` of systems of curves have a **nondegenerate
triple point**, where the branches through the parameter `s₁` of the `i`-th curve, `s₂` of the
`j`-th curve and `s₃` of the `k`-th curve meet, and are regular otherwise.  The three parameter
points are different and have the same shadow; read in the chart `e` of the base, the velocities
are pairwise linearly independent, and the map sending a time and three parameters to the two
differences of consecutive shadows has injective derivative there; no fourth parameter point has
this shadow; the shadows are immersed; and over the complement of the triple point they are
regular. -/
structure IsTripleEvent (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (C : ℝ → Fin n → ℝ → M)
    (c : ℝ) (i j k : Fin n) (s₁ s₂ s₃ : ℝ) : Prop where
  /-- The triple point lies in the domain of the chart. -/
  mem_source : p (C c i s₁) ∈ e.source
  /-- The first and the second parameter point are different. -/
  ne₁₂ : ¬ (i = j ∧ ∃ m : ℤ, s₂ = s₁ + m)
  /-- The first and the third parameter point are different. -/
  ne₁₃ : ¬ (i = k ∧ ∃ m : ℤ, s₃ = s₁ + m)
  /-- The second and the third parameter point are different. -/
  ne₂₃ : ¬ (j = k ∧ ∃ m : ℤ, s₃ = s₂ + m)
  /-- The first and the second branch meet. -/
  proj_eq₁₂ : p (C c i s₁) = p (C c j s₂)
  /-- The second and the third branch meet. -/
  proj_eq₂₃ : p (C c j s₂) = p (C c k s₃)
  /-- The first and the second branch are transversal. -/
  planeDet_ne_zero₁₂ : planeDet (deriv (fun s => e (p (C c i s))) s₁)
    (deriv (fun s => e (p (C c j s))) s₂) ≠ 0
  /-- The first and the third branch are transversal. -/
  planeDet_ne_zero₁₃ : planeDet (deriv (fun s => e (p (C c i s))) s₁)
    (deriv (fun s => e (p (C c k s))) s₃) ≠ 0
  /-- The second and the third branch are transversal. -/
  planeDet_ne_zero₂₃ : planeDet (deriv (fun s => e (p (C c j s))) s₂)
    (deriv (fun s => e (p (C c k s))) s₃) ≠ 0
  /-- The triple point is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
    (e (p (C x.1 i x.2.1)) - e (p (C x.1 j x.2.2.1)),
      e (p (C x.1 j x.2.2.1)) - e (p (C x.1 k x.2.2.2)))) (c, s₁, s₂, s₃))
  /-- No fourth parameter point has the shadow of the triple point. -/
  eq_of_proj_eq : ∀ l s, p (C c l s) = p (C c i s₁) → (l = i ∧ ∃ m : ℤ, s = s₁ + m) ∨
    (l = j ∧ ∃ m : ℤ, s = s₂ + m) ∨ (l = k ∧ ∃ m : ℤ, s = s₃ + m)
  /-- The shadows are immersed, in every fibre chart. -/
  immersed : ∀ e' ψ', IsFibreChart o p e' ψ' → ∀ l s, p (C c l s) ∈ e'.source →
    deriv (fun s => e' (p (C c l s))) s ≠ 0
  /-- Away from the triple point the shadows are regular. -/
  isRegularOver : IsRegularOver o p (C c) {p (C c i s₁)}ᶜ

/-- The **sign of a cusp event**: the sign of the product of the vertical velocity of the core
at the cusp, in the fibre chart `ψ`, and the determinant of the time derivative of the velocity
of the shadow and its acceleration, in the base chart `e`. -/
def cuspSign (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (C : ℝ → Fin n → ℝ → M) (c : ℝ) (i : Fin n)
    (s₀ : ℝ) : ℤ :=
  SignType.sign (deriv (fun s => chartHeight ψ (C c i s)) s₀ *
    planeDet (deriv (fun u => deriv (fun s => e (p (C u i s))) s₀) c)
      (iteratedDeriv 2 (fun s => e (p (C c i s))) s₀))

end Skein.Fibred
