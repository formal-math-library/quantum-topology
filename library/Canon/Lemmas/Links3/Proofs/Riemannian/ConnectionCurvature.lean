/-
The curvature of Levi-Civita data in an algebra of functions.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra
import Canon.Published3.Riemannian.ConnectionCurvature

/-!
# Curvature in an algebra of functions

`TensorCalc.LeviCivita` is a metric with its symbols `Γ^l_{ij}`, read in an algebra `A` with
commuting derivations.  When the elements of `A` are functions on an open set of `ℝⁿ` and the
derivations are the partial derivatives, its curvature `R i j k l` is the component `l` of the
curvature tensor `R(∂_i, ∂_j) ∂_k` of the connection with these symbols.

## Main results

* `Published3.Links.ConnectionCurvature.map_R_eq`: functions on an open set.
* `Published3.Links.ConnectionCurvature.evalAt_flow_R_eq`: the metrics of a Ricci flow.
-/

open TensorCalc Riemannian.Coord Published3.Riemannian

namespace Published3.Links.ConnectionCurvature

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {U : Set (Space n)}

/-- **The curvature of Levi-Civita data.**  Let the elements of `A` have values at the points of a
set `U`, as differentiable functions with the derivations `C.d i` for partial derivatives.  Then the
values of `C.R i j k l` are the components of the curvature tensor of the connection with the
symbols `C.Γ`. -/
theorem map_R_eq (C : LeviCivita (Fin n) A) (ev : U → A →ₐ[ℝ] ℝ)
    (hd : ∀ (f : A) (F : Space n → ℝ), (∀ q : U, F q = ev q f) → ∀ q : U,
      DifferentiableAt ℝ F q ∧ ∀ i, ev q (C.d i f) = fderiv ℝ F q (vec i))
    (Γ : Space n → Space n → Space n → Space n)
    (hΓ : ∀ (q : U) (u v : Space n) (l : Fin n),
      Γ q u v l = ∑ i, ∑ j, u i * v j * ev q (C.Γ i j l))
    (q : U) (i j k l : Fin n) :
    ev q (C.R i j k l) = connectionCurvature Γ q (vec i) (vec j) (vec k) l := by
  have hv : ∀ (q : U) (i j l : Fin n), Γ q (vec i) (vec j) l = ev q (C.Γ i j l) :=
    fun q i j l => by simp [hΓ]
  have hD : ∀ i j k l : Fin n,
      fderiv ℝ (fun z => Γ z (vec j) (vec k)) q (vec i) l = ev q (C.d i (C.Γ j k l)) := by
    intro i j k l
    have h : DifferentiableAt ℝ (fun z => Γ z (vec j) (vec k)) (q : Space n) :=
      differentiableAt_euclidean.2 fun m =>
        (hd (C.Γ j k m) (fun z => Γ z (vec j) (vec k) m) (fun z => hv z j k m) q).1
    rw [(hd (C.Γ j k l) (fun z => Γ z (vec j) (vec k) l) (fun z => hv z j k l) q).2 i]
    exact congrArg (· (vec i)) ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp (q : Space n)
      h.hasFDerivAt).fderiv.symm
  have hQ : ∀ i j k l : Fin n, Γ q (vec i) (Γ q (vec j) (vec k)) l =
      ∑ m, ev q (C.Γ i m l) * ev q (C.Γ j k m) := by
    intro i j k l
    rw [hΓ, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    exact Finset.sum_congr rfl fun m _ => by simp [hv, mul_comm]
  simp only [connectionCurvature, LeviCivita.R, PiLp.add_apply, PiLp.sub_apply, hD, hQ, map_add,
    map_sub, map_sum, map_mul, Finset.sum_sub_distrib]
  ring

/-- **Ricci flows.**  For the metrics `g t` of a Ricci flow in coordinates, read in the algebra of
the smooth functions of time and position, the curvature of the Levi-Civita data has the values of
the curvature tensor of the connection with the Christoffel symbols of `g t`. -/
theorem evalAt_flow_R_eq (α : FlowData n) (p : α.dom) (i j k l : Fin n) :
    evalAt p (α.leviCivita.R i j k l) =
      connectionCurvature (Riemannian.christoffel (α.G p.1.1)) p.1.2 (vec i) (vec j) (vec k) l :=
  FlowData.evalAt_R p i j k l

end Published3.Links.ConnectionCurvature
