import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Indecomposable
import Canon.Other.Proofs.Lemmas.Category.Split.Sum

/-!
# Decomposing the class of a homogeneous idempotent

A degree zero idempotent `e` that is a sum of products `u r * v r` through orthogonal pieces, with
`v r * u r` an idempotent `f r`, cuts out a summand whose class is the sum of the shifted classes
of the summands of the `f r`.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

universe u v

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- If `e = ∑ u r * v r` and `v r * u r' = δ f r`, with `u r` of degree `a - b r`, then
`[A e {a}] = ∑ [A (f r) {b r}]`. -/
theorem K0.of_ofIdempotent_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℤ} {e : A}
    {he : e ∈ 𝒜 0} {hee : e * e = e} {b : ι → ℤ} {f : ι → A} {hf : ∀ r, f r ∈ 𝒜 0}
    {hff : ∀ r, f r * f r = f r} (u v : ι → A) (hu : ∀ r, u r ∈ 𝒜 (a - b r))
    (hv : ∀ r, v r ∈ 𝒜 (b r - a)) (heu : ∀ r, e * u r = u r) (huf : ∀ r, u r * f r = u r)
    (hfv : ∀ r, f r * v r = v r) (hve : ∀ r, v r * e = v r) (hsum : ∑ r, u r * v r = e)
    (hvu : ∀ r r', v r * u r' = if r = r' then f r else 0) :
    K0.of (ofIdempotent a e he hee) = ∑ r, K0.of (ofIdempotent (b r) (f r) (hf r) (hff r)) := by
  let X := ofIdempotent a e he hee
  let Y (r : ι) := ofIdempotent (b r) (f r) (hf r) (hff r)
  let U (r : ι) : X ⟶ Y r := homMk (Matrix.of fun _ _ => u r) (fun _ _ => hu r)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, e * u r = u r
      simp [heu])
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, u r * f r = u r
      simp [huf])
  let V (r : ι) : Y r ⟶ X := homMk (Matrix.of fun _ _ => v r) (fun _ _ => hv r)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, f r * v r = v r
      simp [hfv])
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, v r * e = v r
      simp [hve])
  refine SplitK0.of_eq_sum Finset.univ U V ?_ (fun r _ => hom_ext (Matrix.ext fun _ _ => ?_))
    fun r _ r' _ hne => hom_ext (Matrix.ext fun _ _ => ?_)
  · refine hom_ext (Matrix.ext fun p q => ?_)
    have hs : matrix (∑ r, U r ≫ V r) = ∑ r, matrix (U r ≫ V r) :=
      map_sum (AddMonoidHom.mk' (matrix (X := X) (Y := X)) matrix_add) _ _
    rw [hs, Matrix.sum_apply]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hsum
    show ∑ _l : Unit, u r * v r = u r * v r
    simp
  · show ∑ _l : Unit, v r * u r = f r
    simp [hvu]
  · show ∑ _l : Unit, v r * u r' = 0
    simp [hvu, hne]

end Canon.GradedProjective
