/-
The sign of a crossing under a map of the surfaces and changes of parameter.
-/
import Canon.Lemmas.Virtual.GaussDiagramMap

/-!
# The sign of a crossing of a link in a thickened surface

The sign of a crossing is read off from the directions of the two branches, so it does not change
under an orientation-preserving map of the surfaces, nor under changes of parameter in the same
direction.

## Main results

* `Published3.isPositivePair_smul_iff`: positive multiples of a positive pair.
* `Published3.isPositivePair_iff_of_preservesAt`: corresponding crossings have the same sign.
-/

open scoped Manifold ContDiff
open Module Virtual Virtual.SurfaceLink

namespace Published3

/-- Positive multiples of two vectors are a positive pair exactly when the two vectors are. -/
theorem isPositivePair_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (o : Orientation ℝ V (Fin d)) (u v : V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPositivePair o (a • u) (b • v) ↔ IsPositivePair o u v := by
  refine exists_congr fun φ => exists_congr fun _ => and_congr_right fun _ => ?_
  have h : (fun k : Fin d => if (k : ℕ) = 0 then a • u else b • v) =
      fun k : Fin d => (if (k : ℕ) = 0 then a else b) • if (k : ℕ) = 0 then u else v := by
    funext k
    split_ifs <;> rfl
  rw [h, φ.map_smul_univ, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (Finset.prod_pos fun k _ => by split_ifs <;> assumption)

variable {P Q : SurfaceLink}

/-- The direction of a branch that is the image of another branch with a change of parameter. -/
theorem tangent_eq_smul {f : P.S → Q.S} {i : Fin Q.n} {k : Fin P.n} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h : ∀ t, Q.proj i t = f (P.proj k (θ t))) (s : ℝ)
    (hf : MDifferentiableAt P.model Q.model f (P.proj k (θ s))) :
    (show Q.E from Q.tangent i s) =
      deriv θ s • (show Q.E from mfderiv P.model Q.model f (P.proj k (θ s))
        (P.tangent k (θ s))) := by
  have h1 : HasDerivAt θ (deriv θ s) s := (hθ.differentiable (by simp) s).hasDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) P.model (P.proj k) (θ s) :=
    (contMDiff_shadow P.link k).mdifferentiable (by simp) _
  have h3 := (hf.hasMFDerivAt.comp (θ s) h2.hasMFDerivAt).comp s h1.hasFDerivAt.hasMFDerivAt
  have h4 : Q.proj i = (f ∘ P.proj k) ∘ θ := funext h
  let A : ℝ →L[ℝ] P.E := mfderiv 𝓘(ℝ, ℝ) P.model (P.proj k) (θ s)
  let B : P.E →L[ℝ] Q.E := mfderiv P.model Q.model f (P.proj k (θ s))
  have h5 : (show Q.E from Q.tangent i s) =
      (show ℝ →L[ℝ] Q.E from mfderiv 𝓘(ℝ, ℝ) Q.model ((f ∘ P.proj k) ∘ θ) s) 1 := by
    rw [← h4]
    rfl
  refine (h5.trans (congrArg (fun L : ℝ →L[ℝ] Q.E => L 1) h3.mfderiv)).trans ?_
  show B (A ((1 : ℝ) • deriv θ s)) = deriv θ s • B (A 1)
  rw [one_smul, ← B.map_smul, ← A.map_smul, smul_eq_mul, mul_one]

/-- **The sign of a crossing.**  Let the `i`-th and the `j`-th branch of `Q` be the images of the
`k`-th and the `l`-th branch of `P` under a map `f` of the surfaces, with changes of parameter in
the same direction.  If `f` preserves orientation at a crossing, the directions of the two
branches of `Q` there are a positive pair exactly when those of `P` are. -/
theorem isPositivePair_iff_of_preservesAt {f : P.S → Q.S} {i j : Fin Q.n} {k l : Fin P.n}
    {θ η : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) (hθ' : ∀ t, 0 < deriv θ t)
    (hη' : ∀ t, 0 < deriv η t) (hi : ∀ t, Q.proj i t = f (P.proj k (θ t)))
    (hj : ∀ t, Q.proj j t = f (P.proj l (η t))) {s t : ℝ}
    (hst : P.proj k (θ s) = P.proj l (η t))
    (hf : P.orientation.PreservesAt Q.orientation f (P.proj k (θ s))) :
    IsPositivePair (Q.orientation.toFun (Q.proj i s)) (Q.tangent i s) (Q.tangent j t) ↔
      IsPositivePair (P.orientation.toFun (P.proj k (θ s))) (P.tangent k (θ s))
        (P.tangent l (η t)) := by
  have hE : Nontrivial P.E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [P.finrank_eq]
    exact Nat.zero_lt_two)
  have hd := mdifferentiableAt_of_preservesAt hf
  have h1 := tangent_eq_smul hθ hi s hd
  have h2 := tangent_eq_smul hη hj t (hst ▸ hd)
  have h3 := positivePair_mfderiv_iff_of_preservesAt hf (P.tangent k (θ s)) (P.tangent l (η t))
  refine Iff.trans ?_ h3
  have h4 : (show Q.E from mfderiv P.model Q.model f (P.proj l (η t)) (P.tangent l (η t))) =
      mfderiv P.model Q.model f (P.proj k (θ s)) (P.tangent l (η t)) :=
    mfderiv_congr_point (Q := Q) hst.symm _
  rw [h4] at h2
  have h5 := positivePair_congr_point (Q := Q) (hi s) (Q.tangent i s) (Q.tangent j t)
  refine Iff.trans h5 ?_
  have h6 := isPositivePair_smul_iff (Q.orientation.toFun (f (P.proj k (θ s))))
    (mfderiv P.model Q.model f (P.proj k (θ s)) (P.tangent k (θ s)))
    (mfderiv P.model Q.model f (P.proj k (θ s)) (P.tangent l (η t))) (hθ' s) (hη' t)
  refine Iff.trans (Eq.to_iff ?_) h6
  exact congrArg₂ (fun u v : Q.E => IsPositivePair (V := Q.E)
    (Q.orientation.toFun (f (P.proj k (θ s)))) u v) h1 h2

end Published3
