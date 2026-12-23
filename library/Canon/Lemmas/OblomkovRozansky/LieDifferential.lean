/-
The derivative of the differential of an equivariant factorization along a root.
-/
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# The derivative of the differential along a root

As the total operator of an equivariant factorization squares to the potential, the corrections with
one form say how the differential changes along the unipotent radicals, where these fix the carrier.

## Main results

* `MatrixFactorization.EquivariantFactorization.map_lie`: coordinates commute with derivatives.
* `MatrixFactorization.EquivariantFactorization.lie_diff_add`: the invariance of the differential.
-/

noncomputable section

namespace MatrixFactorization.EquivariantFactorization

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- Where the unipotent radicals fix the carrier, coordinates commute with derivatives. -/
theorem map_lie (hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v) (π : X.carrier →ₗ[ℂ] ℂ)
    {f : S.Point → X.carrier} (hf : f ∈ regularMaps S.ring X.carrier) (r : Root n ℓ)
    (z : S.Point) : π (S.lie X.rep r f z) =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (fun y => π (f y)) z := by
  have h2 : π.compLeft S.Point (S.lie X.rep r f) =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r fun y => π (f y) := by
    rw [BorelSpace.lie, BorelSpace.lie, ← curveDeriv_linearMap (π.compLeft S.Point)
      (BorelSpace.curve_mem X.rational r hf)]
    congr 1
    funext t y
    simp [BorelSpace.mapRep_apply, hfix]
  exact congrFun h2 z

/-- Where the unipotent radicals fix the carrier, the derivative of the differential is minus its
commutator with the corrections. -/
theorem lie_diff_add (hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v) (r : Root n ℓ) (z : S.Point)
    (v : X.carrier) : S.lie X.rep r (fun y => X.diff ∅ y v) z +
      (X.sign (X.diff ∅ z (X.sign (X.diff {r} z v))) + X.diff {r} z (X.diff ∅ z v)) = 0 := by
  have hu : (Forms.single ∅ fun _ : S.Point => v) ∈ S.cochains X.carrier :=
    BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps _)
  have hce : S.ce X.rep (Forms.single ∅ fun _ : S.Point => v) = 0 := by
    rw [BorelSpace.ce, BorelSpace.ceOn_single_empty]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : S.lie X.rep q (fun _ : S.Point => v) = 0 := by
      rw [BorelSpace.lie, show (fun t => S.mapRep X.rep (rootSubgroup q t) fun _ => v) =
        fun _ => fun _ => v from funext fun t => funext fun y => by simp [hfix]]
      exact curveDeriv_const _
    rw [h0]
    funext T y
    simp [Forms.ext_apply, Forms.single]
  have htot := congrFun (congrFun (X.total_total _ hu) {r}) z
  rw [show S.totalOp X.rep X.sign X.diff (Forms.single ∅ fun _ : S.Point => v) =
      fun T y => X.diff T y v from funext fun T => funext fun y => by
        rw [BorelSpace.totalOp, hce, zero_add, BorelSpace.act_single_const]] at htot
  have hact : S.act X.sign X.sign X.diff (fun T y => X.diff T y v) {r} z =
      X.sign (X.diff ∅ z (X.sign (X.diff {r} z v))) + X.diff {r} z (X.diff ∅ z v) := by
    have hp : ({r} : Finset (Root n ℓ)).powerset = {∅, {r}} := by
      ext T
      simp [Finset.subset_singleton_iff]
    simp [BorelSpace.act, Forms.mul, hp, conjParity]
  have hce' : S.ce X.rep (fun T y => X.diff T y v) {r} z =
      S.lie X.rep r (fun y => X.diff ∅ y v) z := by
    simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Pi.sub_apply]
    have hb : ∀ q : Root n ℓ, S.bracketForm q (fun T y => X.diff T y v) {r} z = 0 :=
      fun q => by
        simp only [BorelSpace.bracketForm, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Forms.ext_apply]
        split_ifs with h1 h2
        · rw [Finset.mem_singleton.1 h1, Finset.erase_singleton] at h2
          exact absurd h2 (Finset.notMem_empty _)
        · simp
        · rfl
    simp only [hb, sub_zero, Finset.mem_univ, Finset.filter_true, Forms.ext_apply,
      Finset.mem_singleton]
    rw [Finset.sum_eq_single r (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_univ r) h),
      if_pos rfl, Finset.erase_singleton, Forms.shuffle_empty_right, one_smul]
    rfl
  rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, hce', hact] at htot
  exact htot.trans (by simp [BorelSpace.potentialMul, Forms.single_apply_ne])

end MatrixFactorization.EquivariantFactorization
