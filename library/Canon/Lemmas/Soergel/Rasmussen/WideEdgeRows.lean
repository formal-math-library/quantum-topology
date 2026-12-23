import Canon.Lemmas.Soergel.Rasmussen.FinsuppConcentrated
import Canon.Lemmas.Soergel.Rasmussen.TowerExtend
import Canon.Lemmas.Soergel.Rasmussen.TowerSum

/-!
# The rows of the old variables after adding a variable

For a complex `M` of graded bimodules over `n` variables, the operators `θ_p` and `π_p` of the
complex `M[y]` with one more variable act, for an old variable `x_p`, on the coefficients of the
polynomials (`Soergel.BimoduleComplex.extend_theta_castSucc`,
`Soergel.BimoduleComplex.extend_arcOp_castSucc`). Hence, when the homology of the Hochschild
homology of `M` is concentrated, the first `n` rows of `M[y]` are concentrated in the sense of
`Soergel.KoszulConcentrated`, with top degree `n`
(`Soergel.BimoduleComplex.IsConcentrated.extend_castSucc`), and so are the first `n` rows of a
tower of Bott–Samelson functors of the old braid generators over `W[y]`, when the tower over `W`
is concentrated (`Soergel.BimoduleComplex.koszulConcentrated_bsOn_map_liftGen_extend`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The operator `θ_p` of `M[y]`, for an old variable `x_p`, acts on the coefficients. -/
theorem extend_theta_castSucc (M : BimoduleComplex k n) (p : Fin n) :
    M.extend.theta p.castSucc = Finsupp.mapRange.linearMap (M.theta p) := by
  refine LinearMap.ext fun x => Finsupp.ext fun m => ?_
  rw [theta_apply, extend_xl_castSucc, extend_xr_castSucc]
  rfl

/-- The operator `π_p` of `M[y]`, for an old variable `x_p`, acts on the coefficients. -/
theorem extend_arcOp_castSucc (M : BimoduleComplex k n) (N : ℕ) (p : Fin n) :
    M.extend.arcOp N p.castSucc = Finsupp.mapRange.linearMap (M.arcOp N p) := by
  refine LinearMap.ext fun x => Finsupp.ext fun m => ?_
  let ev : M.extend.carrier →ₗ[k] M.carrier := Finsupp.lapply m
  have hl : ∀ z, ev (M.extend.xl p.castSucc z) = M.xl p (ev z) := fun z => by
    rw [extend_xl_castSucc]
    rfl
  have hr : ∀ z, ev (M.extend.xr p.castSucc z) = M.xr p (ev z) := fun z => by
    rw [extend_xr_castSucc]
    rfl
  have hl' : ∀ (j : ℕ) z, ev ((M.extend.xl p.castSucc ^ j) z) = (M.xl p ^ j) (ev z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hl, ih]
  have hr' : ∀ (j : ℕ) z, ev ((M.extend.xr p.castSucc ^ j) z) = (M.xr p ^ j) (ev z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hr, ih]
  change ev (M.extend.arcOp N p.castSucc x) = M.arcOp N p (ev x)
  simp only [arcOp, LinearMap.sum_apply, map_sum, Module.End.mul_apply, hl', hr']

/-- The first `n` rows of `M[y]`, those of the old variables, are concentrated (top degree `n`)
when `M` is: they act on the coefficients. -/
theorem IsConcentrated.extend_castSucc {M : BimoduleComplex k n} {N : ℕ}
    (h : M.IsConcentrated N) :
    KoszulConcentrated (fun i : Fin n => M.extend.theta i.castSucc)
      (fun i : Fin n => M.extend.arcOp N i.castSucc) := by
  have h1 := KoszulConcentrated.finsupp h
  have e1 : (fun i : Fin n => M.extend.theta i.castSucc) =
      fun i => Finsupp.mapRange.linearMap (M.theta i) := funext fun i => extend_theta_castSucc M i
  have e2 : (fun i : Fin n => M.extend.arcOp N i.castSucc) =
      fun i => Finsupp.mapRange.linearMap (M.arcOp N i) :=
    funext fun i => extend_arcOp_castSucc M N i
  rw [e1, e2]
  exact h1

/-- The first `n` rows of the tower of the old generators over `W[y]`, those of the old
variables, are concentrated (top degree `n`) when the tower over `W` is: the tower over `W[y]`
is the tower over `W` with a variable added. -/
theorem koszulConcentrated_bsOn_map_liftGen_extend (N : ℕ) (W : BimoduleComplex k n)
    (u : List (Fin (n - 1))) (h : (bsOn u W).IsConcentrated N) :
    KoszulConcentrated (fun i : Fin n => (bsOn (u.map liftGen) W.extend).theta i.castSucc)
      (fun i : Fin n => (bsOn (u.map liftGen) W.extend).arcOp N i.castSucc) := by
  have hθ : ∀ (i : Fin n) (w : (bsOn u W).extend.carrier),
      bsOnExtendEquiv u W ((bsOn u W).extend.theta i.castSucc w) =
        (bsOn (u.map liftGen) W.extend).theta i.castSucc (bsOnExtendEquiv u W w) := fun i w =>
    map_theta (bsOnExtendEquiv u W).toLinearMap i.castSucc (bsOnExtendEquiv_xl u W i.castSucc)
      (bsOnExtendEquiv_xr u W i.castSucc) w
  have hπ : ∀ (i : Fin n) (w : (bsOn u W).extend.carrier),
      bsOnExtendEquiv u W ((bsOn u W).extend.arcOp N i.castSucc w) =
        (bsOn (u.map liftGen) W.extend).arcOp N i.castSucc (bsOnExtendEquiv u W w) := fun i w =>
    map_arcOp (bsOnExtendEquiv u W).toLinearMap N i.castSucc (bsOnExtendEquiv_xl u W i.castSucc)
      (bsOnExtendEquiv_xr u W i.castSucc) w
  refine KoszulConcentrated.of_retract (IsConcentrated.extend_castSucc h)
    (bsOnExtendEquiv u W).symm.toLinearMap (bsOnExtendEquiv u W).toLinearMap
    (bsOnExtendEquiv u W).apply_symm_apply (fun i v => ?_) (fun i v => ?_) hθ hπ
  · refine (bsOnExtendEquiv u W).injective ?_
    change bsOnExtendEquiv u W ((bsOnExtendEquiv u W).symm _) =
      bsOnExtendEquiv u W ((bsOn u W).extend.theta i.castSucc ((bsOnExtendEquiv u W).symm v))
    rw [hθ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · refine (bsOnExtendEquiv u W).injective ?_
    change bsOnExtendEquiv u W ((bsOnExtendEquiv u W).symm _) =
      bsOnExtendEquiv u W ((bsOn u W).extend.arcOp N i.castSucc ((bsOnExtendEquiv u W).symm v))
    rw [hπ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end BimoduleComplex

end Soergel
