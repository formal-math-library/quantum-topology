import Canon.Lemmas.VonNeumann.AdjunctionTransport
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Adjunction
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.Modular.Intertwining
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The conjugate bimodule on a standard space

Let `X` be an `M`-`N`-bimodule that is the standard space of `N` as a right module, so that `M`
acts on it through a homomorphism `φ : M → N`, and let `X` have an index expectation. Then the
conjugate bimodule is the standard space of `N` with the left action of `N` and the right action
of `M` through `φ`: the conjugate of `X` by the modular conjugation. For a cyclic separating
vector `Ω` of the cone of `L²M` the vector `(U, Ω)` is cyclic and separating, and the operator
`w ↦ (U, w)` intertwines the modular conjugations.

## Main results

* `VonNeumannAlgebra.Bimodule.IndexExpectation.exists_unitary_conjugate`: the unitary.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.nonempty_adjunction_standard`: the adjoint.
-/

universe u

open Filter Topology TomitaTakesaki
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The conjugation of a standard form is the modular one of any cyclic separating vector of the
cone. -/
theorem StandardForm.J_eq_modular (S : StandardForm M) {ξ : S.space} (hξ : ξ ∈ S.cone)
    (hΩ : IsCyclicSeparating S.algebra ξ) (v : S.space) : S.J v = hΩ.subspace.J v := by
  refine IsConeConjugation.eq_J (C := S.cone) ⟨S.J_J, fun a ha => S.antiConj_mem_commutant ha,
    fun b hb => S.antiConj_mem hb, S.cone_eq, S.J_of_mem_cone, hξ, fun a ha η hη => ?_⟩ hΩ v
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  have h := S.mul_right_mem_cone x η hη
  rwa [S.right_apply, star_star] at h

namespace Bimodule.IndexExpectation

variable {X : Bimodule M N} (D : X.IndexExpectation) (S : StandardForm M) {T : StandardForm N}
  (U : T.space ≃ₗᵢ[ℂ] X.space)
  (hU : ∀ y v, U ((T.right y).unop v) = (X.right y).unop (U v))

/-- The unitary as a bounded vector. -/
def standardVector : T.boundedVectors X :=
  ⟨(U : T.space →L[ℂ] X.space), mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => hU y v⟩

/-- Every bounded vector is a translate of the unitary. -/
theorem starAct_standardVector (ξ : T.boundedVectors X) :
    starAct (star (T.coord U hU ξ)) (standardVector U hU) = ξ :=
  Subtype.ext <| ContinuousLinearMap.ext fun v => by
    show U (T.rep (star (star (T.coord U hU ξ))) v) = _
    rw [star_star, T.apply_coord]

/-- An element of `M` moves from the second entry of a pair to the first. -/
theorem vec_rep (ξ : T.boundedVectors X) (m : M.toStarSubalgebra) (w : S.space) :
    D.vec S ξ (S.rep m w) = D.vec S
      (T.boundedVectorsComp (X.left (star m)) (ConnesFusion.left_comp_right X (star m)) ξ) w :=
  D.eq_of_inner_vec S fun ζ v => by
    rw [inner_vec, inner_vec, D.pair_mul_left (m := star m) (ξ := ζ) (ζ := ξ)
      (ζ' := T.boundedVectorsComp (X.left (star m)) (ConnesFusion.left_comp_right X (star m)) ξ)
      rfl, star_star,
      map_mul, mul_apply_eq_comp]

/-- The image of a cyclic separating vector is cyclic. -/
theorem dense_leftRep_standardVector {Ω : S.space} (hΩ : IsCyclicSeparating S.algebra Ω) :
    Dense ((fun x : D.Space T S →L[ℂ] D.Space T S => x (D.vec S (standardVector U hU) Ω)) ''
      (IsNormalMap.range (D.leftRep T S) (D.isNormalMap_leftRep T S) : Set _)) := by
  let L : N.toStarSubalgebra →ₗ[ℂ] D.Space T S :=
    { toFun := fun n => D.leftRep T S n (D.vec S (standardVector U hU) Ω)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have key : ∀ ξ, D.vec S ξ Ω ∈ LinearMap.range L := fun ξ => ⟨star (T.coord U hU ξ), by
    show D.leftRep T S _ (D.vec S (standardVector U hU) Ω) = _
    rw [leftRep_vec, starAct_standardVector]⟩
  have hmem : ∀ ξ w, D.vec S ξ w ∈ (LinearMap.range L).topologicalClosure := by
    intro ξ w
    refine hΩ.dense.induction (P := fun w => D.vec S ξ w ∈ (LinearMap.range L).topologicalClosure)
      ?_ ((Submodule.isClosed_topologicalClosure _).preimage (D.conjVector S ξ).1.continuous) w
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, rfl⟩ := IsNormalMap.mem_range.1 ha
    rw [D.vec_rep S]
    exact Submodule.le_topologicalClosure _ (key _)
  have htop : ∀ v, v ∈ (LinearMap.range L).topologicalClosure := fun v =>
    (D.denseRange_total T S).induction_on v (Submodule.isClosed_topologicalClosure _) fun f => by
      rw [total_eq_sum]
      exact Submodule.sum_mem _ fun ξ _ => hmem ξ _
  refine Dense.mono (s₁ := (LinearMap.range L : Set (D.Space T S))) ?_ fun v => htop v
  rintro _ ⟨n, rfl⟩
  exact ⟨_, IsNormalMap.mem_range.2 ⟨n, rfl⟩, rfl⟩

/-- The image of a cyclic separating vector is separating, also for `N` itself. -/
theorem eq_zero_of_leftRep_standardVector {Ω : S.space} (hΩ : IsCyclicSeparating S.algebra Ω)
    {n : N.toStarSubalgebra} (h : D.leftRep T S n (D.vec S (standardVector U hU) Ω) = 0) :
    n = 0 := by
  set ξ := starAct n (standardVector U hU) with hξ
  have hzero : ∀ w, D.vec S ξ w = 0 := by
    intro w
    refine hΩ.dense_commutant.induction (P := fun w => D.vec S ξ w = 0) ?_
      (isClosed_eq (D.conjVector S ξ).1.continuous continuous_const) w
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hb
    rw [← rightRep_vec, hξ, ← leftRep_vec, h, map_zero]
  have hp : S.rep (D.pair ξ ξ) = 0 := ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [← D.inner_vec S ξ ξ v w, hzero, hzero, inner_zero_left, zero_apply, inner_zero_right]
  have hp' : D.pair ξ ξ = 0 := S.rep_injective (hp.trans (map_zero _).symm)
  have h₀ : ContinuousLinearMap.adjoint ξ.1 = 0 := ContinuousLinearMap.ext fun x => by
    have := D.norm_sum_adjoint_sq_le (fun _ : Unit => ξ) fun _ => x
    simp only [Finset.univ_unique, Finset.sum_singleton, hp', map_zero, zero_apply,
      inner_zero_right, Complex.zero_re, mul_zero] at this
    simpa using norm_le_zero_iff.1 (not_lt.1 fun hlt => (pow_pos hlt 2).not_ge this)
  have h₁ : ξ.1 = 0 := by
    rw [← ContinuousLinearMap.adjoint_adjoint ξ.1, h₀, map_zero]
  refine star_eq_zero.1 (T.rep_injective ?_)
  rw [map_zero]
  refine ContinuousLinearMap.ext fun v => U.injective ?_
  rw [zero_apply, map_zero]
  exact congrArg (fun A : T.space →L[ℂ] X.space => A v) h₁

include hU in
/-- **The conjugate bimodule is the standard space.** -/
theorem exists_unitary_conjugate [TopologicalSpace.SeparableSpace H] :
    ∃ W : T.space ≃ₗᵢ[ℂ] (D.conjugate T S).space,
      (∀ n v, W (T.rep n v) = (D.conjugate T S).left n (W v)) ∧
      ∀ m v, W ((T.right (T.unitaryHom U hU m)).unop v) =
        ((D.conjugate T S).right m).unop (W v) := by
  obtain ⟨Ω, hΩc, hΩ⟩ := S.exists_isCyclicSeparating
  let e := D.vec S (standardVector U hU)
  let Ω' : D.Space T S := e Ω
  let R := IsNormalMap.range (D.leftRep T S) (D.isNormalMap_leftRep T S)
  have hinj : Function.Injective (D.leftRep T S) := fun a b h => sub_eq_zero.1 <|
    D.eq_zero_of_leftRep_standardVector S U hU hΩ (by rw [map_sub, h, sub_self, zero_apply])
  have hΩ' : IsCyclicSeparating R Ω' :=
    IsCyclicSeparating.of_separating (D.dense_leftRep_standardVector S U hU hΩ) fun x hx hx0 => by
      obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 hx
      rw [D.eq_zero_of_leftRep_standardVector S U hU hΩ hx0, map_zero]
  have hb : Function.Bijective
      (IsNormalMap.toRange (D.leftRep T S) (D.isNormalMap_leftRep T S)).toStarAlgHom :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective _ _⟩
  obtain ⟨W', hW, -, hWr, -⟩ :=
    T.exists_unitary (hΩ'.standardForm.pullback _ hb)
  let W : T.space ≃ₗᵢ[ℂ] D.Space T S := W'
  refine ⟨W, fun n v => hW n v, fun m v => ?_⟩
  refine (hWr _ v).trans ?_
  -- both operators commute with `N`, so it suffices to compare them at `Ω'`
  let v₁ : S.space →L[ℂ] D.Space T S := (D.conjVector S (standardVector U hU)).1
  set φ := T.unitaryHom U hU with hφ
  have hv : ∀ m : M.toStarSubalgebra, v₁ (S.rep m Ω) = D.leftRep T S (φ m) Ω' := fun m => by
    show D.vec S _ (S.rep m Ω) = D.leftRep T S (φ m) (D.vec S _ Ω)
    rw [D.vec_rep S, leftRep_vec]
    refine congrArg (fun ξ => D.vec S ξ Ω) (Subtype.ext <| ContinuousLinearMap.ext fun v => ?_)
    show X.left (star m) (U v) = U (T.rep (star (φ m)) v)
    rw [← map_star φ.toStarAlgHom]
    exact (T.rep_unitaryHom U hU (star m) v).symm
  have hv' : ∀ n : N.toStarSubalgebra, ContinuousLinearMap.adjoint v₁ (D.leftRep T S n Ω') =
      S.rep (D.pair (standardVector U hU) (starAct n (standardVector U hU))) Ω := fun n =>
    ext_inner_left ℂ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      show ⟪D.vec S _ w, D.leftRep T S n (D.vec S _ Ω)⟫_ℂ = _
      rw [leftRep_vec, inner_vec]
  have hJ : ∀ x, v₁ (S.J x) = hΩ'.subspace.J (v₁ x) := fun x => by
    rw [S.J_eq_modular hΩc hΩ]
    refine hΩ.map_J hΩ' (fun a ha has => ?_) (fun b hb' hbs => ?_) x
    · obtain ⟨m, rfl⟩ := IsNormalMap.mem_range.1 ha
      rw [hv]
      refine hΩ'.apply_mem_subspace (IsNormalMap.mem_range.2 ⟨_, rfl⟩) ?_
      rw [IsSelfAdjoint, ← map_star, ← map_star φ.toStarAlgHom,
        S.rep_injective ((map_star S.rep m).trans has.star_eq)]
    · obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 hb'
      rw [hv']
      refine hΩ.apply_mem_subspace (IsNormalMap.mem_range.2 ⟨_, rfl⟩) ?_
      have hn : star n = n := hinj ((map_star (D.leftRep T S) n).trans hbs.star_eq)
      rw [IsSelfAdjoint, ← map_star, star_pair, pair_starAct, hn]
  have hop : ((D.conjugate T S).right m).unop =
      (hΩ'.rightAction ⟨D.leftRep T S (φ m), IsNormalMap.mem_range.2 ⟨_, rfl⟩⟩).unop := by
    refine hΩ'.commutant.ext (mem_commutant_iff.2 fun g hg => ?_) ?_ ?_
    · obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 hg
      exact (D.conjugate T S).left_right_comm n m
    · exact hΩ'.conjOp_mem_commutant (star_mem (IsNormalMap.mem_range.2 ⟨_, rfl⟩))
    · rw [hΩ'.rightAction_apply, hΩ'.J_self]
      show (D.rightRep T S m).unop (D.vec S _ Ω) = hΩ'.subspace.J (star (D.leftRep T S (φ m)) Ω')
      rw [← map_star (D.leftRep T S), ← map_star φ.toStarAlgHom, ← hv, ← hJ, rightRep_vec,
        S.right_apply, S.J_of_mem_cone Ω hΩc]
      rfl
  exact (congrArg (fun A : D.Space T S →L[ℂ] D.Space T S => A (W v)) hop).symm

include D hU in
/-- **An adjoint on the standard space.** With the left action of `N` and the right action of `M`
through `φ`, the standard space of `N` is adjoint to `X`. -/
theorem nonempty_adjunction_standard [TopologicalSpace.SeparableSpace H] :
    Nonempty (Adjunction S T X (T.toBimodule.pullRight (T.unitaryHom U hU))) := by
  obtain ⟨W, hWl, hWr⟩ := D.exists_unitary_conjugate S U hU
  obtain ⟨a⟩ := D.nonempty_adjunction S T
  refine a.nonempty_congr W.symm (fun n v => W.injective ?_) fun m v => W.injective ?_
  · exact (W.apply_symm_apply _).trans
      ((congrArg _ (W.apply_symm_apply v).symm).trans (hWl n (W.symm v)).symm)
  · exact (W.apply_symm_apply _).trans
      ((congrArg _ (W.apply_symm_apply v).symm).trans (hWr m (W.symm v)).symm)

end Bimodule.IndexExpectation

end VonNeumannAlgebra
