/-
Symplectic subvarieties of `T*G` as smooth subvarieties with a nondegenerate restricted form.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SmoothPoints
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticQuotient
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.TangentRepresentatives
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Split
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.StatementNotions.CotangentPoints
import Canon.Lemmas.StatementNotions.SliceVariety

/-!
# The restricted symplectic form

A tangent vector of `T*G ≅ G × 𝔤*` at `(g, ν)` is a pair `(ξ, α)`, of a left-invariant field on the
group and a linear form on its Lie algebra.  The canonical symplectic form is
`ω((ξ, α), (ξ', α')) = α ξ' - α' ξ - ν ⁅ξ, ξ'⁆`.  A subvariety is symplectic if it is smooth and the
restriction of `ω` to its tangent spaces is nondegenerate.

## Main definitions

* `StatementNotions.IsDerivativeAlong`: the derivative of functions along a tangent vector.
* `StatementNotions.tangentDirections`: the Zariski tangent space of a subvariety.

## Main results

* `StatementNotions.exists_isDerivativeAlong_bracket`: the bracket of `T*G` is that of `ω`.
* `StatementNotions.exists_points_eq_iff_smooth_and_nondegenerate`: the `SymplecticSubvariety`s are
  the smooth closed subvarieties, stable under left translations, on which `ω` is nondegenerate.
* `StatementNotions.SymplecticSubvariety.exists_isDerivativeAlong_restrict_bracket`: their bracket is
  that of the restriction of `ω`.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra WithConv
open FurtherTheory.GinzburgKazhdan GarsideBaxter.MooreTachikawa
open scoped TensorProduct

namespace StatementNotions

variable {G : ComplexAlgebraicGroup}

/-- The linear form `D` is the derivative of functions on `T*G ≅ G × 𝔤*` at the point `y = (g, ν)`
along the tangent vector `v = (ξ, α)`: a derivation at `y` that takes a function on the group to its
derivative along the left-invariant field of `ξ` and an element `η` of `𝔤` to `α η`. -/
structure IsDerivativeAlong (y : G.Point × Module.Dual ℂ G.LieAlg)
    (v : G.LieAlg × Module.Dual ℂ G.LieAlg) (D : G.CotangentFunctions →ₗ[ℂ] ℂ) : Prop where
  map_mul : ∀ a b, D (a * b) = cotangentEval y.1 y.2 a * D b + D a * cotangentEval y.1 y.2 b
  map_baseFunction : ∀ f, D (baseFunction f) = PointDerivation.toForm ℂ G.functions v.1
    (leftShift y.1 f)
  map_fibreFunction : ∀ η, D (fibreFunction η) = v.2 η

/-- The Zariski tangent space at `y` of a subvariety `Y` of `T*G`: the vectors along which the
functions that vanish on `Y` have derivative zero. -/
def tangentDirections (Y : Set (G.Point × Module.Dual ℂ G.LieAlg))
    (y : G.Point × Module.Dual ℂ G.LieAlg) : Set (G.LieAlg × Module.Dual ℂ G.LieAlg) :=
  {v | ∃ D, IsDerivativeAlong y v D ∧ ∀ x, (∀ y' ∈ Y, cotangentEval y'.1 y'.2 x = 0) → D x = 0}

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
  {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} {y : G.Point × Module.Dual ℂ G.LieAlg}
  {v : G.LieAlg × Module.Dual ℂ G.LieAlg} {D : G.CotangentFunctions →ₗ[ℂ] ℂ}

namespace IsDerivativeAlong

/-- A tangent vector is zero if and only if the derivative along it is. -/
theorem eq_zero_iff (h : IsDerivativeAlong y v D) : v = 0 ↔ D = 0 := by
  refine ⟨fun hv ↦ eq_zero_of_leibniz _ h.map_mul adjoin_cotangentFunctions ?_, fun hD ↦
    Prod.ext (PointDerivation.ext fun f ↦ ?_) (LinearMap.ext fun η ↦ ?_)⟩
  · rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · rw [h.map_baseFunction, hv]
      simp
    · rw [h.map_fibreFunction, hv]
      rfl
  · have h1 := h.map_baseFunction (leftShift (pointInv y.1) f)
    rw [← AlgHom.comp_apply (leftShift _), leftShift_comp_leftShift, toConv_pointInv,
      inv_mul_cancel, leftShift_one, hD] at h1
    exact h1.symm
  · rw [← h.map_fibreFunction, hD]
    rfl

/-- Derivatives along a linear combination of tangent vectors. -/
theorem smul_add_smul {v' : G.LieAlg × Module.Dual ℂ G.LieAlg} {D' : G.CotangentFunctions →ₗ[ℂ] ℂ}
    (h : IsDerivativeAlong y v D) (h' : IsDerivativeAlong y v' D') (c c' : ℂ) :
    IsDerivativeAlong y (c • v + c' • v') (c • D + c' • D') where
  map_mul a b := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h.map_mul, h'.map_mul, smul_eq_mul]
    ring
  map_baseFunction f := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h.map_baseFunction, h'.map_baseFunction,
      Prod.fst_add, Prod.smul_fst, map_add, map_smul]
  map_fibreFunction η := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h.map_fibreFunction, h'.map_fibreFunction,
      Prod.snd_add, Prod.smul_snd]

/-- The derivative along a tangent vector is unique. -/
theorem unique {D' : G.CotangentFunctions →ₗ[ℂ] ℂ} (h : IsDerivativeAlong y v D)
    (h' : IsDerivativeAlong y v D') : D = D' := by
  have h1 := (h.smul_add_smul h' 1 (-1)).eq_zero_iff.1 (by simp)
  rwa [one_smul, neg_one_smul, add_neg_eq_zero] at h1

end IsDerivativeAlong

/-- **The Hamiltonian vector of a function.** The bracket with a function on `T*G` is, at a point,
the derivative along the vector that is paired with it by the canonical symplectic form. -/
theorem exists_isDerivativeAlong_bracket (hT : T.IsCotangentTrivialization e)
    (x : G.CotangentFunctions) (y : G.Point × Module.Dual ℂ G.LieAlg) :
    ∃ v, IsDerivativeAlong y v ((cotangentEval y.1 y.2).toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ
        T.poisson.bracket (e x) ∘ₗ e.toLinearMap) ∧
      ∀ w D, IsDerivativeAlong y w D → v.2 w.1 - w.2 v.1 - y.2 ⁅v.1, w.1⁆ = D x := by
  let χ := cotangentEval y.1 y.2
  let H (x : G.CotangentFunctions) : G.CotangentFunctions →ₗ[ℂ] ℂ :=
    χ.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ T.poisson.bracket (e x) ∘ₗ e.toLinearMap
  have hH (x x' : G.CotangentFunctions) : H x x' = χ (e.symm (T.poisson.bracket (e x) (e x'))) :=
    rfl
  have hmul (x a b : G.CotangentFunctions) : H x (a * b) = χ a * H x b + H x a * χ b := by
    simp only [hH, map_mul, T.poisson.leibniz, map_add, e.symm_apply_apply]
    ring
  have hswap (x x' : G.CotangentFunctions) : H x x' = -H x' x := by
    rw [hH, T.poisson.bracket_swap, map_neg, map_neg, hH]
  have hx : x ∈ Algebra.adjoin ℂ
      (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G))) := by
    rw [adjoin_cotangentFunctions]
    exact Algebra.mem_top
  change ∃ v, IsDerivativeAlong y v (H x) ∧ _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨φ, rfl⟩ | ⟨ζ, rfl⟩ := hx
    · refine ⟨(0, (PointDerivation.toForm ℂ G.functions).flip (leftShift y.1 φ)),
        ⟨hmul _, fun f ↦ ?_, fun η ↦ ?_⟩, fun w D hD ↦ ?_⟩
      · simp [hH, hT.bracket_base]
      · have h1 : T.poisson.bracket (e (fibreFunction η)) (e (baseFunction φ)) =
            -e (baseFunction (PointDerivation.leftInvariant η φ)) := hT.bracket_fibre_base η φ
        rw [hswap, hH, h1]
        simp [χ, apply_leftInvariant]
      · simp [hD.map_baseFunction]
    · refine ⟨(-ζ, -y.2 ∘ₗ LieAlgebra.ad ℂ G.LieAlg ζ), ⟨hmul _, fun f ↦ ?_, fun η ↦ ?_⟩,
        fun w D hD ↦ ?_⟩
      · have h1 : T.poisson.bracket (e (fibreFunction ζ)) (e (baseFunction f)) =
            -e (baseFunction (PointDerivation.leftInvariant ζ f)) := hT.bracket_fibre_base ζ f
        rw [hH, h1]
        simp [χ, apply_leftInvariant]
      · simp [hH, χ, hT.bracket_fibre]
      · rw [hD.map_fibreFunction, neg_lie, map_neg, map_neg]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
        ring
  | algebraMap r =>
    have h1 (x) : H (algebraMap ℂ _ r) x = 0 := by
      rw [hH, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        (HamiltonianAction.bracket_one _ _).1, smul_zero, map_zero, map_zero]
    refine ⟨0, ⟨hmul _, fun f ↦ (h1 _).trans ?_, fun η ↦ (h1 _).trans ?_⟩, fun w D hD ↦ ?_⟩
    · simp
    · simp
    · have h2 := hD.map_mul 1 1
      rw [mul_one, map_one χ, one_mul, mul_one, left_eq_add] at h2
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h2]
      simp
  | add x x' _ _ hx hx' =>
    obtain ⟨v, hv, hvw⟩ := hx
    obtain ⟨v', hv', hvw'⟩ := hx'
    refine ⟨(1 : ℂ) • v + (1 : ℂ) • v', ?_, fun w D hD ↦ ?_⟩
    · convert hv.smul_add_smul hv' 1 1 using 1
      ext x
      simp [H]
    · rw [map_add, ← hvw w D hD, ← hvw' w D hD]
      simp
      ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨v, hv, hvw⟩ := hx
    obtain ⟨v', hv', hvw'⟩ := hx'
    refine ⟨χ x • v' + χ x' • v, ?_, fun w D hD ↦ ?_⟩
    · convert hv'.smul_add_smul hv (χ x) (χ x') using 1
      refine LinearMap.ext fun z ↦ ?_
      rw [hswap, hmul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hswap x',
        hswap x]
      simp
      ring
    · rw [hD.map_mul, ← hvw w D hD, ← hvw' w D hD]
      simp
      ring

/-- The functions on `T*G` are smooth, and their bracket is nondegenerate at every point. -/
theorem smooth_and_isNondegenerateAt (hT : T.IsCotangentTrivialization e) :
    Algebra.Smooth ℂ T.carrier ∧
      ∀ (m : Ideal T.carrier) [m.IsMaximal], T.poisson.IsNondegenerateAt m := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  let P := MvPolynomial (Fin (Module.finrank ℂ G.LieAlg)) ℂ
  have : Algebra.Smooth ℂ P := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth ℂ (G.functions ⊗[ℂ] P) := .comp ℂ G.functions _
  have hs : Algebra.Smooth ℂ T.carrier := .of_equiv ((Algebra.TensorProduct.congr AlgEquiv.refl
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ G.LieAlg)).symm).trans e)
  have := (Algebra.smooth_iff_isRegularRing ℂ T.carrier).1 hs
  have : IsReduced T.carrier := Algebra.Smooth.isReduced_of_field ℂ
  exact ⟨hs, fun m _ ↦ (isHolonomic_cotangent hT).isHolomorphicSymplecticVariety.nondegenerate m
    inferInstance⟩

/-- The characters of the functions on `T*G` are the values at its points. -/
theorem exists_eq_cotangentEval (χ : G.CotangentFunctions →ₐ[ℂ] ℂ) :
    ∃ y : G.Point × Module.Dual ℂ G.LieAlg, χ = cotangentEval y.1 y.2 :=
  ⟨(χ.comp Algebra.TensorProduct.includeLeft,
    { toFun := fun η ↦ χ (fibreFunction η)
      map_add' := fun η η' ↦ by simp [fibreFunction, TensorProduct.tmul_add]
      map_smul' := fun c η ↦ by simp [fibreFunction] }),
    cotangentFunctions_algHom_ext (fun φ ↦ Eq.symm (by rw [cotangentEval_baseFunction]; rfl))
      fun η ↦ Eq.symm (by rw [cotangentEval_fibreFunction]; rfl)⟩

variable {Y : Set (G.Point × Module.Dual ℂ G.LieAlg)}

/-- The functions that vanish on a set of points. -/
theorem mem_iInf_ker_iff {x : G.CotangentFunctions} :
    x ∈ ⨅ y ∈ Y, RingHom.ker (cotangentEval y.1 y.2) ↔ ∀ y ∈ Y, cotangentEval y.1 y.2 x = 0 := by
  simp only [Submodule.mem_iInf, RingHom.mem_ker]

namespace SymplecticSubvariety

variable (X : SymplecticSubvariety G)

/-- Functions restrict onto the functions on a symplectic subvariety. -/
theorem restrict_surjective : Function.Surjective X.restrict :=
  fun f ↦ (X.exists_extension f).imp fun _ h ↦ h.1

/-- A symplectic subvariety is smooth. -/
theorem smooth_functions : Algebra.Smooth ℂ X.functions.carrier := by
  have ⟨hs, hn⟩ := smooth_and_isNondegenerateAt X.isCotangentTrivialization
  have : Algebra.FiniteType ℂ X.functions.carrier := .of_surjective X.restrict X.restrict_surjective
  refine PoissonAlgebra.smooth_of_isNondegenerateAt (P := X.functions.poisson) fun m _ f hf h ↦ ?_
  have := Ideal.comap_isMaximal_of_surjective X.restrict X.restrict_surjective (K := m)
  obtain ⟨a, rfl, ha⟩ := X.exists_extension f
  have h1 := hn (m.comap X.restrict) a hf fun b ↦ by rw [Ideal.mem_comap, ha]; exact h _
  have h2 := Ideal.mem_map_of_mem X.restrict h1
  rwa [Ideal.map_pow, Ideal.map_comap_of_surjective _ X.restrict_surjective] at h2

/-- Left translations preserve a symplectic subvariety. -/
theorem mul_mem_points (k : PointGroup G) {y : G.Point × Module.Dual ℂ G.LieAlg}
    (hy : y ∈ X.points) : ((k * toConv y.1).ofConv, y.2) ∈ X.points := by
  obtain ⟨I, hI⟩ := X.isClosed
  rw [hI]
  intro x hx
  have h0 : X.restrict (X.trivialization x) = 0 := (X.restrict_eq_zero_iff x).2 fun y hy ↦ by
    rw [hI] at hy
    exact hy x hx
  let a : HamiltonianAction X.cotangent.poisson G := X.cotangent.action (.inl ())
  have h1 : X.restrict (a.act (k⁻¹).ofConv (X.trivialization x)) = 0 :=
    (X.restrict_act _ _).trans ((congrArg _ h0).trans (map_zero _))
  have h2 := (X.restrict_eq_zero_iff (X.trivialization.symm (a.act (k⁻¹).ofConv
    (X.trivialization x)))).1 ((congrArg X.restrict (X.trivialization.apply_symm_apply _)).trans h1)
    y hy
  have h3 := (cotangentEval_act_left X.isCotangentTrivialization (k⁻¹).ofConv y.1 y.2
    (X.trivialization x)).symm.trans h2
  rwa [X.trivialization.symm_apply_apply, toConv_ofConv, inv_inv] at h3

/-- **The bracket of a symplectic subvariety is that of the restricted form.**  At a point `y` the
bracket with the restriction of `x` is the derivative along the tangent vector `v` that the
canonical symplectic form pairs with every tangent vector `w` to the derivative of `x` along `w`. -/
theorem exists_isDerivativeAlong_restrict_bracket (hy : y ∈ X.points) (x : G.CotangentFunctions) :
    ∃ v ∈ tangentDirections X.points y, ∃ D, IsDerivativeAlong y v D ∧
      (∀ w ∈ tangentDirections X.points y, ∀ D', IsDerivativeAlong y w D' →
        v.2 w.1 - w.2 v.1 - y.2 ⁅v.1, w.1⁆ = D' x) ∧
      ∀ x' x'', X.restrict (X.trivialization x'') = X.functions.poisson.bracket
        (X.restrict (X.trivialization x)) (X.restrict (X.trivialization x')) →
          cotangentEval y.1 y.2 x'' = D x' := by
  obtain ⟨a, ha, hab⟩ := X.exists_extension (X.restrict (X.trivialization x))
  obtain ⟨a, rfl⟩ := X.trivialization.surjective a
  obtain ⟨v, hv, hvω⟩ := exists_isDerivativeAlong_bracket X.isCotangentTrivialization a y
  refine ⟨v, ⟨_, hv, fun b hb ↦ (X.restrict_eq_zero_iff _).1 ((congrArg X.restrict
    (X.trivialization.apply_symm_apply _)).trans ((hab _).trans ((congrArg _
      ((X.restrict_eq_zero_iff b).2 hb)).trans (map_zero _)))) y hy⟩, _, hv,
    fun w ⟨D, hD, hD0⟩ D' hD' ↦ ?_, fun x' x'' h ↦ ?_⟩
  · rw [hvω w D' hD', hD'.unique hD, ← sub_eq_zero, ← map_sub]
    exact hD0 _ ((X.restrict_eq_zero_iff _).1 (by rw [map_sub, map_sub, ha, sub_self]))
  · rw [← sub_eq_zero]
    refine (map_sub _ _ _).symm.trans ((X.restrict_eq_zero_iff _).1 ?_ y hy)
    rw [map_sub, map_sub, h, sub_eq_zero]
    exact ((congrArg X.restrict (X.trivialization.apply_symm_apply _)).trans (hab _)).symm

end SymplecticSubvariety

/-- The sets of points of symplectic subvarieties, in terms of the Zariski tangent spaces. -/
private theorem exists_points_eq_iff_tangentDirections :
    (∃ X : SymplecticSubvariety G, X.points = Y) ↔
      (∃ I : Set G.CotangentFunctions, Y = {y | ∀ x ∈ I, cotangentEval y.1 y.2 x = 0}) ∧
      (∀ k : PointGroup G, ∀ y ∈ Y, ((k * toConv y.1).ofConv, y.2) ∈ Y) ∧
      Algebra.Smooth ℂ (G.CotangentFunctions ⧸ ⨅ y ∈ Y, RingHom.ker (cotangentEval y.1 y.2)) ∧
      ∀ y ∈ Y, ∀ v ∈ tangentDirections Y y,
        (∀ w ∈ tangentDirections Y y, v.2 w.1 - w.2 v.1 - y.2 ⁅v.1, w.1⁆ = 0) → v = 0 := by
  refine ⟨?_, fun ⟨hY, hst, hsm, hnd⟩ ↦ ?_⟩
  · rintro ⟨X, rfl⟩
    refine ⟨X.isClosed, fun k y ↦ X.mul_mem_points k, ?_, fun y hy v ⟨D, hD, hD0⟩ h ↦
      hD.eq_zero_iff.2 (LinearMap.ext fun x ↦ ?_)⟩
    · have := X.smooth_functions
      let r : G.CotangentFunctions →ₐ[ℂ] X.functions.carrier :=
        X.restrict.comp X.trivialization.toAlgHom
      have hr : Function.Surjective r := X.restrict_surjective.comp X.trivialization.surjective
      refine .of_equiv ((Ideal.quotientKerAlgEquivOfSurjective hr).symm.trans
        (Ideal.quotientEquivAlgOfEq ℂ (Ideal.ext fun x ↦ ?_)))
      rw [mem_iInf_ker_iff]
      exact X.restrict_eq_zero_iff x
    · obtain ⟨w, hw, -, -, hwD, -⟩ := X.exists_isDerivativeAlong_restrict_bracket hy x
      rw [← hwD v ⟨D, hD, hD0⟩ D hD, LinearMap.zero_apply, ← neg_eq_zero, ← h w hw, ← lie_skew v.1,
        map_neg]
      ring
  · have := smooth_of_charZero (k := ℂ) (H := G.functions)
    obtain ⟨T, ⟨e, hT⟩, hfin⟩ := exists_isCotangent_of_smooth G
    obtain ⟨hs, hn⟩ := smooth_and_isNondegenerateAt hT
    have : IsNoetherianRing T.carrier := Algebra.FiniteType.isNoetherianRing ℂ _
    let K : Ideal G.CotangentFunctions := ⨅ y ∈ Y, RingHom.ker (cotangentEval y.1 y.2)
    let I : Ideal T.carrier := K.map e
    have hI (a : T.carrier) : a ∈ I ↔ ∀ y ∈ Y, cotangentEval y.1 y.2 (e.symm a) = 0 := by
      rw [← mem_iInf_ker_iff, Ideal.mem_map_of_equiv e]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (e.symm_apply_apply x).symm ▸ hx,
        fun h ↦ ⟨_, h, e.apply_symm_apply a⟩⟩
    have : Algebra.Smooth ℂ (T.carrier ⧸ I) :=
      .of_equiv (A := G.CotangentFunctions ⧸ K) (Ideal.quotientEquivAlg K I e rfl)
    have htan := T.poisson.exists_sub_mem_and_bracket_mem (I := I) fun m _ hIm f hf h ↦ by
      obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
      obtain ⟨y, hχ⟩ := exists_eq_cotangentEval (χ.comp e.toAlgHom)
      replace hχ (a) : cotangentEval y.1 y.2 (e.symm a) = χ a := by
        rw [← hχ]
        exact congrArg χ (e.apply_symm_apply a)
      have hy : y ∈ Y := by
        obtain ⟨J, hJ⟩ := hY
        rw [hJ]
        intro x hx
        rw [← e.symm_apply_apply x, hχ]
        refine hIm ((hI _).2 fun y' hy' ↦ ?_)
        rw [hJ] at hy'
        rw [e.symm_apply_apply]
        exact hy' x hx
      obtain ⟨v, hv, hvω⟩ := exists_isDerivativeAlong_bracket hT (e.symm f) y
      rw [e.apply_symm_apply] at hv
      have hv0 := hnd y hy v ⟨_, hv, fun x hx ↦ (hχ _).trans (h (e x) ((hI (e x)).2 (by
        rwa [e.symm_apply_apply])))⟩ fun w ⟨D, hD, hD0⟩ ↦ (hvω w D hD).trans (hD0 _ ((hI f).1 hf))
      refine Ideal.mem_mul_of_mem_sq ℂ hIm hf (pow_two (RingHom.ker χ) ▸
        hn (RingHom.ker χ) f (hIm hf) fun b ↦ ?_)
      have h1 := LinearMap.congr_fun (hv.eq_zero_iff.1 hv0) (e.symm b)
      rw [← e.apply_symm_apply b]
      exact (hχ _).symm.trans h1
    let aL : HamiltonianAction T.poisson G := T.action (.inl ())
    have hstable (g : G.Point) (a : T.carrier) (ha : a ∈ I) : aL.act g a ∈ I := by
      refine (hI (aL.act g a)).2 fun y hy ↦ ?_
      have h1 := (hI a).1 ha _ (hst (toConv g)⁻¹ y hy)
      exact (cotangentEval_act_left hT g y.1 y.2 a).trans h1
    obtain ⟨Q, d, hQ, hact, hμ⟩ := aL.exists_restriction I hstable htan
    let Z : HamiltonianAlgebra fun _ : Unit ↦ G :=
      { carrier := T.carrier ⧸ I
        poisson := Q
        action := fun _ ↦ d
        act_comm := fun i j h ↦ absurd (Subsingleton.elim i j) h
        act_comoment := fun i j h ↦ absurd (Subsingleton.elim i j) h }
    refine (IsCotangentRestriction.exists_symplecticSubvariety (Z := Z) ⟨T, e,
      Ideal.Quotient.mkₐ ℂ I, hT, fun x ↦ ?_, fun z ↦ ?_, fun g a ↦ (hact g a).symm,
      fun ξ ↦ (hμ ξ).symm⟩ hY).imp fun _ h ↦ h.1
    · refine Ideal.Quotient.eq_zero_iff_mem.trans ((hI _).trans ?_)
      rw [e.symm_apply_apply]
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha, ha'⟩ := htan z
      exact ⟨a, Ideal.Quotient.eq.2 ha, fun b ↦ (hQ a ha' b).trans
        (congrArg (fun c ↦ Q.bracket c _) (Ideal.Quotient.eq.2 ha))⟩

/-- **The symplectic subvarieties of `T*G`** that are stable under left translations.  A set `Y` of
points of `T*G ≅ G × 𝔤*` is the set of points of one exactly when it is closed, stable under left
translations and smooth, and the canonical symplectic form
`ω((ξ, α), (ξ', α')) = α ξ' - α' ξ - ν ⁅ξ, ξ'⁆` is nondegenerate on the tangent space `T` of `Y` at
each of its points `(g, ν)`: the vectors `(ξ, α)`, of a left-invariant field on the group and a
linear form on its Lie algebra, along which the functions that vanish on `Y` have derivative `0`.
-/
theorem exists_points_eq_iff_smooth_and_nondegenerate :
    (∃ X : SymplecticSubvariety G, X.points = Y) ↔
      (∃ I : Set G.CotangentFunctions, Y = {y | ∀ x ∈ I, cotangentEval y.1 y.2 x = 0}) ∧
      (∀ k : PointGroup G, ∀ y ∈ Y, ((k * toConv y.1).ofConv, y.2) ∈ Y) ∧
      Algebra.Smooth ℂ (G.CotangentFunctions ⧸ ⨅ y ∈ Y, RingHom.ker (cotangentEval y.1 y.2)) ∧
      ∀ y ∈ Y, ∀ T : Set (G.LieAlg × Module.Dual ℂ G.LieAlg),
        (∀ v, v ∈ T ↔ ∃ D : G.CotangentFunctions →ₗ[ℂ] ℂ,
          (∀ a b, D (a * b) = cotangentEval y.1 y.2 a * D b + D a * cotangentEval y.1 y.2 b) ∧
          (∀ f, D (baseFunction f) =
            PointDerivation.toForm ℂ G.functions v.1 (leftShift y.1 f)) ∧
          (∀ η, D (fibreFunction η) = v.2 η) ∧
          ∀ x, (∀ y' ∈ Y, cotangentEval y'.1 y'.2 x = 0) → D x = 0) →
        ∀ v ∈ T, (∀ w ∈ T, v.2 w.1 - w.2 v.1 - y.2 ⁅v.1, w.1⁆ = 0) → v = 0 := by
  have hT (y : G.Point × Module.Dual ℂ G.LieAlg) (v : G.LieAlg × Module.Dual ℂ G.LieAlg) :
      v ∈ tangentDirections Y y ↔ ∃ D : G.CotangentFunctions →ₗ[ℂ] ℂ,
        (∀ a b, D (a * b) = cotangentEval y.1 y.2 a * D b + D a * cotangentEval y.1 y.2 b) ∧
        (∀ f, D (baseFunction f) = PointDerivation.toForm ℂ G.functions v.1 (leftShift y.1 f)) ∧
        (∀ η, D (fibreFunction η) = v.2 η) ∧
        ∀ x, (∀ y' ∈ Y, cotangentEval y'.1 y'.2 x = 0) → D x = 0 :=
    ⟨fun ⟨D, ⟨h₁, h₂, h₃⟩, h₄⟩ ↦ ⟨D, h₁, h₂, h₃, h₄⟩, fun ⟨D, h₁, h₂, h₃, h₄⟩ ↦
      ⟨D, ⟨h₁, h₂, h₃⟩, h₄⟩⟩
  rw [exists_points_eq_iff_tangentDirections]
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun y _ ↦
    ⟨fun h T hv ↦ ?_, fun h ↦ h _ (hT y)⟩)))
  rwa [Set.ext fun v ↦ (hv v).trans (hT y v).symm]

end StatementNotions
