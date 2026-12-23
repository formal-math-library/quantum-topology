/-
The product of a group with a Kostant slice and the restricted symplectic form.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Poisson
import Canon.Lemmas.StatementNotions.SymplecticSubvariety.RestrictedForm

/-!
# The symplectic form of `G × S`

At a point `(g, ν)` of `T*G ≅ G × 𝔤*` the tangent vectors of `G × S`, for an affine subspace `S` of
`𝔤*`, are the pairs `(ξ, α)` of an element of `𝔤` and a direction of `S`.  For a Kostant slice the
canonical symplectic form of `T*G` is nondegenerate on them, and the algebra of functions on `G × S`
has the bracket of this restricted form.

## Main results

* `StatementNotions.mem_tangentDirections_prod_iff`: the tangent spaces of `G × S`.
* `StatementNotions.isSliceBundle_iff_restrictedForm`: the Hamiltonian algebra of `G × S`.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra WithConv Polynomial
open FurtherTheory.GinzburgKazhdan
open scoped TensorProduct

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} {g : G.Point} {ν : Module.Dual ℂ G.LieAlg}

/-- The restriction of functions to `G × {ν}`. -/
def restrictBase (ν : Module.Dual ℂ G.LieAlg) : G.CotangentFunctions →ₐ[ℂ] G.functions :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ _) ((Algebra.ofId ℂ _).comp (SymmetricAlgebra.lift ν))
    fun _ _ ↦ Commute.all _ _

/-- The values of the restriction. -/
theorem apply_restrictBase (x : G.CotangentFunctions) :
    g (restrictBase ν x) = cotangentEval g ν x :=
  DFunLike.congr_fun (cotangentFunctions_algHom_ext (F := g.comp (restrictBase ν))
    (F' := cotangentEval g ν) (fun f ↦ by simp [restrictBase])
    fun η ↦ by simp [restrictBase, Algebra.ofId_apply]) x

/-- The restriction of functions to the line through `(g, ν)` in the direction `α`. -/
def restrictLine (g : G.Point) (ν α : Module.Dual ℂ G.LieAlg) : G.CotangentFunctions →ₐ[ℂ] ℂ[X] :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ _).comp g) (SymmetricAlgebra.lift
    (LinearMap.toSpanSingleton ℂ ℂ[X] X ∘ₗ α + Algebra.linearMap ℂ ℂ[X] ∘ₗ ν))
    fun _ _ ↦ Commute.all _ _

/-- The values of the restriction. -/
theorem eval_restrictLine (α : Module.Dual ℂ G.LieAlg) (x : G.CotangentFunctions) (t : ℂ) :
    (restrictLine g ν α x).eval t = cotangentEval g (t • α + ν) x :=
  DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (Polynomial.aeval t).comp (restrictLine g ν α)) (F' := cotangentEval g (t • α + ν))
    (fun f ↦ by simp [restrictLine, Algebra.ofId_apply])
    fun η ↦ by simp [restrictLine, mul_comm]) x

/-- The derivative along a tangent vector of `G × S`. -/
theorem exists_isDerivativeAlong (g : G.Point) (ν : Module.Dual ℂ G.LieAlg)
    (v : G.LieAlg × Module.Dual ℂ G.LieAlg) : ∃ D, IsDerivativeAlong (g, ν) v D ∧
      ∀ x, (∀ h, ∀ t : ℂ, cotangentEval h (t • v.2 + ν) x = 0) → D x = 0 := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  have h0 (x) : (restrictLine g ν v.2 x).coeff 0 = cotangentEval g ν x := by
    rw [coeff_zero_eq_eval_zero, eval_restrictLine, zero_smul, zero_add]
  refine ⟨PointDerivation.toForm ℂ G.functions v.1 ∘ₗ (leftShift g).toLinearMap ∘ₗ
    (restrictBase ν).toLinearMap + lcoeff ℂ 1 ∘ₗ (restrictLine g ν v.2).toLinearMap,
    ⟨fun a b ↦ ?_, fun f ↦ ?_, fun η ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have h1 (f : G.functions) : Coalgebra.counit (R := ℂ) (leftShift g f) = g f :=
      (apply_leftShift g (Bialgebra.counitAlgHom ℂ _) f).trans
        (congrArg (fun h : PointGroup G ↦ h.ofConv f) (mul_one (toConv g)))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      PointDerivation.toForm_mul, lcoeff_apply, mul_coeff_one, h0, h1, apply_restrictBase]
    ring
  · simp [restrictBase, restrictLine]
  · simp [restrictBase, restrictLine, Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]
  · have h1 : restrictBase ν x = 0 := eq_of_forall_point fun h ↦ by
      rw [apply_restrictBase, map_zero]
      simpa using hx h 0
    have h2 : restrictLine g ν v.2 x = 0 := Polynomial.funext fun t ↦ by
      rw [eval_restrictLine, hx, eval_zero]
    simp [h1, h2]

/-- **The tangent spaces of `G × S`** for an affine subspace `S`: a tangent vector `(ξ, α)` of `T*G`
is tangent to `G × S` exactly when `α` is a direction of `S`. -/
theorem mem_tangentDirections_prod_iff (S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)) (hν : ν ∈ S)
    {v : G.LieAlg × Module.Dual ℂ G.LieAlg} :
    v ∈ tangentDirections (Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg))) (g, ν) ↔
      v.2 ∈ S.direction := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  refine ⟨fun ⟨D, hD, h0⟩ ↦ by_contra fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨L, hL, hLS⟩ := Submodule.exists_le_ker_of_notMem hv
    obtain ⟨η, rfl⟩ := (Module.evalEquiv ℂ G.LieAlg).surjective L
    have h1 := hD.map_mul 1 1
    have h2 := h0 (fibreFunction η - algebraMap ℂ _ (ν η)) fun y hy ↦ by
      have h3 : (y.2 - ν) η = 0 := hLS (AffineSubspace.vsub_mem_direction hy.2 hν)
      rwa [map_sub, cotangentEval_fibreFunction, AlgHom.commutes]
    rw [map_one, one_mul, mul_one, one_mul, left_eq_add] at h1
    rw [map_sub, hD.map_fibreFunction, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
      sub_zero] at h2
    exact hL h2
  · obtain ⟨D, hD, h0⟩ := exists_isDerivativeAlong g ν v
    exact ⟨D, hD, fun x hx ↦ h0 x fun h t ↦ hx (h, t • v.2 + ν)
      ⟨trivial, AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hv) hν⟩⟩

variable {S : Set (Module.Dual ℂ G.LieAlg)} {Z : HamiltonianAlgebra fun _ : Unit ↦ G}

/-- A Kostant slice is an affine subspace. -/
theorem exists_affineSubspace_eq (hS : IsKostantSlice S) :
    ∃ A : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg), (A : Set (Module.Dual ℂ G.LieAlg)) = S := by
  obtain ⟨_, e, h, f, hehf, rfl⟩ := hS
  exact ⟨(slodowySlice hehf.1).map (killingForm ℂ G.LieAlg).toAffineMap, AffineSubspace.coe_map _ _⟩

/-- The vector that the restricted form pairs with the derivatives of a function is unique. -/
theorem SymplecticSubvariety.eq_of_forall_tangentDirections (X : SymplecticSubvariety G)
    {y : G.Point × Module.Dual ℂ G.LieAlg} (hy : y ∈ X.points)
    {v v' : G.LieAlg × Module.Dual ℂ G.LieAlg} (hv : v ∈ tangentDirections X.points y)
    (hv' : v' ∈ tangentDirections X.points y) (h : ∀ w ∈ tangentDirections X.points y,
      v.2 w.1 - w.2 v.1 - y.2 ⁅v.1, w.1⁆ = v'.2 w.1 - w.2 v'.1 - y.2 ⁅v'.1, w.1⁆) : v = v' := by
  obtain ⟨D, hD, h0⟩ := hv
  obtain ⟨D', hD', h0'⟩ := hv'
  have hu := hD.smul_add_smul hD' 1 (-1)
  have hu0 : (1 : ℂ) • v + (-1 : ℂ) • v' ∈ tangentDirections X.points y :=
    ⟨_, hu, fun x hx ↦ by simp [h0 x hx, h0' x hx]⟩
  have h1 := hu.eq_zero_iff.2 (LinearMap.ext fun x ↦ by
    obtain ⟨w, hw, -, -, hwD, -⟩ := X.exists_isDerivativeAlong_restrict_bracket hy x
    have h2 := h w hw
    rw [← hwD _ hu0 _ hu, LinearMap.zero_apply, ← lie_skew w.1]
    simp only [one_smul, neg_smul, Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg, map_add,
      map_neg, add_lie, neg_lie, LinearMap.add_apply, LinearMap.neg_apply]
    linear_combination -h2)
  rwa [one_smul, neg_one_smul, add_neg_eq_zero] at h1

/-- **The Hamiltonian algebra of `G × S`** for a Kostant slice `S`.  It consists of the functions on
`T*G ≅ G × 𝔤*`, restricted to `G × S`.  At a point `(g, ν)` the bracket `{x, x'}` is the derivative
of `x'` along the tangent vector `v` of `G × S` that the restriction of the canonical symplectic
form `ω((ξ, α), (ξ', α')) = α ξ' - α' ξ - ν ⁅ξ, ξ'⁆` pairs with each tangent vector `w` to the
derivative of `x` along `w`.  The group acts by left translations of the first factor, and the
moment map is `(g, ν) ↦ Ad*_g ν`. -/
theorem isSliceBundle_iff_restrictedForm : IsSliceBundle S Z ↔ IsKostantSlice S ∧
    ∃ r : G.CotangentFunctions →ₐ[ℂ] Z.carrier, Function.Surjective r ∧
      (∀ x, r x = 0 ↔ ∀ g, ∀ ν ∈ S, cotangentEval g ν x = 0) ∧
      (∀ x x' x'', r x'' = Z.poisson.bracket (r x) (r x') → ∀ g, ∀ ν ∈ S,
        ∃ v : G.LieAlg × Module.Dual ℂ G.LieAlg, v.2 ∈ vectorSpan ℂ S ∧
          (∀ w : G.LieAlg × Module.Dual ℂ G.LieAlg, w.2 ∈ vectorSpan ℂ S →
            ∀ D, IsDerivativeAlong (g, ν) w D → v.2 w.1 - w.2 v.1 - ν ⁅v.1, w.1⁆ = D x) ∧
          ∀ D, IsDerivativeAlong (g, ν) v D → cotangentEval g ν x'' = D x') ∧
      (∀ h x x', r x' = (Z.action ()).act h (r x) → ∀ g, ∀ ν ∈ S,
        cotangentEval g ν x' = cotangentEval ((toConv h)⁻¹ * toConv g).ofConv ν x) ∧
      ∀ ξ x, r x = (Z.action ()).comoment ξ → ∀ g, ∀ ν ∈ S,
        cotangentEval g ν x = ν (PointDerivation.adjoint (pointInv g) ξ) := by
  have hsm := smooth_of_charZero (k := ℂ) (H := G.functions)
  refine ⟨fun hZ ↦ ?_, fun ⟨hS, r, hr, hker, hbr, hact, hμ⟩ ↦ ?_⟩
  · obtain ⟨hS, hZ⟩ := isSliceBundle_iff.1 hZ
    obtain ⟨A, rfl⟩ := exists_affineSubspace_eq hS
    obtain ⟨X, hX, rfl⟩ := hZ.exists_symplecticSubvariety (exists_prod_eq A)
    have hT {g ν} (hν : ν ∈ A) {v : G.LieAlg × Module.Dual ℂ G.LieAlg} :
        v ∈ tangentDirections X.points (g, ν) ↔
          v.2 ∈ vectorSpan ℂ (A : Set (Module.Dual ℂ G.LieAlg)) := by
      rw [hX, mem_tangentDirections_prod_iff A hν, AffineSubspace.direction_eq_vectorSpan]
    have hk (x) : X.restrict (X.trivialization x) = 0 ↔
        ∀ g, ∀ ν ∈ (A : Set (Module.Dual ℂ G.LieAlg)), cotangentEval g ν x = 0 := by
      rw [X.restrict_eq_zero_iff, hX]
      exact ⟨fun h g ν hν ↦ h (g, ν) ⟨trivial, hν⟩, fun h y hy ↦ h y.1 y.2 hy.2⟩
    refine ⟨hS, X.restrict.comp X.trivialization.toAlgHom,
      X.restrict_surjective.comp X.trivialization.surjective, hk, fun x x' x'' h g ν hν ↦ ?_,
      fun h x x' e g ν hν ↦ ?_, fun ξ x e g ν hν ↦ ?_⟩
    · obtain ⟨v, hv, D, hD, hw, hx⟩ := X.exists_isDerivativeAlong_restrict_bracket
        (y := (g, ν)) (hX ▸ ⟨trivial, hν⟩) x
      exact ⟨v, (hT hν).1 hv, fun w hw' D' hD' ↦ hw w ((hT hν).2 hw') D' hD', fun D' hD' ↦
        (hx x' x'' h).trans (congrArg (· x') (hD.unique hD'))⟩
    · refine Eq.trans ?_ (cotangentEval_act_left X.isCotangentTrivialization h g ν
        (X.trivialization x) |>.trans (by rw [X.trivialization.symm_apply_apply]))
      rw [← sub_eq_zero, ← map_sub]
      refine (hk _).1 ?_ g ν hν
      rw [map_sub, map_sub, X.trivialization.apply_symm_apply, sub_eq_zero]
      exact e.trans (X.restrict_act h _).symm
    · have h1 := congrArg (SymmetricAlgebra.lift ν)
        (X.isCotangentTrivialization.comoment_left g ξ)
      rw [SymmetricAlgebra.lift_ι_apply] at h1
      refine Eq.trans ?_ h1
      change _ = cotangentEval g ν _
      rw [← sub_eq_zero, ← map_sub]
      refine (hk _).1 ?_ g ν hν
      rw [map_sub, map_sub, X.trivialization.apply_symm_apply, sub_eq_zero]
      exact e.trans (X.restrict_comoment ξ).symm
  · obtain ⟨_, e, h, f, hehf, rfl⟩ := id hS
    obtain ⟨A, hA⟩ := exists_affineSubspace_eq hS
    obtain ⟨X, hX, -⟩ := (isSliceBundle_iff.1
      (isSliceBundle_bundle hehf)).2.exists_symplecticSubvariety (hA ▸ exists_prod_eq A)
    have hT {g ν} (hν : ν ∈ kostantSlice hehf) {v : G.LieAlg × Module.Dual ℂ G.LieAlg} :
        v ∈ tangentDirections X.points (g, ν) ↔ v.2 ∈ vectorSpan ℂ (kostantSlice hehf) := by
      rw [← hA] at hν hX ⊢
      rw [hX, mem_tangentDirections_prod_iff A hν, AffineSubspace.direction_eq_vectorSpan]
    have hk (x) : X.restrict (X.trivialization x) = 0 ↔ r x = 0 := by
      rw [X.restrict_eq_zero_iff, hX, hker]
      exact ⟨fun h g ν hν ↦ h (g, ν) ⟨trivial, hν⟩, fun h y hy ↦ h y.1 y.2 hy.2⟩
    have hk' (a b) : X.restrict a = X.restrict b ↔
        r (X.trivialization.symm a) = r (X.trivialization.symm b) := by
      rw [← sub_eq_zero, ← map_sub, ← X.trivialization.apply_symm_apply (a - b), hk, map_sub,
        map_sub, sub_eq_zero]
    have hr' {x x'} (h : ∀ g, ∀ ν ∈ kostantSlice hehf, cotangentEval g ν x = cotangentEval g ν x') :
        r x = r x' := by
      rw [← sub_eq_zero, ← map_sub, hker]
      exact fun g ν hν ↦ by rw [map_sub, h g ν hν, sub_self]
    refine isSliceBundle_iff.2 ⟨hS, X.cotangent, X.trivialization,
      r.comp X.trivialization.symm.toAlgHom, X.isCotangentTrivialization, fun x ↦ ?_, fun z ↦ ?_,
      fun h a ↦ ?_, fun ξ ↦ ?_⟩
    · change r (X.trivialization.symm (X.trivialization x)) = 0 ↔ _
      rw [X.trivialization.symm_apply_apply, ← hk, X.restrict_eq_zero_iff, hX]
    · obtain ⟨x, rfl⟩ := hr z
      obtain ⟨a, ha, hab⟩ := X.exists_extension (X.restrict (X.trivialization x))
      refine ⟨a, ((hk' _ _).1 ha).trans (by rw [X.trivialization.symm_apply_apply]), fun b ↦ ?_⟩
      change r (X.trivialization.symm (X.cotangent.poisson.bracket a b)) =
        Z.poisson.bracket (r x) (r (X.trivialization.symm b))
      obtain ⟨x'', hx''⟩ := hr (Z.poisson.bracket (r x) (r (X.trivialization.symm b)))
      rw [← hx'']
      refine hr' fun g ν hν ↦ ?_
      have hy : (g, ν) ∈ X.points := hX ▸ ⟨trivial, hν⟩
      obtain ⟨v, hv, hw, hD⟩ := hbr x _ x'' hx'' g ν hν
      obtain ⟨v', hv', D, hD', hw', hx⟩ := X.exists_isDerivativeAlong_restrict_bracket hy x
      obtain rfl := X.eq_of_forall_tangentDirections hy ((hT hν).2 hv) hv' fun w hw₀ ↦ by
        obtain ⟨D'', hD'', -⟩ := id hw₀
        exact (hw w ((hT hν).1 hw₀) D'' hD'').trans (hw' w hw₀ D'' hD'').symm
      rw [hD D hD']
      refine hx _ _ ?_
      rw [X.trivialization.apply_symm_apply, hab, X.trivialization.apply_symm_apply]
    · obtain ⟨x', hx'⟩ := hr ((Z.action ()).act h (r (X.trivialization.symm a)))
      refine Eq.trans ?_ hx'
      exact hr' fun g ν hν ↦ (cotangentEval_act_left X.isCotangentTrivialization h g ν a).trans
        (hact h _ x' hx' g ν hν).symm
    · obtain ⟨x, hx⟩ := hr ((Z.action ()).comoment ξ)
      refine Eq.trans (hr' fun g ν hν ↦ ?_) hx
      rw [hμ ξ x hx g ν hν]
      have h1 := congrArg (SymmetricAlgebra.lift ν)
        (X.isCotangentTrivialization.comoment_left g ξ)
      rwa [SymmetricAlgebra.lift_ι_apply] at h1

end StatementNotions
