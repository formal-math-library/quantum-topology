/-
Tangent extensions of functions on the bundle over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Split
import Canon.Lemmas.StatementNotions.SliceTransport.Basic

/-!
# Extensions with tangent Hamiltonian fields

Let `π` be the pull-back of functions on the cotangent bundle of a group `G` to the bundle `G × S₀`
over a Kostant slice `S₀`, along a map with image `G × S` for an affine space `S`.  The Hamiltonian
field of a function on the group, for the bracket on `G × S₀`, differs from its field on the
cotangent bundle by elements of the Lie algebra that are constant on `S`.  These depend regularly on
the point, so the function has an extension whose Hamiltonian field is tangent to `G × S`.

## Main results

* `StatementNotions.exists_coefficient`: families of elements of the Lie algebra are regular when they
  are given by derivatives.
* `StatementNotions.exists_tangentExtension`: the extension.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions]
  {e h f : G.LieAlg} {hehf : IsPrincipalSl2Triple e h f} {g : SliceSpace f → PointGroup G}
  {κ : SliceSpace f → G.LieAlg} {π : G.CotangentFunctions →ₐ[ℂ] bundleFunctions (kostantSlice hehf)}

/-- A family of elements of the Lie algebra is regular when the derivatives along it are. -/
theorem exists_coefficient (hπ : IsTransport hehf g κ π)
    {N : PointGroup G → SliceSpace f → G.LieAlg}
    (hN : ∀ φ : G.functions, ∃ F : bundleFunctions (kostantSlice hehf), ∀ y v,
      F.1 (y, slicePoint hehf v) =
        unitDerivative (N y v) fun k ↦ (y * (g v)⁻¹ * k).ofConv φ) (l : Dual ℂ G.LieAlg) :
    ∃ F : bundleFunctions (kostantSlice hehf), ∀ y v, F.1 (y, slicePoint hehf v) = l (N y v) := by
  obtain ⟨φ, hφ⟩ := PointDerivation.exists_toForm_eq l
  have key : ∀ t : TensorProduct ℂ G.functions G.functions,
      ∃ F : bundleFunctions (kostantSlice hehf), ∀ y v, F.1 (y, slicePoint hehf v) =
        PointDerivation.toForm ℂ G.functions (N y v) (leftShift (y * (g v)⁻¹).ofConv
          (Algebra.TensorProduct.lid ℂ _ (Algebra.TensorProduct.map (y * (g v)⁻¹)⁻¹.ofConv
            (AlgHom.id ℂ _) t))) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun y v ↦ by simp⟩
    | add t t' h h' =>
      obtain ⟨F, hF⟩ := h
      obtain ⟨F', hF'⟩ := h'
      exact ⟨F + F', fun y v ↦ by
        simp only [map_add, ← hF, ← hF']
        rfl⟩
    | tmul a b =>
      obtain ⟨F, hF⟩ := hN b
      refine ⟨π (baseFunction (antipode ℂ a)) * F, fun y v ↦ ?_⟩
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul, map_smul,
        AlgHom.id_apply,
        ← unitDerivative_eq fun k ↦ (apply_leftShift (y * (g v)⁻¹).ofConv k.ofConv b).symm]
      exact congrArg₂ (· * ·) ((hπ _ y v).trans (cotangentEval_baseFunction _ _ _)) (hF y v)
  obtain ⟨F, hF⟩ := key (Coalgebra.comul φ)
  refine ⟨F, fun y v ↦ (hF y v).trans ?_⟩
  rw [← hφ]
  have := DFunLike.congr_fun (leftShift_comp_leftShift (y * (g v)⁻¹).ofConv
    (y * (g v)⁻¹)⁻¹.ofConv) φ
  rw [toConv_ofConv, toConv_ofConv, inv_mul_cancel, leftShift_one] at this
  exact congrArg _ this

section Extension

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
  {ε : G.CotangentFunctions ≃ₐ[ℂ] T.carrier}

omit [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions] in
/-- At a point where elements `η j` of the Lie algebra have the values `r j`, a combination of the
functions `η j - r j` counts in a bracket with the values of its coefficients. -/
theorem cotangentEval_bracket_add_sum {ι : Type*} [Fintype ι] {η : ι → G.LieAlg} {r : ι → ℂ}
    {ν : Dual ℂ G.LieAlg} (hν : ∀ j, ν (η j) = r j) (c : ι → G.CotangentFunctions)
    (z w : G.CotangentFunctions) (q : G.Point) :
    cotangentEval q ν (ε.symm (T.poisson.bracket
        (ε (z + ∑ j, c j * (fibreFunction (η j) - algebraMap ℂ _ (r j)))) (ε w))) =
      cotangentEval q ν (ε.symm (T.poisson.bracket (ε z) (ε w))) +
        ∑ j, cotangentEval q ν (c j) *
          cotangentEval q ν (ε.symm (T.poisson.bracket (ε (fibreFunction (η j))) (ε w))) := by
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  have h0 : T.poisson.bracket (ε (algebraMap ℂ _ (r j))) (ε w) = 0 := by
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      (HamiltonianAction.bracket_one _ _).1, smul_zero]
  have h1 : cotangentEval q ν (fibreFunction (η j) - algebraMap ℂ _ (r j)) = 0 := by
    rw [map_sub, cotangentEval_fibreFunction, AlgHom.commutes, hν]
    exact sub_self _
  rw [map_mul, T.poisson.bracket_skew_and_leibniz.2, map_add, map_mul, map_mul,
    ε.symm_apply_apply, ε.symm_apply_apply, map_add, map_mul, map_mul, h1, zero_mul, add_zero,
    map_sub, map_sub, LinearMap.sub_apply, h0, sub_zero]

/-- Let the Hamiltonian field of a function on the group at each point of `G × S` be the difference
of that on the cotangent bundle and of a translation by an element which is normal to `S`.  Then the
function has an extension to the cotangent bundle whose Hamiltonian field is tangent to `G × S`. -/
theorem exists_tangentExtension (hπ : IsTransport hehf g κ π) (hπs : Function.Surjective π)
    {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)} (hS : ∀ v, killingForm ℂ G.LieAlg (κ v) ∈ S)
    (hT : T.IsCotangentTrivialization ε) {φ : G.functions}
    (hn : ∀ y v, ∃ n : G.LieAlg, (∀ d ∈ S.direction, d n = 0) ∧
      (∀ φ', ((bundlePoisson hehf).bracket (π (baseFunction φ)) (π (baseFunction φ'))).1
        (y, slicePoint hehf v) = -unitDerivative n fun k ↦ (y * (g v)⁻¹ * k).ofConv φ') ∧
      ∀ η, ((bundlePoisson hehf).bracket (π (baseFunction φ)) (π (fibreFunction η))).1
        (y, slicePoint hehf v) = (unitDerivative η fun k ↦ (y * (g v)⁻¹ * k).ofConv φ) -
          killingForm ℂ G.LieAlg (κ v) ⁅n, η⁆) :
    ∃ a, π a = π (baseFunction φ) ∧ ∀ b, π (ε.symm (T.poisson.bracket (ε a) (ε b))) =
      (bundlePoisson hehf).bracket (π a) (π b) := by
  choose N hNS hNφ hNη using hn
  let W : Submodule ℂ G.LieAlg := S.direction.dualCoannihilator
  let η := finBasis ℂ W
  -- coordinates of the elements that are normal to the slice
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hN : ∀ y v (l : Dual ℂ G.LieAlg), ∑ j, η.coord j (p (N y v)) * l (η j) = l (N y v) :=
    fun y v l ↦ by
      have h1 : N y v ∈ W := (Submodule.mem_dualCoannihilator _).2 (hNS y v)
      have h2 : p (N y v) = ⟨N y v, h1⟩ := LinearMap.congr_fun hp ⟨N y v, h1⟩
      rw [h2]
      refine Eq.trans ?_ (congrArg (l ∘ₗ W.subtype) (η.sum_repr ⟨N y v, h1⟩))
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (map_smul (l ∘ₗ W.subtype) _ _).symm
  have hc : ∀ j, ∃ c : G.CotangentFunctions, ∀ y v,
      (π c).1 (y, slicePoint hehf v) = η.coord j (p (N y v)) := fun j ↦ by
    obtain ⟨F, hF⟩ := exists_coefficient hπ (N := N) (fun φ' ↦
      ⟨-(bundlePoisson hehf).bracket (π (baseFunction φ)) (π (baseFunction φ')), fun y v ↦
        neg_eq_iff_eq_neg.2 (hNφ y v φ')⟩) (η.coord j ∘ₗ p)
    obtain ⟨c, rfl⟩ := hπs F
    exact ⟨c, hF⟩
  choose c hc using hc
  have hr : ∀ v j, killingForm ℂ G.LieAlg (κ v) (η j) = killingForm ℂ G.LieAlg (κ 0) (η j) :=
    fun v j ↦ sub_eq_zero.1 ((Submodule.mem_dualCoannihilator _).1 (η j).2 _
      (S.vsub_mem_direction (hS v) (hS 0)))
  let a : G.CotangentFunctions := baseFunction φ + ∑ j, c j * (fibreFunction (η j : G.LieAlg) -
    algebraMap ℂ _ (killingForm ℂ G.LieAlg (κ 0) (η j)))
  have ha : π a = π (baseFunction φ) := ext_slicePoint fun y v ↦ by
    rw [hπ, hπ]
    simp [a, hr]
  refine ⟨a, ha, fun b ↦ ext_slicePoint fun y v ↦ ?_⟩
  let χ : G.CotangentFunctions →ₐ[ℂ] ℂ :=
    cotangentEval (y * (g v)⁻¹).ofConv (killingForm ℂ G.LieAlg (κ v))
  let χ' : bundleFunctions (kostantSlice hehf) →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (y, slicePoint hehf v)).comp (bundleFunctions _).val
  have hχ : ∀ x, χ' (π x) = χ x := fun x ↦ hπ x y v
  let D : G.CotangentFunctions →ₗ[ℂ] ℂ :=
    χ.toLinearMap ∘ₗ ε.symm.toLinearMap ∘ₗ T.poisson.bracket (ε a) ∘ₗ ε.toLinearMap -
      χ'.toLinearMap ∘ₗ (bundlePoisson hehf).bracket (π a) ∘ₗ π.toLinearMap
  have hD : ∀ b, D b = χ (ε.symm (T.poisson.bracket (ε a) (ε b))) -
      χ' ((bundlePoisson hehf).bracket (π a) (π b)) := fun b ↦ rfl
  have ha' : ∀ w, χ (ε.symm (T.poisson.bracket (ε a) (ε w))) =
      χ (ε.symm (T.poisson.bracket (ε (baseFunction φ)) (ε w))) + ∑ j, η.coord j (p (N y v)) *
        χ (ε.symm (T.poisson.bracket (ε (fibreFunction (η j))) (ε w))) := fun w ↦ by
    refine (cotangentEval_bracket_add_sum (hr v) c _ w _).trans ?_
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← hc, hπ]
  rw [hπ]
  refine sub_eq_zero.1 ((hD b).symm.trans (LinearMap.congr_fun (eq_zero_of_leibniz χ (D := D)
    (fun b b' ↦ ?_) adjoin_cotangentFunctions fun b hb ↦ ?_) b))
  · simp only [hD, map_mul, PoissonAlgebra.leibniz, map_add, ε.symm_apply_apply, hχ]
    ring
  · rw [hD, ha', ha, sub_eq_zero]
    obtain ⟨φ', rfl⟩ | ⟨ζ, rfl⟩ := hb
    · rw [hT.bracket_base, map_zero, map_zero, zero_add]
      refine Eq.trans ?_ (hNφ y v φ').symm
      rw [unitDerivative_eq fun k ↦ (apply_leftShift (y * (g v)⁻¹).ofConv k.ofConv φ').symm]
      refine Eq.trans ?_ (congrArg Neg.neg (hN y v
        ((PointDerivation.toForm ℂ G.functions).flip (leftShift (y * (g v)⁻¹).ofConv φ'))))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cotangentEval_bracket_baseFunction hT, mul_neg,
        unitDerivative_eq fun k ↦ (apply_leftShift (y * (g v)⁻¹).ofConv k.ofConv φ').symm]
      rfl
    · refine Eq.trans ?_ (hNη y v ζ).symm
      rw [T.poisson.bracket_swap, map_neg, map_neg, cotangentEval_bracket_baseFunction hT, neg_neg,
        sub_eq_add_neg, ← map_neg, lie_skew]
      refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        (hN y v (killingForm ℂ G.LieAlg (κ v) ∘ₗ ad ℂ G.LieAlg ζ)))
      rw [hT.bracket_fibre, map_neg, ε.symm_apply_apply, map_neg, cotangentEval_fibreFunction,
        ← map_neg, lie_skew]
      rfl

end Extension

end StatementNotions
