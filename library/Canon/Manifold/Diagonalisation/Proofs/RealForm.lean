/-
The real intersection form of a closed four-manifold with negative definite integral form.
-/
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.SingularCohomology.IntegralClasses
import Canon.Manifold.ClosedSignature
import Canon.Manifold.Diagonalisation.Proofs.IntersectionForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The real intersection form of a definite four-manifold

The real classes of a basis of the second integral cohomology modulo torsion form a basis of the
second real cohomology in which the real cup product pairing has the integral matrix.  When the
integral form is negative definite so is the real one, and the signature of the manifold is minus
the rank.

## Main results

* `BordismB.ClosedOrientedManifold.exists_basis_real_cupPairing`
* `BordismB.ClosedOrientedManifold.real_cupPairing_neg`
* `BordismB.ClosedOrientedManifold.signature_eq_neg_finrank`
-/

open AlgebraicTopology Module Matrix
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}

variable (M) in
/-- The real cup product pairing of the second cohomology exists. -/
theorem exists_isCupPairing_real :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 2), M.IsCupPairing ℝ β := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  have hz0 := Manifold.IsFundamentalCycle.boundary_eq_zero hz
  have hzero : ∀ θ ∈ singularCoboundariesB ℝ M.carrier ℝ (2 + 2),
      Finsupp.linearCombination ℤ θ z = 0 := by
    intro θ hθ
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, hz0, map_zero]
  let P : singularCocyclesB ℝ M.carrier ℝ 2 →ₗ[ℝ] singularCocyclesB ℝ M.carrier ℝ 2 →ₗ[ℝ] ℝ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of M.carrier)) (LinearMap.mul ℝ ℝ) 2 2).compr₂
      (Manifold.IntersectionForm.chainEval z)).domRestrict₁₂ _ _
  refine ⟨P.liftQ₂ _ _ (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) hφ ψ.2)))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) ψ.2 hφ))),
    z, hz, fun φ ψ => rfl⟩

/-- The real cup product pairing of two real classes of integral classes is the integral one. -/
theorem IsCupPairing.apply_intClassMap
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 2)}
    (hβ : M.IsCupPairing ℝ β)
    {γ : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (hγ : M.IsCupPairing ℤ γ) (a c : singularCohomologyB ℤ M.carrier ℤ 2) :
    β (intClassMap M.carrier 2 a) (intClassMap M.carrier 2 c) = (γ a c : ℝ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨z, hz, hγz⟩ := hγ
  rw [intClassMap_mk, intClassMap_mk, IsCupPairing.apply_mk_mk (k := 2) hβ hz, hγz,
    ← linearCombination_intCochain]
  exact congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (cochainCup_intCochain φ.1 ψ.1)

variable {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
  Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 2)}

/-- **The real form has the integral matrix**: in the real classes of a basis of the integral
classes modulo torsion, which form a basis, the real pairing takes the integral values. -/
theorem exists_basis_real_cupPairing
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hβ : M.IsCupPairing ℝ β) {n : ℕ}
    (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))) :
    ∃ B : Basis (Fin n) ℝ (singularCohomologyB ℝ M.carrier ℝ 2),
      ∀ i j, β (B i) (B j) = (Q (b i) (b j) : ℝ) := by
  choose a ha using fun i => Submodule.mkQ_surjective _ (b i)
  set v : Fin n → singularCohomologyB ℝ M.carrier ℝ 2 := fun i => intClassMap M.carrier 2 (a i)
  have hval : ∀ i j, β (v i) (v j) = (Q (b i) (b j) : ℝ) := fun i j => by
    rw [IsCupPairing.apply_intClassMap hβ hQ, LinearMap.compl₁₂_apply, ha, ha]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (2 + 2)) M.carrier
    rw [← span_range_intClassMap (m := 1) (X := M.carrier) (hN.1 2), Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    set w := x - ∑ i, b.repr (Submodule.mkQ _ x) i • a i
    have hw : w ∈ Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact ((LinearMap.map_smul _ _ _).trans (congrArg _ (ha i))).symm
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff w).1 hw
    have h0 : intClassMap M.carrier 2 w = 0 := by
      have h := congrArg (intClassMap M.carrier 2) hr
      rw [show r • w = (r : ℤ) • w from rfl, map_smulₛₗ, map_zero] at h
      exact (smul_eq_zero.1 h).resolve_left
        (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero r.2))
    have hx : intClassMap M.carrier 2 x =
        ∑ i, (b.repr (Submodule.mkQ _ x) i : ℝ) • v i := by
      rw [map_sub, sub_eq_zero, map_sum] at h0
      rw [h0]
      exact Finset.sum_congr rfl fun i _ => map_smulₛₗ _ _ _
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set A : Matrix (Fin n) (Fin n) ℤ := LinearMap.BilinForm.toMatrix b Q with hA
  have hdet : IsUnit A.det := by
    let E := LinearEquiv.ofBijective Q (intersectionForm_bijective hQ)
    have hM : LinearMap.toMatrix b b.dualBasis E.toLinearMap = A := by
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, hA, LinearMap.BilinForm.toMatrix_apply]
      exact intersectionForm_comm hQ (b j) (b i)
    rw [← hM]
    exact LinearEquiv.isUnit_det E b b.dualBasis
  have hind : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hzero : g ᵥ* A.map (Int.castRingHom ℝ) = 0 := funext fun j => by
      have h := LinearMap.congr_fun (congrArg β hg) (v j)
      simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, hval] at h
      simpa [vecMul, dotProduct, hA, LinearMap.BilinForm.toMatrix_apply] using h
    have hdetR : IsUnit (A.map (Int.castRingHom ℝ)).det := by
      rw [show (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) from
        ((Int.castRingHom ℝ).map_det A).symm]
      exact hdet.map (Int.castRingHom ℝ)
    exact congrFun (Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 hdetR)
      (hzero.trans (Matrix.zero_vecMul _).symm))
  exact ⟨Basis.mk hind hspan, fun i j => by rw [Basis.mk_apply, Basis.mk_apply, hval]⟩

/-- The real second cohomology has the rank of the integral one modulo torsion. -/
theorem finrank_real_eq (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _))) :
    finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 2) =
      finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) := by
  have := finite_cohomology_mod_torsion M
  have := free_cohomology_mod_torsion M
  obtain ⟨β, hβ⟩ := exists_isCupPairing_real M
  obtain ⟨B, -⟩ := exists_basis_real_cupPairing hQ hβ (Module.finBasis ℤ _)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

/-- **The real form is negative definite** when the integral one is. -/
theorem real_cupPairing_neg
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0) (hβ : M.IsCupPairing ℝ β)
    {x : singularCohomologyB ℝ M.carrier ℝ 2} (hx : x ≠ 0) : β x x < 0 := by
  obtain ⟨n, b, A, -, -, hA, hval⟩ := exists_basis_posDef_matrix hQ hneg
  obtain ⟨B, hB⟩ := exists_basis_real_cupPairing hQ hβ b
  have hm : LinearMap.BilinForm.toMatrix B (-β) = A.map (Int.castRingHom ℝ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.neg_apply, LinearMap.neg_apply, hB]
    have h := hval (b i) (b j)
    rw [Basis.repr_self, Basis.repr_self] at h
    simp only [Finsupp.single_eq_pi_single, single_dotProduct, mulVec_single, one_mul,
      MulOpposite.op_one, one_smul, col_apply] at h
    rw [Matrix.map_apply, ← h]
    simp
  have hv : ⇑(B.repr x) ≠ 0 := fun h => hx (B.repr.injective (Finsupp.ext fun i => by
    simpa using congrFun h i))
  have h := hA.dotProduct_mulVec_pos hv
  rw [star_trivial, ← hm, ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec,
    LinearMap.neg_apply, LinearMap.neg_apply, neg_pos] at h
  exact h

/-- **The signature of a negative definite four-manifold is minus the rank.** -/
theorem signature_eq_neg_finrank
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0) :
    Manifold.signature 1 M.orientation =
      -(finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) : ℤ) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 2))) = 2 * 1 + 2 * 1 :=
    finrank_euclideanSpace_fin
  have hs : Manifold.IsSignature 1 M.orientation (Manifold.signature 1 M.orientation) := by
    rw [Manifold.signature, dif_pos hE]
    exact Exists.choose_spec _
  obtain ⟨z, R, hz, hR, hsig⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  rw [hsig]
  obtain ⟨β, hβ⟩ := exists_isCupPairing_real M
  have hb : (𝓡 (2 + 2)).boundary M.carrier = (∅ : Set M.carrier) :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  have hle : relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 ≤
      singularCocyclesB ℝ M.carrier ℝ 2 := fun _ h => h.2
  have hbd : (relativeCoboundaries ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2).submoduleOf
        (relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2) ≤
      LinearMap.ker ((Submodule.mkQ ((singularCoboundariesB ℝ M.carrier ℝ 2).submoduleOf
        (singularCocyclesB ℝ M.carrier ℝ 2))).comp (Submodule.inclusion hle)) := by
    rintro φ ⟨χ, -, hχ⟩
    exact LinearMap.mem_ker.2 (singularCohomologyB.mk_eq_zero_iff.2 ⟨χ, hχ⟩)
  let e : relativeCohomology ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 →ₗ[ℝ]
      singularCohomologyB ℝ M.carrier ℝ 2 := Submodule.liftQ _ _ hbd
  have hmem : ∀ φ : singularCocyclesB ℝ M.carrier ℝ 2,
      φ.1 ∈ relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 := fun φ => by
    refine ⟨?_, φ.2⟩
    rw [hb]
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 2 φ.1)
  have he : Function.Bijective e := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.mp
        (singularCohomologyB.mk_eq_zero_iff.1 hc)
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨χ, ?_, hχ⟩
      rw [hb]
      exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 1 χ)
    · intro c
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact ⟨Submodule.Quotient.mk ⟨φ.1, hmem φ⟩, rfl⟩
  have heq : QuadraticMap.Equivalent R β.toQuadraticMap := by
    refine ⟨{ LinearEquiv.ofBijective e he with map_app' := fun c => ?_ }⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (IsCupPairing.apply_mk_mk (k := 2) hβ hz ⟨φ.1, hle φ.2⟩ ⟨φ.1, hle φ.2⟩).trans (hR φ).symm
  rw [heq.sigPos_eq, heq.sigNeg_eq]
  obtain ⟨B, -⟩ := exists_basis_real_cupPairing hQ hβ
    (have := finite_cohomology_mod_torsion M; have := free_cohomology_mod_torsion M
     Module.finBasis ℤ _)
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 2) := Module.Finite.of_basis B
  have hneg' : ∀ x, x ≠ 0 → β.toQuadraticMap x < 0 := fun x hx =>
    real_cupPairing_neg hQ hneg hβ hx
  have hnonpos : ∀ x ∈ (⊤ : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 2)),
      β.toQuadraticMap x ≤ 0 := fun x _ => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [QuadraticMap.map_zero]
    · exact (hneg' x hx).le
  have hp : sigPos β.toQuadraticMap = 0 := by
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
    rw [finrank_top] at h
    omega
  have hn : sigNeg β.toQuadraticMap = finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 2) := by
    refine le_antisymm (sigPos_le_finrank (Q := -β.toQuadraticMap)) ?_
    rw [← finrank_top ℝ (singularCohomologyB ℝ M.carrier ℝ 2)]
    exact le_sigNeg_of_negDef _ fun x hx =>
      neg_pos.2 (hneg' x.1 fun h => hx (Subtype.ext h))
  rw [hp, hn, finrank_real_eq hQ]
  simp

end BordismB.ClosedOrientedManifold

end
