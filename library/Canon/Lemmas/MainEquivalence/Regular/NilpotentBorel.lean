import Canon.Lemmas.ClassicalLanglands.NilpotentCone.ConeGeometry
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Nilpotency.SemisimplePart
import Canon.Lemmas.MainEquivalence.Regular.Levels

/-!
# Nilpotent tangent vectors lie in Borel subalgebras

A tangent vector of a reductive group with values in an algebraically closed field whose matrix in a
generating representation is nilpotent is conjugate to a sum of negative root vectors. Over the
ground field this is the description of the nilpotent cone; the conjugating elements form a scheme
of finite type over the Lie algebra, so points over the ground field suffice.

## Main results

* `HopfAlgebra.RootDecomposition.nilpotentCone_eq_span`: the nilpotent cone.
* `HopfAlgebra.IsReductive.exists_tangentAdjoint_eq_bigCellTangent`
-/

noncomputable section

open Module

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H Λ : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {ι Y : Type*} [AddCommGroup Y]

/-- The root vectors of a root decomposition as tangent vectors. -/
theorem CellDatum.toTangent_rootVec {D : CellDatum k H ι Λ Y} {F : RootDecomposition D.torus D.P}
    (hF : D.root = F.rootCurve) (i : ι) :
    toTangent (F.rootVec i) = (D.isRootHom i).rootTangent k := by
  refine Subtype.ext (LinearMap.ext fun f ↦ ?_)
  rw [(D.isRootHom i).coe_rootTangent, hF, RootDecomposition.rootCurve, coeff_expCurve,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Finite ℤ Λ] [Fintype ι]

/-- The nilpotent cone is the saturation of the root vectors that are positive at a regular point of
the torus. -/
theorem RootDecomposition.nilpotentCone_eq_span [Module.Free ℤ Λ]
    {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {R : RootDatum ι Λ Y} (F : RootDecomposition φ R)
    (hG : IsReductive k H) {y : PointDerivation k (AddMonoidAlgebra k Λ)}
    (hy : ∀ i, ∃ n : ℤ, n ≠ 0 ∧ characterDifferential (R.root i) y = n) :
    nilpotentCone k H = {ξ | ∃ g, ∃ η ∈ Submodule.span k (F.rootVec ''
      {i | ∃ z : ℤ, 0 < z ∧ characterDifferential (R.root i) y = z}),
        lieAdjointRepresentation k H g η = ξ} := by
  obtain ⟨b, hint⟩ := F.exists_basis_rootForm_integral
  have hc := F.isRootSpanned
  let l := (Finite.equivFin ι).symm
  refine hG.nilpotentCone_eq hc b (fun a ↦ hint (l a)) ?_ (PointDerivation.map φ y) ?_
  · rintro ⟨_, x, rfl⟩ hx
    have hx' : ∀ i, ∃ z : ℤ, z ≠ 0 ∧ characterDifferential (R.root i) x = z := fun i ↦ by
      obtain ⟨a, rfl⟩ := l.surjective i
      obtain ⟨z, hz, hzx⟩ := hx a
      exact ⟨z, hz, (F.rootForm_map (l a) x).symm.trans hzx⟩
    obtain ⟨σ, hσ, hpos⟩ := F.exists_torusWeylGroup_pos hy hx'
    obtain ⟨g, -, hg⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
    refine ⟨g, ⟨_, σ x, rfl⟩, (hg x).symm, fun a ⟨z, hz, hzx⟩ ↦
      Submodule.subset_span ⟨l a, hpos (l a) ⟨z, hz, ?_⟩, rfl⟩⟩
    exact (F.rootForm_map (l a) (σ x)).symm.trans hzx
  · rw [Submodule.span_le]
    rintro _ ⟨i, ⟨z, hz, hza⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz ?_)
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
    simp [F.lie_map_rootVec, hza]

variable {D : CellDatum k H ι Λ Y} {F : RootDecomposition D.torus D.P} (hG : IsReductive k H)
  (hF : D.root = F.rootCurve) (b : D.P.Base) {n : ℕ} {V : WeightRep D.torus n}
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)

include hG hF hV

/-- Nilpotent tangent vectors over the ground field are conjugate to sums of negative root
vectors. -/
theorem IsReductive.exists_tangentAdjoint_eq_bigCellTangent_self {v : tangentSpace k H k}
    (hv : IsNilpotent (V.tangentMat v)) : ∃ (g : Points k H k) (a : ι → k),
      (∀ i, b.IsPos i → a i = 0) ∧ tangentAdjoint g v = bigCellTangent D.isRootHom (0, a) := by
  have : IsReflexive ℤ Λ := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ Λ := inferInstance
  obtain ⟨M, e, hM⟩ := FDComod.exists_coeff_eq V.isComatrix
  let x : PointDerivation k H := PointDerivation.mk (v : H →ₗ[k] k) v.2
  have hx : x ∈ nilpotentCone k H := by
    rw [mem_nilpotentCone_iff_isNilpotent_action (M := M) (by
        rw [FDComod.coeffSpan_eq_span_of_basis M e _ (FDComod.coact_basis M e), hM,
          Algebra.adjoin_span, hV]),
      ← IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv e).injective]
    have h : LinearMap.toMatrixAlgEquiv e (PointDerivation.differential M x) = V.tangentMat v := by
      refine (FDComod.toMatrix_act M e (PointDerivation.toForm k H x)).trans ?_
      rw [hM]
      rfl
    rwa [h]
  let y : PointDerivation k (AddMonoidAlgebra k Λ) :=
    torusVector k Λ ((Int.castAddHom k).comp (-D.level b))
  have hy (i : ι) : characterDifferential (D.P.root i) y = ((-(2 * b.height i) : ℤ) : k) := by
    rw [characterDifferential_torusVector, ← D.level_root]
    rfl
  rw [F.nilpotentCone_eq_span hG (y := y)
    fun i ↦ ⟨_, by simpa using b.height_ne_zero i, hy i⟩] at hx
  obtain ⟨g, η, hη, hg⟩ := hx
  obtain ⟨a, ha, haη⟩ : ∃ a : ι → k, (∀ i, b.IsPos i → a i = 0) ∧
      toTangent η = bigCellTangent D.isRootHom (0, a) := by
    clear hg
    induction hη using Submodule.span_induction with
    | mem η hη =>
      classical
      obtain ⟨i, ⟨z, hz, hi⟩, rfl⟩ := hη
      refine ⟨Pi.single i 1, fun j hj ↦ Pi.single_eq_of_ne ?_ _, ?_⟩
      · rintro rfl
        rw [hy] at hi
        have h1 : 0 < b.height j := hj
        have h2 := Int.cast_injective hi
        omega
      · rw [D.toTangent_rootVec hF, bigCellTangent_apply, map_zero, zero_add]
        simp [Pi.single_apply]
    | zero => exact ⟨0, fun _ _ ↦ rfl, by rw [map_zero]; exact (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨a', ha', hy⟩ := hy
      refine ⟨a + a', fun i hi ↦ by rw [Pi.add_apply, ha i hi, ha' i hi, add_zero], ?_⟩
      rw [map_add, hx, hy, ← map_add, Prod.mk_add_mk, add_zero]
    | smul r x _ hx =>
      obtain ⟨a, ha, hx⟩ := hx
      refine ⟨r • a, fun i hi ↦ by rw [Pi.smul_apply, ha i hi, smul_zero], ?_⟩
      rw [map_smul, hx, ← map_smul, Prod.smul_mk, smul_zero]
  have hv' : v = tangentAdjoint (toUnits g) (toTangent η) := by
    refine V.tangentMat_injective (Eq.trans ?_ (V.tangentMat_tangentAdjoint _ _).symm)
    refine Eq.trans ?_ (V.map_toForm_lieAdjointRepresentation g η)
    rw [hg]
    rfl
  exact ⟨(toUnits g)⁻¹, a, ha, by rw [hv', tangentAdjoint_inv_tangentAdjoint, haη]⟩

/-- **Nilpotent tangent vectors lie in Borel subalgebras**, over every algebraically closed field:
they are conjugate to sums of negative root vectors. -/
theorem IsReductive.exists_tangentAdjoint_eq_bigCellTangent {K : Type u} [Field K] [Algebra k K]
    [IsAlgClosed K] {v : tangentSpace k H K} (hv : IsNilpotent (V.tangentMat v)) :
    ∃ (g : Points k H K) (a : ι → K),
      (∀ i, b.IsPos i → a i = 0) ∧ tangentAdjoint g v = bigCellTangent D.isRootHom (0, a) := by
  have : IsReflexive ℤ Λ := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ Λ := inferInstance
  obtain ⟨A, w, hA, rfl⟩ := exists_tangentBaseChange_val_eq v
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.1 hA
  have hw : V.tangentMat w ^ n = 0 := by
    have h := hv.matrix_pow_card
    rw [Fintype.card_fin, V.map_tangentMat] at h
    have h' : (V.tangentMat w ^ n).map A.val = 0 := (map_pow A.val.mapMatrix _ n).trans h
    ext i j
    exact congrFun (congrFun h' i) j
  obtain ⟨C, _, _, _, i, g, _, h⟩ := exists_universal_points (k := k) (H := H) (X := Λ) A
  obtain ⟨c, a, hca⟩ := D.exists_bigCellTangent_eq (tangentAdjoint g (tangentBaseChange i w))
  have key {R : Type u} [CommRing R] [Algebra k R] (φ : C →ₐ[k] R) :
      tangentAdjoint (pointsMap k H φ g) (tangentBaseChange (φ.comp i) w) =
        bigCellTangent D.isRootHom ((φ : C →+ R).comp c, φ ∘ a) := by
    rw [← tangentMap_bigCellTangent, hca, tangentMap_tangentAdjoint, tangentBaseChange_comp]
  let J : Ideal C := Ideal.span (Set.range c ∪ a '' {i | b.IsPos i})
  have hJ {R : Type u} [CommRing R] [Algebra k R] (φ : C →ₐ[k] R) : (∀ x ∈ J, φ x = 0) ↔
      (∀ x, φ (c x) = 0) ∧ ∀ i, b.IsPos i → φ (a i) = 0 := by
    change J ≤ RingHom.ker φ ↔ _
    rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff]
    rfl
  obtain ⟨β, hβ⟩ := AlgHom.exists_comp_eq_of_forall_exists (f := (Ideal.Quotient.mkₐ k J).comp i)
    (j := A.val) (fun χ ↦ by
      obtain ⟨g₀, a₀, h1, h2⟩ := hG.exists_tangentAdjoint_eq_bigCellTangent_self hF b hV
        (v := tangentBaseChange χ w) ⟨n, by
          rw [V.map_tangentMat]
          exact (map_pow χ.mapMatrix _ n).symm.trans ((congrArg _ hw).trans (map_zero _))⟩
      obtain ⟨φ, rfl, rfl, -⟩ := h χ g₀ 0
      have h3 := D.bigCellTangent_injective ((key φ).symm.trans h2)
      refine ⟨Ideal.Quotient.liftₐ J φ ((hJ φ).2 ⟨fun x ↦ ?_, fun i hi ↦ ?_⟩), rfl⟩
      · exact DFunLike.congr_fun (congrArg Prod.fst h3) x
      · exact (congrFun (congrArg Prod.snd h3) i).trans (h1 i hi)) Subtype.val_injective
  let ψ : C →ₐ[k] K := β.comp (Ideal.Quotient.mkₐ k J)
  obtain ⟨h1, h2⟩ := (hJ ψ).1 fun x hx ↦
    (congrArg β (Ideal.Quotient.eq_zero_iff_mem.2 hx)).trans (map_zero β)
  refine ⟨pointsMap k H ψ g, ψ ∘ a, h2, ?_⟩
  rw [← hβ]
  refine (key ψ).trans (congrArg (fun s ↦ bigCellTangent D.isRootHom (s, ψ ∘ a)) ?_)
  exact AddMonoidHom.ext h1

end HopfAlgebra
