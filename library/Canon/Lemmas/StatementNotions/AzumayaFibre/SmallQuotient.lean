/-
The map of the specialised De Concini–Kac form to the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.QuantumGroup.SpecialisationToRestricted
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The small quantum group as a quotient of the De Concini–Kac form

The quantum group `U_q` at a root of unity maps to the small quantum group that acts on the objects
of finite rank.  The map respects the coproduct and the counit.

## Main definition

* `StatementNotions.SmallHopf.specToSmallHopf`: the map.

## Main results

* `StatementNotions.SmallHopf.comul_specToSmallHopf`: the map respects the coproduct.
* `StatementNotions.SmallHopf.counit_specToSmallHopf`: it respects the counit.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G q) in
/-- The image of `U_q` in Lusztig's form is in the small quantum group. -/
private theorem specialization_mem (x : Uq.deConciniKacSpecialization ℂ G.cartan q) :
    RestrictedUq.ofRootLattice G.latticeDatum ℂ q
      ((Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose x) ∈
        G.smallSubalgebra q := by
  obtain ⟨hE, hF, hK⟩ :=
    (Uq.exists_specialization_to_restrictedUq G.isFiniteType (k := ℂ) q).choose_spec
  suffices h : ⊤ ≤ (G.smallSubalgebra q).comap
      ((RestrictedUq.ofRootLattice G.latticeDatum ℂ q).comp
        (Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose) from h (trivial : x ∈ _)
  rw [← Uq.deConciniKacSpecialization.adjoin_eq_top]
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;>
    rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.comp_apply]
  · rw [hE, RestrictedUq.ofRootLattice_E]
    exact RestrictedUq.E_one_mem_firstPowers G.latticeDatum ℂ q i
  · rw [hF, RestrictedUq.ofRootLattice_F]
    exact RestrictedUq.F_one_mem_firstPowers G.latticeDatum ℂ q i
  · rw [hK, RestrictedUq.ofRootLattice_K]
    exact RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q _

variable (G q) in
/-- **The map of the specialised De Concini–Kac form to the small quantum group.** -/
def specToSmallHopf : Uq.deConciniKacSpecialization ℂ G.cartan q →ₐ[ℂ] SmallHopf G q :=
  (Ideal.Quotient.mkₐ ℂ (kernel G q)).comp (AlgHom.codRestrict
    ((RestrictedUq.ofRootLattice G.latticeDatum ℂ q).comp
      (Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose) (G.smallSubalgebra q)
        (specialization_mem G q))

theorem specToSmallHopf_E (i : I) :
    specToSmallHopf G q (Uq.deConciniKacSpecialization.E ℂ G.cartan q i) = E G q i :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext ((congrArg _
    ((Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose_spec.1 i)).trans
      (RestrictedUq.ofRootLattice_E _ ℂ q i 1)))

theorem specToSmallHopf_F (i : I) :
    specToSmallHopf G q (Uq.deConciniKacSpecialization.F ℂ G.cartan q i) = F G q i :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext ((congrArg _
    ((Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose_spec.2.1 i)).trans
      (RestrictedUq.ofRootLattice_F _ ℂ q i 1)))

theorem specToSmallHopf_K (μ : I →₀ ℤ) :
    specToSmallHopf G q (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) =
      K G q (Uq.rootSum G.latticeDatum μ) :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext ((congrArg _
    ((Uq.exists_specialization_to_restrictedUq G.isFiniteType q).choose_spec.2.2 μ)).trans
      (RestrictedUq.ofRootLattice_K _ ℂ q μ)))

theorem isPrimitiveRoot : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
  IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)

/-- The map respects the counit. -/
theorem counit_specToSmallHopf (x : Uq.deConciniKacSpecialization ℂ G.cartan q) :
    Coalgebra.counit (R := ℂ) (specToSmallHopf G q x) = Uq.counitSpec ℂ G.cartan q x := by
  have h : (Bialgebra.counitAlgHom ℂ (SmallHopf G q)).comp (specToSmallHopf G q) =
      Uq.counitSpec ℂ G.cartan q := by
    refine AlgHom.ext_of_adjoin_eq_top
      (Uq.deConciniKacSpecialization.adjoin_eq_top ℂ G.cartan q) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · rw [AlgHom.comp_apply, specToSmallHopf_E, Uq.counitSpec_E]
      exact counit_E i
    · rw [AlgHom.comp_apply, specToSmallHopf_F, Uq.counitSpec_F]
      exact counit_F i
    · rw [AlgHom.comp_apply, specToSmallHopf_K, Uq.counitSpec_K]
      exact counit_K _
  exact DFunLike.congr_fun h x

variable [hq : Fact (G.IsFrobeniusOrder q)] [DecidableEq I]

theorem isGoodValue : Uq.IsGoodValue G.cartan q :=
  Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot

/-- The map respects the coproduct. -/
theorem comul_specToSmallHopf (x : Uq.deConciniKacSpecialization ℂ G.cartan q) :
    Coalgebra.comul (R := ℂ) (specToSmallHopf G q x) = Algebra.TensorProduct.map
      (specToSmallHopf G q) (specToSmallHopf G q) (Uq.comulSpec G.isFiniteType isGoodValue x) := by
  have h : (Bialgebra.comulAlgHom ℂ (SmallHopf G q)).comp (specToSmallHopf G q) =
      (Algebra.TensorProduct.map (specToSmallHopf G q) (specToSmallHopf G q)).comp
        (Uq.comulSpec G.isFiniteType isGoodValue) := by
    refine AlgHom.ext_of_adjoin_eq_top
      (Uq.deConciniKacSpecialization.adjoin_eq_top ℂ G.cartan q) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · simp only [AlgHom.comp_apply, specToSmallHopf_E, Uq.comulSpec_E, map_add,
        Algebra.TensorProduct.map_tmul, map_one, specToSmallHopf_K, Bialgebra.comulAlgHom_apply,
        comul_E, Uq.rootSum_root]
    · simp only [AlgHom.comp_apply, specToSmallHopf_F, Uq.comulSpec_F, map_add,
        Algebra.TensorProduct.map_tmul, map_one, specToSmallHopf_K, Bialgebra.comulAlgHom_apply,
        comul_F, Uq.rootSum_root, map_neg]
    · simp only [AlgHom.comp_apply, specToSmallHopf_K, Uq.comulSpec_K,
        Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, comul_K]
  exact DFunLike.congr_fun h x

end StatementNotions.SmallHopf
