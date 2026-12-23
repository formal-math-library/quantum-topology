/-
Connections on the lattices of the family of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartFields
import Canon.Lemmas.StatementNotions.GenusOne.CokernelConnection
import Canon.Lemmas.StatementNotions.GenusOne.QuantumConnection

/-!
# Connections on lattices over the family of flags

The quantum group becomes an algebra `B` over the functions on a family of flags, on which its
central elements take constant values.  The tangent vectors of the classical group that are sums of
brackets act on the cokernels of the R-matrix on columns over left ideals of `B`.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_connection_coker`
-/

noncomputable section

open Module QuantumGroup ChainFactorization
open StatementNotions.SmallHopf (quantumTrace)
open Uq.latticeSpecialization (monomial)
open scoped Matrix.Module

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}

/-- **Connections on the lattices of the family of flags.** -/
theorem HalfRMatrix.IsRMatrix.exists_connection_coker (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra (ClassicalFunctions G) Z] [IsScalarTower ℂ (ClassicalFunctions G) Z]
    [Algebra.FormallyEtale (ClassicalFunctions G) Z]
    [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hjZ : ∀ f, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)
      (algebraMap (ClassicalFunctions G) Z f) = j f)
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    {w : List I} (hw : G.cartan.IsLongestWord w) (hg : Uq.IsGoodValue G.cartan q)
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {h : torusInvariants ℂ (Subgroup.closure (Set.range
      (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection)) →ₐ[ℂ]
        Uq.latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    {v : HopfAlgebra.PointDerivation ℂ (ClassicalFunctions G)} (hv : v ∈ Submodule.span ℂ {u |
      ∃ v w : HopfAlgebra.PointDerivation ℂ (ClassicalFunctions G), ⁅v, w⁆ = u})
    -- the functions on the family of flags
    {R K H L : Type*} [CommRing R] [CommRing K] [CommRing H] [Field L] [Algebra ℂ R] [Algebra ℂ H]
    [Algebra ℂ L] [Algebra (ClassicalFunctions G) R] [Algebra (ClassicalFunctions G) L]
    [Algebra R H] [Algebra R L] [Algebra K H] [Algebra H L] [IsScalarTower ℂ R L]
    [IsScalarTower ℂ (ClassicalFunctions G) R] [IsScalarTower ℂ (ClassicalFunctions G) L]
    [IsScalarTower (ClassicalFunctions G) R L] [IsScalarTower R H L] [IsScalarTower ℂ H L]
    [FaithfulSMul H L] [Algebra.FormallyEtale (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) L]
    (hH : Algebra.adjoin R (Set.range (algebraMap K H)) = ⊤)
    (hK : ∀ z : K, v.conjugationField.etaleExtension L (algebraMap H L (algebraMap K H z)) = 0)
    -- the centre
    {A : Type*} [CommRing A] [Algebra Z A] [Algebra A (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (Uq.latticeSpecialization ℂ G.weightDatum q)] [Algebra A H] [Algebra Z L]
    [IsScalarTower ℂ Z L] [IsScalarTower (ClassicalFunctions G) Z L]
    (hZL : ∀ t, algebraMap H L (algebraMap A H (algebraMap Z A t)) = algebraMap Z L t)
    (hA : Algebra.adjoin Z {a | ∃ f, algebraMap A _ a = h f ∧
      ∃ z, algebraMap A H a = algebraMap K H z} = ⊤)
    -- the cokernel
    {B : Type*} [Ring B] [Algebra A B] [Algebra H B] [IsScalarTower A H B]
    {ρ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[A] B} (hρ : IsBaseChange H ρ.toLinearMap)
    (V : FreeLusztigRep G ℂ q) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {e : B} (he : IsIdempotentElem e) {M : Type*} [AddCommGroup M] [Module H M]
    {p : (ι → Ideal.span {e}) →ₗ[H] M} (hp : Function.Surjective p) {χ : K}
    (hp0 : ∀ w, p w = 0 ↔ ∃ u : ι → Ideal.span {e},
      w = (basisMatrix b (P.matrix V)).map ρ • u - algebraMap K H χ • u) :
    ∃ η : Derivation ℂ H H, (∀ f, v.conjugationField.etaleExtension L (algebraMap H L f) =
        algebraMap H L (η f)) ∧
      ∃ F : M →+ M, (∀ (f : H) m, F (f • m) = η f • m + f • F m) ∧
        ∀ f (T : M →+ M), (∀ w, T (p w) =
          p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map ρ • w)) →
            ∀ m, F (T m) = T (F m) := by
  have : Algebra.FormallyEtale R L := .of_restrictScalars (R := ClassicalFunctions G)
  have : Algebra.FormallyEtale Z L := .of_restrictScalars (R := ClassicalFunctions G)
  have hinj := FaithfulSMul.algebraMap_injective H L
  obtain ⟨η, hη⟩ := (v.conjugationField.etaleExtension L).exists_restrict (A := H) fun f => by
    have hf : f ∈ Algebra.adjoin R (Set.range (algebraMap K H)) := hH ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨z, rfl⟩ := hf
      exact ⟨0, by rw [hK, map_zero]⟩
    | algebraMap r =>
      refine ⟨algebraMap R H (v.conjugationField.etaleExtension R r), ?_⟩
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        Derivation.etaleExtension_apply_algebraMap]
    | add f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨f * b + g * a, by
        rw [map_mul, Derivation.leibniz, ha, hb, map_add, map_mul, map_mul, smul_eq_mul,
          smul_eq_mul]⟩
  have hηK (z : K) : η (algebraMap K H z) = 0 := hinj (by rw [hη, hK, map_zero])
  obtain ⟨F, h1, h2, h3⟩ := hP.exists_connection hR hD hj hjZ hZ hw hg hZ' hv V b hh
  let S : Set A := {a | ∃ f, algebraMap A _ a = h f ∧ ∃ z, algebraMap A H a = algebraMap K H z}
  have hS : Subring.closure (Set.range (algebraMap Z A) ∪ S) = ⊤ :=
    (Algebra.adjoin_eq_ring_closure S).symm.trans (congrArg Subalgebra.toSubring hA)
  have h4 (a) (ha : a ∈ Set.range (algebraMap Z A) ∪ S) : ∃ a',
      η (algebraMap A H a) = algebraMap A H a' ∧ ∀ m, F (a • m) = a' • m + a • F m := by
    obtain ⟨t, rfl⟩ | ⟨f, hf, z, hz⟩ := ha
    · refine ⟨algebraMap Z A (v.conjugationField.etaleExtension Z t), hinj ?_, fun m => ?_⟩
      · rw [hη, hZL, hZL, Derivation.etaleExtension_apply_algebraMap]
      · rw [algebraMap_smul, algebraMap_smul, algebraMap_smul, h1]
    · have h5 (m : ι → Uq.latticeSpecialization ℂ G.weightDatum q) : a • m = fun i => m i * h f :=
        funext fun i => by rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes, hf]
      exact ⟨0, by rw [hz, hηK, map_zero], fun m => by rw [h5, (h3 f).1, zero_smul, zero_add, h5]⟩
  obtain ⟨F₀, h5, h6⟩ :=
    StatementNotions.GenusOne.exists_connection_coker hρ hS h4 h2 (hηK χ) he hp hp0
  exact ⟨η, fun f => (hη f).symm, F₀, h5, fun f T hT => h6 _ T (h3 f).2 hT⟩

end StatementNotions.GenusOne
