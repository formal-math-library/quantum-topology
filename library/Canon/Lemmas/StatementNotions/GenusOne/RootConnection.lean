/-
Connections on the cokernels of the R-matrix over a family of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BracketVectors
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFlagField
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCentre
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCovering
import Canon.Lemmas.StatementNotions.GenusOne.FlagConnection
import Canon.Lemmas.StatementNotions.GenusOne.FlagConstants
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws

/-!
# Connections over a family of flags

Lemmas only.  The left invariant vector fields of the root vectors extend to a family of flags, and
there to the cokernels of the R-matrix.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_formallyEtale`: the `l`-centre.
* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_connection_flag`: the connections.
-/

open AffineGroup ChainFactorization HopfAlgebra IsLocalRing Module QuantumGroup SatakeCategory
open TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus
open Multiplicative (ofAdd)
open StatementNotions.SmallHopf (quantumTrace)
open scoped Matrix.Module Polynomial

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {w : List I}

/-- The `l`-centre is étale over the functions on the group. -/
theorem HalfRMatrix.IsClassicalMap.exists_formallyEtale {P : HalfRMatrix G q} (hP : P.IsRMatrix)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q) {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ : IsWeightTorus G φ)
    {Z : Type*} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p))) :
    ∃ i : ClassicalFunctions G →ₐ[ℂ] Z,
      (∀ a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) (i a) = j a) ∧
        i.toRingHom.FormallyEtale := by
  obtain ⟨i, -, hi, -, -, -, het, -⟩ := exists_formallyEtale_powerCentre (AddMonoidHom.id Λ)
    (fun _ => rfl) (fun _ _ => rfl) hq.1 hw Function.injective_id one_pos
    (fun y => ⟨y, (one_smul ℕ y).symm⟩) hg hj hj' hP hφ hZ hZ'
  refine ⟨i, fun a => (hi a).trans ?_, het⟩
  refine DFunLike.congr_fun (g := AlgHom.id ℂ _) (AlgHom.ext_of_adjoin_eq_top
    latticeSpecialization.adjoin_eq_top ?_) (j a)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩) <;> simp

/-- **Connections on the cokernels** over the family of flags, in the letters of its root
vectors. They commute with the centre. -/
theorem HalfRMatrix.IsQuasi.exists_connection_flag (hP : P.IsQuasi)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the two parts of the centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the torus
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (F : RootDecomposition φ (rootDatum G))
    {r : Module.Dual ℤ Λ} (hr : ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r)
    (hr' : r ∈ AddSubgroup.closure (Set.range (rootDatum G).coroot))
    -- the base ring
    {R : Type} [CommRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G) R] [IsScalarTower ℂ (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R] [Algebra Z R] [IsScalarTower ℂ Z R]
    (hZR : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      algebraMap Z R z = algebraMap (ClassicalFunctions G) R a)
    -- the functions on the pairs, and the field of flags
    {H L : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Algebra Z H]
    [IsScalarTower Z R H] [Algebra (torusGerm ℂ Λ) H]
    (hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ Λ) H)) = ⊤) [Field L] [Algebra ℂ L]
    [Algebra (ClassicalFunctions G) L] [IsScalarTower ℂ (ClassicalFunctions G) L]
    [Algebra.FormallyEtale (ClassicalFunctions G) L] [Algebra R L] [IsScalarTower ℂ R L]
    [IsScalarTower (ClassicalFunctions G) R L] [Algebra (torusGerm ℂ Λ) L]
    [IsScalarTower ℂ (torusGerm ℂ Λ) L] [Algebra H L] [IsScalarTower R H L] [IsScalarTower ℂ H L]
    [IsScalarTower (torusGerm ℂ Λ) H L] [FaithfulSMul H L] {s : Multiplicative Λ →* ℂˣ} {n : ℕ}
    (hn : n ≠ 0) {a : G.cartan.roots → L}
    (ha : ∀ f, ((F.cellDatum (base G)).flagPt ((algebraMap (torusGerm ℂ Λ) L : _ →* L).comp
      (torusGerm.point s n)) a).toAlgHom f = algebraMap (ClassicalFunctions G) L f)
    -- the quantum group over the pairs
    {A : Type} [CommRing A] [Algebra Z A] [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A H]
    [IsScalarTower Z A H] {a' z : torusInvariants ℂ W → _}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A H (a' f) = algebraMap (torusGerm ℂ Λ) H (z f))
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    -- the cokernel
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {e : H ⊗[A] latticeSpecialization ℂ G.weightDatum q} (he : IsIdempotentElem e) {M : Type}
    [AddCommGroup M] [Module H M] {p : (ι → Ideal.span {e}) →ₗ[H] M} (hp : Function.Surjective p)
    {χ : torusGerm ℂ Λ} (hp0 : ∀ w, p w = 0 ↔ ∃ u : ι → Ideal.span {e},
      w = (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) • u -
        algebraMap (torusGerm ℂ Λ) H χ • u) {v}
    (hv : v ∈ insert (torusLie (F.cellDatum (base G)).torus ((Int.castAddHom ℂ).comp
      (((F.cellDatum (base G)).P.toLinearMap.flip r).toAddMonoidHom)))
        (Set.range (F.cellDatum (base G)).rootDerivation)) :
    ∃ η : Derivation ℂ H H, (∀ f, v.conjugationField.etaleExtension L (algebraMap H L f) =
        algebraMap H L (η f)) ∧
      ∃ F : M →+ M, (∀ (f : H) n, F (f • n) = η f • n + f • F n) ∧
        ∀ f (T : End H M) (z : torusGerm ℂ Λ), (∀ w, T (p w) =
          p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map
            (fun u => (1 : H) ⊗ₜ[A] u) • w) - algebraMap (torusGerm ℂ Λ) H z • p w) →
              ∀ n, F (T n) = T (F n) := by
  subst hW
  obtain ⟨jZ, hjZ, het⟩ := hj.exists_formallyEtale hP.isRMatrix hj' hw hg hφ hZ hZ'
  let _ : Algebra (ClassicalFunctions G) Z := jZ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (ClassicalFunctions G) Z := .of_algebraMap_eq' jZ.comp_algebraMap.symm
  have : Algebra.FormallyEtale (ClassicalFunctions G) Z := het
  let _ : Algebra Z L := ((algebraMap H L).comp (algebraMap Z H)).toAlgebra
  have hZL (z : Z) : algebraMap Z L z = algebraMap R L (algebraMap Z R z) := by
    rw [IsScalarTower.algebraMap_apply R H L, ← IsScalarTower.algebraMap_apply Z R H]
    rfl
  have : IsScalarTower ℂ Z L := .of_algebraMap_eq fun z => by
    rw [hZL, ← IsScalarTower.algebraMap_apply ℂ Z R, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower (ClassicalFunctions G) Z L := .of_algebraMap_eq fun f => by
    rw [hZL, hZR (algebraMap _ Z f) f (hjZ f), ← IsScalarTower.algebraMap_apply]
  have hK (z : torusGerm ℂ Λ) :
      v.conjugationField.etaleExtension L (algebraMap H L (algebraMap _ H z)) = 0 :=
    IsScalarTower.algebraMap_apply (torusGerm ℂ Λ) H L z ▸ etaleExtension_torusGerm_eq_zero
      (fun i => (mem_lpos_cellDatum F (base G)).1) hr s hn ha v z
  have hA' : Algebra.adjoin Z {a | ∃ f, algebraMap A _ a = h f ∧
      ∃ z, algebraMap A H a = algebraMap (torusGerm ℂ Λ) H z} = ⊤ :=
    top_unique (hA.ge.trans (Algebra.adjoin_mono (by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, (ha' f).1, _, (ha' f).2⟩)))
  have hZL' (t : Z) : algebraMap H L (algebraMap A H (algebraMap Z A t)) = algebraMap Z L t := by
    rw [← IsScalarTower.algebraMap_apply Z A H]
    rfl
  have hv' := (F.cellDatum (base G)).mem_span_lie hr' hv
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : latticeSpecialization ℂ G.weightDatum q →ₐ[A]
      H ⊗[A] latticeSpecialization ℂ G.weightDatum q,
      IsBaseChange H ρ.toLinearMap ∧ (fun u => (1 : H) ⊗ₜ[A] u) = ρ :=
    ⟨Algebra.TensorProduct.includeRight,
      TensorProduct.isBaseChange A (latticeSpecialization ℂ G.weightDatum q) H, rfl⟩
  rw [hρ'] at hp0 ⊢
  obtain ⟨η, hη, F₀, hF₀, hF⟩ := hP.isRMatrix.exists_connection_coker (hP.isRMatrixLeg D) hD hj hjZ
    hZ hw hg hZ' (h := h) (fun V => hh V _ rfl) hv' hH hK hZL' hA' hρ V b he hp hp0
  refine ⟨η, hη, F₀, hF₀, fun f T z hT n => ?_⟩
  have hηz : η (algebraMap _ H z) = 0 :=
    FaithfulSMul.algebraMap_injective H L (by rw [← hη, hK, map_zero])
  have hz (n : M) : F₀ (algebraMap _ H z • n) = algebraMap _ H z • F₀ n := by
    rw [hF₀, hηz, zero_smul, zero_add]
  have h1 := hF f (T.toAddMonoidHom + (algebraMap _ H z • (1 : End H M)).toAddMonoidHom)
    (fun w => by
      change T (p w) + algebraMap _ H z • p w = _
      rw [hT, sub_add_cancel]) n
  change F₀ (T n + algebraMap _ H z • n) = T (F₀ n) + algebraMap _ H z • F₀ n at h1
  rwa [map_add, hz, add_left_inj] at h1

end StatementNotions.GenusOne
