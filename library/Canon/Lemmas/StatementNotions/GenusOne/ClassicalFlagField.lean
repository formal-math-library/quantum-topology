/-
The field of flags of a classical group, and its integral functions.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Localization
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCell
import Canon.Lemmas.StatementNotions.GenusOne.EigenvaluePairs
import Canon.Lemmas.StatementNotions.GenusOne.FlagFieldDegree
import Canon.Lemmas.StatementNotions.GenusOne.FlagFunctionField
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.StableClassFunctions
import Canon.Lemmas.StatementNotions.GenusOne.TorusTrace

/-!
# The field of flags of a classical group

Lemmas only.  Let `R` be a regular local ring, étale over the functions of a classical group `G`
with simply connected derived group, at a point `s` of the torus.  The general point over `R` keeps
a flag over the field of fractions `L` of `R ⊗ K`, where `K` is the local ring of the torus, and
`R ⊗ K` has all elements of `L` that are integral over `R`.

## Main results

* `StatementNotions.GenusOne.free_and_finite_stableGerms`: `K` is free over the invariants.
* `StatementNotions.GenusOne.exists_classicalFlagField`: the field `L`.
-/

noncomputable section

open ChainFactorization HopfAlgebra IsLocalRing QuantumGroup SatakeCategory ShortProofs.GoodLocus
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- The product of the `1 - α` over all roots `α` is invariant under the Weyl group. -/
theorem prod_one_sub_mem_torusInvariants (k : Type*) [Field k] {ι X Y : Type*} [Fintype ι]
    [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) :
    ∏ i, (1 - AddMonoidAlgebra.single (P.root i) (1 : k)) ∈
      torusInvariants k (Subgroup.closure (Set.range P.reflection)) := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [map_prod, ← (P.reflectionPerm j).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, AddMonoidAlgebra.domCongr_single, P.root_reflectionPerm]
    exact congrArg (fun x => 1 - AddMonoidAlgebra.single x 1) (P.reflection_same j _)
  | one => exact AlgEquiv.congr_fun AddMonoidAlgebra.domCongr_refl _
  | mul w v _ _ hw hv => rw [domCongr_mul, hv, hw]
  | inv w _ hw =>
    conv_lhs => rw [← hw]
    rw [← domCongr_mul, inv_mul_cancel]
    exact AlgEquiv.congr_fun AddMonoidAlgebra.domCongr_refl _

/-- The germs at a point of a torus are free over those that the stabiliser of the point fixes, if
the derived group is simply connected. -/
theorem free_and_finite_stableGerms {I : Type*} [Fintype I] [DecidableEq I] {X : Type*}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {G : ReductiveDatum I X}
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i) {W : Subgroup (X ≃ₗ[ℤ] X)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection)) (s : Multiplicative X →* ℂˣ) :
    Module.Free (stableGerms W s) (torusGerm ℂ X) ∧
      Module.Finite (stableGerms W s) (torusGerm ℂ X) := by
  obtain ⟨m, -, hm⟩ := FixesRegular.exists_fixed_forall (G := G) (s := s) (v := 1)
    ⟨one_mem _, fun _ => rfl, fun β _ => ⟨(rootDatum G).root β, rfl, by simp⟩⟩
  obtain ⟨n, e, -, -, -⟩ := exists_basis_torusGerm_trace_ne_zero (G := G) (c := s) (v := 1)
    (one_mem _) (fun _ h => h) rfl hm
  have h (V : Subgroup (X ≃ₗ[ℤ] X)) (hV : V = pointWeylGroup G s) :
      Module.Free (FixedPoints.subalgebra ℂ (torusGerm ℂ X) V) (torusGerm ℂ X) ∧
        Module.Finite (FixedPoints.subalgebra ℂ (torusGerm ℂ X) V) (torusGerm ℂ X) := by
    subst hV
    exact ⟨.of_basis e, .of_basis e⟩
  exact h _ (by rw [hW, pointStabiliser_eq_pointWeylGroup hG])

/-- **The field of flags of a classical group** whose derived group is simply connected. -/
theorem exists_classicalFlagField {I : Type} [Fintype I] [DecidableEq I] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {G : ReductiveDatum I X} [Finite G.cartan.roots]
    [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))]
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : RootDecomposition φ (rootDatum G))
    {W : Subgroup (X ≃ₗ[ℤ] X)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    (s : Multiplicative X →* ℂˣ) {l : ℕ} (hl : l ≠ 0)
    -- the base ring
    {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R] [Algebra (ClassicalFunctions G) R]
    [IsScalarTower ℂ (ClassicalFunctions G) R] [Algebra.EssFiniteType (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R] (π : R →+* ℂ) [IsLocalHom π]
    (hπ : ∀ f, π (algebraMap (ClassicalFunctions G) R f) = torusValue s (φ f))
    [Algebra (stableGerms W s) R]
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G), ∀ a : stableGerms W s,
      (a : torusGerm ℂ X) = torusGerm.expand s l (φ f) → algebraMap _ R f = algebraMap _ R a) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (_ : Algebra (ClassicalFunctions G) L)
      (_ : IsScalarTower ℂ (ClassicalFunctions G) L) (_ : FaithfulSMul (ClassicalFunctions G) L)
      (_ : Algebra R L) (_ : IsScalarTower ℂ R L) (_ : IsScalarTower (ClassicalFunctions G) R L)
      (_ : FaithfulSMul R L) (_ : Algebra.IsAlgebraic R L) (_ : Algebra (torusGerm ℂ X) L)
      (_ : IsScalarTower ℂ (torusGerm ℂ X) L) (_ : FaithfulSMul (torusGerm ℂ X) L)
      (_ : MulSemiringAction (pointStabiliser W s) L)
      (_ : Algebra (R ⊗[stableGerms W s] torusGerm ℂ X) L)
      (_ : IsScalarTower R (R ⊗[stableGerms W s] torusGerm ℂ X) L)
      (_ : IsFractionRing (R ⊗[stableGerms W s] torusGerm ℂ X) L) (a : G.cartan.roots → L),
      (∀ x : torusGerm ℂ X, algebraMap (R ⊗[stableGerms W s] torusGerm ℂ X) L (1 ⊗ₜ x) =
        algebraMap _ L x) ∧
      (∀ (w : pointStabiliser W s) (x : torusGerm ℂ X),
        w • algebraMap _ L x = algebraMap _ L (w • x)) ∧
      (∀ (w : pointStabiliser W s) (r : R), w • algebraMap R L r = algebraMap R L r) ∧
      (∀ u : L, (∀ w : pointStabiliser W s, w • u = u) → ∃ r s : R, s ≠ 0 ∧
        algebraMap R L s * u = algebraMap R L r) ∧
      (∀ u : L, IsIntegral R u → ∃ (n : ℕ) (c : Fin n → R) (e : Fin n → torusGerm ℂ X),
        u = ∑ i, algebraMap R L (c i) * algebraMap _ L (e i)) ∧
      ∀ f, ((F.cellDatum (base G)).flagPt
        ((algebraMap (torusGerm ℂ X) L : _ →* L).comp (torusGerm.point s l)) a).toAlgHom f =
          algebraMap (ClassicalFunctions G) L f := by
  have := finite_closure_reflection (P := rootDatum G)
  have : Finite W := hW ▸ this
  let b := base G
  let D := F.cellDatum b
  have : D.P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  have hst : pointStabiliser W s = Subgroup.closure {w | ∃ i, s (ofAdd (D.P.root i)) = 1 ∧
      D.P.reflection i = w} := by
    rw [hW, pointStabiliser_eq_pointWeylGroup hG]
    rfl
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have := IsRegularLocalRing.isDomain R
  have := IsRegularLocalRing.isRegularRing R
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, a, h1, h2, h3, h4, h5, h6⟩ :=
    exists_flagField D (fun i => mem_lpos_cellDatum F b) hr s hl hst π hπ hcl
      (maximalIdeal_stableGerms_le_span D F b hW s hl)
  have := Fintype.ofFinite G.cartan.roots
  have := Fintype.ofFinite (pointStabiliser W s)
  have := (free_and_finite_stableGerms hG hW s).1
  have := (free_and_finite_stableGerms hG hW s).2
  obtain ⟨i13, i14, h7, i15⟩ := exists_isFractionRing_tensorProduct (A := stableGerms W s)
    (K := torusGerm ℂ X) h1 h2 h3 h4 h5
  obtain ⟨δ, hδ, hδ'⟩ := (map_classFunctions D F b hW).ge
    (hW ▸ prod_one_sub_mem_torusInvariants ℂ (rootDatum G))
  have := Algebra.FiniteType.isNoetherianRing ℂ (ClassicalFunctions G)
  have : Module.Flat (ClassicalFunctions G) R :=
    Algebra.FormallySmooth.flat_of_essFiniteType _ _
  have := isDomain_classicalFunctions G
  have : FaithfulSMul (ClassicalFunctions G) R := inferInstance
  have hinj : Function.Injective (algebraMap (ClassicalFunctions G) L) := by
    rw [IsScalarTower.algebraMap_eq (ClassicalFunctions G) R L]
    exact (FaithfulSMul.algebraMap_injective R L).comp (FaithfulSMul.algebraMap_injective _ R)
  have : IsScalarTower ℂ R L := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply ℂ (ClassicalFunctions G) R,
      ← IsScalarTower.algebraMap_apply (ClassicalFunctions G) R L,
      ← IsScalarTower.algebraMap_apply ℂ (ClassicalFunctions G) L]
  refine ⟨L, i1, i2, i3, i4, (faithfulSMul_iff_algebraMap_injective _ _).2 hinj, i5, this, i6, i7,
    i11, i8, i9, i10, i12, i13, i14, i15, a, h7, h2, h3, h4,
    fun u => exists_eq_sum_char_of_isIntegral D hδ hδ' ((Units.coeHom ℂ).comp s) hl ?_ ?_ ?_ h1 h2
      h3 h4, h6⟩
  · exact hst.trans (by simp)
  · exact fun f => (isUnit_map_iff π _).symm.trans (by rw [hπ, isUnit_iff_ne_zero]; rfl)
  · exact fun f hf a ha => hcl f hf a ha

end StatementNotions.GenusOne
