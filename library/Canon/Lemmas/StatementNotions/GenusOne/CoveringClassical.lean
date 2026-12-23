/-
The functions of a reductive group in the quantum group of a covering group.
-/
import Canon.Lemmas.StatementNotions.CentreHigher.Coefficients
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.CoveringTraces
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCovering
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily

/-!
# The functions of `G` in the quantum group of a covering group

The quantum Frobenius homomorphism of a covering group is that of the group, so that the pull-back
of a representation of the group is the same for both.  Hence the map of the functions on the
covering group to its quantum group extends that of the group.

## Main results

* `StatementNotions.GenusOne.map_quantumFrobenius`: the quantum Frobenius homomorphisms.
* `StatementNotions.GenusOne.map_classicalMap`: the values of the functions in the quantum groups.
-/

open CategoryTheory ChainFactorization QuantumGroup QuantumGroup.ReductiveDatum TensorProduct
open ChainFactorization.IsFrobeniusMap (pullFree)
open Uq (latticeSpecialization deConciniKacSpecialization)

noncomputable section

namespace StatementNotions.GenusOne

section Entries

variable {k : Type*} [Field k] {U U' B : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U']
  [Module k U'] [Ring B] [Algebra k B]

/-- The entries of matrices that a map intertwines. -/
theorem entriesOf_eq_of_endIntertwines {F : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B} (h : EndIntertwines F m m') (v : U) (ψ : Module.Dual k U') :
    entriesOf m ((ψ ∘ₗ F) ∘ₗ LinearMap.applyₗ v) = entriesOf m' (ψ ∘ₗ LinearMap.applyₗ (F v)) :=
  (entriesOf_map_left (LinearMap.compRight k F) m (ψ ∘ₗ LinearMap.applyₗ v)).symm.trans
    ((congrArg (entriesOf · (ψ ∘ₗ LinearMap.applyₗ v)) h).trans
      (entriesOf_map_left (LinearMap.lcomp k U' F) m' (ψ ∘ₗ LinearMap.applyₗ v)))

end Entries

variable {I : Type} [Fintype I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ} {f : Λ →+ M}
  (hC : G'.cartan = G.cartan) (hroot : ∀ i, f (G.root i) = G'.root i)
  (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
  {π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ}
  (hπe : ∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.e G' ℂ i)) =
    envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i))
  (hπf : ∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.f G' ℂ i)) =
    envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i))
  (hq : G.IsFrobeniusOrder q) (hq' : G'.IsFrobeniusOrder q)

include hπe hπf hq hq' in
/-- **The quantum Frobenius homomorphisms** of a group and of its covering. -/
theorem map_quantumFrobenius (a : RestrictedUq G'.latticeDatum ℂ q) :
    π (G'.quantumFrobenius q a) = G.quantumFrobenius q
      (RestrictedUq.mapSubdatum (coweightHom hC hroot hcoroot) ℂ q a) := by
  have h := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  have h' := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq'
  refine DFunLike.congr_fun (f := π.comp (G'.quantumFrobenius q : _ →ₐ[ℂ] _))
    (g := (G.quantumFrobenius q : _ →ₐ[ℂ] G.envelopingAlgebra ℂ).comp
      (RestrictedUq.mapSubdatum (coweightHom hC hroot hcoroot) ℂ q))
    (RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => ?_) a
  · change π (G'.quantumFrobenius q _) =
      G.quantumFrobenius q (RestrictedUq.mapSubdatum _ ℂ q _)
    rw [h'.1, RestrictedUq.mapSubdatum_E, h.1]
    split_ifs
    · rw [envelopingAlgebra.E, map_smul, map_pow, hπe]
      rfl
    · exact map_zero π
  · change π (G'.quantumFrobenius q _) =
      G.quantumFrobenius q (RestrictedUq.mapSubdatum _ ℂ q _)
    rw [h'.2, RestrictedUq.mapSubdatum_F, h.2]
    split_ifs
    · rw [envelopingAlgebra.F, map_smul, map_pow, hπf]
      rfl
    · exact map_zero π
  · change π (G'.quantumFrobenius q _) =
      G.quantumFrobenius q (RestrictedUq.mapSubdatum _ ℂ q _)
    rw [RestrictedUq.mapSubdatum_K, map_K_eq_one, map_K_eq_one, map_one]

variable (hf : Function.Injective f)
  {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
  (hE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
  (hF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
  (hK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))
  {P : HalfRMatrix G q} {P' : HalfRMatrix G' q}
  {Θ Θ' : ∀ C : CartanDatum I, Multiset I → RestrictedUq (RootDatum.rootLattice C) ℂ q ⊗[ℂ]
    deConciniKacSpecialization ℂ C q}
  (hP : ∀ s, P.lowerPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
    (latticeSpecialization.ofRootLattice G.weightDatum) (Θ G.cartan s))
  (hP' : ∀ s, P'.lowerPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
    (latticeSpecialization.ofRootLattice G'.weightDatum) (Θ G'.cartan s))
  (hQ : ∀ s, P.upperPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
    (latticeSpecialization.ofRootLattice G.weightDatum) (Θ' G.cartan s))
  (hQ' : ∀ s, P'.upperPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
    (latticeSpecialization.ofRootLattice G'.weightDatum) (Θ' G'.cartan s))
  (hπh : ∀ μ : M →+ ℤ, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.h G' ℂ μ)) =
    envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (μ.comp f)))
  {ι₀ : ClassicalFunctions G → ClassicalFunctions G'}
  (hι₀ : ∀ (a : ClassicalFunctions G) x, (ι₀ a).1.ofConv x = a.1.ofConv (π x))
  {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
  (hj : P.IsClassicalMap hq j)
  {j' : ClassicalFunctions G' →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
  (hj' : P'.IsClassicalMap hq' j')

include hC hroot hcoroot hf hE hF hK hP hP' hQ hQ' hπe hπf hπh hι₀ hj hj' in
/-- **The functions on a group in the quantum group of its covering.** -/
theorem map_classicalMap (a : ClassicalFunctions G) : j' (ι₀ a) = ι (j a) := by
  obtain ⟨V, _, v, ψ, rfl⟩ := CentreHigher.exists_coeff_eq a
  let V' : ClassicalRep G' ℂ :=
    { V := V.V
      ρ := V.ρ.comp π
      locallyFinite := fun v => by
        obtain ⟨N, hv, hN, h⟩ := V.locallyFinite v
        exact ⟨N, hv, hN, fun a => h (π a)⟩
      iSup_weightSpace := eq_top_iff.2 (V.iSup_weightSpace.ge.trans (iSup_le fun x v hv =>
        Submodule.mem_iSup_of_mem (f x) (mem_weightSpace_comp hπh hv))) }
  have : Module.Finite ℂ V'.V := inferInstanceAs (Module.Finite ℂ V.V)
  have h1 : ι₀ (ClassicalFunctions.coeff V v ψ) = ClassicalFunctions.coeff V' v ψ :=
    Subtype.ext (congrArg WithConv.toConv (LinearMap.ext fun x => hι₀ _ x))
  let i : coveringRep hC hroot hcoroot hf (pullFree hq V) ⟶ pullFree hq' V' :=
    ObjectProperty.homMk ⟨(LinearMap.id : V.V →ₗ[ℂ] V.V), fun a => congrArg V.ρ
      (map_quantumFrobenius hC hroot hcoroot hπe hπf hq hq' a).symm, fun y v hv => by
    by_cases hy : y ∈ f.range
    · obtain ⟨x, rfl⟩ := hy
      rw [weight_coveringRep] at hv
      refine IsQuantumFrobenius.pullbackWeight_induction V.ρ hv fun z hz w hw => ?_
      rw [← hz, map_nsmul]
      exact IsQuantumFrobenius.weightSpace_le_pullbackWeight V'.ρ (f z)
        (mem_weightSpace_comp hπh hw)
    · rw [weight_coveringRep_of_notMem _ _ _ _ _ hy] at hv
      rw [(Submodule.mem_bot ℂ).1 hv]
      exact zero_mem _⟩
  rw [h1, hj', hj, ← entriesOf_map, map_matrix hC hroot hcoroot hf hE hF hK hP hP' hQ hQ']
  exact (entriesOf_eq_of_endIntertwines
    ((P'.endIntertwines_upperMatrix i).mul (P'.endIntertwines_lowerMatrix i)) v ψ).symm

end StatementNotions.GenusOne

end
