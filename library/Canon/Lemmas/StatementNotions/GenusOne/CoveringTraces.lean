/-
The quantum traces of a reductive group and of a covering group.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Lemmas.StatementNotions.GenusOne.ClassTraces
import Canon.Lemmas.StatementNotions.GenusOne.CoveringRep
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrix

/-!
# Quantum traces for a covering group

The R-matrix with one leg in the quantum group depends on the weights only by its torus part.  So
its matrix on an object of `Rep_q(G)` is the one for a covering group, and the quantum traces agree.

## Main results

* `StatementNotions.GenusOne.map_matrix`: the matrices.
* `StatementNotions.GenusOne.map_centralTrace`: the quantum traces.
-/

noncomputable section

open TensorProduct QuantumGroup ChainFactorization FurtherNotions.QuantumGroup.ReductiveDatum
open StatementNotions.SmallHopf

namespace StatementNotions.GenusOne

open Uq (latticeSpecialization deConciniKacSpecialization)

variable {I : Type} [Fintype I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ} {f : Λ →+ M}
  (hC : G'.cartan = G.cartan) (hroot : ∀ i, f (G.root i) = G'.root i)
  (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) (hf : Function.Injective f)
  {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
  (hE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
  (hF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
  (hK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))

include hK in
/-- The torus parts agree. -/
theorem map_torusMatrix (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι (torusMatrix V) =
      torusMatrix (coveringRep hC hroot hcoroot hf V) := by
  refine ext_mul_proj (V := coveringRep hC hroot hcoroot hf V) fun y => ?_
  by_cases hy : y ∈ f.range
  · obtain ⟨x, rfl⟩ := hy
    rw [torusMatrix_mul_proj, proj_coveringRep]
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι)
      (torusMatrix_mul_proj V x)
    rw [map_mul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, hK,
      map_neg] at h
    exact h
  · rw [proj_coveringRep_of_notMem _ _ _ _ _ hy, zero_tmul]
    exact (mul_zero _).trans (mul_zero _).symm

include hE hF hK in
/-- The image of a tensor that belongs to the Cartan datum. -/
theorem map_rootRep (V : FreeLusztigRep G ℂ q) (Θ : ∀ C : CartanDatum I,
      RestrictedUq (RootDatum.rootLattice C) ℂ q ⊗[ℂ] deConciniKacSpecialization ℂ C q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι
      (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)
        (Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (latticeSpecialization.ofRootLattice G.weightDatum) (Θ G.cartan))) =
      Algebra.TensorProduct.map (rootRep (coveringRep hC hroot hcoroot hf V).obj) (AlgHom.id ℂ _)
        (Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (latticeSpecialization.ofRootLattice G'.weightDatum) (Θ G'.cartan)) := by
  obtain ⟨C', h1, h2, r, c, h3⟩ := G'
  obtain rfl : C' = G.cartan := hC
  let G' : ReductiveDatum I M := ⟨G.cartan, h1, h2, r, c, h3⟩
  let V' : FreeLusztigRep G' ℂ q := coveringRep (G := G) (G' := G') rfl hroot hcoroot hf V
  have h1 : ι.comp (latticeSpecialization.ofRootLattice G.weightDatum) =
      latticeSpecialization.ofRootLattice G'.weightDatum := by
    refine deConciniKacSpecialization.algHom_ext_generators (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, latticeSpecialization.ofRootLattice_E, hE,
        latticeSpecialization.ofRootLattice_E]
    · rw [AlgHom.comp_apply, latticeSpecialization.ofRootLattice_F, hF,
        latticeSpecialization.ofRootLattice_F]
    · rw [AlgHom.comp_apply, latticeSpecialization.ofRootLattice_K, hK,
        latticeSpecialization.ofRootLattice_K]
      exact congrArg _ ((congrArg f (Uq.rootSum_root G.weightDatum i)).trans
        ((hroot i).trans (Uq.rootSum_root G'.weightDatum i).symm))
  have h2 : (rootRep V'.obj : _ →ₐ[ℂ] Module.End ℂ V.obj.V) = rootRep V.obj := by
    let S := coweightHom (G := G) (G' := G') rfl hroot hcoroot
    have h (a) : rootRep V'.obj a =
        V.obj.ρ (RestrictedUq.mapSubdatum S ℂ q (RestrictedUq.ofRootLattice _ ℂ q a)) := rfl
    refine RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => ?_
    · rw [h, RestrictedUq.ofRootLattice_E, RestrictedUq.mapSubdatum_E]
      exact congrArg V.obj.ρ (RestrictedUq.ofRootLattice_E _ _ _ _ _).symm
    · rw [h, RestrictedUq.ofRootLattice_F, RestrictedUq.mapSubdatum_F]
      exact congrArg V.obj.ρ (RestrictedUq.ofRootLattice_F _ _ _ _ _).symm
    · rw [h, RestrictedUq.ofRootLattice_K, RestrictedUq.mapSubdatum_K]
      refine congrArg V.obj.ρ (Eq.trans (congrArg _ ?_) (RestrictedUq.ofRootLattice_K _ _ _ _).symm)
      refine DFunLike.congr_fun (f := S.lattice.comp (Uq.rootSum G'.latticeDatum))
        (g := Uq.rootSum G.latticeDatum) (Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_) μ
      exact (congrArg S.lattice (Uq.rootSum_root G'.latticeDatum i)).trans
        ((S.root_eq i).trans (Uq.rootSum_root G.latticeDatum i).symm)
  refine DFunLike.congr_fun (f := (Algebra.TensorProduct.map (AlgHom.id ℂ _) ι).comp
    ((Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)).comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) (latticeSpecialization.ofRootLattice _))))
    (g := (Algebra.TensorProduct.map (rootRep V'.obj : _ →ₐ[ℂ] Module.End ℂ V.obj.V)
      (AlgHom.id ℂ _)).comp (Algebra.TensorProduct.map (AlgHom.id ℂ _)
        (latticeSpecialization.ofRootLattice _))) (Algebra.TensorProduct.ext' fun a b => ?_) _
  rw [h2]
  exact congrArg (rootRep V.obj a ⊗ₜ[ℂ] ·) (DFunLike.congr_fun h1 b)

section Matrix

variable {P : HalfRMatrix G q} {P' : HalfRMatrix G' q}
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

include hE hF hK hP hP' hQ hQ' in
/-- **The matrix of the R-matrix on an object** is the one for a covering group. -/
theorem map_matrix (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι (P.matrix V) =
      P'.matrix (coveringRep hC hroot hcoroot hf V) := by
  have hL (s) : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι (P.lowerOn V s) =
      P'.lowerOn (coveringRep hC hroot hcoroot hf V) s := by
    rw [HalfRMatrix.lowerOn, HalfRMatrix.lowerOn, hP, hP']
    exact map_rootRep hC hroot hcoroot hf hE hF hK V fun C => Θ C s
  have hU (s) : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι (P.upperOn V s) =
      P'.upperOn (coveringRep hC hroot hcoroot hf V) s := by
    rw [HalfRMatrix.upperOn, HalfRMatrix.upperOn, hQ, hQ']
    exact map_rootRep hC hroot hcoroot hf hE hF hK V fun C => Θ' C s
  obtain ⟨N₁, -, h₁⟩ := P.exists_lowerMatrix_eq V
  obtain ⟨N₂, -, h₂⟩ := P.exists_upperMatrix_eq V
  obtain ⟨N₃, -, h₃⟩ := P'.exists_lowerMatrix_eq (coveringRep hC hroot hcoroot hf V)
  obtain ⟨N₄, -, h₄⟩ := P'.exists_upperMatrix_eq (coveringRep hC hroot hcoroot hf V)
  let n := N₁ + N₂ + N₃ + N₄
  rw [HalfRMatrix.matrix, HalfRMatrix.matrix, h₁ n (by omega), h₂ n (by omega), h₃ n (by omega),
    h₄ n (by omega), map_mul, map_mul, map_mul, map_torusMatrix hC hroot hcoroot hf hK]
  simp only [map_sum, hL, hU]
  rfl

include hE hF hK hP hP' hQ hQ' in
/-- **The quantum trace on an object** is the one for a covering group. -/
theorem map_entriesOf_quantumTrace (V : FreeLusztigRep G ℂ q) :
    ι (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) =
      entriesOf (P'.matrix (coveringRep hC hroot hcoroot hf V))
        (quantumTrace G'.twoRhoCoweight (coveringRep hC hroot hcoroot hf V)) := by
  have h1 : quantumTrace G'.twoRhoCoweight (coveringRep hC hroot hcoroot hf V) =
      quantumTrace G.twoRhoCoweight V := by
    have h2 : (-G'.twoRhoCoweight).comp f = -G.twoRhoCoweight := AddMonoidHom.ext fun x => by
      change -G'.twoRhoCoweight (f x) = -G.twoRhoCoweight x
      simp only [ReductiveDatum.twoRhoCoweight_apply, hC, hcoroot]
    have h3 : rep (coveringRep hC hroot hcoroot hf V) (K G' q (-G'.twoRhoCoweight)) =
        rep V (K G q (-G.twoRhoCoweight)) := by
      rw [← h2]
      exact congrArg V.obj.ρ (RestrictedUq.mapSubdatum_K _ _ _ _)
    exact congrArg (fun z => LinearMap.trace ℂ V.obj.V ∘ₗ LinearMap.mulLeft ℂ z) h3
  have h4 (X : Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) : ι (entriesOf X ξ) =
        entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ι X) ξ := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
    | tmul a b => rw [Algebra.TensorProduct.map_tmul, entriesOf_tmul, entriesOf_tmul, map_smul]; rfl
  rw [h1, h4, ← map_matrix hC hroot hcoroot hf hE hF hK hP hP' hQ hQ']
  rfl

include hC hroot hcoroot hf hE hF hK hP hP' hQ hQ' in
/-- **The Harish-Chandra centre of a covering group** contains that of the group. -/
theorem map_centralTrace [DecidableEq I]
    {h : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₗ[ℂ]
      latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    {h' : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G').reflection)) →ₗ[ℂ]
      latticeSpecialization ℂ G'.weightDatum q}
    (hh' : ∀ V, h' ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P'.matrix V) (quantumTrace G'.twoRhoCoweight V))
    {a : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection))}
    {b : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G').reflection))}
    (hab : (b : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.mapDomain f (a : AddMonoidAlgebra ℂ Λ)) :
    ι (h a) = h' b := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_repCharacter q (mem_torusInvariants_iff.1 a.2))
  have h1 : a = ∑ V ∈ c.support, c V • ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ :=
    Subtype.ext (by rw [← hc]; simp [Finsupp.sum])
  have h2 : b = ∑ V ∈ c.support, c V • ⟨repCharacter (coveringRep hC hroot hcoroot hf V),
      repCharacter_mem_torusInvariants _⟩ := by
    refine Subtype.ext (hab.trans ?_)
    rw [← hc]
    let L := AddMonoidAlgebra.mapDomainLinearMap ℂ ℂ f
    refine (map_sum L _ _).trans ((Finset.sum_congr rfl fun V _ => ?_).trans
      (map_sum (Subalgebra.val _) _ _).symm)
    exact (map_smul L _ _).trans
      (congrArg (c V • ·) (repCharacter_coveringRep hC hroot hcoroot hf V).symm)
  rw [h1, h2, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_smul, map_smul, map_smul, hh, hh',
    map_entriesOf_quantumTrace hC hroot hcoroot hf hE hF hK hP hP' hQ hQ']

end Matrix

end StatementNotions.GenusOne

end
