/-
Connections on the quantum group over the functions on a classical group.
-/
import Canon.Lemmas.RingTheory.EtaleDerivation
import Canon.Lemmas.StatementNotions.GenusOne.CentralTraces
import Canon.Lemmas.StatementNotions.GenusOne.ChevalleyFrame
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFractions
import Canon.Lemmas.StatementNotions.GenusOne.LatticeConnection
import Canon.Lemmas.StatementNotions.GenusOne.LoopBaseChange
import Canon.Lemmas.StatementNotions.GenusOne.LoopConnection
import Canon.Lemmas.StatementNotions.GenusOne.LoopImage
import Canon.Lemmas.StatementNotions.GenusOne.LoopInjective
import Canon.Lemmas.StatementNotions.GenusOne.LusztigConnection
import Canon.Lemmas.StatementNotions.GenusOne.PartialTrace
import Canon.Lemmas.StatementNotions.GenusOne.PowerMonomials
import Canon.Lemmas.StatementNotions.GenusOne.TwistMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists

/-!
# Connections on the quantum group

The quantum group `U` at a root of unity of order `l` is an algebra over its `l`-centre, an étale
extension of the functions on the classical group.  The tangent vectors of the group move these
functions by conjugation.  Brackets of tangent vectors act on the columns over `U` along this, and
commute with the matrix of the R-matrix and with the Harish-Chandra centre.

## Main definition

* `StatementNotions.GenusOne.basisMatrix`: the matrix of an element of `End V ⊗ C`.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_connection`
-/

noncomputable section

open CategoryTheory MonoidalCategory Coalgebra HopfAlgebra Module QuantumGroup ChainFactorization
  ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety
open StatementNotions.SmallHopf (quantumTrace)
open Uq.latticeSpecialization (K monomial)
open scoped Matrix TensorProduct

namespace StatementNotions.GenusOne

/-- The matrix of an element of `End V ⊗ C` in a basis of `V`. -/
def basisMatrix {k V C ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Ring C] [Algebra k C]
    [Fintype ι] [DecidableEq ι] (b : Basis ι k V) : Module.End k V ⊗[k] C →ₐ[k] Matrix ι ι C :=
  (matrixOfTensor ι k C).toAlgHom.comp
    (Algebra.TensorProduct.map (LinearMap.toMatrixAlgEquiv b).toAlgHom (.id k C))

/-- The entries of the matrix. -/
theorem basisMatrix_apply {k V C ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Ring C]
    [Algebra k C] [Fintype ι] [DecidableEq ι] (b : Basis ι k V) (x : Module.End k V ⊗[k] C)
    (i j : ι) : basisMatrix b x i j = entriesOf x (b.coord i ∘ₗ LinearMap.applyₗ (b j)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, ← hx, ← hy, Matrix.add_apply]
  | tmul x c =>
    rw [entriesOf_tmul]
    change matrixOfTensor ι k C (LinearMap.toMatrixAlgEquiv b x ⊗ₜ c) i j = _
    rw [matrixOfTensor_tmul]
    simp [LinearMap.toMatrixAlgEquiv_apply, Algebra.smul_def, Algebra.commutes]

/-- The entries of an element that a map on the first leg changes. -/
private theorem entriesOf_rTensor {k V W C : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] (τ : V →ₗ[k] W) (x : V ⊗[k] C)
    (ξ : Dual k W) : entriesOf (τ.rTensor C x) ξ = entriesOf x (ξ ∘ₗ τ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x c => simp [entriesOf_tmul]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- All brackets have connections. -/
private theorem mem_connectionVectors
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1} (hFr : IsFrobeniusMap D 1 Fr)
    {v : PointDerivation ℂ (ClassicalFunctions G)} (hv : v ∈ Submodule.span ℂ {u |
      ∃ v w : PointDerivation ℂ (ClassicalFunctions G), ⁅v, w⁆ = u}) :
    v ∈ connectionVectors Fr := by
  classical
  obtain ⟨φ, F, -, he, hf⟩ := exists_triangularFrame_lieVector G
  refine (Submodule.span_le (p := (connectionVectors Fr).toSubmodule)).2 ?_ hv
  rintro _ ⟨v, w, rfl⟩
  refine F.lie_mem (fun i => ?_) (fun i => ?_) v w
  · obtain ⟨i, rfl⟩ := (CommutingPairs.simpleEquiv G).surjective i
    exact ⟨_, he i ▸ isConnectionElement_neg_E hFr i⟩
  · obtain ⟨i, rfl⟩ := (CommutingPairs.simpleEquiv G).surjective i
    exact ⟨_, hf i ▸ isConnectionElement_neg_F hFr i⟩

variable [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}

variable [DecidableEq I] (hP : P.IsRMatrix)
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
  {v : PointDerivation ℂ (ClassicalFunctions G)} (hv : v ∈ Submodule.span ℂ {u |
    ∃ v w : PointDerivation ℂ (ClassicalFunctions G), ⁅v, w⁆ = u})
  (V : FreeLusztigRep G ℂ q) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)

include hP hR hD hj hjZ hZ hw hg hZ' hv

/-- Connections on the quantum group that commute with the quantum traces. -/
private theorem exists_connection_trace :
    ∃ F : (ι → Uq.latticeSpecialization ℂ G.weightDatum q) →+
        (ι → Uq.latticeSpecialization ℂ G.weightDatum q),
      (∀ (t : Z) m, F (t • m) = v.conjugationField.etaleExtension Z t • m + t • F m) ∧
      (∀ m, F (basisMatrix b (P.matrix V) *ᵥ m) = basisMatrix b (P.matrix V) *ᵥ F m) ∧
      ∀ W, (∀ m, F (fun i => m i * entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W)) =
          fun i => F m i * entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W)) ∧
        ∀ m, F (basisMatrix b (firstLeg (weightAction D V.obj)
            (entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W))) *ᵥ m) =
          basisMatrix b (firstLeg (weightAction D V.obj)
            (entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W))) *ᵥ F m := by
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  let O := ClassicalFunctions G
  obtain ⟨Fr, hFr, hc⟩ := exists_isFrobeniusMap_range_le_center_of_bicharacter (g := 1) hq.1 hD
  let L := loopSubalgebra D 1 (.b 0)
  have hl : SurfaceLoop.b (0 : Fin 1) ∈ ModuliGenerators.positiveLoops 1 := ⟨0, .inr rfl⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily hl (hP.isLoopFamily D)
  have hφi := HalfRMatrix.injective hl hφ
  obtain ⟨hφE, hφK, hE⟩ := HalfRMatrix.mem_evenPart hq.1 hφ
  obtain ⟨j', hj', hji, hjF⟩ := P.exists_isClassicalMap hq.1 hFr 0 hφ
  obtain rfl : j' = j := by
    obtain ⟨κ, c, hc⟩ := exists_basis_coeff G
    refine AlgHom.toLinearMap_injective (c.ext fun i => ?_)
    obtain ⟨V, _, v, ψ, hi⟩ := hc i
    rw [hi]
    exact (hj' V v ψ).trans (hj V v ψ).symm
  obtain ⟨φ₀, -, hφ₀, -⟩ := exists_triangularFrame_lieVector G
  -- the functions on the group in the algebra of the loop
  let ι₀ : O →ₐ[ℂ] L := (loopFunction Fr).codRestrict L fun f => (hjF f).1
  have hι (f : O) : φ (ι₀ f) = j' f := (hjF f).2
  have hιc (f : O) (a : L) : ι₀ f * a = a * ι₀ f := Subtype.ext
    (Subalgebra.mem_center_iff.1 (hc ⟨_, rfl⟩) (a : moduliAlgebra D 1)).symm
  let _ : Algebra O L := ι₀.toRingHom.toAlgebra' hιc
  have : IsScalarTower ℂ O L := .of_algebraMap_eq fun c => (ι₀.commutes c).symm
  let _ : Module O U := Module.compHom U (algebraMap O Z)
  have : IsScalarTower O Z U := .of_algebraMap_smul fun _ _ => rfl
  let ψ : L →ₗ[O] U :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun f a => by
        change φ (ι₀ f * a) = algebraMap O Z f • φ a
        rw [map_mul, hι, Algebra.smul_def, hjZ] }
  have hψ : IsBaseChange Z (ψ.compLeft ι) := (isBaseChange_of_evenPart hq.1.odd hφi hφE hφK hE
    (fun x hx => (hj.exists_eq_K hφ₀ hP hx).imp fun f hf => (hι f).trans hf.1)
    (fun u hu => (hj.exists_eq_K_mul hji hP hu).imp fun x hx =>
      hx.imp_right fun ⟨f, hf⟩ => ⟨f, (hι f).trans hf⟩) hZ
    (fun x => (hZ' _).2 (K_mem_span_monomial hw G.weightDatum hg x))
    (fun t => span_monomial_le hq.1 hw hg ((hZ' _).1 ⟨t, rfl⟩)) fun _ => rfl).finitePow ι
  -- the connection
  obtain ⟨h, hv⟩ := mem_connectionVectors hFr hv
  obtain ⟨F₀, hF₀, hFX, hFz⟩ := hv.exists_loop (.b 0) V b
  obtain ⟨F, hF, hFψ, hFT⟩ := exists_connection_baseChange hψ
    (ξ := v.conjugationField) (ξ' := v.conjugationField.etaleExtension Z)
    (Derivation.etaleExtension_algebraMap Z _) F₀.toAddMonoidHom fun f m => funext fun i => by
      have h1 := hF₀ f (ι₀ f) (ι₀ (v.conjugationField f)) rfl rfl m i
      change F₀ (fun i => ι₀ f * m i) i = ι₀ _ * m i + ι₀ f * F₀ m i
      simp only [hιc]
      rw [h1, add_comm]
  have hmat (Y) (hY : IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D 1) Y)
      (Y' : Module.End ℂ V.obj.V ⊗[ℂ] U)
      (h : ∀ ξ, ∃ h : entriesOf Y ξ ∈ L, φ ⟨_, h⟩ = entriesOf Y' ξ) (m : ι → U) :
      F (basisMatrix b Y' *ᵥ m) = basisMatrix b Y' *ᵥ F m := by
    choose h1 h2 using h
    let X : Matrix ι ι L := .of fun i j => ⟨_, h1 (b.coord i ∘ₗ LinearMap.applyₗ (b j))⟩
    have hX : basisMatrix b Y' = X.map φ := by
      ext i j
      exact (basisMatrix_apply b Y' i j).trans (h2 _).symm
    rw [hX]
    let T : (ι → L) →ₗ[O] ι → L :=
      { toFun := (X *ᵥ ·)
        map_add' := Matrix.mulVec_add X
        map_smul' := fun a w => Matrix.mulVec_smul X a w }
    let T' : (ι → U) →ₗ[Z] ι → U :=
      { toFun := (X.map φ *ᵥ ·)
        map_add' := Matrix.mulVec_add _
        map_smul' := fun a w => Matrix.mulVec_smul _ a w }
    refine hFT T T' (fun m => funext fun i => ?_) (hFX Y hY X fun _ _ => rfl) m
    change ∑ j, φ (X i j) * φ (m j) = φ (∑ j, X i j * m j)
    rw [map_sum, Finset.sum_congr rfl fun j _ => (map_mul φ _ _).symm]
  have hPV := hmat _ (isInvariantMatrix_loopMatrix (.b 0) V) (P.matrix V) fun ξ => ⟨_, hφ V ξ⟩
  refine ⟨F, hF, hPV, fun W => ⟨fun m => funext fun i => ?_, fun m => ?_⟩⟩
  · let z : L := ⟨entriesOf (loopMatrix D 1 (.b 0) W) (quantumTrace G.twoRhoCoweight W),
      Algebra.subset_adjoin ⟨W, _, rfl⟩⟩
    have hz : φ z = entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W) := hφ W _
    rw [← hz]
    let T : (ι → L) →ₗ[O] ι → L :=
      { toFun := fun m i => m i * z
        map_add' := fun m m' => funext fun i => add_mul _ _ _
        map_smul' := fun f m => funext fun i => mul_assoc (ι₀ f) _ _ }
    let T' : (ι → U) →ₗ[Z] ι → U :=
      { toFun := fun m i => m i * φ z
        map_add' := fun m m' => funext fun i => add_mul _ _ _
        map_smul' := fun f m => funext fun i => smul_mul_assoc _ _ _ }
    exact congrFun (hFT T T' (fun m => funext fun i => (map_mul φ _ _).symm)
      (fun m => funext fun i => hFz z (act_entriesOf_quantumTrace _ W) m i) m) i
  · obtain ⟨τ, hτ, hτ'⟩ := hP.exists_partialTrace hR V W
    have h1 := hmat _ (hτ 1 (.b 0)) (τ.rTensor _ (tensorValue P.matrix W V)) fun ξ => by
      have h2 := entriesOf_rTensor τ (tensorValue (loopMatrix D 1 (.b 0)) W V) ξ
      exact ⟨h2.symm ▸ Algebra.subset_adjoin ⟨W ⊗ V, _, rfl⟩, (congrArg φ (Subtype.ext h2)).trans
        ((hφ (W ⊗ V) _).trans (entriesOf_rTensor τ (tensorValue P.matrix W V) ξ).symm)⟩
    rw [hτ', map_mul] at h1
    obtain ⟨B, hB, -⟩ := isUnit_iff_exists.1
      (((hP.isLoopFamily D).isUnit (isRMatrixFamily_rFamily D) V).map (basisMatrix b).toMonoidHom)
    have h2 : basisMatrix b (P.matrix V) *ᵥ (B *ᵥ m) = m :=
      (Matrix.mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ m) hB).trans (Matrix.one_mulVec m))
    have h3 := h1 (B *ᵥ m)
    rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hPV, h2] at h3

/-- **Connections on the quantum group** over the functions on the classical group: the brackets of
tangent vectors act on the columns over it. -/
theorem HalfRMatrix.IsRMatrix.exists_connection
    {h : torusInvariants ℂ (Subgroup.closure (Set.range
      (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection)) →ₐ[ℂ]
        Uq.latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) :
    ∃ F : (ι → Uq.latticeSpecialization ℂ G.weightDatum q) →+
        (ι → Uq.latticeSpecialization ℂ G.weightDatum q),
      (∀ (t : Z) m, F (t • m) = v.conjugationField.etaleExtension Z t • m + t • F m) ∧
      (∀ m, F (basisMatrix b (P.matrix V) *ᵥ m) = basisMatrix b (P.matrix V) *ᵥ F m) ∧
      ∀ f, (∀ m, F (fun i => m i * h f) = fun i => F m i * h f) ∧
        ∀ m, F (basisMatrix b (firstLeg (weightAction D V.obj) (h f)) *ᵥ m) =
          basisMatrix b (firstLeg (weightAction D V.obj) (h f)) *ᵥ F m := by
  obtain ⟨F, h1, h2, h3⟩ := exists_connection_trace hP hR hD hj hjZ hZ hw hg hZ' hv V b
  have hc (c : ℂ) m : F (c • m) = c • F m := by
    have h := h1 (algebraMap ℂ Z c) m
    rwa [Derivation.map_algebraMap, zero_smul, zero_add, algebraMap_smul, algebraMap_smul] at h
  refine ⟨F, h1, h2, fun f => ?_⟩
  obtain ⟨c, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_repCharacter q (mem_torusInvariants_iff.1 f.2))
  have hf' : f = c.sum fun V a => a • ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ :=
    Subtype.ext (by rw [← hf]; simp [Finsupp.sum])
  let S : Submodule ℂ (Uq.latticeSpecialization ℂ G.weightDatum q) :=
    { carrier := {u | (∀ m, F (fun i => m i * u) = fun i => F m i * u) ∧
        ∀ m, F (basisMatrix b (firstLeg (weightAction D V.obj) u) *ᵥ m) =
          basisMatrix b (firstLeg (weightAction D V.obj) u) *ᵥ F m}
      zero_mem' := by simp [Matrix.zero_mulVec, ← Pi.zero_def]
      add_mem' := fun {x y} hx hy => by
        refine ⟨fun m => ?_, fun m => ?_⟩
        · have h : (fun i => m i * (x + y)) = (fun i => m i * x) + fun i => m i * y :=
            funext fun i => mul_add _ _ _
          rw [h, map_add, hx.1, hy.1]
          exact funext fun i => (mul_add _ _ _).symm
        · rw [map_add, map_add, Matrix.add_mulVec, map_add, hx.2, hy.2, Matrix.add_mulVec]
      smul_mem' := fun a x hx => by
        refine ⟨fun m => ?_, fun m => ?_⟩
        · have h : (fun i => m i * (a • x)) = a • fun i => m i * x :=
            funext fun i => mul_smul_comm _ _ _
          rw [h, hc, hx.1]
          exact funext fun i => (mul_smul_comm a (F m i) x).symm
        · rw [map_smul, map_smul, Matrix.smul_mulVec, hc, hx.2, Matrix.smul_mulVec] }
  suffices h f ∈ S from this
  rw [hf', map_finsuppSum]
  refine sum_mem fun W _ => ?_
  change h (c W • _) ∈ S
  rw [map_smul, hh]
  exact S.smul_mem _ (h3 W)

end StatementNotions.GenusOne
