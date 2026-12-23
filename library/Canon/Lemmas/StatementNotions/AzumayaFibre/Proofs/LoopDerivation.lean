/-
Derivations from the loops and the exact sequences of irreducible representations.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Derivation
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRep
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Deformation
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Canon.Lemmas.StatementNotions.SmallHopf.PairRep

/-!
# Derivations from loops

Let the moduli algebra act on the simple module `W` over a point `χ` of `G ^ (2 g)`.  The matrix of
a loop on an object of finite rank is an operator on the tensor product with `W` that commutes with
the small quantum group, and on a pulled back representation it acts by the point of the loop.  An
exact sequence that deforms an irreducible representation then gives derivations with values in the
operators on `W`.

## Main results

* `StatementNotions.AzumayaFibre.pairRep_loopMatrix_pullFree`: the operator of a loop on a pulled back
  representation.
* `StatementNotions.AzumayaFibre.exists_derivation_of_sequence`: the derivations.
-/

open TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree loopOf)

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

section Operator

variable {k A V V' W : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] {π : A →ₐ[k] Module.End k W}

/-- Maps between matrices are maps between their operators. -/
private theorem rTensor_comp_pairRep {F : V →ₗ[k] V'} {X : Module.End k V ⊗[k] A}
    {X' : Module.End k V' ⊗[k] A} (h : EndIntertwines F X X') :
    F.rTensor W ∘ₗ pairRep (AlgHom.id k (Module.End k V)) π X =
      pairRep (AlgHom.id k (Module.End k V')) π X' ∘ₗ F.rTensor W := by
  let Φ : (V →ₗ[k] V') ⊗[k] A →ₗ[k] V ⊗[k] W →ₗ[k] V' ⊗[k] W :=
    TensorProduct.homTensorHomMap (RingHom.id k) V W V' W ∘ₗ π.toLinearMap.lTensor _
  have h1 (X : Module.End k V ⊗[k] A) :
      F.rTensor W ∘ₗ pairRep (AlgHom.id k (Module.End k V)) π X = Φ (afterMap A F X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
    | tmul e a => exact TensorProduct.ext' fun v w => rfl
  have h2 (X : Module.End k V' ⊗[k] A) :
      pairRep (AlgHom.id k (Module.End k V')) π X ∘ₗ F.rTensor W = Φ (beforeMap A F X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
    | tmul e a => exact TensorProduct.ext' fun v w => rfl
  rw [h1, h2]
  exact congrArg Φ h

/-- The operator of a matrix of numbers. -/
private theorem pairRep_eq_rTensor {X : Module.End k V ⊗[k] A} {a : Module.End k V}
    (h : Algebra.TensorProduct.map (AlgHom.id k _) π X = a ⊗ₜ 1) :
    pairRep (AlgHom.id k (Module.End k V)) π X = a.rTensor W := by
  rw [pairRep, AlgHom.comp_apply, h]
  exact TensorProduct.ext' fun v w => rfl

end Operator

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The matrix of a loop on a pulled back representation acts by the point. -/
theorem pairRep_loopMatrix_pullFree (hFr : IsFrobeniusMap D g Fr)
    {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W} (hπ : ∀ f, π (Fr f) = algebraMap ℂ _ (χ f))
    (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (i : Fin g ⊕ Fin g) {a : Module.End ℂ L.V}
    (ha : ∀ v φ, φ (a v) = χ ((universalPoint (ClassicalFunctions G) g i).hom
      (ClassicalFunctions.coeff L v φ))) :
    pairRep (AlgHom.id ℂ (Module.End ℂ L.V)) π (loopMatrix D g (loopOf i) (pullFree hq.1 L)) =
      a.rTensor W := by
  let P := pullFree hq.1 L
  let a' : Module.End ℂ P.obj.V := a
  have : Module.Finite ℂ P.obj.V := P.property.1
  have h1 (v : P.obj.V) (φ : Module.Dual ℂ P.obj.V) : coef (loopMatrix D g (loopOf i) P) v φ =
      Fr ((universalPoint (ClassicalFunctions G) g i).hom (ClassicalFunctions.coeff L v φ)) := by
    obtain ⟨_, h⟩ := hFr
    rcases i with n | n
    exacts [(h L ‹_› n v φ).1.symm, (h L ‹_› n v φ).2.symm]
  have e : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ P.obj.V)) π
      (loopMatrix D g (loopOf i) P) = a' ⊗ₜ 1 := by
    refine eq_of_coef (Module.finBasis ℂ P.obj.V) fun m n => ?_
    rw [coef, entriesOf_map, ← coef, h1, hπ, coef_tmul, Algebra.algebraMap_eq_smul_one]
    exact congrArg (· • (1 : Module.End ℂ W)) (ha _ _).symm
  exact pairRep_eq_rTensor e

variable [DecidableEq I]

/-- **The derivations from the exact sequence of an irreducible representation.** -/
theorem exists_derivation_of_sequence (hFr : IsFrobeniusMap D g Fr)
    {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W} {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
    (hπ : ∀ f, π (Fr f) = algebraMap ℂ _ (χ f)) (hφ : IsMomentMap π φ) {w : List I}
    (hw : G.cartan.IsLongestWord w) {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V]
    {x : (Fin w.length ⊕ Fin w.length) ⊕ I → Module.End ℂ L.V}
    {V' V : FreeLusztigRep G ℂ q} {β : pullFree hq.1 L ⟶ V'} {α : V' ⟶ V}
    {γ : V ⟶ pullFree hq.1 L} {s : L.V →ₗ[ℂ] V.obj.V}
    {d : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] L.V →ₗ[ℂ] V'.obj.V}
    (hβ : Function.Injective β.hom.1) (hβα : Function.Exact β.hom.1 α.hom.1)
    (hαγ : Function.Exact α.hom.1 γ.hom.1) (hs : ∀ v, γ.hom.1 (s v) = v)
    (hd : ∀ x y, d (x * y) = rep V' (specToSmallHopf G q x) ∘ₗ d y +
      Uq.counitSpec ℂ G.cartan q y • d x)
    (hdα : ∀ x, α.hom.1 ∘ₗ d x = rep V (specToSmallHopf G q x) ∘ₗ s -
      Uq.counitSpec ℂ G.cartan q x • s)
    (hdf : ∀ j v, d (centralParameter G q w j) v = β.hom.1 (x j v))
    (i : Fin g ⊕ Fin g) {a : Module.End ℂ L.V}
    (ha : ∀ v φ, φ (a v) = χ ((universalPoint (ClassicalFunctions G) g i).hom
      (ClassicalFunctions.coeff L v φ))) (v : L.V) (η : Module.Dual ℂ L.V) :
    ∃ δ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] Module.End ℂ W,
      (∀ y z, δ (y * z) = δ y * φ (specToSmallHopf G q z) + φ (specToSmallHopf G q y) * δ z) ∧
        ∀ j, δ (centralParameter G q w j) = η (a (x j v) - x j (a v)) • 1 := by
  let X (V : FreeLusztigRep G ℂ q) : Module.End ℂ (V.obj.V ⊗[ℂ] W) :=
    pairRep (AlgHom.id ℂ (Module.End ℂ V.obj.V)) π (loopMatrix D g (loopOf i) V)
  have hX (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q) :
      Commute (X V) (Hopf.tensorRep (rep V) φ h) :=
    (hφ (loopOf i) V h).map (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ))
  have hN {V V' : FreeLusztigRep G ℂ q} (f : V ⟶ V') :
      f.hom.1.rTensor W ∘ₗ X V = X V' ∘ₗ f.hom.1.rTensor W :=
    rTensor_comp_pairRep (intertwines_loopMatrix (loopOf i) f)
  have hL : X (pullFree hq.1 L) = a.rTensor W := pairRep_loopMatrix_pullFree hFr hπ L i ha
  have hβε (y : Uq.deConciniKacSpecialization ℂ G.cartan q) :
      rep V' (specToSmallHopf G q y) ∘ₗ β.hom.1 = Uq.counitSpec ℂ G.cartan q y • β.hom.1 := by
    rw [← comp_rep, ← counit_specToSmallHopf]
    refine LinearMap.ext fun v => ?_
    have hv := rep_apply_of_mem_smallInvariants (V := pullFree hq.1 L) (v := v)
      ((IsFrobeniusMap.smallInvariants_pullFree hq.1 L).ge Submodule.mem_top)
      (specToSmallHopf G q y)
    exact (congrArg β.hom.1 hv).trans (map_smul _ _ _)
  obtain ⟨δ, hδ, hδf⟩ := exists_derivation (Uq.comulSpec G.isFiniteType isGoodValue)
    (Uq.counitSpec ℂ G.cartan q)
    (DFunLike.congr_fun (Uq.counitSpec_rTensor G.isFiniteType isGoodValue)) (specToSmallHopf G q)
    comul_specToSmallHopf φ (rep V) (rep V') hβ hβα hαγ (LinearMap.ext hs) hβε (comp_rep α) hd hdα
    ((hN β).symm.trans (congrArg (β.hom.1.rTensor W ∘ₗ ·) hL)) (hN α)
    ((hN γ).trans (congrArg (· ∘ₗ γ.hom.1.rTensor W) hL)) (hX V) (hX V') v η
  refine ⟨δ, hδ, fun j => hδf _ (x j) ?_ ?_ ?_⟩
  · exact lTensor_comulSpec_of_mem_lCenter hw (centralParameter_mem_lCenter hw j)
  · exact specToSmallHopf_centralParameter hw j
  · exact LinearMap.ext (hdf j)

end StatementNotions.AzumayaFibre
