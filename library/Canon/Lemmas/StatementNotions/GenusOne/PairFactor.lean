/-
The triangular factor of the commutator near a commuting pair.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.StatementNotions.GenusOne.FrobeniusFactors
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Canon.Lemmas.StatementNotions.GenusOne.TriangularNear

/-!
# The triangular factor of the commutator near a commuting pair

Near a commuting pair the commutator of two points of the group is near `1`, and it is the product
of an upper and a lower triangular point.  The quantum group at a root of unity gives these factors:
they are the two halves of the R-matrix at the boundary of the punctured torus.  But they do not
depend on the root of unity.

## Main definitions

* `StatementNotions.GenusOne.IsLowerFactor`: the lower triangular factor of a point near `1`.

## Main results

* `StatementNotions.GenusOne.IsLowerFactor.eq`: it is unique.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_isLowerFactor`: that of the commutator.
-/

open AffineGroup IsLocalRing TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open ShortProofs.GoodLocus

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}

/-- A point `u` is the **lower triangular factor** of a point `w`, and it is near `1` modulo `m`. -/
def IsLowerFactor {S : Type*} [CommRing S] [Algebra ℂ S] (m : Ideal S)
    (w u : Points ℂ (ClassicalFunctions G) S) : Prop :=
  (∀ f, u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m) ∧ ∃ t p,
    IsTriangular (.closure (Set.range fun i => -G.root i)) t u ∧
      IsTriangular (.closure (Set.range G.root)) t p ∧ p * u = w

/-- The lower triangular factor of a point near `1` is unique. -/
theorem IsLowerFactor.eq {S : Type*} [CommRing S] [Algebra ℂ S] {m : Ideal S} [IsHausdorff m S]
    {w u u' : Points ℂ (ClassicalFunctions G) S}
    (hw : ∀ f, w.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m) (h : IsLowerFactor m w u)
    (h' : IsLowerFactor m w u') : u = u' := by
  obtain ⟨hu, t, p, hut, hpt, hpu⟩ := h
  obtain ⟨hu', t', p', hut', hpt', hpu'⟩ := h'
  refine eq_of_isTriangular (m := m) hu (map_mk_eq_one_iff.1 ?_) hu' hut hpt hut' hpt'
    (hpu.trans hpu'.symm)
  rw [← map_mk_eq_one_iff] at hw hu
  rwa [← hpu, map_mul, hu, mul_one] at hw

variable [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}

/-- **The boundary matrix of a pull-back** has the values of the classical moment map as entries. -/
theorem coef_secondLeg_momentMatrix_pullFree {g : ℕ}
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g} (hFr : IsFrobeniusMap D g Fr)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {B : Type*} [Ring B] [Algebra ℂ B]
    (e : moduliAlgebra D g →ₐ[ℂ] B) (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (v : L.V)
    (φ : Module.Dual ℂ L.V) :
    coef (secondLeg _ e (momentMatrix D g (pullFree hq.1 L))) v φ =
      e (Fr (momentMap (ClassicalFunctions G) g (ClassicalFunctions.coeff L v φ))) := by
  rw [← entriesOf_coeffMatrix_applyₗ]
  refine (entriesOf_map _ _ _).trans (congrArg e ?_)
  refine (congrArg (fun X => entriesOf X (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v))
    (IsFrobeniusMap.map_momentMap hq.1 L hFr hD).symm).trans ?_
  exact (entriesOf_map _ _ _).trans (congrArg Fr (entriesOf_map _ _ _))

/-- **The commutator near a commuting pair has a lower triangular factor**: the matrices of half the
R-matrix at the boundary. -/
theorem HalfRMatrix.IsRMatrix.exists_isLowerFactor (hP : P.IsRMatrix)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1} (hFr : IsFrobeniusMap D 1 Fr)
    {S B : Type*} [CommRing S] [IsLocalRing S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    (hS : relationIdeal (ClassicalFunctions G) 1 ≤ (maximalIdeal S).comap (algebraMap _ S)) [Ring B]
    [Algebra ℂ B] [Algebra S B] [IsScalarTower ℂ S B] (hinj : Function.Injective (algebraMap S B))
    {e : moduliAlgebra D 1 →ₐ[ℂ] B} (he : ∀ f, e (Fr f) = algebraMap S B (algebraMap _ S f))
    {m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B}
    (hm : ∀ V, secondLeg _ m (P.matrix V) = secondLeg _ e (momentMatrix D 1 V))
    {d : Multiplicative Λ →* Sˣ}
    (hd : ∀ y, m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S B (d (.ofAdd y))) (hd1 : ∀ y, residue S (d y) = 1) :
    ∃ u, IsLowerFactor (maximalIdeal S) ((commutatorProduct
        (universalPoint (ClassicalFunctions G) 1)).map (IsScalarTower.toAlgHom ℂ _ S)) u ∧
      ∀ M (hM : isGroupRep G M) v φ, coef (secondLeg _ m (P.lowerMatrix (pullObj hq.1 M hM))) v φ =
        algebraMap S B (u.hom (coeffAt hM φ v)) := by
  obtain ⟨u, p, hpu, hu, hp, h⟩ := hP.exists_isTriangular hq.1 hinj (m := m)
    (χ := (Units.coeHom S).comp d) hd (w := (commutatorProduct
      (universalPoint (ClassicalFunctions G) 1)).map (IsScalarTower.toAlgHom ℂ _ S))
    fun M hM v φ => by
      have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
      refine (congrArg (fun X => coef X v φ) (hm _)).trans ?_
      exact (coef_secondLeg_momentMatrix_pullFree hFr hD e (toClassicalRep G M hM) v φ).trans (he _)
  refine ⟨u, ⟨mem_of_isTriangular hu hp (fun x => ?_) fun f => ?_, _, p, hu, hp, hpu⟩, h⟩
  · have h1 := hd1 (.ofAdd (-x))
    rwa [← map_one (residue S), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at h1
  · rw [hpu]
    have h1 := hS (Ideal.subset_span ⟨f, rfl⟩)
    rwa [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply] at h1

end StatementNotions.GenusOne

end
