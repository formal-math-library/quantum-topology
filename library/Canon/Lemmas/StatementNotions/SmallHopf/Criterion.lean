/-
The integral of the small quantum group and the ideal of the moment map.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices
import Canon.Lemmas.StatementNotions.SmallHopf.Fusion
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# The criterion for functions of the moment ideal

A loop family that is `1` on the pull-backs of classical representations comes from one element of
the small quantum group, which the integral absorbs. Where the relations of the closed surface
vanish, the boundary matrices are such a family. So a function whose image lies in the moment ideal
vanishes, modulo the relations, behind the integral of the boundary.

## Main results

* `StatementNotions.SmallHopf.entriesOf_sub_one_mul_eq_zero`: the integral absorbs a loop family.
* `StatementNotions.SmallHopf.map_momentMatrix_pullFree_eq_one`: the boundary matrices of pull-backs.
* `StatementNotions.SmallHopf.smul_apply_eq_zero`: the criterion.
* `StatementNotions.SmallHopf.sum_apply_eq_zero`: integrals over several objects.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- The crossing with a pull-back is trivial for a loop family which is `1` on it. -/
theorem tensorValue_pullFree_eq (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {B : Type*} [Ring B] [Algebra ℂ B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V]
    (h : X (IsFrobeniusMap.pullFree hq.1 F) = 1) (V : FreeLusztigRep G ℂ q) :
    tensorValue X (IsFrobeniusMap.pullFree hq.1 F) V =
      rightFactor (IsFrobeniusMap.pullFree hq.1 F).obj.V (X V) := by
  have h1 := hX.fusion (IsFrobeniusMap.pullFree hq.1 F) V
  have h2 : (rFamily D (IsFrobeniusMap.pullFree hq.1 F) V).1 = 1 :=
    rMatrix_eq_one_left hq.1 hD (IsFrobeniusMap.smallInvariants_pullFree hq.1 F) V
  have h3 : leftFactor V.obj.V (1 : Module.End ℂ (IsFrobeniusMap.pullFree hq.1 F).obj.V ⊗[ℂ] B) =
    1 := (leftFactor V.obj.V).map_one'
  have h4 : Slot.sc B (1 : Module.End ℂ ((IsFrobeniusMap.pullFree hq.1 F).obj.V ⊗[ℂ] V.obj.V)) =
    1 := rfl
  rwa [h2, h, h3, h4, one_mul, one_mul, one_mul] at h1

/-- **The integral absorbs a loop family** that is `1` on the pull-backs. -/
theorem entriesOf_sub_one_mul_eq_zero (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {B : Type*} [Ring B] [Algebra ℂ B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X)
    (h : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V], X (IsFrobeniusMap.pullFree hq.1 F) = 1)
    {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ y) * x))
    {V : FreeLusztigRep G ℂ q} {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)}
    (hξ : ∀ a, ξ (rep V a) = l a) (W : FreeLusztigRep G ℂ q)
    (η : Module.Dual ℂ (Module.End ℂ W.obj.V)) :
    entriesOf (X W - 1) η * entriesOf (X V) ξ = 0 := by
  obtain ⟨m, hm⟩ := exists_forall_map_rep_eq X hX.natural fun F _ V =>
    tensorValue_pullFree_eq hD hX F (h F) V
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix (D := D) (G := G) (q := q) hD
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  rw [← hm V, ← hm W]
  refine entriesOf_sub_one_mul_of_matrices hP (isUniversalRMatrix hR) hl hl' ?_ (rep W) η (rep V) hξ
  rw [hR, hm, ← rep_tensorObj]
  exact (congrArg (Slot.sc B (rMatrix D P P) * ·) (hm (P ⊗ P))).trans (hX.fusion P P)

variable {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- Where the relations vanish the boundary matrices of the pull-backs are `1`. -/
theorem map_momentMatrix_pullFree_eq_one (hFr : IsFrobeniusMap D g Fr)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {B : Type*} [Ring B] [Algebra ℂ B] (π : moduliAlgebra D g →ₐ[ℂ] B)
    (hπ : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, π (Fr j) = 0)
    (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) π
      (momentMatrix D g (IsFrobeniusMap.pullFree hq.1 F)) = 1 := by
  have h : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ F.V)) π
      (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ F.V)) Fr (pointMatrix F
        (commutatorProduct (universalPoint (ClassicalFunctions G) g)))) = 1 := by
    refine eq_of_coef (Module.finBasis ℂ F.V) fun i j => ?_
    have h := hπ _ (Ideal.subset_span ⟨ClassicalFunctions.coeff F (Module.finBasis ℂ F.V j)
      ((Module.finBasis ℂ F.V).coord i), rfl⟩)
    rw [map_sub, map_sub, sub_eq_zero, AlgHom.commutes, AlgHom.commutes] at h
    rw [coef, entriesOf_map, entriesOf_map, ← coef, coef_pointMatrix, coef_one]
    refine h.trans (congrArg _ ?_)
    change (Module.finBasis ℂ F.V).coord i (F.ρ 1 _) = _
    rw [map_one]
    rfl
  exact (congrArg _ (IsFrobeniusMap.map_momentMap hq.1 F hFr hD).symm).trans h

omit hq in
/-- The relations generate a two-sided ideal that the maps of `O(G ^ (2 g))`-modules kill. -/
theorem exists_isTwoSided (hc : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g))
    {N : Type*} [AddCommGroup N] [Module (FramedRing (ClassicalFunctions G) g) N]
    (hN : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, ∀ n : N, j • n = 0)
    (T : moduliAlgebra D g →+ N) (hT : ∀ f a, T (Fr f * a) = f • T a) :
    ∃ K : Ideal (moduliAlgebra D g), K.IsTwoSided ∧
      (∀ j ∈ relationIdeal (ClassicalFunctions G) g, Fr j ∈ K) ∧ ∀ y ∈ K, T y = 0 := by
  have hcomm : ∀ j a, a * Fr j = Fr j * a := fun j a =>
    Subalgebra.mem_center_iff.1 (hc ⟨j, rfl⟩) a
  let K : Ideal (moduliAlgebra D g) :=
    Ideal.span (Fr '' (relationIdeal (ClassicalFunctions G) g : Set _))
  refine ⟨K, ⟨fun {a} b ha => ?_⟩, fun j hj => Ideal.subset_span ⟨j, hj, rfl⟩, fun y hy => ?_⟩
  · induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [← hcomm]
      exact K.mul_mem_left b (Ideal.subset_span ⟨j, hj, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem K
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact K.mul_mem_left c hx
  · suffices h : ∀ a, T (a * y) = 0 by rw [← one_mul y, h]
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact fun a => by rw [hcomm, hT, hN j hj]
    | zero => exact fun a => by rw [mul_zero, map_zero]
    | add x y _ _ hx hy => exact fun a => by rw [mul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => exact fun a => by rw [smul_eq_mul, ← mul_assoc, hx]

/-- **The criterion**: a function whose image lies in the moment ideal vanishes, modulo the
relations, under every map of `O(G ^ (2 g))`-modules behind the integral of the boundary. -/
theorem smul_apply_eq_zero (hFr : IsFrobeniusMap D g Fr)
    (hc : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g))
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ y) * x))
    {V : FreeLusztigRep G ℂ q} {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)}
    (hξ : ∀ a, ξ (rep V a) = l a)
    {N : Type*} [AddCommGroup N] [Module (FramedRing (ClassicalFunctions G) g) N]
    (hN : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, ∀ n : N, j • n = 0)
    (T : moduliAlgebra D g →+ N) (hT : ∀ f a, T (Fr f * a) = f • T a)
    {f : FramedRing (ClassicalFunctions G) g} (hf : Fr f ∈ momentIdeal D g)
    (c : moduliAlgebra D g) :
    f • T (entriesOf (momentMatrix D g V) ξ * c) = 0 := by
  obtain ⟨K, hK, hFK, hTK⟩ := exists_isTwoSided hc hN T hT
  let π : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D g ⧸ K := Ideal.Quotient.mkₐ ℂ K
  have hπ : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, π (Fr j) = 0 := fun j hj =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hFK j hj)
  have hmem : ∀ x ∈ momentIdeal D g, x * entriesOf (momentMatrix D g V) ξ ∈ K := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨W, η, rfl⟩ := hx
      refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans (map_mul π _ _) ?_)
      rw [← entriesOf_map, ← entriesOf_map, map_sub, map_one]
      exact entriesOf_sub_one_mul_eq_zero hD (FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries π
        (FurtherTheory.CharacterVariety.isLoopFamily_momentMatrix D g))
        (fun F _ => map_momentMatrix_pullFree_eq_one hFr hD π hπ F) hl hl' hξ W η
    | zero => rw [zero_mul]; exact zero_mem K
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact K.mul_mem_left c hx
  rw [← hT, ← mul_assoc]
  exact hTK _ (K.mul_mem_right c (hmem _ hf))

/-- **Integrals over several objects**: modulo the relations, the values of functionals at the
boundary matrices depend only on their sum on the small quantum group. -/
theorem sum_apply_eq_zero (hFr : IsFrobeniusMap D g Fr)
    (hc : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g))
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {ι : Type*} [Fintype ι] (V : ι → FreeLusztigRep G ℂ q)
    (ξ : ∀ j, Module.Dual ℂ (Module.End ℂ (V j).obj.V)) (hξ : ∀ a, ∑ j, ξ j (rep (V j) a) = 0)
    {N : Type*} [AddCommGroup N] [Module (FramedRing (ClassicalFunctions G) g) N]
    (hN : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, ∀ n : N, j • n = 0)
    (T : moduliAlgebra D g →+ N) (hT : ∀ f a, T (Fr f * a) = f • T a) :
    ∑ j, T (entriesOf (momentMatrix D g (V j)) (ξ j)) = 0 := by
  obtain ⟨K, hK, hFK, hTK⟩ := exists_isTwoSided hc hN T hT
  let π : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D g ⧸ K := Ideal.Quotient.mkₐ ℂ K
  have hX := FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries π
    (FurtherTheory.CharacterVariety.isLoopFamily_momentMatrix D g)
  obtain ⟨m, hm⟩ := exists_forall_map_rep_eq _ hX.natural fun F _ => tensorValue_pullFree_eq hD hX F
    (map_momentMatrix_pullFree_eq_one hFr hD π
      (fun j hj => Ideal.Quotient.eq_zero_iff_mem.2 (hFK j hj)) F)
  rw [← map_sum]
  refine hTK _ (Ideal.Quotient.eq_zero_iff_mem.1 ((map_sum π _ _).trans ?_))
  have h : ∑ j, ξ j ∘ₗ (rep (V j)).toLinearMap = 0 := LinearMap.ext fun a => by
    simpa using hξ a
  calc ∑ j, π (entriesOf (momentMatrix D g (V j)) (ξ j))
      = ∑ j, TensorProduct.lid ℂ _ ((ξ j ∘ₗ (rep (V j)).toLinearMap).rTensor _ m) :=
        Finset.sum_congr rfl fun j _ => by rw [← entriesOf_map_rep, hm, ← entriesOf_map]
    _ = 0 := by
      have h1 := map_sum (LinearMap.rTensorHom (R := ℂ) (moduliAlgebra D g ⧸ K))
        (fun j => ξ j ∘ₗ (rep (V j)).toLinearMap) Finset.univ
      rw [h, map_zero] at h1
      rw [← map_sum, ← LinearMap.sum_apply]
      exact (congrArg _ (LinearMap.congr_fun h1 m).symm).trans (map_zero _)

end StatementNotions.SmallHopf
