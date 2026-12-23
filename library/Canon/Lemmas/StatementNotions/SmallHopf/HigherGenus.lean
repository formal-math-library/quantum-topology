/-
The quantum Frobenius map of a closed surface of genus at least two is injective.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.StatementNotions.SmallHopf.BoundaryFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.CharacterObject
import Canon.Lemmas.StatementNotions.SmallHopf.Criterion
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon
import Canon.Lemmas.StatementNotions.SmallHopf.Splitting
import Canon.Lemmas.StatementNotions.SmallHopf.Steinberg
import Canon.Lemmas.StatementNotions.SurfaceRelations.NonZeroDivisor
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# Functions of the moment ideal in genus at least two

Let `Fr : O(G ^ (2 g)) → A` be the quantum Frobenius map of a surface of genus `g ≥ 2` with one
boundary circle.  A function `f` whose image lies in the ideal of the moment map vanishes on the
representations of the closed surface: behind the integral of the boundary `f` is killed modulo
the relations, and that integral goes to a product of functions of the second points of the handles,
which are no zero divisors there.

* `StatementNotions.SmallHopf.mem_relationIdeal_of_map_mem`: the theorem.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety StatementNotions.SurfaceRelations
open ShortProofs.CharacterVariety.Model (invertedPoint)

noncomputable section

namespace StatementNotions.SmallHopf

/-- An entry of a constant times a matrix. -/
theorem entriesOf_const_mul {E B : Type*} [Ring E] [Algebra ℂ E] [Ring B] [Algebra ℂ B] (e : E)
    (X : E ⊗[ℂ] B) (ξ : Module.Dual ℂ E) :
    entriesOf (e ⊗ₜ[ℂ] 1 * X) ξ = entriesOf X (ξ ∘ₗ LinearMap.mulLeft ℂ e) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul y b => simp [entriesOf_tmul]
  | add X Y hX hY => simp only [mul_add, map_add, LinearMap.add_apply, hX, hY]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- Functions of the second points of the handles are no zero divisors modulo the relations. -/
theorem mem_relationIdeal_of_mul_prod_mem (hg : 2 ≤ g) {h : Fin g → ClassicalFunctions G}
    (hh : ∀ i, h i ≠ 0) {f : FramedRing (ClassicalFunctions G) g} (s : Finset (Fin g))
    (hf : f * ∏ i ∈ s, (invertedPoint G g (.inr i)).hom (h i) ∈
      relationIdeal (ClassicalFunctions G) g) : f ∈ relationIdeal (ClassicalFunctions G) g := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.prod_empty, mul_one] at hf
  | insert n s hn ih =>
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    have := ShortProofs.GoodLocus.isDomain_classicalFunctions (G := G)
    have := ShortProofs.GoodLocus.finiteType_classicalFunctions (G := G)
    obtain ⟨m, hm⟩ := exists_ne n
    rw [Finset.prod_insert hn, mul_comm ((invertedPoint G g (.inr n)).hom (h n)), ← mul_assoc] at hf
    have h1 : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (h n)) = h n :=
      congrArg (fun x : AffineGroup.Points ℂ (ClassicalFunctions G) (ClassicalFunctions G) =>
        x.hom (h n)) (inv_inv (AffineGroup.Points.of (AlgHom.id ℂ _)))
    have h2 : handleFunction n (1 ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (h n)) =
        (invertedPoint G g (.inr n)).hom (h n) := by
      rw [handleFunction, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      rfl
    refine ih (mem_relationIdeal_of_mul_mem (isKilling_characterKernel G) hm
      (F := 1 ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (h n)) (fun h0 => hh n ?_) (h2 ▸ hf))
    have h3 := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℂ _) (AlgHom.id ℂ _)) h0
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_zero, map_one, one_mul] at h3
    rw [← h1]
    exact (congrArg (HopfAlgebra.antipode ℂ) h3).trans (map_zero _)

/-- **Functions of the moment ideal** vanish on the representations of a closed surface of genus at
least two. -/
theorem mem_relationIdeal_of_map_mem (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hg : 2 ≤ g)
    (hFr : IsFrobeniusMap D g Fr) {f : FramedRing (ClassicalFunctions G) g}
    (hf : Fr f ∈ momentIdeal D g) : f ∈ relationIdeal (ClassicalFunctions G) g := by
  classical
  have hq : Fact (G.IsFrobeniusOrder q) := ⟨hFr.1⟩
  have hθ := isDoubleBraidingTwist (D := D) hD
  have hc := range_le_center hD hFr
  obtain ⟨L, x, v, e, hv0, hvx, hx, hvE, hv, hgen, hee, hSe⟩ := exists_steinberg (G := G) (q := q)
  obtain ⟨μ, hμ⟩ := exists_antipode_antipode_eq (G := G) (q := q)
  obtain ⟨t, ht0, htl⟩ := Hopf.exists_isLeftIntegral_ne_zero (k := ℂ) (H := SmallHopf G q)
  have htr := (isUnimodular t).1 htl
  obtain ⟨l, hl0, hl, hl'⟩ := exists_isRightIntegralOn (G := G) (q := q)
  obtain ⟨n, χ, e', c, hc0, hχ, he'e', he'c, he'avg, hsplit⟩ :=
    exists_splitting hv0 hvx hx hvE hv hGq hgen hee hSe ht0 htl htr hl0 hl hl' hμ
  obtain ⟨hL, h1⟩ := exists_conjMap_eq_one ht0 htl htr hee hSe (rep L) hv0 hv hgen
  have : Nontrivial L.obj.V := ⟨v, 0, hv0⟩
  obtain ⟨T, hT, hTe, h, hh, hTL⟩ := exists_linearMap_momentMatrix hθ hD hFr hg hμ htl htr hL h1
    he'e' he'c he'avg
  obtain ⟨P, hP⟩ := exists_injective_rep (G := G) (q := q) hq.1
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (rep P).toLinearMap
    (LinearMap.ker_eq_bot.2 hP)
  let ξ : Module.Dual ℂ (Module.End ℂ P.obj.V) := l ∘ₗ r
  have hξ : ∀ a, ξ (rep P a) = l a := fun a => congrArg l (LinearMap.congr_fun hr a)
  let J := relationIdeal (ClassicalFunctions G) g
  let T' : moduliAlgebra D g →+ FramedRing (ClassicalFunctions G) g ⧸ J :=
    (Ideal.Quotient.mk J).toAddMonoidHom.comp T.toAddMonoidHom
  have hT' (f a) : T' (Fr f * a) = f • T' a := congrArg (Ideal.Quotient.mk J) (hT f a)
  have hJ : ∀ j ∈ J, ∀ n : FramedRing (ClassicalFunctions G) g ⧸ J, j • n = 0 := fun j hj n => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective n
    exact Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right b hj)
  let V : Option (Fin (n + 1)) → FreeLusztigRep G ℂ q
    | none => P
    | some j => ModuliGenerators.tensorObj L (χ j)
  let ζ : ∀ o, Module.Dual ℂ (Module.End ℂ (V o).obj.V)
    | none => ξ ∘ₗ LinearMap.mulLeft ℂ (rep P e') - ξ
    | some j => c • (LinearMap.trace ℂ _ ∘ₗ
        LinearMap.mulLeft ℂ ((rep L (K G q (-μ))).rTensor (χ j).obj.V))
  have hζ (a) : ∑ o, ζ o (rep (V o) a) = 0 := by
    rw [Fintype.sum_option]
    have h2 : ξ (rep P e' * rep P a) = l (e' * a) := by rw [← map_mul, hξ]
    change (ξ (rep P e' * rep P a) - ξ (rep P a)) + ∑ j, c * LinearMap.trace ℂ _
      ((rep L (K G q (-μ))).rTensor (χ j).obj.V ∘ₗ rep (ModuliGenerators.tensorObj L (χ j)) a) = 0
    rw [h2, hξ, hsplit a, ← Finset.mul_sum]
    ring
  have h2 := smul_apply_eq_zero hFr hc hD hl hl' hξ hJ T' hT' hf 1
  have h3 := sum_apply_eq_zero hFr hc hD V ζ hζ hJ T' hT'
  have hP' : T (entriesOf (momentMatrix D g P) (ξ ∘ₗ LinearMap.mulLeft ℂ (rep P e'))) = 0 := by
    rw [← entriesOf_lTensor_apply, ← entriesOf_const_mul, hTe P, map_zero, LinearMap.zero_apply]
  have hnone : T' (entriesOf (momentMatrix D g P) (ζ none)) =
      -T' (entriesOf (momentMatrix D g P) ξ) := by
    change Ideal.Quotient.mk J (T _) = -Ideal.Quotient.mk J (T _)
    rw [map_sub, map_sub, hP', zero_sub, map_neg]
  have hsome (j) : T' (entriesOf (momentMatrix D g (V (some j))) (ζ (some j))) =
      Ideal.Quotient.mk J (c • ∏ i, (invertedPoint G g (.inr i)).hom (h i)) := by
    refine congrArg (Ideal.Quotient.mk J) ?_
    rw [← hTL, ← entriesOf_momentMatrix_character hθ μ L (hχ j), ← map_smul, ← map_smul]
    rfl
  rw [Fintype.sum_option, hnone, neg_add_eq_zero] at h3
  rw [mul_one, h3] at h2
  simp only [hsome, ← map_sum] at h2
  have h4 : f * ∑ _j : Fin (n + 1), c • ∏ i, (invertedPoint G g (.inr i)).hom (h i) ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.1 h2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_smul_comm] at h4
  refine mem_relationIdeal_of_mul_prod_mem hg hh Finset.univ ?_
  exact (Submodule.smul_mem_iff (J.restrictScalars ℂ)
    (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) hc0)).1 h4

end StatementNotions.SmallHopf
