import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourPoles
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.LostWeights
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelSections

/-!
# Kernels of representations whose weights have one value at a character

Let a group have a character of weight `ω`, and let the weights of some representations of the dual
group each have one value at `ω`.  The kernel of their exterior product vanishes at the chains that
do not lose the sum of these values.

## Main result

* `MainEquivalence.IsActionKernelClass.losesDegree_sum`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet
open ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement SatakeTheory
open DerivedGeometry.Prestack
open LanglandsTheory hiding pointDisc
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H Hd Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : IsReductive k H) (hHd : IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  -- a character
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) {ω : Λ}
  (hW' : FDComod.weightSpace P.torus W ω = ⊤)

include hH hHd hdual hη hS hW hW'

/-- **The kernel of an exterior product** of representations whose weights have the values `w` at
the weight of a character vanishes at the chains that do not lose their sum. -/
theorem IsActionKernelClass.losesDegree_sum {U : Labels.{u} n → FDComod.{u, u} k Hd}
    {v : Labels.{u} n → SheafClasses BG}
    (hv : ∀ a, IsRepresentationClass η (degreeZero (U a)) (v a))
    {f : SheafClasses (labelsActionFibre L e).deRham}
    (hf : IsActionKernelClass S hG e (∏ a, pullbackClass (Tori.entryValue X BG a) (v a)) f)
    {w : Labels.{u} n → ℤ} (hw : ∀ a κ, FDComod.weightSpace Pd.torus (U a) κ ≠ ⊥ → κ ω = w a)
    {z : (labelsActionFibre L e).obj} (hz : IsField ((labelsActionFibre L e).p.obj z))
    (h : ¬ VanishesAt f z) : losesDegree L e W (∑ a, w a) z := by
  obtain ⟨O, v₀, hv₀, hO, h₀, rfl⟩ := hf.exists_section
  obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
  let g : GroupLike k H := ⟨x, hx⟩
  have hg : P.torus (g : H) = .single ω 1 := torus_eq_single hW hW' hxW
  have hg' : P.torus ((g⁻¹ : GroupLike k H) : H) = .single (-ω) 1 := by
    refine left_inv_eq_right_inv (a := P.torus (g : H)) ?_ ?_
    · exact (map_mul _ _ _).symm.trans
        ((congrArg (fun y : GroupLike k H ↦ P.torus (y : H)) (inv_mul_cancel g)).trans
          (map_one _))
    · rw [hg, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]
  have hL := (leftFibrations_chains (X := X) hH).1
  have key {K : Type u} [Field K] [IsAlgClosed K] {a : (labelsDisc hL n).obj}
      (f : (labelsDisc hL n).p.obj a ≃+* K)
      (ha : ¬ VanishesAt (sheafClass (labelsDiscSheaf hL hv₀)) a) (y : GroupLike k H) {φ : Λ}
      (hy : P.torus (y : H) = .single φ 1) {ν : Labels.{u} n → ℤ}
      (hν : ∀ a κ, FDComod.weightSpace Pd.torus (U a) κ ≠ ⊥ → κ φ = ν a) :
      HasMovesLE hL (fun i ↦ ν ⟨i⟩) (y : H) a := by
    have := simple_characterComodule y.isGroupLikeElem_val
    have hy₁ : FDComod.coeffMap (characterComodule (y : H) y.isGroupLikeElem_val)
        LinearMap.id (1 : k) = (y : H) := one_smul k (y : H)
    rw [← hy₁]
    intro R x i t ht
    exact hasMovesLE_of_not_vanishesAt hH hHd hdual hη hS (fun _ _ ↦ le_rfl)
      (isHighestWeight_characterComodule y.isGroupLikeElem_val hy) hv hO
      (fun a ↦ hasWeightsLE_comp_iff.2 fun κ hκ ↦ by_contra fun h ↦ hκ.ne' (hν a κ h)) h₀ f ha _ _
      ht
  have hsum : ∑ a : Fin (n + 1), w ⟨a⟩ = ∑ a, w a :=
    (Equiv.ulift.sum_comp fun a : Fin (n + 1) ↦ w ⟨a⟩).symm
  rw [← hsum]
  exact losesDegree_of_not_vanishesAt hW hxW hL hG
    (fun f ha ↦ ⟨key f ha g hg hw, key f ha g⁻¹ hg' (ν := -w) fun a κ h ↦ by
      rw [map_neg, hw a κ h, Pi.neg_apply]⟩) hz h

end MainEquivalence

end
