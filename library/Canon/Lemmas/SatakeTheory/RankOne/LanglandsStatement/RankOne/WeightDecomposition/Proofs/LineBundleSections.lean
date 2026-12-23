import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Proofs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.SheafWeights
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Sections of line bundles on a classifying stack of a diagonalisable group

On a classifying stack of the group with functions `k[X]` over a field of characteristic zero a
line bundle that is not trivial has no non-zero map from a sheaf pulled back from the point: its
pushforward to the point vanishes.  For `X = ℤ` this is what makes a sheaf of one weight pair
with one component of the Picard stack only.

## Main results

* `DerivedGeometry.subsingleton_hom_pullback_toPoint_of_isLineBundle`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open SatakeTheory.RankOne.LanglandsStatement (BasePoint.isTensorOf_structureSheaf)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.ComoduleTuple Koszul

variable {k : Type u} [Field k] [CharZero k] {X : Type} [AddCommGroup X]
  [Algebra.FiniteType k (AddMonoidAlgebra k X)] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k X) ⟶ Z.obj}

/-- **A non-trivial line bundle on a classifying stack of a diagonalisable group has no
sections.** -/
theorem subsingleton_hom_pullback_toPoint_of_isLineBundle
    (hη : IsClassifyingStack k (AddMonoidAlgebra k X) η)
    {M : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hM : Prestack.IsLineBundle Z M)
    (hne : ¬ Nonempty (hoObj M ≅ hoObj (Prestack.structureSheaf Z)))
    (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (hoObj ((Prestack.underlyingPullback (Prestack.toPoint Z)).app (op ⦋0⦌) s) ⟶
      hoObj M) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k X)
    (isEquivalence_toAnimated (k := k)) η
  obtain ⟨-, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, H⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k X)
  obtain ⟨F, Φ, T, J, -, ⟨hT, hlT⟩, ⟨hJ, -, hlJ⟩, hF, -, -, F₁, hF₁, hF₁e, ht, -⟩ :=
    H Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨L, p, hp⟩
  have hval : ∀ y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (F₁.app (op ⦋0⦌) y).1 = F.app (op ⦋0⦌) y.1 := fun y =>
    congrArg (fun φ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ L => φ.app (op ⦋0⦌) y) hF₁
  obtain ⟨hMc, M', hM'c, t, htM, ht₀⟩ := id hM
  obtain ⟨χ, N, hN, hx⟩ := h.exists_isPresentedBy_isWeightLine hp hl
    (ht.1 _ hMc) (ht.1 _ hM'c) (t := F.app _ t)
    ((congrArg (fun v => IsTensorOf p v _) (funext fun i =>
      by fin_cases i <;> exact (hval _).symm)).mp
      (htM.map hF.1))
    ((congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp (ht₀.map hF.1))
  by_cases hχ : χ = 0
  · refine absurd ?_ hne
    subst hχ
    obtain ⟨-, z, hz, ⟨a⟩⟩ := hx
    -- the structure sheaf and the weight zero line are both units
    have hO : IsTensorOf p ![] (F₁.app (op ⦋0⦌) (Prestack.structureSheaf Z)).1 := by
      rw [hval]
      exact (congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp
        ((BasePoint.isTensorOf_structureSheaf Z ![] fun i => i.elim0).map hF.1)
    have hw := ComoduleComplex.IsWeightLine.tensor (M := fun i : Fin 0 => (i.elim0 :
        ComoduleComplex k (AddMonoidAlgebra k X))) (χ := fun i => i.elim0)
      (S := Koszul.fibre (FinPtd.fold.{u} 0) (0 : Fin 1)) fun i _ => i.elim0
    rw [show ∑ i ∈ Koszul.fibre (FinPtd.fold.{u} 0) (0 : Fin 1),
      (fun i : Fin 0 => (i.elim0 : X)) i = 0
      from Finset.sum_eq_zero fun i _ => i.elim0] at hw
    have hz₀ : IsTensorOf p ![] z.1 := by
      rw [hz]
      refine (congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp
        (ComoduleTuple.isTensorOf_app_of_iso hl (hw.nonempty_point_iso hN).some)
    obtain ⟨e₁⟩ := nonempty_iso_unit_of_isTensorOf (C := C) hz₀ (underlyingColour (C := C) z).2
    obtain ⟨e₂⟩ := nonempty_iso_unit_of_isTensorOf (C := C) hO
      (underlyingColour (C := C) (F₁.app (op ⦋0⦌) (Prestack.structureSheaf Z))).2
    have := isEquivalence_underlyingToColours (C := C)
    have := isEquivalence_hoFunctor_map hF₁e
    exact ⟨(hoFunctor.map F₁).toFunctor.preimageIso
      (a ≪≫ (underlyingToColours C).preimageIso (e₁ ≪≫ e₂.symm))⟩
  · exact subsingleton_hom_pullback_toPoint h hT.1 hlT hJ.1 hlJ hF.2 hF₁ hF₁e hχ hN hx s

end SatakeTheory.RankOne.DerivedGeometry

end
