import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveThinLoops
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.SmoothPointsLifts

/-!
# Prestacks with the discrete points of a smooth affine scheme

Let `F` be a Postnikov local left fibration over animated algebras and `x` a point of it over a
smooth algebra `C`.  If every point over an ordinary algebra `R` is the transport of `x` along
exactly one map `C ⟶ R`, up to components, the loops over ordinary algebras are contractible and
points over `T ⊕ N[m]`, `m ≥ 1`, with one image over `T` are in one component, then `F` is
corepresented by `x`: it is `Spec C`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat CommDGAlgCat
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.DerivedGeometry

variable {k : Type u} [Field k]

/-- The projection of `T ⊕ N[m]` to `T`, for `m ≥ 1`, is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_splitQuotient (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (n : ℕ) :
    Function.Bijective (homologyZeroMap (A := squareZeroShift k T N (n + 1 : ℕ))
      (DGQuotient.commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨x, hx, hxb⟩ := DGQuotient.exists_commQuotientMap_eq b.2.1
    refine ⟨⟨x, hx, (Submodule.eq_bot_iff _).1 (squareZeroShift_connective k T N
      (Int.natCast_nonneg (n + 1)) (0 - 1) (by decide)) _
        ((squareZeroShift k T N _).obj.d_mem hx)⟩,
      ?_⟩
    rw [hxb, sub_self]
    exact zero_mem _
  · obtain ⟨w, hw, hdw⟩ := ha
    rw [(Submodule.eq_bot_iff _).1 (splitSquareZero_quotient_discrete k T N _ (0 + 1) (by decide))
      _ hw, map_zero] at hdw
    have h₁ := mem_shiftIdeal.1 (DGQuotient.commQuotientMap_eq_zero_iff.1 hdw.symm)
    have h₂ : a.1 = (0 : TrivSqZeroExt T N) :=
      TrivSqZeroExt.ext h₁ (a.2.1.2 (by omega))
    rw [h₂]
    exact zero_mem _

end SatakeTheory.RankOne.LanglandsSpectral

end
