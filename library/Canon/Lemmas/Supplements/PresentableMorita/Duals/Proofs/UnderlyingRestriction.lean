import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndsFibration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyLimits

/-!
# Restriction keeps underlying objects

A Cartesian edge over the ends restricts a bimodule along maps of the two algebras.  It does not
change the underlying objects.

## Main results

* `Supplements.isInvertibleEdge_underlyingObjects`
* `Supplements.PointedMorita.isInvertibleEdge_underlyingObjects`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A map of bimodules is invertible on underlying objects if its values at the crossing letters
are. -/
theorem isInvertibleEdge_underlyingObjects (hp : IsDeltaMonoidal n p)
    {e : (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) _⦋1⦌}
    (h : ∀ c : CrossingLetter.{u} n, C.IsInvertibleEdge
      ((evalVertex C (nerveEquiv.symm (op (Over.mk c.1)))).app _ e.1)) :
    IsInvertibleEdge (SSet.Edge.mk' ((underlyingObjects p).app _ e)) := by
  have := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory C := SSet.quasicategory_of_innerFibration p
  refine isInvertibleEdge_pi _ fun c => ?_
  have h₁ : underlyingObjects p ≫ Pi.π _ c =
      compositeValue p _ (ComparisonTheorems.CompositeAlgebra.corollaVertex c.1).1 := Pi.lift_π _ _
  refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' ((compositeValue p _
    (ComparisonTheorems.CompositeAlgebra.corollaVertex c.1).1).app _ e))
    (congrArg (fun φ => φ.app _ e) h₁.symm) ?_
  refine isInvertibleEdge_subcomplex p (fibre p (NDelta.corolla n)) _ (eq_σ_of_mem_fibre
    ((compositeValue p _ (ComparisonTheorems.CompositeAlgebra.corollaVertex c.1).1).app _ e).2)
    (fun a ha _ => (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩) ?_
  exact (isInvertibleEdge_iff_edge _).2 (h c)

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

/-- **Restriction along maps of algebras keeps underlying objects.** -/
theorem isInvertibleEdge_underlyingObjects {ψ : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋1⦌}
    (hψ : SSet.IsCartesianEdge (segalFamilyEnds (lastFamily (P.plain.obj (1 : ℕ)))) ψ) :
    IsInvertibleEdge (SSet.Edge.mk' ((P.underlyingObjects h hn).app _ ψ)) := by
  have := quasicategory_underlyingObjects (n := n) h
  obtain ⟨hp, hg⟩ := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts n
  let Ψ := (lastShape n).op ⋙ h.isMonoidalFibration.compositeFamily hn (1 : ℕ)
  let β := P.familyIso h hn
  let ψ' : Ψ _⦋1⦌ _⦋1⦌ := (β.hom.app (op ⦋1⦌)).app _ ψ
  have hψ' : SSet.IsCartesianEdge (segalFamilyEnds Ψ) ψ' :=
    IsCartesianEdge.of_isPullback (isPullback_ends β.symm)
      ((congrArg (fun φ => φ.app _ ψ) (β.hom_inv_id_app (op ⦋1⦌))).symm ▸ hψ)
  obtain ⟨e', hy, he, hc, hi⟩ := exists_cartesian_lift_isComposite
    ((exists_predStable_deltaPower h.isSymmetricMonoidal hn
      h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) hp hg hn ((Ψ _⦋1⦌).δ 0 ψ')
        ((segalFamilyEnds Ψ).app _ ψ')
      (SSet.δ_naturality_apply (segalFamilyEnds Ψ) 0 ψ').symm
  have hΨ : IsSegalFamily Ψ := (P.isSegalFamily h hn).of_iso β
  have := hΨ.isIsofibration_ends.2.1
  have := hΨ.isIsofibration_ends.2.2.1
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_isCartesianEdge
    (p := segalFamilyEnds Ψ)
    (Supplements.underlyingObjects (deltaPower.proj q n (1 : ℕ))) hψ' hc hy he
      ((isInvertibleEdge_iff_edge _).1 (Supplements.isInvertibleEdge_underlyingObjects hp
        fun c => hi c.1 c.2)))

end PointedMorita

end Supplements

end
