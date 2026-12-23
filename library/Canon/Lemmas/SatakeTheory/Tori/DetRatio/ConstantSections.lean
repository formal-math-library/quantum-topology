import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.LanglandsStatement.SatakeFunctor.ChainSections

/-!
# Adjoint sections of a commutative group

The adjoint representation of a commutative group is trivial, so each adjoint section on a disc is
a combination of constant ones.  These extend over every modification: along a chain each section
at a node agrees with one at every other node.

## Main results

* `SatakeTheory.Tori.exists_eq_sum_constantSection`: sections are combinations of constant ones.
* `SatakeTheory.Tori.map_agreeing_eq_top`: every section is in an agreeing pair.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  TensorProduct

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Constant

variable {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

variable (P) in
/-- The constant adjoint section with a given value. -/
def constantSection (v : HopfAlgebra.adjointComodule k H) : DiscSections D P :=
  SquareRoot.constSection (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left
    P.schemeAct P.schemeAct_proj HopfAlgebra.adjointCoact_of_isCocomm ⊤ v

/-- Constant sections restrict to constant sections. -/
theorem pullback_constantSection {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (v : HopfAlgebra.adjointComodule k H) :
    DiscSections.pullback f e (constantSection P v) = constantSection P' v :=
  DiscSections.ext ((LinearMap.rTensor_tmul _ _ _ _).trans
    (congrArg (· ⊗ₜ[k] v) (map_one (DiscSections.totalMap e))))

/-- Combinations of constant sections restrict to combinations of them. -/
theorem pullback_sum_constantSection {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) {n : ℕ}
    (c : Fin n → PuncturedDiscData.functionsFunctor.obj D)
    (v : Fin n → HopfAlgebra.adjointComodule k H) :
    DiscSections.pullback f e (∑ i, c i • constantSection P (v i)) =
      ∑ i, (PuncturedDiscData.functionsFunctor.map f).hom (c i) • constantSection P' (v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, pullback_constantSection]
  rfl

variable (P) in
/-- **Every adjoint section is a combination of constant ones.** -/
theorem exists_eq_sum_constantSection {n : ℕ}
    (b : Module.Basis (Fin n) k (HopfAlgebra.adjointComodule k H)) (s : DiscSections D P) :
    ∃ c : Fin n → PuncturedDiscData.functionsFunctor.obj D,
      s = ∑ i, c i • constantSection P (b i) := by
  have hfix := P.isTorsorAction.existsUnique_toTotal
  let r : Fin n → Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤) := fun i =>
    SquareRoot.coordSection (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left
      P.schemeAct P.schemeAct_proj HopfAlgebra.adjointCoact_of_isCocomm (b.coord i) hfix ⊤ s
  choose c hc using fun i => (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).inv).2 (r i)
  refine ⟨c, ?_⟩
  have h := congr(($(SquareRoot.sum_coordHom_constHom
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left P.schemeAct
    P.schemeAct_proj HopfAlgebra.adjointCoact_of_isCocomm b hfix)).app ⊤ s)
  refine h.symm.trans
    ((SquareRoot.app_sum_apply (M := associatedBundle _ _ _ _ _) _ _ ⊤ s).trans ?_)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun a : Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤) =>
      a • constantSection P (b i)) (hc i).symm

end Constant

/-- **Along a chain every adjoint section agrees with one at every other node.** -/
theorem map_agreeing_eq_top (A : ChainPoint.{u, w} X (hopfGroup k H))
    {L : Set (FactorisationOperation.Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) :
    (A.agreeing h).map (LinearMap.fst _ _ _) = ⊤ ∧
      (A.agreeing h).map (LinearMap.snd _ _ _) = ⊤ := by
  have key (c : Fin (Module.finrank k (HopfAlgebra.adjointComodule k H)) →
      PuncturedDiscData.functionsFunctor.obj (A.discOn L)) :
      (∑ i, c i • constantSection (A.torsor (n.around L)) (Module.finBasis k _ i),
        ∑ i, c i • constantSection (A.torsor (n'.around L)) (Module.finBasis k _ i)) ∈
        A.agreeing h := by
    exact (pullback_sum_constantSection _ _ _).trans (pullback_sum_constantSection _ _ _).symm
  refine ⟨top_unique fun s _ => ?_, top_unique fun s _ => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_sum_constantSection _ (Module.finBasis k _) s
    exact ⟨_, key c, rfl⟩
  · obtain ⟨c, rfl⟩ := exists_eq_sum_constantSection _ (Module.finBasis k _) s
    exact ⟨_, key c, rfl⟩

end SatakeTheory.Tori

end
