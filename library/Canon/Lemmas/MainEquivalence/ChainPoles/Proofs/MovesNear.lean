import Canon.Lemmas.MainEquivalence.ChainPoles.PointMoves
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke

/-!
# Moves of a chain near a label

The chains with roots over an operation have labelled points.  Near the point with a label the last
bundle is moved to the first by points of the group.  A map of chains keeps these moves if the part
has all the steps near its labels.

## Main definitions and results

* `MainEquivalence.IsMoveNear`: the moves near a label.
* `MainEquivalence.isMoveNear_iff`: the moves of parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation (Label colour heckeInputs labelMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (pointDisc)
open SatakeTheory.PointFibre (allPunctured)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X)

/-- The point `t` of the group is **a move near a label** of a chain, at the point `x`. -/
def IsMoveNear (i : Label σ) (a : (localFibre hL σ).obj)
    (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H) : Prop :=
  ∃ ψ : a.1.chain.algebra ⟶ R, IsIso ψ ∧ testHom ψ ≫ labelPoint hL i a = x ∧
    IsChainMove a.1.chain (D := pointDisc x) ψ t

variable {x} {o : ρ ⟶ σ} {a : (localFibre hL ρ).obj} {b : (localFibre hL σ).obj} {m : a.1 ⟶ b.1}
  {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H}

/-- **The moves near a label of a part** are those of the whole. -/
theorem isMoveNear_iff (hR : IsField R) (ho : HasNearSteps o)
    (hρ : ∀ c d, ¬ FactorisationOperation.Precedes ρ c d) (hσ : (colour σ).isHecke = true)
    (hm : IsMapOver (RootedChainPoint.toBase k H X) o m) (i : Label σ) :
    IsMoveNear hL x (labelMap o i) a t ↔ IsMoveNear hL x i b t := by
  have hp (ψ : b.1.chain.algebra ⟶ R) : testHom (m.chain.map ≫ ψ) ≫
      labelPoint hL (labelMap o i) a = testHom ψ ≫ labelPoint hL i b :=
    (congrArg (· ≫ _) (PuncturedDiscData.testHom_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg _ (labelPoint_of_isMapOver hL hm i)))
  obtain ⟨A, rfl⟩ := a
  obtain ⟨B, rfl⟩ := b
  obtain ⟨_, _, h, e⟩ := hm
  have e₁ : m.chain.operation = o :=
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id _))
  have e₂ : m.chain.map = eqToHom h := congrArg Prod.snd e
  have : IsIso m.chain.map := e₂ ▸ (eqToIso h).isIso_hom
  have key : ∀ ψ : B.chain.algebra ⟶ R, testHom ψ ≫ labelPoint hL i ⟨B, rfl⟩ = x →
      (IsChainMove A.chain (D := pointDisc x) (m.chain.map ≫ ψ) t ↔
        IsChainMove B.chain (D := pointDisc x) ψ t) := fun ψ hψ => by
    obtain ⟨⟨f, hf⟩, f', hf'⟩ := exists_toPointDisc (C := B.chain) hσ hR hψ
    exact isChainMove_iff m.chain (e₁ ▸ ho) hρ hσ hf hf'
  constructor
  · rintro ⟨ψ, _, hψ, h⟩
    have e' : m.chain.map ≫ inv m.chain.map ≫ ψ = ψ := IsIso.hom_inv_id_assoc _ _
    have hx := (hp _).symm.trans ((congrArg (fun y => testHom y ≫ _) e').trans hψ)
    exact ⟨_, inferInstance, hx, (key _ hx).1 (e'.symm ▸ h)⟩
  · rintro ⟨ψ, _, hψ, h⟩
    exact ⟨_, inferInstance, (hp ψ).trans hψ, (key ψ hψ).2 h⟩

end MainEquivalence

end
