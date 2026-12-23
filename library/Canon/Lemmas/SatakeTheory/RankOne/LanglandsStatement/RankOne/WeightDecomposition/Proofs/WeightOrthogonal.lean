import Canon.Lemmas.CategoryTheory.DerivedOrthogonal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.WeightLines
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.DerivedWeights

/-!
# Representations of different weights are orthogonal

A complex of comodules over `k[X]` with no vectors of weight `χ` has no non-zero map in the
derived category to one that is all of weight `χ`.

## Main results

* `Comod.exists_weightEndo`: the projection to a weight as an endomorphism of the identity.
* `DerivedGeometry.IsDerivedRepresentationCategory.subsingleton_hom_of_weight`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.Comod

open _root_.Comod

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X]

omit [AddCommMonoid X] in
/-- Projection to the weight `χ` is an endomorphism of the identity functor. -/
theorem exists_weightEndo (χ : X) :
    ∃ ε : 𝟭 (Comod.{u, u, u} k (AddMonoidAlgebra k X)) ⟶ 𝟭 _,
      (∀ M, weightPart M χ = ⊥ → ε.app M = 0) ∧ ∀ M, weightPart M χ = ⊤ → ε.app M = 𝟙 M := by
  classical
  let T := toGraded.{u, 0, u} k X
  let g (M : Comod.{u, u, u} k (AddMonoidAlgebra k X)) : T.obj M ⟶ T.obj M :=
    fun ψ => if ψ = χ then 𝟙 _ else 0
  have nat : ∀ {M N} (f : M ⟶ N), T.map f ≫ g N = g M ≫ T.map f := fun {M N} f => by
    funext ψ
    change T.map f ψ ≫ g N ψ = g M ψ ≫ T.map f ψ
    by_cases h : ψ = χ <;> simp [g, h]
  refine ⟨{ app := fun M => T.preimage (g M), naturality := fun M N f => ?_ }, fun M hM => ?_,
    fun M hM => ?_⟩
  · apply T.map_injective
    simp only [Functor.id_map, Functor.map_comp, Functor.map_preimage]
    exact nat f
  all_goals
    apply T.map_injective
    rw [Functor.map_preimage]
    funext ψ
    ext ⟨v, hv⟩
  · by_cases h : ψ = χ
    · subst h
      obtain rfl : v = 0 := (Submodule.mem_bot k).1 (hM.le hv)
      exact map_zero (g M ψ).hom |>.trans (map_zero (T.map (0 : M ⟶ M) ψ).hom).symm
    · simp only [g, if_neg h]
      rfl
  · by_cases h : ψ = χ
    · subst h
      simp only [g, if_pos]
      rfl
    · obtain rfl : v = 0 := by
        have h₁ := DFunLike.congr_fun
          ((weightFamily_of_mem M hv).symm.trans (weightFamily_of_mem M (hM.ge Submodule.mem_top)))
          ψ
        simpa [Finsupp.single_eq_of_ne h] using h₁
      exact map_zero (g M ψ).hom |>.trans (map_zero (T.map (𝟙 M) ψ).hom).symm

end SatakeTheory.RankOne.Comod

namespace SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

open _root_.DerivedGeometry
open _root_.DerivedGeometry.ComoduleTuple Koszul

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X] {L : SSet.{u + 1}}
  {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}

/-- **Different weights are orthogonal.** -/
theorem subsingleton_hom_of_weight
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    {M N : ComoduleComplex k (AddMonoidAlgebra k X)} (χ : X)
    (hM : ∀ n, Comod.weightPart (M.piece n) χ = ⊥) (hN : ∀ n, Comod.weightPart (N.piece n) χ = ⊤)
    {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (objectVertex M).1)
    (hw : w.1 = l.app (op ⦋0⦌) (objectVertex N).1) :
    Subsingleton (hoObj z ⟶ hoObj w) := by
  have := HasDerivedCategory.standard (Comod.{u, u, u} k (AddMonoidAlgebra k X))
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, hG, hloc⟩ := h.exists_isLocalization l₀ h₀
  let W := (HomologicalComplex.quasiIso (Comod.{u, u, u} k (AddMonoidAlgebra k X))
    (ComplexShape.up ℤ)).inverseImage (toCochainFunctor k (AddMonoidAlgebra k X))
  let F := toCochainFunctor k (AddMonoidAlgebra k X) ⋙ DerivedCategory.Q
  have : F.IsLocalization W := isLocalization_toCochainFunctor_comp_Q
  have : G.IsLocalization W := hloc
  let E := Localization.uniq G F W
  let e := Localization.compUniqFunctor G F W
  have hobj : ∀ (K : ComoduleComplex k (AddMonoidAlgebra k X))
      (y : (underlying p : SSet.{u + 1}) _⦋0⦌), y.1 = l.app (op ⦋0⦌) (objectVertex K).1 →
      G.obj (point K) = hoObj y := fun K y hy => by
    refine (congrArg (fun a => a.left) (hG (𝟙 (point K)))).trans ?_
    exact congrArg hoObj (Subtype.ext ((congrArg
      (fun φ : (underlying (ComoduleTuple.proj k (AddMonoidAlgebra k X)) : SSet.{u + 1}) ⟶ L =>
        φ.app (op ⦋0⦌) (objectVertex K)) h₀).trans hy.symm))
  obtain ⟨ε, hε₀, hε₁⟩ := Comod.exists_weightEndo (k := k) χ
  let a : ∀ (K : ComoduleComplex k (AddMonoidAlgebra k X))
      (y : (underlying p : SSet.{u + 1}) _⦋0⦌), y.1 = l.app (op ⦋0⦌) (objectVertex K).1 →
      (E.functor.obj (hoObj y) ≅ F.obj (point K)) := fun K y hy =>
    E.functor.mapIso (eqToIso (hobj K y hy).symm) ≪≫ e.app (point K)
  refine ⟨fun f g => E.functor.map_injective ?_⟩
  refine ((a M z hz).homCongr (a N w hw)).injective ?_
  exact (DerivedCategory.eq_zero_of_natTrans ε (K := M.toCochain) (L := N.toCochain)
    (fun i => hε₀ _ (hM (-i))) (fun i => hε₁ _ (hN (-i))) _).trans
    (DerivedCategory.eq_zero_of_natTrans ε (K := M.toCochain) (L := N.toCochain)
      (fun i => hε₀ _ (hM (-i))) (fun i => hε₁ _ (hN (-i))) _).symm

end SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

end
