import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.TopTest
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.GeneratorMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRingEval
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Representations give tests of the top layer

A map of the categorified quantum group to Rouquier's 2-Kac–Moody algebra lets a representation
of the latter evaluate diagrams at an object of weight `λ`. Followed by an additive functor that
kills the objects of lower sequences this gives a test of the top layer, if closed diagrams act on
the object by scalars and the layer acts faithfully in the degrees considered.

## Main definitions

* `Canon.CategorifiedQuantumGroup.actionEval`: the evaluation between sorted sequences.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_isTopTest_of_action`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

universe u v w v' w'

variable {I : Type u} {X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Field k] {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {C' : Type v'} [Category.{w'} C'] [Preadditive C'] [Linear k C']

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex
open GradedTwoQuiver hiding degree source target

open scoped Classical

variable (F : GeneratorMap (presentation R P) (TwoKacMoody.Brundan.A R P))
  (A : TwoKacMoody.Action k C I) (lam : X) (M : C)

/-- The morphism of a combination of diagrams of `U(g)` at the object. -/
def actionHom (x y : SignedSequence I) :
    (quiver R).DiagramAlgebra k →ₗ[k] (A.pathObj x M ⟶ A.pathObj y M) :=
  A.eval R.toGeneralized (TwoKacMoody.Generator.degree R) lam M x y ∘ₗ
    (F.onDiagrams lam).toLinearMap

lemma actionHom_apply (x y : SignedSequence I) (a : (quiver R).DiagramAlgebra k) :
    actionHom F A lam M x y a =
      A.eval R.toGeneralized (TwoKacMoody.Generator.degree R) lam M x y (F.onDiagrams lam a) :=
  rfl

variable {F A lam M} {HasWeight : C → X → Prop} (hF : F.Respects)
  (hA : A.IsRepresentation R.toGeneralized P.Q HasWeight) (hM : HasWeight M lam)

lemma actionHom_mul {x y z : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k x y) (hb : b ∈ (quiver R).diagrams k y z) :
    actionHom F A lam M x z (a * b) =
      actionHom F A lam M x y a ≫ actionHom F A lam M y z b := by
  simp only [actionHom_apply, map_mul]
  exact TwoKacMoody.Action.eval_mul (F.onDiagrams_mem ha) (F.onDiagrams_mem hb)

/-- Strands to the left of diagrams that act by a scalar do not change the scalar. -/
lemma actionHom_whisker_left {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) {c : k}
    (h : actionHom F A lam M [] [] a = c • 𝟙 _) :
    ∀ (u w : SignedSequence I), w = u →
      actionHom F A lam M w w ((quiver R).whisker k u [] a) = c • 𝟙 _ := by
  intro u
  suffices H : actionHom F A lam M (u ++ [] ++ []) (u ++ [] ++ [])
      ((quiver R).whisker k u [] a) = c • 𝟙 _ by
    intro w hw
    obtain rfl : w = u ++ [] ++ [] := by simpa using hw
    exact H
  rw [actionHom_apply, F.onDiagrams_whisker,
    TwoKacMoody.Action.eval_whisker u [] (F.onDiagrams_mem ha)]
  have h' : A.eval R.toGeneralized (TwoKacMoody.Generator.degree R)
      (lam + (TwoKacMoody.quiver R.toGeneralized (TwoKacMoody.Generator.degree R)).pathWeight [])
      (A.pathObj [] M) [] [] (F.onDiagrams (lam + (presentation R P).quiver.pathWeight []) a) =
        c • 𝟙 _ := by
    have e : ∀ μ μ', μ = lam → μ' = lam → A.eval R.toGeneralized
        (TwoKacMoody.Generator.degree R) μ M [] [] (F.onDiagrams μ' a) = c • 𝟙 M := by
      rintro μ μ' rfl rfl
      exact h
    exact e _ _ (by simp [GradedTwoQuiver.pathWeight]) (by simp [GradedTwoQuiver.pathWeight])
  rw [h', TwoKacMoody.Action.pathMap_smul, TwoKacMoody.Action.pathMap_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul]
  exact congrArg (c • ·) (eqToHom_trans _ _)

/-- A diagram on a block of strands above another one evaluates block by block: the left block at
the object that the right one reaches. -/
lemma actionHom_beside {u u' v v' : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k u u') (hb : b ∈ (quiver R).diagrams k v v') :
    actionHom F A lam M (u ++ v) (u' ++ v')
        ((quiver R).whisker k [] v a * (quiver R).whisker k u' [] b) =
      eqToHom (A.pathObj_append u v M) ≫
        actionHom F A (lam + (quiver R).pathWeight v) (A.pathObj v M) u u' a ≫
          A.pathMap u' (actionHom F A lam M v v' b) ≫ eqToHom (A.pathObj_append u' v' M).symm := by
  have hl : ∀ x x' : SignedSequence I, x = [] ++ u ++ v → x' = [] ++ u' ++ v →
      ∀ (h₁ : A.pathObj x M = A.pathObj u (A.pathObj v M))
        (h₂ : A.pathObj u' (A.pathObj v M) = A.pathObj x' M),
      actionHom F A lam M x x' ((quiver R).whisker k [] v a) =
        eqToHom h₁ ≫ actionHom F A (lam + (quiver R).pathWeight v) (A.pathObj v M) u u' a ≫
          eqToHom h₂ := by
    rintro _ _ rfl rfl h₁ h₂
    rw [actionHom_apply, F.onDiagrams_whisker,
      TwoKacMoody.Action.eval_whisker [] v (F.onDiagrams_mem ha), ← F.pathWeight_eq,
      actionHom_apply]
    rfl
  have hr : ∀ x x' : SignedSequence I, x = u' ++ v ++ [] → x' = u' ++ v' ++ [] →
      ∀ (h₁ : A.pathObj x M = A.pathObj u' (A.pathObj v M))
        (h₂ : A.pathObj u' (A.pathObj v' M) = A.pathObj x' M),
      actionHom F A lam M x x' ((quiver R).whisker k u' [] b) =
        eqToHom h₁ ≫ A.pathMap u' (actionHom F A lam M v v' b) ≫ eqToHom h₂ := by
    rintro _ _ rfl rfl h₁ h₂
    rw [actionHom_apply, F.onDiagrams_whisker,
      TwoKacMoody.Action.eval_whisker u' [] (F.onDiagrams_mem hb)]
    have e : ∀ μ μ', μ = lam → μ' = lam → A.eval R.toGeneralized
        (TwoKacMoody.Generator.degree R) μ M v v' (F.onDiagrams μ' b) =
          actionHom F A lam M v v' b := by
      rintro μ μ' rfl rfl
      rfl
    erw [e _ _ (by simp [GradedTwoQuiver.pathWeight]) (by simp [GradedTwoQuiver.pathWeight])]
    rfl
  rw [actionHom_mul (y := u' ++ v) (by simpa using whisker_mem_diagrams [] v ha)
      (by simpa using whisker_mem_diagrams u' [] hb),
    hl (u ++ v) (u' ++ v) rfl rfl (A.pathObj_append u v M) (A.pathObj_append u' v M).symm,
    hr (u' ++ v) (u' ++ v') (List.append_nil _).symm (List.append_nil _).symm
      (A.pathObj_append u' v M) (A.pathObj_append u' v' M).symm]
  simp

/-- The evaluation between sorted sequences, seen through a functor. -/
def actionEval (Φ : C ⥤ C') [Φ.Additive] [Φ.Linear k] (ν ν' : I →₀ ℕ) :
    PathEval (presentation R P) lam (sortedPaths (I := I) ν ν') C' where
  obj s := Φ.obj (A.pathObj (sortedPaths ν ν' s) M)
  map s t := Φ.mapLinearMap k ∘ₗ actionHom F A lam M (sortedPaths ν ν' s) (sortedPaths ν ν' t)
  map_one s := by
    show Φ.map (actionHom F A lam M _ _ 1) = _
    rw [actionHom_apply, map_one, TwoKacMoody.Action.eval_one, Φ.map_id]
  map_mul ha hb := by
    show Φ.map (actionHom F A lam M _ _ _) = _
    rw [actionHom_mul ha hb, Φ.map_comp]
    rfl
  map_relations ha := by
    show Φ.map (actionHom F A lam M _ _ _) = 0
    rw [actionHom_apply, hA.eval_relations hM (hF.relations ha), Φ.map_zero]

attribute [local instance] CategoryTheory.Mat_.linear

include hF hA hM in
/-- A representation gives a test: lower sequences die under the functor, closed diagrams act by
scalars on the object and the layer acts faithfully in the degrees at most `d`. -/
theorem exists_isTopTest_of_action (Φ : C ⥤ C') [Φ.Additive] [Φ.Linear k] {ν ν' : I →₀ ℕ} {d : ℤ}
    (hlow : ∀ z, IsLower ν ν' z → Limits.IsZero (Φ.obj (A.pathObj z M)))
    (hscalar : ∀ f : M ⟶ M, ∃ c : k, c • 𝟙 M = f)
    (hinj : ∀ x ∈ ⨆ e ≤ d, layerPiece P ν ν' e,
      (actionEval hF hA hM Φ ν ν').hom (layerMap R P lam ν ν' x) = 0 → x = 0) :
    ∃ K, IsTopTest R P lam ν ν' d K := by
  refine ⟨_, isTopTest_ker (actionEval hF hA hM Φ ν ν').hom (fun s t z hz a b ha hb => ?_)
    (fun π => ?_) hinj⟩
  · refine PathEval.hom_single_eq_zero _ _ ?_
    show Φ.map (actionHom F A lam M _ _ _) = 0
    rw [actionHom_mul ha hb, Φ.map_comp, (hlow z hz).eq_of_tgt (Φ.map _) 0, Limits.zero_comp]
  · obtain ⟨N, rfl⟩ := PathRing.mk_surjective π
    obtain ⟨c, hc⟩ := hscalar (actionHom F A lam M [] [] (N.1 () ()))
    refine ⟨c, ?_⟩
    have e : sortedMap R P lam ν ν' (1 ⊗ₜ (1 ⊗ₜ PathRing.mk N)) =
        PathRing.mk (rightMatrices (upwardSequence (I := I) (ν := ν)) _
          (rightMatrices (downwardSequence (I := I) (ν := ν')) (emptyPaths (I := I)) N)) := by
      simp only [sortedMap, PathRing.juxtaposeHom, PathRing.juxtapose, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lift_tmul, one_mul,
        AlgHom.coe_id, id_eq]
      rfl
    rw [e]
    refine PathEval.hom_eq_algebraMap _ (fun s t hst => ?_) fun s => ?_
    · obtain ⟨s₁, s₂, ⟨⟩⟩ := s
      obtain ⟨t₁, t₂, ⟨⟩⟩ := t
      show rightMatrix _ (rightMatrix _ N.1) _ _ = 0
      rw [rightMatrix_apply]
      split_ifs with h
      · obtain rfl : s₁ = t₁ := h
        rw [rightMatrix_apply, if_neg (fun h' : s₂ = t₂ => hst (by rw [h'])), map_zero]
      · rfl
    · obtain ⟨s₁, s₂, ⟨⟩⟩ := s
      show Φ.map (actionHom F A lam M _ _ (rightMatrix _ (rightMatrix _ N.1) _ _)) =
        c • 𝟙 (Φ.obj _)
      rw [rightMatrix_apply, if_pos rfl, rightMatrix_apply, if_pos rfl, whisker_whisker,
        List.append_nil, actionHom_whisker_left (N.2 () ()) hc.symm _ _
          (congrArg _ (List.append_nil _)),
        Φ.map_smul, Φ.map_id]

end CategorifiedQuantumGroup

end Canon

end
