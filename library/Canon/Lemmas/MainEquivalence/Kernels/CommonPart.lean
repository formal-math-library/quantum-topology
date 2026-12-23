import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Universal arrows and restriction to a common part

Let two categories restrict to a third one.  Objects out of which both restrictions are bijective on
morphisms correspond to each other if they have the same restriction.  So an arrow from one of them
that is universal to a functor `a` gives one from the other that is universal to every functor `b`
with the same restrictions, naturally.

## Main results

* `SatakeTheory.MainEquivalence.exists_commonPart`: families of objects correspond.
* `SatakeTheory.MainEquivalence.exists_universal_commonPart`: so do universal arrows.
* `SatakeTheory.MainEquivalence.exists_algHom_commonPart`: an algebra acts on both objects.
-/

namespace SatakeTheory.MainEquivalence

open CategoryTheory

variable {D E W P B : Type*} [Category* D] [Category* E] [Category* W] [Category* P] [Category* B]
  {u : W ⥤ E} {q : P ⥤ E} {M : D ⥤ W}

/-- **Families of objects with the same restriction.** -/
theorem exists_commonPart {Z : ObjectProperty P}
    (hZ : ∀ G, Z G → ∀ X, Function.Bijective (q.map : (G ⟶ X) → _))
    (h : ∀ F, ∃ G, Z G ∧ Nonempty (q.obj G ≅ u.obj (M.obj F))) :
    ∃ G : D ⥤ P, (∀ F, Z (G.obj F)) ∧ Nonempty (G ⋙ q ≅ M ⋙ u) := by
  choose G hG j using h
  let j' F := (j F).some
  let g {F F'} (f : F ⟶ F') := (hZ _ (hG F) (G F')).2 ((j' F).hom ≫ u.map (M.map f) ≫ (j' F').inv)
  refine ⟨{ obj := G
            map f := (g f).choose
            map_id F := (hZ _ (hG F) _).1 ((g (𝟙 F)).choose_spec.trans (by simp))
            map_comp {F _ _} f f' := (hZ _ (hG F) _).1 ((g (f ≫ f')).choose_spec.trans (by
              rw [q.map_comp, (g f).choose_spec, (g f').choose_spec]
              simp)) }, hG, ⟨NatIso.ofComponents j' fun f => ?_⟩⟩
  exact (congrArg (· ≫ (j' _).hom) (g f).choose_spec).trans (by simp)

/-- **Universal arrows of families with the same restriction.** -/
theorem exists_universal_commonPart {a : B ⥤ W} {b : B ⥤ P} (e : a ⋙ u ≅ b ⋙ q) {G : D ⥤ P}
    (hG : ∀ F X, Function.Bijective (q.map : (G.obj F ⟶ X) → _))
    (hM : ∀ F X, Function.Bijective (u.map : (M.obj F ⟶ X) → _)) (j : G ⋙ q ≅ M ⋙ u) {N : D ⥤ B}
    (η : M ⟶ N ⋙ a) (hη : ∀ F, a.IsUniversalArrowTo (η.app F)) :
    ∃ ε : G ⟶ N ⋙ b, (∀ F, b.IsUniversalArrowTo (ε.app F)) ∧
      ∀ F, q.map (ε.app F) = j.hom.app F ≫ u.map (η.app F) ≫ e.hom.app (N.obj F) := by
  choose ε hε using fun F => (hG F (b.obj (N.obj F))).2
    (j.hom.app F ≫ u.map (η.app F) ≫ e.hom.app (N.obj F))
  refine ⟨{ app := ε
            naturality F F' f := (hG F _).1 ?_ }, fun F X => ?_, hε⟩
  · have h₁ := j.hom.naturality f
    have h₂ := e.hom.naturality (N.map f)
    have h₃ := congrArg u.map (η.naturality f)
    dsimp at h₁ h₂ h₃ ⊢
    rw [q.map_comp, q.map_comp, hε, hε, reassoc_of% h₁, Category.assoc, Category.assoc, ← h₂,
      ← u.map_comp_assoc, h₃, u.map_comp_assoc]
  · refine (Function.Bijective.of_comp_iff' (hG F _) _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ : N.obj F ⟶ X => ?_)).mpr
      (((j.app F).symm.homCongr (e.app X)).bijective.comp ((hM F _).comp (hη F X)))
    have h := e.hom.naturality φ
    dsimp at h ⊢
    simp [hε, h]

/-- **An algebra that acts on an object acts on one with the same restriction**, and on universal
arrows with the same restriction. -/
theorem exists_algHom_commonPart {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    [Preadditive E] [CategoryTheory.Linear k E] [Preadditive W] [CategoryTheory.Linear k W]
    [Preadditive P] [CategoryTheory.Linear k P] [u.Additive] [u.Linear k] [q.Additive] [q.Linear k]
    {G : P} {M : W} (hG : ∀ X, Function.Bijective (q.map : (G ⟶ X) → _)) (j : q.obj G ≅ u.obj M)
    (α : A →ₐ[k] End M) : ∃ γ : A →ₐ[k] End G,
      (∀ r, q.map (γ r : G ⟶ G) ≫ j.hom = j.hom ≫ u.map (α r : M ⟶ M)) ∧
        ∀ {a : B ⥤ W} {b : B ⥤ P} (e : a ⋙ u ≅ b ⋙ q) {N : B} {η : M ⟶ a.obj N} {ε : G ⟶ b.obj N},
          q.map ε = j.hom ≫ u.map η ≫ e.hom.app N → ∀ {r} {β : N ⟶ N},
            (α r : M ⟶ M) ≫ η = η ≫ a.map β → (γ r : G ⟶ G) ≫ ε = ε ≫ b.map β := by
  choose γ hγ using fun r => (hG G).2 (j.hom ≫ u.map (α r : M ⟶ M) ≫ j.inv)
  have h (r) {φ : G ⟶ G} (hφ : q.map φ = j.hom ≫ u.map (α r : M ⟶ M) ≫ j.inv) : γ r = φ :=
    (hG G).1 ((hγ r).trans hφ.symm)
  refine ⟨AlgHom.ofLinearMap (B := End G)
    { toFun := γ
      map_add' := fun a b => h _ ?_
      map_smul' := fun c a => h _ ?_ } (h _ ?_) fun a b => h _ ?_, fun r => ?_, ?_⟩
  · rw [q.map_add, hγ, hγ, _root_.map_add, ← Preadditive.comp_add, ← Preadditive.add_comp,
      ← u.map_add]
  · rw [RingHom.id_apply, Functor.map_smul, hγ, _root_.map_smul, ← CategoryTheory.Linear.comp_smul,
      ← CategoryTheory.Linear.smul_comp, ← u.map_smul]
  · rw [map_one]
    simp [End.one_def]
  · rw [map_mul]
    simp [End.mul_def, hγ]
  · exact (congrArg (· ≫ j.hom) (hγ r)).trans (by simp)
  · intro a b e N η ε hε r β hβ
    refine (hG _).1 ?_
    have h₁ := e.hom.naturality β
    have h₂ := congrArg u.map hβ
    have h₃ : q.map (γ r) = _ := hγ r
    dsimp at h₁ h₂ ⊢
    rw [q.map_comp, q.map_comp, hε, Category.assoc, Category.assoc, ← h₁, ← u.map_comp_assoc, ← hβ]
    simp [h₃]

end SatakeTheory.MainEquivalence
