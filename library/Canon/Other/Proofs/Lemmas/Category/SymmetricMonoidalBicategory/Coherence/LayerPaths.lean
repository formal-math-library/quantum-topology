import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Layers
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Coherence of concatenation of paths

Concatenation of paths is associative and unital, and the comparisons with composition of their
values are coherent.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} {obj : O → M} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- Concatenation of paths is associative. -/
theorem Layers.append_assoc : ∀ {L L' L'' L''' : List O} (p : Layers G L L')
    (q : Layers G L' L'') (r : Layers G L'' L'''), (p.append q).append r = p.append (q.append r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons f p, q, r => congrArg (Layers.cons f) (Layers.append_assoc p q r)

/-- The empty path is neutral behind. -/
theorem Layers.append_nil : ∀ {L L' : List O} (p : Layers G L L'), p.append (.nil L') = p
  | _, _, .nil _ => rfl
  | _, _, .cons f p => congrArg (Layers.cons f) (Layers.append_nil p)

/-- Equal paths differ by an identification behind a layer. -/
theorem Layers.eqToHom_cons {L L' L'' : List O} (f : Layer G L L') {p q : Layers G L' L''}
    (h : p = q) :
    eqToHom (congrArg (Layers.eval obj hom) (congrArg (Layers.cons f) h)) =
      f.eval obj hom ◁ eqToHom (congrArg (Layers.eval obj hom) h) := by
  subst h; simp

/-- The comparisons of concatenation with composition are associative. -/
theorem Layers.evalAppend_assoc : ∀ {L L' L'' L''' : List O} (p : Layers G L L')
    (q : Layers G L' L'') (r : Layers G L'' L'''),
    eqToHom (congrArg (Layers.eval obj hom) (Layers.append_assoc p q r)) ≫
        (Layers.evalAppend obj hom p (q.append r)).hom ≫
        p.eval obj hom ◁ (Layers.evalAppend obj hom q r).hom =
      (Layers.evalAppend obj hom (p.append q) r).hom ≫
        (Layers.evalAppend obj hom p q).hom ▷ r.eval obj hom ≫ (α_ _ _ _).hom
  | _, _, _, _, .nil _, q, r => by
      simp only [Layers.evalAppend, eqToHom_refl, Iso.symm_hom]
      bicategory
  | _, _, _, _, .cons f p, q, r => by
      have ih := congrArg (fun z ↦ f.eval obj hom ◁ z) (Layers.evalAppend_assoc p q r)
      simp only [Bicategory.whiskerLeft_comp] at ih
      rw [show Layers.append_assoc (.cons f p) q r =
        congrArg (Layers.cons f) (Layers.append_assoc p q r) from rfl,
        Layers.eqToHom_cons f (Layers.append_assoc p q r)]
      simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      obtain ⟨e, he⟩ : ∃ e, eqToHom
          (congrArg (Layers.eval obj hom) (Layers.append_assoc p q r)) = e :=
        ⟨_, rfl⟩
      rw [he] at ih ⊢
      calc _ = (f.eval obj hom ◁ e ≫
            f.eval obj hom ◁ (Layers.evalAppend obj hom p (q.append r)).hom ≫
            f.eval obj hom ◁ p.eval obj hom ◁ (Layers.evalAppend obj hom q r).hom) ⊗≫ 𝟙 _ := by
            bicategory
        _ = _ := by rw [ih]; bicategory

/-- The comparison with an empty path behind is the right unitor. -/
theorem Layers.evalAppend_nil : ∀ {L L' : List O} (p : Layers G L L'),
    (Layers.evalAppend obj hom p (.nil L')).hom ≫ (ρ_ _).hom =
      eqToHom (congrArg (Layers.eval obj hom) (Layers.append_nil p))
  | _, _, .nil _ => by simp [Layers.evalAppend]
  | _, _, .cons f p => by
      have ih := congrArg (fun z ↦ f.eval obj hom ◁ z) (Layers.evalAppend_nil p)
      simp only [Bicategory.whiskerLeft_comp] at ih
      rw [show Layers.append_nil (.cons f p) =
        congrArg (Layers.cons f) (Layers.append_nil p) from rfl,
        Layers.eqToHom_cons f (Layers.append_nil p)]
      simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      obtain ⟨e, he⟩ : ∃ e, eqToHom (congrArg (Layers.eval obj hom) (Layers.append_nil p)) = e :=
        ⟨_, rfl⟩
      rw [he] at ih ⊢
      rw [← ih]
      bicategory

end Canon.SymmetricMonoidalBicategoryData
