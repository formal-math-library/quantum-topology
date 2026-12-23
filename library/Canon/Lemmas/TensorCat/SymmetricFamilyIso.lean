/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.CompleteSegalDiagram
import Canon.Lemmas.Checks.TensorCat.TensorSquares
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.TensorCat.BraidedFamily
import Canon.TensorCat.TC.Presentation

/-!
# Families of monoidal products in the homotopy category

The homotopy category of a symmetric monoidal complete fold Segal space is a symmetric monoidal
category.  Labelled objects and arrows form a family of monoidal products with their symmetry
exactly when their classes are tensor products and braidings there.

## Main results

* `TensorCat.isSymmetricTensorFamily_iff_exists_iso_tensor`
-/

universe w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat

/-- **Families of monoidal products are tensor products in the homotopy category.**  The homotopy
category of `A⟨1⟩` carries the symmetric monoidal structure that the span
`A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` induces (`HigherCat.InducedComparisons`).  Labelled objects and arrows
of `A⟨1⟩` form a family of monoidal products with their symmetry exactly when there are isomorphisms
`φ x` from `F x ⊗ G x` to `K x` that carry the tensor product of `Fm s` and `Gm s` to `Km s`, and
the braiding followed by the tensor product of `Fb b` and `Gb b` to `Kb b`. -/
theorem isSymmetricTensorFamily_iff_exists_iso_tensor {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) {T : Type*} {S : T → T → Type*} {B : Type*}
    (l r : B → T) (F G K : T → (A.obj (1 : ℕ)).Obj)
    (Fm : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (F x) (F x')).Obj)
    (Gm : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (G x) (G x')).Obj)
    (Km : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (K x) (K x')).Obj)
    (Fb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (G (l b)) (F (r b))).Obj)
    (Gb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (F (l b)) (G (r b))).Obj)
    (Kb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (K (l b)) (K (r b))).Obj) :
    IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb ↔
      ∃ φ : ∀ x, hoCat.mk (F x) ⊗ hoCat.mk (G x) ≅ hoCat.mk (K x),
        (∀ {x x' : T} (s : S x x'), (hoCat.homMk (Fm s) ⊗ₘ hoCat.homMk (Gm s)) ≫ (φ x').hom =
          (φ x).hom ≫ hoCat.homMk (Km s)) ∧
        ∀ b : B, (β_ (hoCat.mk (F (l b))) (hoCat.mk (G (l b)))).hom ≫
          (hoCat.homMk (Fb b) ⊗ₘ hoCat.homMk (Gb b)) ≫ (φ (r b)).hom =
            (φ (l b)).hom ≫ hoCat.homMk (Kb b) := by
  obtain ⟨⟨-, τ, -, -, hbraid, -⟩⟩ := h
  have hE := Bridge.isEquivalence_segalPair_of_segalDiagram
    hA.segalDiagram_hoDiagram
  have key : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)), foldMorphism = f → swapMorphism = s →
      ∃ (h₁ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p)
        (h₂ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p)
        (h₃ : ∀ p, (hoCat.map (A.map f)).obj ((hoCat.map (A.map s)).obj p) =
          (hoCat.map (A.map f)).obj p),
        IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb ↔
          TCPresentation.IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
            (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map f))
            (hoCat.map (A.map s)) h₁ h₂ h₃ l r (fun x => hoCat.mk (F x)) (fun x => hoCat.mk (G x))
            (fun x => hoCat.mk (K x)) (fun s => hoCat.homMk (Fm s)) (fun s => hoCat.homMk (Gm s))
            (fun s => hoCat.homMk (Km s)) (fun b => hoCat.homMk (Fb b))
            (fun b => hoCat.homMk (Gb b)) (fun b => hoCat.homMk (Kb b)) := by
    rintro _ _ rfl rfl
    exact ⟨_, _, _, fun h => h.2, fun h => ⟨hA.1, h⟩⟩
  obtain ⟨h₁, h₂, h₃, h⟩ := key (SegalGamma.ofFun ![1, 1]) (SegalGamma.ofFun ![2, 1])
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
  rw [h]
  refine ⟨fun ⟨t, a, b, c, hnat, hflip⟩ => exists_iso_tensor_of_squares (h₁ := h₁) (h₂ := h₂)
    (h₃ := h₃) τ (fun p => hbraid p) t a b c hnat hflip, fun ⟨φ, hnat, hflip⟩ =>
    Checks.exists_squares_of_iso_tensor (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) τ (fun p => hbraid p) φ
      hnat hflip⟩

end TensorCat
