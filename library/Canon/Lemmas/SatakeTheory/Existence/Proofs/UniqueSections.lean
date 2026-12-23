import Canon.Lemmas.SatakeTheory.Existence.Proofs.DiscreteMaps

/-!
# Sections from a property that singles out one class of edges

A section of a family over the nerve of a category with discrete mapping spaces between its values
is an edge over each morphism, with equations of classes for identities and composites.  These
equations hold by themselves when the edges are singled out by a property that identities have and
that passes to composites: for instance a given restriction to a part where maps are determined.

## Main result

* `SatakeTheory.exists_section_of_unique`.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {B : Type u} [Category.{v} B]

/-- An edge whose class lifts an arrow of the base lies over the edge of that arrow. -/
theorem app_edge_of_isHomLift {D : SSet.{max u v}} (q : D ⟶ nerve B) {x y : D _⦋0⦌} (e : Edge x y)
    {b b' : B} (m : b ⟶ b')
    [(indexFunctor q).IsHomLift m (HomotopyCategory.homMk e.toTruncated)] :
    q.app _ e.edge = ComposableArrows.mk₁ m := by
  subst_hom_lift (indexFunctor q) m (HomotopyCategory.homMk e.toTruncated)
  exact (mk₁_arrowBelow q e).symm.trans (congrArg ComposableArrows.mk₁ (indexFunctor_map q e).symm)

variable {D : SSet.{max u v}} [Quasicategory D]

/-- **Sections from a property of edges.**  Suppose that over each morphism of the base one class of
edges between given objects has a property `P`, that identities have it and that it passes to
composites.  If the mapping spaces between the objects are discrete, these classes are those of a
section. -/
theorem exists_section_of_unique (q : D ⟶ nerve B) (Q : Set (D _⦋0⦌))
    (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (K : B → D _⦋0⦌) (hK : ∀ b, K b ∈ Q) (hKq : ∀ b, q.app _ (K b) = nerveEquiv.symm b)
    (P : ∀ {b b' : B}, (b ⟶ b') → Edge (K b) (K b') → Prop)
    (hex : ∀ {b b' : B} (m : b ⟶ b'), ∃ e : Edge (K b) (K b'),
      q.app _ e.edge = ComposableArrows.mk₁ m ∧ P m e)
    (huniq : ∀ {b b' : B} (m : b ⟶ b') (e e' : Edge (K b) (K b')),
      q.app _ e.edge = ComposableArrows.mk₁ m → q.app _ e'.edge = ComposableArrows.mk₁ m →
      P m e → P m e' →
        HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated)
    (hid : ∀ b, P (𝟙 b) (Edge.id (K b)))
    (hcomp : ∀ {b b' b'' : B} (m : b ⟶ b') (m' : b' ⟶ b'') {e : Edge (K b) (K b')}
      {e' : Edge (K b') (K b'')} {e'' : Edge (K b) (K b'')}, Edge.CompStruct e e' e'' →
      P m e → P m' e' → P (m ≫ m') e'') :
    ∃ F : nerve B ⟶ D, F ≫ q = 𝟙 _ ∧ (∀ x : (nerve B) _⦋0⦌, F.app _ x = K (nerveEquiv x)) ∧
      ∀ {x y : (nerve B) _⦋0⦌} (a : Edge x y), ∃ e : Edge (K (nerveEquiv x)) (K (nerveEquiv y)),
        P (nerve.homEquiv a) e ∧ Arrow.mk (HomotopyCategory.homMk (a.map F).toTruncated) =
          Arrow.mk (HomotopyCategory.homMk e.toTruncated) := by
  choose t ht hP using @hex
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_section_of_classes q Q hfill K hK t ht
    (fun b => (huniq (𝟙 b) (t (𝟙 b)) (Edge.id (K b)) (ht _) (by
      refine (σ_naturality_apply q 0 (K b)).trans ?_
      rw [hKq]
      exact nerve.σ_zero_nerveEquiv_symm b) (hP _) (hid b)).trans (HomotopyCategory.homMk_id _))
    (fun m m' => by
      obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (t m).toTruncated ≫
        HomotopyCategory.homMk (t m').toTruncated)
      obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (t m) (t m') e).2 he.symm
      have := isHomLift_homMk q (t m) m (ht m)
      have := isHomLift_homMk q (t m') m' (ht m')
      have : (indexFunctor q).IsHomLift (m ≫ m') (HomotopyCategory.homMk e.toTruncated) := by
        rw [he]
        infer_instance
      exact he.symm.trans (huniq _ _ _ (app_edge_of_isHomLift q e (m ≫ m')) (ht _)
        (hcomp m m' s (hP m) (hP m')) (hP _)))
  exact ⟨F, h₁, h₂, fun a => ⟨_, hP _, h₃ a⟩⟩

end SatakeTheory
