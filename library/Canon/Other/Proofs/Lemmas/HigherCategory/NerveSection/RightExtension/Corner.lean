import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CornerProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Sections over a cut

Over a cut at the last vertex of a chain a section on the chains missing a vertex of the chain
extends to all, when the values at that vertex, at both pieces and at their common part are up to
homotopy the products of values at the cells and the corner edges are equivalences.

## Main results

* `Canon.CornerVertex.exists_extension_corner`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.CornerVertex

variable {p : ℕ}

/-- The vertices of the given part go to the last one. -/
def toPoint : CornerVertex p → CornerVertex 0
  | pre _ => pre 0
  | left => left
  | right => right
  | mid => mid

theorem toPoint_monotone : Monotone (toPoint (p := p)) := fun a b h ↦ by
  have := Fin.le_def.1 h.1
  have h' := h.2
  refine ⟨Fin.le_def.2 ?_, ?_⟩ <;>
    cases a <;> cases b <;> simp [toPoint, rank, IsSplit] at * <;> omega

/-- The projection of the shape of a cut of a chain to that of a cut of a vertex. -/
def proj (p : ℕ) : CornerVertex p ⥤ CornerVertex 0 :=
  (toPoint_monotone (p := p)).functor

variable {κ : Type} {Kl Kr : Set κ} {A : κ → SSet.{u}}

/-- The comparison with the products over cells at any length of the chain. -/
noncomputable def projComparison {F₀ : CornerVertex 0 ⥤ SSet.{u}}
    (φ : F₀ ⟶ cellProduct Kl Kr A) : proj p ⋙ F₀ ⟶ cellProduct (p := p) Kl Kr A where
  app := fun
    | pre _ => φ.app (pre 0)
    | left => φ.app left
    | right => φ.app right
    | mid => φ.app mid
  naturality a b h := by
    cases a <;> cases b <;> exact φ.naturality ((proj p).map h)

/-- A section on the chains missing a vertex of the given part extends to all chains of the cut,
with corner edges equivalences. -/
theorem exists_extension_corner {F : CornerVertex p ⥤ SSet.{u}} {F₀ : CornerVertex 0 ⥤ SSet.{u}}
    (ψ : F ⟶ proj p ⋙ F₀)
    (hψ : ∀ a : CornerVertex p, (∀ i, a = pre i → i = Fin.last p) → IsIso (ψ.app a))
    (hA : ∀ c, SSet.Quasicategory (A c)) (hcover : ∀ c, c ∈ Kl ∨ c ∈ Kr)
    (φ : F₀ ⟶ cellProduct Kl Kr A) (hφ : ∀ a, SSet.HasHomotopyLifts (φ.app a))
    (s : NerveSection ((missingChains p).ι ≫ 𝟙 _) F)
    (hs : ∀ y : (missingChains p : SSet) _⦋1⦌, IsCornerChain y.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app y))) :
    ∃ t : NerveSection (𝟙 (nerve (CornerVertex p))) F,
      (∀ {m : SimplexCategoryᵒᵖ} (y : (missingChains p : SSet).obj m), t.app y.1 = s.app y) ∧
      ∀ y : (nerve (CornerVertex p)) _⦋1⦌, IsCornerChain y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app y)) := by
  let φp := projComparison (p := p) φ
  have hφp : ∀ a, SSet.HasHomotopyLifts (φp.app a) := fun a ↦ by cases a <;> exact hφ _
  let s₁ := s.push (ψ ≫ SSet.pathDiagramConst φp)
  let s₂ := s₁.push (SSet.pathDiagramEnd φp)
  obtain ⟨t₂, ht₂, ht₂e⟩ := exists_extension_cellProduct hA hcover s₂ fun y hy ↦
    SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app (hs y hy) _) _
  obtain ⟨t₁, ht₁, ht₁'⟩ := NerveSection.exists_lift_of_rlp (SSet.pathDiagramEnd φp)
    (fun a ↦ SSet.rlp_pathEnd (hφp a)) s₁ t₂ fun y ↦ (ht₂ y).symm
  let t₀ := t₁.push (SSet.pathDiagramStart φp)
  obtain ⟨t, ht, ht'⟩ := NerveSection.exists_of_push (p := 𝟙 (nerve (CornerVertex p))) ψ
    (fun {m} y hy ↦ hψ _ fun i hi ↦ by
      let z : ComposableArrows (CornerVertex p) m.unop.len := y
      by_contra hne
      refine hy ⟨Fin.last p, fun k hk ↦ hne ?_⟩
      have := leOfHom (z.map (homOfLE (Fin.le_last k)))
      rw [hk, show z.obj (Fin.last _) = pre i from hi] at this
      exact le_antisymm (Fin.le_last i) (Fin.le_def.2 (Fin.le_def.1 this.1)))
    s t₀ fun y ↦ (congrArg ((SSet.pathDiagramStart φp).app _ |>.app _) (ht₁ y)).symm
  refine ⟨t, ht, fun y hy ↦ ?_⟩
  have h₂ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t₀.app y)) := by
    refine SSet.isEquivalenceEdge_mk'_app ?_ _
    refine SSet.isEquivalenceEdge_of_rlp (SSet.rlp_pathEnd (hφp _))
      (SSet.isEquivalenceEdge_of_edge_eq ?_ (ht₂e y hy))
    exact (ht₁' y).symm
  have : IsIso (ψ.app (NerveSection.chain (𝟙 (nerve (CornerVertex p))) y).right) :=
    hψ _ fun i hi ↦ by
    rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;>
    · rw [show (y : ComposableArrows (CornerVertex p) 1).obj 1 = pre i from hi] at h
      simp only [rank] at h
      omega
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    (SSet.isEquivalenceEdge_mk'_app h₂ (inv (ψ.app _)))
  show (inv (ψ.app _)).app _ (t₀.app y) = t.app y
  rw [← ht' y]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (ψ.app _)) _) _

end Canon.CornerVertex
