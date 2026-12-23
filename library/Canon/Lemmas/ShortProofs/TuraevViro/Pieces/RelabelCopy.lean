/-
Relabellings out of a copy of a triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Copy

/-!
# Relabellings of copies

A relabelling of a closure by discs is one of its copy, with the same isomorphism of states read
through the identification with the copy.

## Main results

* `IsRelabelling.of_copy`: the relabelling of the copy.
* `IsRelabelling.relabel_of_copy`: its isomorphism of states.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

open CategoryTheory MonoidalCategory TensorCat
open _root_.TuraevViro _root_.TuraevViro.Excision

variable {n n' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P P₁ : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}

/-- A relabelling is one of the copy. -/
theorem of_copy (h : IsRelabelling S S' σ e) (hP : P = P₁) :
    IsRelabelling (copyClosure hP S) S' σ e := by
  subst hP
  exact h

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι' → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- A relabelling reads equal closures alike. -/
theorem relabel_congr {T : DiscClosure K P v} (hT : T = S) (h' : IsRelabelling T S' σ e)
    (h : IsRelabelling S S' σ e) {y : T.space k (Y ∘ e)} {x : S.space k (Y ∘ e)} (hy : HEq y x) :
    h'.relabel k Y r y = h.relabel k Y r x := by
  subst hT
  rw [eq_of_heq hy]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The identification with a copy by an equation does not move a state. -/
theorem heq_copyEquiv (hP : P = P₁) (Z : ι → Center C) (x : S.space k Z) :
    HEq (copyEquiv k hP S Z x) x := by
  subst hP
  exact HEq.rfl

omit [IsSpherical C] in
/-- The states of the copy go where those of the closure go. -/
theorem relabel_of_copy (h : IsRelabelling S S' σ e) (hP : P = P₁) (x : S.space k (Y ∘ e)) :
    (h.of_copy hP).relabel k Y r (copyEquiv k hP S (Y ∘ e) x) = h.relabel k Y r x := by
  subst hP
  exact relabel_congr (S := S) (T := copyClosure rfl S) k Y r (Eq.refl S) (h.of_copy rfl) h
    (y := copyEquiv k rfl S (Y ∘ e) x) (x := x) (heq_copyEquiv k rfl (Y ∘ e) x)

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling
