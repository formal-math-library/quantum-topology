/-
Connected pieces of a part of a disjoint union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Mathlib.Logic.Relation

/-!
# Paths in the parts of a disjoint union

A path along the edges of a disjoint union of two closed triangulated surfaces which starts in a
part stays in it, so it is a path of that part.

## Main results

* `IsDisjointUnion.reflTransGen_left`, `IsDisjointUnion.reflTransGen_right`: the paths.
-/

open Relation TuraevViro

namespace ShortProofs.TuraevViro.IsDisjointUnion

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- A path from a vertex of the first part is a path in the first part. -/
theorem reflTransGen_left (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {a b : Fin n₁}
    (hab : ReflTransGen (fun x y => {x, y} ∈ K.faces) (i₁ a) (i₁ b)) :
    ReflTransGen (fun x y => {x, y} ∈ K₁.faces) a b := by
  suffices hs : ∀ z, ReflTransGen (fun x y => {x, y} ∈ K.faces) (i₁ a) z →
      ∃ b', i₁ b' = z ∧ ReflTransGen (fun x y => {x, y} ∈ K₁.faces) a b' by
    obtain ⟨b', hb', h'⟩ := hs _ hab
    rwa [← h.left.strictMono.injective hb']
  intro z hz
  induction hz with
  | refl => exact ⟨a, rfl, .refl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨p', rfl, hp'⟩ := ih
    rcases h.cover _ hpq with ⟨s, hs, he⟩ | ⟨s, -, he⟩
    · obtain ⟨q', -, hq⟩ := Finset.mem_image.1 (he ▸ by simp : q ∈ s.image i₁)
      subst hq
      refine ⟨q', rfl, hp'.tail ?_⟩
      have : ({p', q'} : Finset (Fin n₁)) = s := Finset.image_injective h.left.strictMono.injective
        (by rw [Finset.image_insert, Finset.image_singleton, he])
      exact this ▸ hs
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ by simp : i₁ p' ∈ s.image i₂)
      exact absurd hy.symm (h.disjoint p' y)

/-- A path from a vertex of the second part is a path in the second part. -/
theorem reflTransGen_right (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {a b : Fin n₂}
    (hab : ReflTransGen (fun x y => {x, y} ∈ K.faces) (i₂ a) (i₂ b)) :
    ReflTransGen (fun x y => {x, y} ∈ K₂.faces) a b := by
  refine reflTransGen_left (S := S) (S₁ := S₂) (S₂ := S₁) (i₂ := i₁) (j₁ := j₂) (j₂ := j₁) ?_ hab
  exact ⟨h.right, h.left, fun x y => (h.disjoint y x).symm, fun s hs => (h.cover s hs).symm,
    by simpa [Sum.elim_swap] using h.discs.comp (Equiv.sumComm ι₂ ι₁).bijective⟩

end ShortProofs.TuraevViro.IsDisjointUnion
