/-
Two evaluations of one tangle diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# Two evaluations of one tangle diagram

A relation between two kinds of values that holds for the units, caps, cups and crossings and is
kept by composition holds for the values of every tangle diagram.

## Main results

* `StatementNotions.CautisKamnitzer.evaluate_rel`
-/

universe u₁ u₂

open CautisKamnitzer TangleDiagram Diagram.Layered

namespace StatementNotions.CautisKamnitzer

variable {K : ℕ → ℕ → Sort u₁} {K' : ℕ → ℕ → Sort u₂} (r : ∀ a b, K a b → K' a b → Prop)

theorem rel_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {x : K a b} {y : K' a b}
    (h : r a b x y) : r a' b' (cast (congrArg₂ K ha hb) x) (cast (congrArg₂ K' ha hb) y) := by
  subst ha hb
  exact h

variable {one : ∀ k, K k k} {conv : ∀ {a b c}, K b c → K a b → K a c}
  {cap : ∀ k, Fin (k + 1) → K k (k + 2)} {cup : ∀ k, Fin (k + 1) → K (k + 2) k}
  {cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2)}
  {one' : ∀ k, K' k k} {conv' : ∀ {a b c}, K' b c → K' a b → K' a c}
  {cap' : ∀ k, Fin (k + 1) → K' k (k + 2)} {cup' : ∀ k, Fin (k + 1) → K' (k + 2) k}
  {cross' : Fin 4 → ∀ k, Fin (k + 1) → K' (k + 2) (k + 2)}
  (hone : ∀ k, r k k (one k) (one' k))
  (hconv : ∀ {a b c} (x : K b c) (y : K a b) (x' : K' b c) (y' : K' a b),
    r b c x x' → r a b y y' → r a c (conv x y) (conv' x' y'))
  (hcap : ∀ k i, r k (k + 2) (cap k i) (cap' k i))
  (hcup : ∀ k i, r (k + 2) k (cup k i) (cup' k i))
  (hcross : ∀ l k i, r (k + 2) (k + 2) (cross l k i) (cross' l k i))

include hcap hcup hcross in
theorem rel_layerValue : ∀ l : TangleLayer,
    r _ _ (layerValue cap cup cross l) (layerValue cap' cup' cross' l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) => by
    rw [layerValue, layerValue]
    exact rel_cast r (length_append_nil p q).symm (length_append_pair p q (!x) x).symm (hcap _ _)
  | (p, .inr (.inr (.inl x)), q) => by
    rw [layerValue, layerValue]
    exact rel_cast r (length_append_pair p q x (!x)).symm (length_append_nil p q).symm (hcup _ _)
  | (p, .inr (.inr (.inr (x, y, o))), q) => by
    rw [layerValue, layerValue]
    exact rel_cast r (length_append_pair p q y x).symm (length_append_pair p q x y).symm
      (hcross _ _ _)

include hone hconv hcap hcup hcross in
theorem rel_pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (h : IsTanglePath u ls v),
    r _ _ (pathValue one @conv cap cup cross u ls v h)
      (pathValue one' @conv' cap' cup' cross' u ls v h)
  | u, [], _, h => by
    rw [pathValue, pathValue]
    exact rel_cast r (congrArg List.length h) rfl (hone u.length)
  | _, l :: ls, v, h => by
    rw [pathValue, pathValue]
    exact rel_cast r rfl (congrArg List.length h.1).symm
      (hconv _ _ _ _ (rel_layerValue r hcap hcup hcross l) (rel_pathValue _ ls v h.2))

include hone hconv hcap hcup hcross in
/-- **A relation of the values of the pieces that composition keeps relates the values of every
diagram.** -/
theorem evaluate_rel {u v : List Bool} (D : TangleDiagram u v) :
    r _ _ (D.evaluate one @conv cap cup cross) (D.evaluate one' @conv' cap' cup' cross') :=
  rel_pathValue r hone hconv hcap hcup hcross u D.1 v D.2

end StatementNotions.CautisKamnitzer
