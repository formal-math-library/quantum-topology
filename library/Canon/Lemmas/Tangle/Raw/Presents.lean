/-
The raw code of the plane diagram of a tangle in generic position.
-/
import Canon.Tangle.Presents
import Canon.Lemmas.Tangle.Raw.Basic

/-!
# Raw codes of plane diagrams of tangles

The relation `TangleB.PD.Presents` between oriented diagram codes and tangles, stated for raw
codes: the code read off a tangle in generic position is first a raw code, and is planar by a
theorem.

## Main definition

* `TangleB.RawPD.Presents P o T`: the raw code `P` with the orientation `o` is read off the plane
  diagram of the tangle `T`.
* `TangleB.PD.presents_toRaw`: a diagram code presents a tangle exactly when its raw code does.
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

namespace RawPD

/-- The functions `comp` and `par` place the darts of the raw code `P` on the tangle `T`, the
dart `d` at the point of parameter `par d` of the component `comp d`: the conditions of
`TangleB.PD.IsMarking`, for a raw code. -/
def IsMarking (P : RawPD a b) (o : P.Orientation) (T : TangleB k l)
    (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ) : Prop :=
  (∀ x, comp (Sum.inl (P.opp x)) = comp (Sum.inl x) ∧ par (Sum.inl (P.opp x)) = par (Sum.inl x)) ∧
    (∀ d, par d ∈ Icc (0 : ℝ) 1) ∧
    (∀ c, T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) ≠
        T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) ∧
      proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) =
        proj (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))) ∧
    (∀ c, P.oddOver c = true ↔
      InFront (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))
        (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) ∧
    (∀ c, o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) ↔
      0 < det2 (proj (deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
        (proj (deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1)))))) ∧
    BijOn (fun c => proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) univ
      T.crossings ∧
    (∀ i : Fin a, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inl i)) = Sum.inl e.1 ∧
      par (Sum.inr (Sum.inl i)) = (if e.2 then 1 else 0) ∧
      o.out (Sum.inr (Sum.inl i)) = !e.2 ∧ (T.endPoint e).2.2 = 0) ∧
    StrictMono (fun i : Fin a =>
      (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1) ∧
    (∀ e, (T.endPoint e).2.2 = 0 → ∃ i : Fin a,
      T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) = T.endPoint e) ∧
    (∀ i : Fin b, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inr i)) = Sum.inl e.1 ∧
      par (Sum.inr (Sum.inr i)) = (if e.2 then 1 else 0) ∧
      o.out (Sum.inr (Sum.inr i)) = !e.2 ∧ (T.endPoint e).2.2 = T.height) ∧
    StrictMono (fun i : Fin b =>
      (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1) ∧
    (∀ e, (T.endPoint e).2.2 = T.height → ∃ i : Fin b,
      T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) = T.endPoint e) ∧
    (∀ d, o.out d = true → ∃ δ > 0, comp (P.edge d) = comp d ∧
      SameParam (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings) ∧
    P.loops = Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}

/-- The oriented raw code `(P, o)` is the code of the plane diagram of the tangle `T`, which is
in generic position: the relation `TangleB.PD.Presents`, for a raw code. -/
def Presents (P : RawPD a b) (o : P.Orientation) (T : TangleB k l) : Prop :=
  T.HasGenericProjection ∧
    ∃ (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ), P.IsMarking o T comp par

end RawPD

namespace PD

/-- A diagram code presents a tangle exactly when its raw code does. -/
theorem presents_toRaw (P : PD a b) (o : P.Orientation) (T : TangleB k l) :
    P.toRaw.Presents o.toRaw T ↔ P.Presents o T :=
  Iff.rfl

end PD

end TangleB
