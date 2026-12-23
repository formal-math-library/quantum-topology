/-
The marks at the ends of the arcs of a part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTree
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamTurns

/-!
# The ends of the arcs of a part

A band reads a circle from the mark to the mark.  So an arc of the rim just before or after a
circle ends or starts at its mark: the arcs of pants go from the mark of the outer circle to the
marks of the two legs, and the arc of an annulus from the mark of one circle to that of the
other.  The upright edges of a seamed surface are thus the edges between marks.

## Main results

* `IsBandIn.vert_circle`: the mark of a circle along the band.
* `IsBandIn.pants_marks`, `IsBandIn.annulus_mark`: **the ends of the arcs.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {n : ℕ} {ι : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {S : _root_.TuraevViro.DiscClosure K P v} {Γ : Set K.OrdEdge} {Rm κ : Type}
  {Sh : BandShape C Rm κ} {Y : ι → Center C} {j : Rm → K.Dart} {σ : κ → ι} {pair : Rm → Rm}
  {b₀ : Rm}
  (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun c => Sum.inr (σ c))

include h

/-- The sides along a circle start at its mark and end there. -/
theorem IsBandIn.vert_circle {c : κ} {A : List Rm} (hA : Sh.side c = A.reverse) (hne : A ≠ []) :
    (j (A.head hne)).1.1 = v (σ c) ∧ (j (A.getLast hne)).1.2 = v (σ c) := by
  have e := congrArg List.head? (h.side_eq c)
  rw [TuraevViro.Excision.head?_walk, hA, List.map_reverse, List.head?_reverse, List.getLast?_map,
    List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq] at e
  have hlast : (j (A.getLast hne)).1.2 = v (σ c) :=
    (congrArg (fun d : K.Dart => d.1.1) e).trans (S.vert_discBase (σ c))
  exact ⟨((h.isNextIn_circle hA hne).vert_eq).trans hlast, hlast⟩

variable [Finite Rm]

/-- **The arcs of pants run from the mark of the outer circle to those of the legs.** -/
theorem IsBandIn.pants_marks {A₁ A₂ CL CR CU : List Rm} {cL cR cU : κ}
    (hr : IsPantsRim Sh pair b₀ A₁ A₂ CL CR CU cL cR cU) (hA₁ : A₁ ≠ []) (hA₂ : A₂ ≠ []) :
    (j (A₁.getLast hA₁)).1.2 = v (σ cL) ∧ (j (A₂.getLast hA₂)).1.2 = v (σ cR) ∧
      (j (A₁.head hA₁)).1.1 = v (σ cU) := by
  obtain ⟨-, hCL, hCR, hCU⟩ := hr.ne_nil
  obtain ⟨sL, sR, sU⟩ := hr.side
  have hR := hr.subdivided
  have e₁ := (h.isNextIn_segs hR (P := []) (A := A₁) (A' := CL) rfl hA₁ hCL).vert_eq
  have e₂ := (h.isNextIn_segs hR (P := [A₁, CL, (A₁.map pair).reverse]) (A := A₂) (A' := CR)
    rfl hA₂ hCR).vert_eq
  have e₃ := (h.isNextIn_close hR (A := CU) (A' := A₁) rfl rfl hCU hA₁).vert_eq
  exact ⟨e₁.trans (h.vert_circle sL hCL).1, e₂.trans (h.vert_circle sR hCR).1,
    e₃.symm.trans (h.vert_circle sU hCU).2⟩

/-- **The arc of an annulus starts at the mark of the first circle.** -/
theorem IsBandIn.annulus_mark {A C₀ C₁ : List Rm} {d₀ d₁ : κ}
    (hr : IsSubdividedRim Sh pair b₀ (leaf (spike (leaf nil) nil)) [A] [d₀, d₁]
      [C₀, A, C₁, (A.map pair).reverse]) (hA : A ≠ []) :
    (j (A.head hA)).1.1 = v (σ d₀) := by
  have hC₀ : C₀ ≠ [] := hr.ne_nil C₀ (by simp)
  have hw := hr.segWord
  simp only [List.map_cons, List.map_nil] at hw
  have sC₀ : Sh.side d₀ = C₀.reverse := by
    rcases hw with _ | hr'
    exact (List.reverse_reverse _).symm
  exact ((h.isNextIn_segs hr (P := []) (A := C₀) (A' := A) rfl hC₀ hA).vert_eq).symm.trans
    (h.vert_circle sC₀ hC₀).2

end ShortProofs.TuraevViroExtended
