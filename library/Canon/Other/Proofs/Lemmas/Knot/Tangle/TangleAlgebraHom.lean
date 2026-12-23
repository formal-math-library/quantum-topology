import Canon.Other.Proofs.Knot.Tangle.TangleAlgebraHom
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramAction

/-!
# Morphisms out of tangles, read on diagrams

Values of diagrams give a morphism out of the planar algebras of tangles to a planar algebra
exactly when they are related for diagrams of one tangle and commute with placing diagrams into
arc diagrams.
-/

namespace Canon

open VirtualTangleDiagram

variable {Q : ℕ → Type*} {r : ∀ n, Q n → Q n → Prop}
  {op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ}, PlanarArcDiagram k l → (∀ i, Q (k i)) → Q l}
  {Φ : ∀ {b : ℕ} (D : VirtualTangleDiagram b), D.IsPlanar → Q b}

/-- Values that respect the moves and commute with placing labelled diagrams give a morphism out
of the tangles. -/
theorem IsTangleAlgebraHom.of_labelled (hQ : IsPlanarAlgebra r op)
    (hrel : ∀ {n : ℕ} {s : Fin n → Bool} (T T' : LabelledDiagram s),
      T.code.RepresentsSameTangle T'.code →
        r n (Φ T.code T.isPlanar_code) (Φ T'.code T'.isPlanar_code))
    (hop : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
      (D : OrientedPlanarArcDiagram s t) (T : ∀ i, LabelledDiagram (s i)),
      r l (Φ (D.actLabelled T).code (D.actLabelled T).isPlanar_code)
        (op D.toPlanarArcDiagram fun i => Φ (T i).code (T i).isPlanar_code)) :
    IsTangleAlgebraHom r op Φ :=
  ⟨hQ, fun _ _ T => Φ (Quotient.out T).code (Quotient.out T).isPlanar_code,
    { equivalence := fun _ _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      equivalence' := fun n _ => hQ.equivalence n
      congr := fun _ x y h => by rw [funext h]
      congr' := fun D x y h => hQ.congr _ x y h
      map_rel := by rintro n s x y rfl; exact (hQ.equivalence n).refl _
      map_op := fun D x => (hQ.equivalence _).trans
        (hrel _ _ (Quotient.mk_out (s := tangleSetoid _) _))
        (hop D fun i => Quotient.out (x i)) },
    fun _ _ T => hrel _ _ (Quotient.mk_out (s := tangleSetoid _) T)⟩

/-- A morphism out of tangles has related values on diagrams of one tangle. -/
theorem IsTangleAlgebraHom.map_rel (h : IsTangleAlgebraHom r op Φ) {n : ℕ} {s : Fin n → Bool}
    (T T' : LabelledDiagram s) (hT : T.code.RepresentsSameTangle T'.code) :
    r n (Φ T.code T.isPlanar_code) (Φ T'.code T'.isPlanar_code) := by
  obtain ⟨-, Ψ, hΨ, hval⟩ := h
  refine (hΨ.equivalence' n s).trans ((hΨ.equivalence' n s).symm (hval n s T)) ?_
  rw [show (Quotient.mk (tangleSetoid s) T : OfString s) = Quotient.mk _ T' from Quotient.sound hT]
  exact hval n s T'

/-- A morphism out of tangles takes placing diagrams into arc diagrams to the operations. -/
theorem IsTangleAlgebraHom.map_op (h : IsTangleAlgebraHom r op Φ) {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} (D : OrientedPlanarArcDiagram s t)
    (T : ∀ i, LabelledDiagram (s i)) :
    r l (Φ (D.actLabelled T).code (D.actLabelled T).isPlanar_code)
      (op D.toPlanarArcDiagram fun i => Φ (T i).code (T i).isPlanar_code) := by
  obtain ⟨-, Ψ, hΨ, hval⟩ := h
  have h₁ := hΨ.map_op D fun i => Quotient.mk _ (T i)
  rw [D.act_mk] at h₁
  exact (hΨ.equivalence' l t).trans ((hΨ.equivalence' l t).symm (hval l t _))
    ((hΨ.equivalence' l t).trans h₁ (hΨ.congr' D _ _ fun i => hval _ _ (T i)))

end Canon
