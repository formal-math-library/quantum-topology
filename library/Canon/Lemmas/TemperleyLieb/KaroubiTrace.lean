/-
Morphisms of the idempotent completion of the Temperley–Lieb category are compared by traces.
-/
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.TemperleyLieb.Fusion

/-!
# The quotient of the idempotent completion by traces

Two morphisms from `P` to `Q` are identified when their composites with every morphism from `Q` to
`P` have the same trace.

## Main results

* `TemperleyLiebB.karoubiNegligibleRel_iff_trace_eq`: the relation by traces.
-/

open CategoryTheory Idempotents

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- **The relation by traces.** Two morphisms `f`, `g` from `P` to `Q` are related exactly when the
traces of `h ∘ f` and of `h ∘ g` agree for every morphism `h` from `Q` to `P`. -/
theorem karoubiNegligibleRel_iff_trace_eq {P Q : Karoubi (TLCat k δ)} {f g : P ⟶ Q} :
    karoubiNegligibleRel k δ f g ↔
      ∀ h : Q ⟶ P, markovTrace k δ P.X (f ≫ h).f = markovTrace k δ P.X (g ≫ h).f := by
  have key (y : Q.X ⟶ P.X) : markovTrace k δ Q.X (y ≫ (f.f - g.f)) =
      markovTrace k δ P.X (f.f ≫ y) - markovTrace k δ P.X (g.f ≫ y) :=
    (markovTrace_comp_comm y (f.f - g.f)).trans
      ((congrArg (markovTrace k δ P.X) (Preadditive.sub_comp f.f g.f y)).trans
        (map_sub (markovTrace k δ P.X) _ _))
  have cut (f : P ⟶ Q) (y : Q.X ⟶ P.X) :
      markovTrace k δ P.X (f.f ≫ Q.p ≫ y ≫ P.p) = markovTrace k δ P.X (f.f ≫ y) := by
    have e : f.f ≫ Q.p ≫ y ≫ P.p = (f.f ≫ y) ≫ P.p := by
      rw [Karoubi.comp_p_assoc, Category.assoc]
    exact (congrArg (markovTrace k δ P.X) e).trans ((markovTrace_comp_comm (f.f ≫ y) P.p).trans
      (congrArg (markovTrace k δ P.X) (Karoubi.p_comp_assoc f y)))
  refine ⟨fun H h => sub_eq_zero.1 ((key h.f).symm.trans (H h.f)), fun H y => (key y).trans
    (sub_eq_zero.2 ((cut f y).symm.trans ((H ⟨Q.p ≫ y ≫ P.p, by simp⟩).trans (cut g y))))⟩

end TemperleyLiebB
