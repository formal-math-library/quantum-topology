/-
The sheets of a double are two-sided.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# A double is two-sided

The copies of a doubled weight alternate along every dart between pointing to the one side and to
the other, as every dart has evenly many of them and every run of copies is even.

## Main results

* `PatternedComplex.Carrier.isCoorientation_blow_double`: the parity is a coorientation.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Carrier

variable {C : PatternedComplex} {R : C.Carrier} {w : Point R.count → ℕ}

/-- **The parity of the position coorientates a double.** -/
theorem isCoorientation_blow_double (hs : R.SolvesMatching fun p => 2 * w p) :
    (blow hs).IsCoorientation fun x => decide (x.2.1 % 2 = 0) := by
  have hcount : ∀ d, 2 ∣ (blow hs).count d := fun d => by
    rw [blow_count]
    exact Finset.dvd_sum fun i _ => dvd_mul_right 2 (w ⟨d, i⟩)
  have hdec : ∀ a b : ℕ, (a + b) % 2 = 1 → decide (a % 2 = 0) = !decide (b % 2 = 0) :=
    fun a b h => by
      rw [← decide_not, decide_eq_decide]
      omega
  refine ⟨fun x => hdec _ _ ?_, fun x => hdec _ _ ?_, fun x hx => hdec _ _ ?_⟩
  · have := x.2.2
    have := hcount x.1
    rw [(blow hs).val_flipPoint]
    omega
  · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint fun p => 2 * w p).surjective x
    have hstart : ∀ q : Point R.count, 2 ∣ R.copyStart (fun p => 2 * w p) q := fun q =>
      Finset.dvd_sum fun i _ => dvd_mul_right 2 (w ⟨q.1, i⟩)
    have := hstart p
    have := hstart (R.arc p)
    have := c.2
    rw [blow_arc_copyPoint, copyPoint_val, copyPoint_val]
    simp only [Fin.val_cast, Fin.val_rev]
    omega
  · have := x.2.2
    have := hcount x.1
    rw [(blow hs).val_gluePoint hx]
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Carrier
