import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Value

/-!
# The degrees of columns are changes of the Euler characteristic

An elementary column of a fine surface has all critical points of its stretch of time over its
disc, so its degree is the change of the Euler characteristic below the time. The sum of the
degrees over a stretch is thus the same however it is cut.

## Main results

* `LinkCobordism.IsElementaryColumn.hasEulerChar_below`;
* `LinkCobordism.HasValueWithin.exists_hasEulerChar`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {d χ : ℤ}

/-- An elementary column of a fine surface changes the Euler characteristic below by its
degree. -/
theorem IsElementaryColumn.hasEulerChar_below (h : T.IsElementaryColumn c r s t d)
    (hT : T.IsFine) (hχ : HasEulerChar (T.below s) χ) :
    HasEulerChar (T.below t) (χ + d) := by
  have hin : ∀ q, T.IsCriticalPoint q → q.2 ∈ Icc s t → q ∈ T.columnPiece c r s t :=
    fun _ hq hqt => h.toIsColumn.mem_columnPiece hq hqt
  rcases h.kind with ⟨rfl, hiso⟩ | ⟨hM, hkind⟩
  · rw [add_zero]
    exact hasEulerChar_below_of_regular h.lt.le h.subset
      (fun q _ hqt hc => hiso.regular q (hin q hc hqt) hc) hχ
  · obtain ⟨p, hp, hnd, hall, -⟩ := hM.exists_critical
    refine hT.hasEulerChar_below_of_critical h.subset hnd.1 ⟨?_, ?_⟩
      (fun q hq hqt => hall q (hin q hq hqt) hq) (hkind p hp hnd.1) hχ
    · exact hp.2.2.1.lt_of_ne fun e => hM.regular_start p hp.1 e.symm hp.2.1 hnd.1
    · exact hp.2.2.2.lt_of_ne fun e => hM.regular_end p hp.1 e hp.2.1 hnd.1

open CategoryTheory in
/-- At the end of a stretch with a value in any column theory the part below has an Euler
characteristic if it has one at the start. -/
theorem ColumnTheory.HasValueWithin.exists_hasEulerChar {C : Type*} [Category C]
    {Θ : ColumnTheory C} {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {a b : ℝ} {X Y : DrawnDiagram}
    {φ : Θ.obj X ⟶ Θ.obj Y} (h : Θ.HasValueWithin T P a X b Y φ)
    (hT : T.IsFine) (hχ : HasEulerChar (T.below a) χ) :
    ∃ χ', HasEulerChar (T.below b) χ' := by
  induction h with
  | refl => exact ⟨χ, hχ⟩
  | step _ column _ _ _ _ ih =>
    obtain ⟨χ', hχ'⟩ := ih
    exact ⟨_, column.hasEulerChar_below hT hχ'⟩
  | redraw _ _ _ _ _ ih => exact ih

/-- At the end of a stretch with a value the part below has an Euler characteristic if it has one
at the start. -/
theorem HasValueWithin.exists_hasEulerChar {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {a b : ℝ}
    {X Y : DrawnDiagram} {φ : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
    (h : T.HasValueWithin P a X b Y φ)
    (hT : T.IsFine) (hχ : HasEulerChar (T.below a) χ) :
    ∃ χ', HasEulerChar (T.below b) χ' :=
  ColumnTheory.HasValueWithin.exists_hasEulerChar h hT hχ

end Canon.LinkCobordism

end
