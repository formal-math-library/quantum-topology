/-
Isotopy with free ends of framed tangles that have the same end points: the end points need not
move.
-/
import Canon.Lemmas.Tangle.FramedXShear
import Mathlib.Data.Finset.Sort

/-!
# Free ends and fixed ends

Two framed tangles in one box with the same set of end points that are isotopic with free ends
are isotopic with fixed end points. A horizontal shear that carries a finite set of points of
the lines into itself fixes each of them, as an increasing map of a finite set of numbers into
itself is the identity, and it is joined to the identity by shears that do the same.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- An increasing map that carries a finite set of real numbers into itself fixes each of
them. -/
theorem apply_eq_self_of_strictMono_of_mapsTo {f : ℝ → ℝ} (hf : StrictMono f) (s : Finset ℝ)
    (hs : ∀ x ∈ s, f x ∈ s) : ∀ x ∈ s, f x = x := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = x := by
    have : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  have h := Finset.orderEmbOfFin_unique (s := s) rfl
    (f := fun j => f (s.orderEmbOfFin rfl j)) (fun j => hs _ (Finset.orderEmbOfFin_mem _ _ _))
    (hf.comp (s.orderEmbOfFin rfl).strictMono)
  rw [← hi]
  exact congrFun h i

/-- **With the same end points, isotopy with free ends is isotopy with fixed ends.** If two
framed tangles in boxes of the same size have the same set of end points and are isotopic with
free ends, they are fixed-end isotopic. -/
theorem FreeEndIsotopic.fixedEndIsotopic_of_endPoints_eq {S S' : FramedTangleB a c}
    (h : S.FreeEndIsotopic S') (hw : S.width = S'.width) (hh : S.height = S'.height)
    (he : Set.range S.toTangleB.endPoint = Set.range S'.toTangleB.endPoint) :
    S.FixedEndIsotopic S' := by
  obtain ⟨χ, hχ, -, -, hfix⟩ := h.exists_xShear_fixedEndIsotopic hw hh
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hmem : ∀ e : Fin a × Bool,
      TangleB.xShearMap χ (S.toTangleB.endPoint e) ∈ Set.range S.toTangleB.endPoint := by
    intro e
    rw [he]
    exact ⟨(σ e.1, e.2), hσ e⟩
  have hid : ∀ e : Fin a × Bool,
      χ ((S.toTangleB.endPoint e).1, (S.toTangleB.endPoint e).2.2) =
        (S.toTangleB.endPoint e).1 := by
    intro e
    refine apply_eq_self_of_strictMono_of_mapsTo
      (f := fun x => χ (x, (S.toTangleB.endPoint e).2.2)) (hχ.isIncrDiffeo _).strictMono
      (((Finset.univ.image S.toTangleB.endPoint).filter
        fun p => p.2.2 = (S.toTangleB.endPoint e).2.2).image fun p => p.1)
      (fun x hx => ?_) _ ?_
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨p, ⟨⟨e', rfl⟩, hz⟩, rfl⟩ := hx
      obtain ⟨e'', he''⟩ := hmem e'
      refine ⟨_, ⟨⟨e'', rfl⟩, ?_⟩, ?_⟩
      · rw [he'']
        exact hz
      · rw [he'', ← hz]
        rfl
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, ⟨⟨e, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨F, hF, h0, h1, harc⟩ := S.exists_isSmoothFamily_xShear hχ
  have hfe : TangleB.HasFixedEnds fun s => (F s).toTangleB := by
    have hend : ∀ s i (b : Bool), (F s).arc i (if b then 1 else 0) =
        S.toTangleB.endPoint (i, b) := by
      intro s i b
      have h2 : χ ((S.arc i (if b then 1 else 0)).1, (S.arc i (if b then 1 else 0)).2.2) =
          (S.arc i (if b then 1 else 0)).1 := hid (i, b)
      rw [harc, h2, sub_self, mul_zero, add_zero]
      rfl
    exact TangleB.HasFixedEnds.of_forall
      (fun s i => (hend s i false).trans (hend 0 i false).symm)
      (fun s i => (hend s i true).trans (hend 0 i true).symm)
  exact FixedEndIsotopic.trans ⟨F, hF, hfe, h0, h1⟩ hfix

end FramedTangleB
