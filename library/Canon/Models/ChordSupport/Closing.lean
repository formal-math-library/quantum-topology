/-
Closing the only line of a support into a circle is an isomorphism of the spaces of chord
diagrams.
-/
import Canon.Models.ChordSupport.Circles

/-!
# Closing a line into a circle

Closing a line component into a circle gives a linear map between the spaces of chord diagrams,
which is an isomorphism when the support has only one line. The reason is a sum of four-term
relations: in a Gauss code with one foot of a chord `b` missing, the sum over all components of
the difference between the classes with the foot put at the start and at the end of the component
is zero (`ChordDiagram.SupportSpace.sum_insertAt_sub`). On a circle each difference vanishes, so
on a support with one line the difference at the line vanishes as well: the first letter of the
word of the line may be moved to its end.

* `ChordDiagram.supportRelations_singleton`: with one line the relations are those without lines.
* `ChordDiagram.SupportSpace.lineEquiv`: the closing isomorphism for a support with one line.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- In a Gauss code with one foot of the chord `b` missing, put the missing foot at the start of
a component, or at its end. The sum over all components of the differences of the two classes is
zero in the space of chord diagrams on any support: move the foot along each component one step
at a time; the steps across the two feet of any other chord cancel by a four-term relation, and
the step across the other foot of `b` changes nothing. -/
theorem SupportSpace.sum_insertAt_sub (L : Finset (Fin k)) {w : Fin k → List ℕ} {b : ℕ}
    (h : IsCodeMissing w b) :
    ∑ c, (SupportSpace.of R L (insertAt w c 0 b)
      - SupportSpace.of R L (insertAt w c (w c).length b)) = 0 := by
  set F : Fin k → ℕ → SupportSpace R k L := fun c j => SupportSpace.of R L (insertAt w c j b)
    with hF
  have tel : ∀ c, F c 0 - F c (w c).length
      = ∑ j : Fin (w c).length, (F c j - F c (j + 1)) := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (fun j => F c j - F c (j + 1)) (w c).length,
      Finset.sum_range_sub']
  show ∑ c, (F c 0 - F c (w c).length) = 0
  rw [Finset.sum_congr rfl fun c _ => tel c,
    ← Finset.sum_sigma Finset.univ (fun c => (Finset.univ : Finset (Fin (w c).length)))
      (fun p => F p.1 p.2 - F p.1 (p.2 + 1)),
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : (Σ c : Fin k, Fin (w c).length) => (w p.1)[p.2]) (t := (flat w).toFinset)
      (fun p _ => List.mem_toFinset.mpr (mem_flat.mpr ⟨p.1, List.getElem_mem p.2.2⟩))]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha' : a ∈ flat w := List.mem_toFinset.mp ha
  have hcard : ((Finset.univ.sigma fun c => (Finset.univ : Finset (Fin (w c).length))).filter
      fun p : (Σ c : Fin k, Fin (w c).length) => (w p.1)[p.2] = a).card = (flat w).count a := by
    have hsig : ((Finset.univ.sigma fun c => (Finset.univ : Finset (Fin (w c).length))).filter
        fun p : (Σ c : Fin k, Fin (w c).length) => (w p.1)[p.2] = a)
        = Finset.univ.sigma fun c =>
          Finset.univ.filter fun j : Fin (w c).length => (w c)[j] = a := by
      ext ⟨c, j⟩
      simp
    rw [hsig, Finset.card_sigma, count_flat]
    exact Finset.sum_congr rfl fun c _ => card_filter_getElem_eq_count (w c) a
  by_cases hab : a = b
  · subst hab
    rw [h.1] at hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    rw [hx, Finset.sum_singleton]
    have hxa : (w x.1)[x.2] = a := by
      have hmem : x ∈ ((Finset.univ.sigma fun c => (Finset.univ : Finset (Fin (w c).length))).filter
          fun p : (Σ c : Fin k, Fin (w c).length) => (w p.1)[p.2] = a) := by
        rw [hx]
        exact Finset.mem_singleton_self x
      exact (Finset.mem_filter.mp hmem).2
    have h1 : (w x.1)[(x.2 : ℕ)]? = some a := by
      rw [List.getElem?_eq_getElem x.2.2]
      exact congrArg some hxa
    show SupportSpace.of R L (insertAt w x.1 x.2 a)
      - SupportSpace.of R L (insertAt w x.1 (x.2 + 1) a) = 0
    rw [insertAt_succ_of_getElem? w x.1 h1, sub_self]
  · rw [h.2 a ha' hab] at hcard
    obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.mp hcard
    rw [hfib, Finset.sum_pair hxy]
    have hmem : ∀ z ∈ ({x, y} : Finset (Σ c : Fin k, Fin (w c).length)), (w z.1)[z.2] = a := by
      intro z hz
      rw [← hfib] at hz
      exact (Finset.mem_filter.mp hz).2
    have hxa : (w x.1)[x.2] = a := hmem x (by simp)
    have hya : (w y.1)[y.2] = a := hmem y (by simp)
    have h1 : (w x.1)[(x.2 : ℕ)]? = some a := by
      rw [List.getElem?_eq_getElem x.2.2]
      exact congrArg some hxa
    have h2 : (w y.1)[(y.2 : ℕ)]? = some a := by
      rw [List.getElem?_eq_getElem y.2.2]
      exact congrArg some hya
    have hne : (x.1, (x.2 : ℕ)) ≠ (y.1, (y.2 : ℕ)) := by
      obtain ⟨c, i⟩ := x
      obtain ⟨c', i'⟩ := y
      intro hcon
      have hc : c = c' := (Prod.mk.inj hcon).1
      subst hc
      have hi : (i : ℕ) = i' := (Prod.mk.inj hcon).2
      exact hxy (by rw [Fin.ext hi])
    have rel := SupportSpace.fourTerm_relation R L h h1 h2 hne
    show SupportSpace.of R L (insertAt w x.1 x.2 b)
      - SupportSpace.of R L (insertAt w x.1 (x.2 + 1) b)
      + (SupportSpace.of R L (insertAt w y.1 y.2 b)
      - SupportSpace.of R L (insertAt w y.1 (y.2 + 1) b)) = 0
    rw [← rel]
    abel

/-- Putting a letter at the end of a word gives the rotation by one step of the word with the
letter at the start. -/
theorem insertIdx_length_eq_rotate (t : List ℕ) (b : ℕ) :
    t.insertIdx t.length b = (t.insertIdx 0 b).rotate 1 := by
  rw [List.insertIdx_zero, List.rotate_cons_succ, List.rotate_zero, List.insertIdx_length_self]

/-- On a circle, putting the missing foot at the end of the word gives the same class as putting
it at the start. -/
theorem SupportSpace.of_insertAt_length (L : Finset (Fin k)) (w : Fin k → List ℕ) {c : Fin k}
    (hc : c ∉ L) (b : ℕ) :
    SupportSpace.of R L (insertAt w c (w c).length b) = SupportSpace.of R L (insertAt w c 0 b) := by
  have h := SupportSpace.of_update_rotate R L (insertAt w c 0 b) hc 1
  have hfun : Function.update (insertAt w c 0 b) c ((insertAt w c 0 b c).rotate 1)
      = insertAt w c (w c).length b := by
    unfold insertAt
    rw [Function.update_self, Function.update_idem, insertIdx_length_eq_rotate]
  rw [← hfun, h]

/-- On a support with exactly one line, the first letter of the word of the line may be moved to
its end without changing the class of a Gauss code. -/
theorem SupportSpace.of_update_rotate_one_line (c₀ : Fin k) {w : Fin k → List ℕ}
    (hw : IsCode w) :
    SupportSpace.of R {c₀} (Function.update w c₀ ((w c₀).rotate 1)) = SupportSpace.of R {c₀} w := by
  rcases hwc : w c₀ with _ | ⟨b, t⟩
  · rw [List.rotate_nil, ← hwc, Function.update_eq_self]
  · set v : Fin k → List ℕ := Function.update w c₀ t with hv
    have hvc : v c₀ = t := Function.update_self ..
    have hw0 : insertAt v c₀ 0 b = w := by
      unfold insertAt
      rw [hvc, List.insertIdx_zero, hv, Function.update_idem, ← hwc, Function.update_eq_self]
    have hmiss : IsCodeMissing v b :=
      IsCodeMissing.of_isCode_insertAt (c := c₀) (p := 0) (Nat.zero_le _) (by rw [hw0]; exact hw)
    have hsum := SupportSpace.sum_insertAt_sub R {c₀} hmiss
    rw [Finset.sum_eq_single c₀ (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ c₀) h)]
      at hsum
    · have hend : insertAt v c₀ (v c₀).length b = Function.update w c₀ ((b :: t).rotate 1) := by
        unfold insertAt
        rw [hvc, List.insertIdx_length_self, hv, Function.update_idem, List.rotate_cons_succ,
          List.rotate_zero]
      rw [hw0, hend, sub_eq_zero] at hsum
      exact hsum.symm
    · rw [SupportSpace.of_insertAt_length R {c₀} v (fun h => hc (Finset.mem_singleton.mp h)) b,
        sub_self]

/-- On a support with exactly one line, rotating the word of the line does not change the class
of a family of words. -/
theorem SupportSpace.of_update_rotate_line (c₀ : Fin k) (w : Fin k → List ℕ) (n : ℕ) :
    SupportSpace.of R {c₀} (Function.update w c₀ ((w c₀).rotate n)) = SupportSpace.of R {c₀} w := by
  by_cases hw : IsCode w
  · induction n with
    | zero => rw [List.rotate_zero, Function.update_eq_self]
    | succ n ih =>
      have hrot : ∀ c, w c ~r Function.update w c₀ ((w c₀).rotate n) c := by
        intro c
        by_cases hc : c = c₀
        · subst hc
          rw [Function.update_self]
          exact ⟨n, rfl⟩
        · rw [Function.update_of_ne hc]
      have hcode : IsCode (Function.update w c₀ ((w c₀).rotate n)) := hw.of_isRotated hrot
      have step := SupportSpace.of_update_rotate_one_line R c₀ hcode
      rw [Function.update_self, Function.update_idem, List.rotate_rotate] at step
      rw [step, ih]
  · have hrot : ∀ c, Function.update w c₀ ((w c₀).rotate n) c ~r w c := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        rw [Function.update_self]
        exact (List.IsRotated.symm ⟨n, rfl⟩)
      · rw [Function.update_of_ne hc]
    have hw' : ¬ IsCode (Function.update w c₀ ((w c₀).rotate n)) :=
      fun H => hw (H.of_isRotated hrot)
    rw [SupportSpace.of_eq_zero R {c₀} hw, SupportSpace.of_eq_zero R {c₀} hw']

/-- On a support with exactly one line the relations are those of the support without lines:
the word of the line may be rotated as well. -/
theorem supportRelations_singleton (c₀ : Fin k) :
    supportRelations R k {c₀} = supportRelations R k ∅ := by
  refine le_antisymm (supportRelations_mono R (Finset.empty_subset _)) ?_
  refine Submodule.span_le.mpr ?_
  rintro x (((hx | hx) | ⟨w, c, n, -, rfl⟩) | hx)
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl hx)))
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr hx)))
  · rw [SetLike.mem_coe, ← SupportSpace.mkQ_eq_zero_iff, map_sub, sub_eq_zero,
      ← SupportSpace.of_eq_mkQ, ← SupportSpace.of_eq_mkQ]
    by_cases hc : c = c₀
    · subst hc
      exact SupportSpace.of_update_rotate_line R c w n
    · exact SupportSpace.of_update_rotate R {c₀} w (fun h => hc (Finset.mem_singleton.mp h)) n
  · exact Submodule.subset_span (Or.inr hx)

/-- The closing isomorphism: for a support of `k` components with exactly one line, closing the
line into a circle is a linear equivalence from the space of chord diagrams on the support to
the space of chord diagrams on `k` circles. -/
def SupportSpace.lineEquiv (c₀ : Fin k) : SupportSpace R k {c₀} ≃ₗ[R] Space R k :=
  (Submodule.quotEquivOfEq _ _ (supportRelations_singleton R c₀)).trans
    (SupportSpace.circlesEquiv R k)

/-- The closing isomorphism is the closing map: it sends the class of a family of words to its
class on circles. -/
theorem SupportSpace.lineEquiv_of (c₀ : Fin k) (w : Fin k → List ℕ) :
    SupportSpace.lineEquiv R c₀ (SupportSpace.of R {c₀} w) = Space.ofWords R w :=
  SupportSpace.toCircles_of R ∅ w

/-- The closing isomorphism sends the class of a Gauss code to the class of its diagram on
circles. -/
theorem SupportSpace.lineEquiv_of_isCode (c₀ : Fin k) {w : Fin k → List ℕ} (hw : IsCode w) :
    SupportSpace.lineEquiv R c₀ (SupportSpace.of R {c₀} w) = Space.of R (OnCircles.mk w hw) :=
  SupportSpace.toCircles_of_isCode R ∅ hw

/-- The closing isomorphism is the map that closes all lines. -/
theorem SupportSpace.lineEquiv_eq_toCircles (c₀ : Fin k) :
    (SupportSpace.lineEquiv R c₀ : SupportSpace R k {c₀} →ₗ[R] Space R k)
      = SupportSpace.toCircles R {c₀} :=
  SupportSpace.hom_ext R fun w => by
    rw [LinearEquiv.coe_coe, SupportSpace.lineEquiv_of, SupportSpace.toCircles_of]

end ChordDiagram

end
