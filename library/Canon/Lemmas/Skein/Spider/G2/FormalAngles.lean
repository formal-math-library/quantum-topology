/-
The formal angles of G2 webs.
-/
import Canon.Lemmas.Skein.Spider.Bend
import Canon.Lemmas.Skein.Spider.Drawing.ColourMarks
import Canon.Lemmas.Skein.Spider.Drawing.Corners
import Canon.Lemmas.Skein.Spider.G2.BoundaryAngles

/-!
# The formal angles of G2 webs

At a vertex of a G2 web the formal angle between two single legs is `120°` when the third leg is
single and `60°` when it is double, and the formal angles beside a double leg are `150°`. A web of
single and double strands is non-elliptic exactly when each double edge of its drawing has an end on
the real line and the exterior angles of each internal face add up to at least `360°` (Kuperberg,
*Spiders for rank 2 Lie algebras*, Section 4).

## Main results

* `Skein.G2.isNonElliptic_iff_exteriorAngle`: non-elliptic webs and their drawings.
* `Skein.G2.isNonElliptic_iff_exteriorAngle_arcs`: webs with lower ends, which are bent up.
-/

namespace Skein.G2

open PlanarWebSignature WebDrawing Strand

/-- **Non-elliptic G2 webs and their drawings.** A web of single and double strands is non-elliptic
exactly when it has no internal double edge, which means that each component of the double strands
of its drawing reaches the real line, and the exterior angles of each internal face add up to at
least `360°`. The internal faces are the components of the half plane without the drawing that do
not touch the real line, and an exterior angle is `180°` less the formal angle. -/
theorem isNonElliptic_iff_exteriorAngle {s : List signature.Colour} (d : signature.Web [] s) :
    IsNonElliptic (Quot.mk _ d) ↔
      (∀ z ∈ strandsOf double d.1,
        ¬ Disjoint (connectedComponentIn (strandsOf double d.1) z) {z | z.im = 0}) ∧
      ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
        Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
          360 ≤ totalAngle (fun v r => 180 - cornerAngle v r) d.1
            (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) := by
  have key (p : ℂ) : totalAngle (fun v r => 180 - cornerAngle v r) d.1
      (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) =
        ∑ j : Fin (slicesOf d.1).length, (slicesOf d.1)[j].2.corners
          (fun v r => 180 - cornerAngle v r) (slicesOf d.1)[j].1 ((numbers d).colour
            (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) (j + 1)) := by
    rw [drawing_eq]
    exact totalAngle_face _ d p
  simp only [key]
  rw [← forall_shaded_iff_sum (τ := Piece.corners fun v r => 180 - cornerAngle v r)]
  constructor
  · intro h
    have h' : NonElliptic (slicesOf d.1) s := ⟨d, rfl, h⟩
    obtain ⟨b, hi, hb⟩ := h'.exists_sliceIso
    obtain ⟨d', rfl, hi'⟩ := exists_isotopic_of_sliceIso hi
    exact ⟨hi'.strandsOf_of_notMem_dom rfl fun x hx => hb _ (List.mem_map_of_mem hx),
      fun n p hs hp => h'.le_of_shaded_cornerAngle hs hp⟩
  · rintro ⟨h₁, h₂⟩ d' hd
    have hi : Isotopic d d' := .symm _ _ (Quot.eqvGen_exact hd)
    have h₁' := hi.forall_strandsOf rfl h₁
    have hv : ∀ v, (signature.legs v).count double ≤ 1 := by decide
    refine ⟨?_, ?_, fun w hw hc => ?_⟩
    · exact not_contains_of_marks hv rfl h₁' [[], [0], [0], [0], [2, 3]] rfl (by decide) (by decide)
        fun k => by fin_cases k <;> decide
    · exact not_contains_of_marks hv rfl h₁' [[], [0, 1]] rfl (by decide) (by decide)
        fun k => by fin_cases k <;> decide
    · have hs := (shaded_faceLayers w).of_contains hc
      rw [← (FurtherTheory.G2Spider.sliceIso_of_isotopic hi).shaded_iff] at hs
      exact absurd (h₂ _ _ hs trivial) (by omega)

/-- **Webs with lower ends.** A web is non-elliptic exactly when the web with all lower ends bent up
has no internal double edge and the exterior angles of each internal face of its drawing add up to
at least `360°`. -/
theorem isNonElliptic_iff_exteriorAngle_arcs {s t : List signature.Colour}
    (d : signature.Web s t) :
    ∃ b : signature.Web [] ((s.map signature.dual).reverse ++ t),
      b.1 = arcs s ++ whiskLayers (s.map signature.dual).reverse [] d.1 ∧
      (IsNonElliptic (Quot.mk _ d) ↔
        (∀ z ∈ strandsOf double b.1,
          ¬ Disjoint (connectedComponentIn (strandsOf double b.1) z) {z | z.im = 0}) ∧
        ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing b.1,
          Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing b.1) p) {z | z.im = 0} →
            360 ≤ totalAngle (fun v r => 180 - cornerAngle v r) b.1
              (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing b.1) p)) := by
  obtain ⟨_, he⟩ := exists_equiv_bend_all (S := signature) s (t := t) rfl
  obtain ⟨h, -⟩ := he d
  exact ⟨⟨_, h⟩, rfl, (arcs_iff (P := fun _ _ => IsNonElliptic (S := signature))
    IsNonElliptic.of_contains rfl d h).symm.trans (isNonElliptic_iff_exteriorAngle ⟨_, h⟩)⟩

end Skein.G2
