import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Framed links given by curves and by annuli

The isotopy relation and the empty link of `Canon.FramedLink`, curves with a vector field along
them, agree with the published ones for framed links given by annuli.

## Main results

* `Published3.Links.isIsotopic_iff_isotopicB`: two links are isotopic exactly when their
  thickenings are.
* `Published3.Links.isThickening_empty_iff`: the empty links correspond to each other.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Isotopy of framed links.**  In an oriented three-manifold without boundary, thickening is a
bijection between the isotopy classes of links given by curves with vector fields
(`Canon.FramedLink.IsIsotopic`) and those of links given by annuli (`Skein.FramedLink.IsotopicB`):
every link of the first kind has a thickening, every link of the second kind is one, and two links
of the first kind are isotopic exactly when their thickenings are. -/
theorem isIsotopic_iff_isotopicB [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    (∀ L : Canon.FramedLink I M, ∃ K : Skein.FramedLink I M, IsThickening L K) ∧
    (∀ K : Skein.FramedLink I M, ∃ L : Canon.FramedLink I M, IsThickening L K) ∧
    ∀ (L L' : Canon.FramedLink I M) (K K' : Skein.FramedLink I M),
      IsThickening L K → IsThickening L' K' → (L.IsIsotopic L' ↔ K.IsotopicB K') := by
  refine ⟨exists_isThickening, exists_isThickening_coe, fun L L' K K' h h' => ⟨fun hL => ?_,
    fun hK => isIsotopic_of_linkClass_eq o.toOther hE ?_⟩⟩
  · exact Quotient.exact (s := Skein.FramedLink.isotopySetoid I M)
      (h.linkClass_eq.symm.trans ((linkClass_eq_of_isIsotopic hL).trans h'.linkClass_eq))
  · exact h.linkClass_eq.trans ((Quotient.sound (s := Skein.FramedLink.isotopySetoid I M) hK).trans
      h'.linkClass_eq.symm)

/-- A framed link has the empty set as a thickening exactly when it is the empty link. -/
theorem isThickening_empty_set_iff (L : Canon.FramedLink I M) :
    IsThickening L (∅ : Set M) ↔ L = Canon.FramedLink.emptyLink I M := by
  constructor
  · rintro ⟨b, -, hb, -⟩
    refine Canon.FramedLink.eq_emptyLink (Nat.eq_zero_of_not_pos fun h => ?_)
    exact notMem_empty _ (hb ▸ ⟨⟨0, h⟩, 0, 0, by simp, rfl⟩ : b ⟨0, h⟩ (0, 0) ∈ (∅ : Set M))
  · rintro rfl
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, Eq.symm ?_, fun i => i.elim0⟩
    exact eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0

/-- **The empty framed link.**  The annuli of the published empty link `FramedLink.empty` are a
thickening of `Canon.FramedLink.emptyLink` and of no other link given by curves with vector fields,
and the framed links whose annuli are a thickening of `Canon.FramedLink.emptyLink` are those
isotopic to the published empty link. -/
theorem isThickening_empty_iff :
    (∀ L : Canon.FramedLink I M,
      IsThickening L (FramedLink.empty M).ribbon ↔ L = Canon.FramedLink.emptyLink I M) ∧
    ∀ T : FramedLink M,
      IsThickening (Canon.FramedLink.emptyLink I M) T.ribbon ↔ T.Isotopic (FramedLink.empty M) := by
  have h0 : (FramedLink.empty M).ribbon = ∅ := eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim
  refine ⟨fun L => h0 ▸ isThickening_empty_set_iff L, fun T => ⟨?_, ?_⟩⟩
  · rintro ⟨b, -, hb, -⟩
    have hT : T.ribbon = ∅ := hb.trans (eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0)
    exact ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl M, rfl⟩, by
      rw [hT, h0, image_empty]⟩
  · rintro ⟨φ, -, hφ⟩
    rw [h0, image_eq_empty] at hφ
    rw [hφ, isThickening_empty_set_iff]

end Published3.Links
