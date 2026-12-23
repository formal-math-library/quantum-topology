/-
Isotopy classes of multicurves of a marked surface, as flat links and as diagrams.
-/
import Canon.Lemmas.Links5.Proofs.Multicurves.LiftedCurves
import Canon.Lemmas.Links5.Proofs.Multicurves.MotionOfIsotopy

/-!
# Two descriptions of the multicurves of a marked surface

The basis of the skein algebra of a marked surface is proved with multicurves given as links that
lie flat, up to motions through such links.  A multicurve is also a diagram without crossings and
without contractible loops, and two of them are isotopic when an isotopy of the surface that fixes
the marked points carries the one to the other.  On a surface with its marked points on the boundary
the two descriptions agree: every multicurve consists of the curves of a flat link, every flat link
lies over exactly one multicurve, and the two notions of isotopy are the same.

## Main results

* `Links5.isIsotopic_iff_isotopicB`: flat links are isotopic exactly when their multicurves are.
* `Links5.existsUnique_equiv_multicurveClass`: the bijection of the isotopy classes.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff
open Canon Canon.Skein Canon.MarkedSurface

noncomputable section

namespace Links5

/-- Two multicurves are isotopic when an isotopy of the surface that fixes the marked points carries
the points of the one onto those of the other. -/
theorem isotopicB_iff_carrier {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
    (D D' : _root_.Skein.Multicurve B) :
    D.toSurfaceDiagram.IsotopicB D'.toSurfaceDiagram ↔
      ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
        (∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧ (∀ t, ∀ b ∈ B, Φ (t, b) = (t, b)) ∧
        (fun x => (Φ (1, x)).2) '' D.carrier = D'.carrier := by
  refine ⟨fun ⟨Φ, h1, h0, hB, h, _⟩ => ⟨Φ, h1, h0, hB, h⟩, fun ⟨Φ, h1, h0, hB, h⟩ =>
    ⟨Φ, h1, h0, hB, h, fun x N hN => ?_⟩⟩
  have hmark : ∀ (D : _root_.Skein.Multicurve B) y,
      D.mark y = ((fun _ => False : F → Prop) : Filter.Germ (nhds y) Prop) := fun D y =>
    D.mark_eq_false_of_notMem (D.isMulticurve.1 ▸ notMem_empty y)
  rw [hmark, _root_.Skein.SurfaceDiagram.germ_eq_iff] at hN
  rw [hmark, _root_.Skein.SurfaceDiagram.germ_eq_iff]
  exact (continuous_snd.comp
    (Φ.continuous.comp (Continuous.prodMk_right 1))).continuousAt.eventually hN

variable {S : MarkedSurface}

/-- **Isotopy of multicurves.**  Two flat links of a marked surface move into each other through
flat links exactly when their multicurves are isotopic. -/
theorem isIsotopic_iff_isotopicB {C C' : S.FlatMulticurve}
    {D D' : _root_.Skein.Multicurve (S.marked : Set S.carrier)}
    (hD : D.carrier = curves C.link.toTangle) (hD' : D'.carrier = curves C'.link.toTangle) :
    C.IsIsotopic C' ↔ D.toSurfaceDiagram.IsotopicB D'.toSurfaceDiagram := by
  rw [isotopicB_iff_carrier, hD, hD']
  exact ⟨exists_isotopy_of_isIsotopic, fun ⟨Φ, h1, h0, hb, h⟩ => isIsotopic_of_isotopy Φ h1 h0 hb h⟩

/-- **The isotopy classes of multicurves.**  On a marked surface with its marked points on the
boundary there is exactly one bijection from the isotopy classes of flat links to the isotopy
classes of multicurves such that the class of a flat link belongs to the class of the multicurve
with the same curves. -/
theorem existsUnique_equiv_multicurveClass (hS : S.BoundaryMarked) :
    ∃! e : Quot (FlatMulticurve.IsIsotopic (S := S)) ≃
        _root_.Skein.MulticurveClass (S.marked : Set S.carrier),
      ∀ (C : S.FlatMulticurve) (D : _root_.Skein.Multicurve (S.marked : Set S.carrier)),
        D.carrier = curves C.link.toTangle → D.toSurfaceDiagram ∈ e (Quot.mk _ C) := by
  choose D hD hD' using fun C : S.FlatMulticurve => existsUnique_multicurve hS C
  let f : Quot (FlatMulticurve.IsIsotopic (S := S)) →
      _root_.Skein.MulticurveClass (S.marked : Set S.carrier) :=
    Quot.lift (fun C => .of (D C).toSurfaceDiagram (D C).isMulticurve) fun C C' h =>
      (_root_.Skein.MulticurveClass.of_eq_of_iff _ _).2
        ((isIsotopic_iff_isotopicB (hD C) (hD C')).1 h)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨C⟩ ⟨C'⟩ h
      exact Quot.sound ((isIsotopic_iff_isotopicB (hD C) (hD C')).2
        ((_root_.Skein.MulticurveClass.of_eq_of_iff _ _).1 h))
    · intro c
      obtain ⟨E, hE, rfl⟩ := c.exists_of_eq
      obtain ⟨C, hC⟩ := exists_flatMulticurve hS ⟨E, hE⟩
      refine ⟨Quot.mk _ C, ?_⟩
      show _root_.Skein.MulticurveClass.of (D C).toSurfaceDiagram (D C).isMulticurve = _
      rw [← hD' C ⟨E, hE⟩ hC.symm]
  refine ⟨Equiv.ofBijective f hf, fun C E hE => ?_, fun e he => Equiv.ext ?_⟩
  · rw [hD' C E hE]
    exact ⟨(D C).isMulticurve, _root_.Skein.SurfaceDiagram.IsotopicB.refl _⟩
  · rintro ⟨C⟩
    exact (_root_.Skein.MulticurveClass.exists_of_eq_of_mem (he C (D C) (hD C))).choose_spec.symm

end Links5
