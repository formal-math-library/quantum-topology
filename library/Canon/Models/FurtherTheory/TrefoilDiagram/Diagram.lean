/-
The pointed diagram of the trefoil.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Models.FurtherTheory.TrefoilDiagram.Regions
import Canon.Models.FloerAnalysis.SineBigonClass

/-!
# The two waves as a pointed diagram

The two waves on the torus of two angles with the first basepoint make a pointed diagram of genus
one.  Its generators are the three crossings.

## Main definitions

* `FurtherTheory.TrefoilDiagram.diagram`: the pointed diagram, the case of the first basepoint
  of `FurtherTheory.TrefoilDiagram.diagramAt`.
* `FurtherTheory.TrefoilDiagram.gen`: the three generators.

## Main results

* `FurtherTheory.TrefoilDiagram.gen_bijective`: they are all the generators.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

/-- The lower wave is a smoothly embedded circle. -/
theorem isSmoothEmbedding_lowerCurve (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerCurve i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h) (contMDiff_lowerCurve i)
    fun s => velocity_lowerCurve_ne_zero i s

/-- The upper wave is a smoothly embedded circle. -/
theorem isSmoothEmbedding_upperCurve (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperCurve i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.snd h) (contMDiff_upperCurve i)
    fun s => velocity_upperCurve_ne_zero i s

/-- The marked points are off both waves. -/
theorem mem_offCurves_of_mem_markedPoints {q : AngleTorus} (hq : q ∈ markedPoints) :
    q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve) := by
  rintro (h | h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact (markedPoints_notMem hq k).1 hk
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact (markedPoints_notMem hq k).2 hk

/-- The two waves with a basepoint off them. -/
abbrev diagramAt (p : AngleTorus)
    (hp : p ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := lowerCurve
  upper := upperCurve
  w := fun _ => p
  lower_isSmoothEmbedding := isSmoothEmbedding_lowerCurve
  upper_isSmoothEmbedding := isSmoothEmbedding_upperCurve
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun i j _ _ h => transverse i j h
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ => hp
  lower_component := fun _ hq => ⟨0, mem_component_lower
    (fun h => hp (Or.inl (mem_iUnion.2 ⟨0, h⟩))) (fun h => hq (mem_iUnion.2 ⟨0, h⟩)),
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun _ hq => ⟨0, mem_component_upper
    (fun h => hp (Or.inr (mem_iUnion.2 ⟨0, h⟩))) (fun h => hq (mem_iUnion.2 ⟨0, h⟩)),
    fun _ _ => Subsingleton.elim _ _⟩

/-- The two waves with the first basepoint. -/
abbrev diagram : PointedDiagram :=
  diagramAt wPoint (mem_offCurves_of_mem_markedPoints (Or.inl rfl))

/-- The first symmetric product of the torus as the torus itself. -/
abbrev single (q : AngleTorus) : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ => q

/-- The generators: the crossings of the two waves. -/
abbrev Gen : Type := ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve))

/-- The generator at a crossing. -/
def gen (i : Fin 3) : Gen :=
  ⟨single (crossing i), SineBigon.single_mem_torus_iff.2 (crossing_mem_lower i 0),
    SineBigon.single_mem_torus_iff.2 (crossing_mem_upper i 0)⟩

/-- The point of the generator at a crossing. -/
theorem coe_gen (i : Fin 3) : (gen i).1 = single (crossing i) := rfl

/-- **The three crossings are all the generators.** -/
theorem gen_bijective : Function.Bijective gen := by
  refine ⟨fun i j h => crossing_injective
    (SineBigon.single_injective (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨⟨p, hp, he⟩, hx⟩ := x.2
  have he' : x.1 = single (p 0) := he.symm.trans (congrArg SymmetricProductSpace.mk
    (funext fun k => by rw [Subsingleton.elim k 0]))
  rw [he'] at hx
  obtain ⟨i, hi⟩ := exists_eq_crossing (hp 0) (SineBigon.single_mem_torus_iff.1 hx)
  exact ⟨i, Subtype.ext (by rw [he', hi]; rfl)⟩

end FurtherTheory.TrefoilDiagram
