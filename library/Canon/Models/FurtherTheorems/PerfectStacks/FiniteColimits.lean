import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.PointwisePerfect
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherTheorems.PerfectStacks.DualisableFamilies
import Canon.Models.FurtherTheory.SimplicialModules.PerfectModules
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Finite colimits of perfect complexes

A finite colimit of dualisable sheaves on a prestack is dualisable, because it is computed at each
simplicial point and finite colimits of perfect modules are perfect.

## Main results

* `FurtherTheorems.PerfectStacks.mapsToColimit_of_isFullInclusion`: a full inclusion preserves the
  colimits whose vertex it reaches.
* `FurtherTheorems.PerfectStacks.isDualisable_of_isColimitCocone`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

/-- If a diagram in a full part has a colimit in the whole whose vertex lies in the part, then the
inclusion carries the colimit cocones on the diagram to colimit cocones. -/
theorem mapsToColimit_of_isFullInclusion {X Y K : SSet.{u}} [Quasicategory Y] {i : X ⟶ Y}
    (hi : IsFullInclusion i) {p : K ⟶ X} {d : (coconeSpace (p ≫ i)) _⦋0⦌}
    (hd : SSet.IsColimitCocone d) (hx : ∃ x, i.app _ x = coconeApex d)
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) : MapsToColimit i c := by
  let F := InfinityCat.fullSubcomplex Y (Set.range (i.app (op ⦋0⦌)))
  let j : X ⟶ (F : SSet.{u}) := Subcomplex.lift i (range_le_fullSubcomplex _ fun t => ⟨t, rfl⟩)
  have hj : j ≫ F.ι = i := Subcomplex.lift_ι _ _
  have hjf : IsFullInclusion j := ⟨⟨fun a b h => by
    have := hi.mono
    rw [← cancel_mono i, ← hj, reassoc_of% h]⟩, fun f hf => by
    obtain ⟨g, hg⟩ := hi.exists_lift (f ≫ F.ι) fun t =>
      (hf t).imp fun s hs => congrArg Subtype.val hs
    exact ⟨g, (cancel_mono F.ι).1 (by rw [Category.assoc, hj, hg])⟩⟩
  have : IsIso j := hjf.isIso_of_surjective fun y =>
    ((vertex_mem_fullSubcomplex_iff _).1 y.2).imp fun x hx => Subtype.ext hx
  obtain ⟨d', hd', hx'⟩ : ∃ d' : (coconeSpace ((p ≫ j) ≫ F.ι)) _⦋0⦌, SSet.IsColimitCocone d' ∧
      coconeApex d' ∈ Set.range (i.app (op ⦋0⦌)) := by
    rw [Category.assoc, hj]
    exact ⟨d, hd, hx⟩
  have h := MapsToColimit.comp (mapsToColimit_of_isIso j hc) (G := F.ι)
    fun c' hc' => mapsToColimit_fullSubcomplex_ι hd' hx' hc'
  rwa [hj] at h

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- A finite colimit of dualisable modules over a simplicial algebra is dualisable. -/
theorem isDualisable_module_of_isColimitCocone
    (v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) {K : SSet.{u + 1}}
    [K.Finite] {d : K ⊗ Δ[1] ⟶
      (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1})} {x}
    (hx : InfinityCat.IsColimitCocone d x)
    (h : ∀ i, IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v)
      ((ι₀ ≫ d).app _ i)) :
    IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v) x := by
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective v
  exact (FurtherTheory.SimplicialModules.isDualisable_algebraModules_iff_forall_mem B).2
    fun Q hu hs hc hr => hc hx fun i =>
      (FurtherTheory.SimplicialModules.isDualisable_algebraModules_iff_forall_mem B).1 (h i)
        Q hu hs hc hr

/-- **A finite colimit of dualisable sheaves is dualisable.** -/
theorem isDualisable_of_isColimitCocone {K : SSet.{u + 1}} [K.Finite]
    {d : K ⊗ Δ[1] ⟶ (QC Y : SSet.{u + 1})} {x : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (hx : InfinityCat.IsColimitCocone d x)
    (h : ∀ i, IsDualisable (qcProj Y) ((ι₀ ≫ d).app _ i)) : IsDualisable (qcProj Y) x :=
  (DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue Y x).2 fun y =>
    isDualisable_module_of_isColimitCocone _
      ((FurtherTheory.SimplicialModules.isColimitCocone_qc_iff
        Y (fun _ => inferInstance) d x hx.1).1 hx y) fun i =>
        (DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue Y _).1 (h i) y

end FurtherTheorems.PerfectStacks
