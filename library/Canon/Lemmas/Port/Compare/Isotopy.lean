/-
Isotopies of homeomorphisms and of subsets in the sense of the library and of `Port`.
-/
import Canon.Knot.Ambient
import Canon.Topology.Isotopy
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Isotopy in the sense of the library and of `Port`

`Port.AreIsotopic` asks for a level-preserving homeomorphism of cylinders, so for continuity of
the inverse stages, while `Homeomorph.IsotopicB` and `Knot.AmbientIsotopic` ask for a continuous
family of homeomorphisms.  On compact Hausdorff spaces the continuity of the inverse stages is
automatic.

## Main results

* `Port.AreIsotopic.isotopicB`, `Port.areIsotopic_iff_isotopicB_of_compactSpace`;
* `Port.AreAmbientIsotopic.ambientIsotopic`, `Port.areAmbientIsotopic_iff_of_compactSpace`.
-/

open Set Filter Topology
open scoped unitInterval

namespace Port

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- In a continuous family of homeomorphisms of compact Hausdorff spaces over a compact Hausdorff
parameter space the inverse homeomorphisms depend continuously on both variables. -/
theorem continuous_symm_family_of_compactSpace [CompactSpace P] [T2Space P] [CompactSpace X]
    [T2Space Y] (h : P → X ≃ₜ Y) (hh : Continuous fun p : P × X => h p.1 p.2) :
    Continuous fun p : P × Y => (h p.1).symm p.2 := by
  let e : P × X ≃ P × Y :=
    (Equiv.refl P).prodShear fun t => (h t).toEquiv
  have hc : Continuous e := continuous_fst.prodMk hh
  exact continuous_snd.comp (hc.continuous_symm_of_equiv_compact_to_t2)

/-- An isotopy through a homeomorphism of cylinders is an isotopy through homeomorphisms. -/
theorem AreIsotopic.isotopicB {f g : X ≃ₜ Y} (hfg : AreIsotopic f g) : f.IsotopicB g := by
  obtain ⟨F, hF, h0, h1⟩ := hfg
  refine ⟨⟨⟨⟨fun p => (F p).2, continuous_snd.comp F.continuous⟩, fun x => by simp [h0],
    fun x => by simp [h1]⟩, fun t => ?_⟩⟩
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p => by
    rw [← hF (F.symm p), F.apply_symm_apply]
  exact ((⟨⟨fun x => (F (t, x)).2, fun y => (F.symm (t, y)).2, fun x => by
    have e : F (t, x) = (t, (F (t, x)).2) := Prod.ext (hF _) rfl
    simp [← e], fun y => by
    have e : F.symm (t, y) = (t, (F.symm (t, y)).2) := Prod.ext (hF' _) rfl
    simp [← e]⟩, by fun_prop, by fun_prop⟩ : X ≃ₜ Y)).isHomeomorph

/-- A family of homeomorphisms whose inverse family is continuous gives an isotopy through a
homeomorphism of cylinders. -/
theorem areIsotopic_of_family {f g : X ≃ₜ Y} (h : I → X ≃ₜ Y)
    (hh : Continuous fun p : I × X => h p.1 p.2)
    (hh' : Continuous fun p : I × Y => (h p.1).symm p.2) (h0 : ∀ x, h 0 x = f x)
    (h1 : ∀ x, h 1 x = g x) : AreIsotopic f g :=
  ⟨⟨(Equiv.refl I).prodShear fun t => (h t).toEquiv, continuous_fst.prodMk hh,
      continuous_fst.prodMk hh'⟩,
    fun _ => rfl, fun x => Prod.ext rfl (h0 x), fun x => Prod.ext rfl (h1 x)⟩

/-- An isotopy is a family of homeomorphisms indexed by the interval. -/
theorem exists_family_of_isotopicB {f g : X ≃ₜ Y} (hfg : f.IsotopicB g) :
    ∃ h : I → X ≃ₜ Y, Continuous (fun p : I × X => h p.1 p.2) ∧ (∀ x, h 0 x = f x) ∧
      ∀ x, h 1 x = g x := by
  obtain ⟨F⟩ := hfg
  have hF : ∀ t : I, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
  exact ⟨fun t => (hF t).homeomorph _, F.continuous, fun x => F.apply_zero x,
    fun x => F.apply_one x⟩

/-- On compact Hausdorff spaces the two notions of isotopy of homeomorphisms agree. -/
theorem areIsotopic_iff_isotopicB_of_compactSpace [CompactSpace X] [T2Space Y]
    {f g : X ≃ₜ Y} : AreIsotopic f g ↔ f.IsotopicB g := by
  refine ⟨AreIsotopic.isotopicB, fun hfg => ?_⟩
  obtain ⟨h, hh, h0, h1⟩ := exists_family_of_isotopicB hfg
  exact areIsotopic_of_family h hh (continuous_symm_family_of_compactSpace h hh) h0 h1

/-- Subsets related by an isotopy through a homeomorphism of cylinders are ambient isotopic. -/
theorem AreAmbientIsotopic.ambientIsotopic {A B : Set X} (hAB : AreAmbientIsotopic A B) :
    Knot.AmbientIsotopic A B := by
  obtain ⟨φ, hφ, hAB⟩ := hAB
  obtain ⟨h, hh, h0, h1⟩ := exists_family_of_isotopicB hφ.isotopicB
  refine ⟨h, hh, Homeomorph.ext h0, ?_⟩
  rw [← hAB]
  exact congrArg (· '' A) (funext h1)

/-- On compact Hausdorff spaces the two notions of ambient isotopy of subsets agree. -/
theorem areAmbientIsotopic_iff_of_compactSpace [CompactSpace X] [T2Space X] {A B : Set X} :
    AreAmbientIsotopic A B ↔ Knot.AmbientIsotopic A B := by
  refine ⟨AreAmbientIsotopic.ambientIsotopic, fun ⟨h, hh, h0, h1⟩ => ⟨h 1, ?_, h1⟩⟩
  exact areIsotopic_of_family h hh (continuous_symm_family_of_compactSpace h hh)
    (fun x => by rw [h0]) fun _ => rfl

end Port
