/-
Seifert fibrations related by an ambient isotopy.
-/
import Canon.Manifold3.SeifertFibred
import Canon.Topology.IsotopyClasses

/-!
# Isotopic Seifert fibrations

Two Seifert fibrations of `M` are isotopic when a homeomorphism isotopic to the identity carries
the fibres of the first onto those of the second. This is an equivalence relation, and it is
stable under moving either fibration by a homeomorphism isotopic to the identity.

## Main definitions

* `Manifold3.SeifertFibration.IsotopicTo`

## Main results

* `Manifold3.SeifertFibration.IsotopicTo.trans`
* `Manifold3.SeifertFibration.isotopicTo_of_isotopicThrough`
-/

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M]

/-- A homeomorphism isotopic to the identity carries the fibres of `S` onto those of `S'`. -/
def IsotopicTo (S S' : SeifertFibration M) : Prop :=
  ∃ h : (⊤ : Subgroup (M ≃ₜ M)), h ∈ Homeomorph.isotopicToOne ⊤ ∧
    ∀ x y, S.fibres x y ↔ S'.fibres ((h : M ≃ₜ M) x) ((h : M ≃ₜ M) y)

/-- A fibre-preserving homeomorphism isotopic to the identity makes the fibrations isotopic. -/
theorem isotopicTo_of_isotopicThrough {S S' : SeifertFibration M} {f : M ≃ₜ M}
    (hf : Homeomorph.IsotopicThrough ⊤ f 1)
    (h : ∀ x y, S.fibres x y ↔ S'.fibres (f x) (f y)) : S.IsotopicTo S' :=
  ⟨⟨f, Subgroup.mem_top f⟩, Homeomorph.mem_isotopicToOne.2 hf, h⟩

/-- Every fibration is isotopic to itself. -/
theorem IsotopicTo.refl (S : SeifertFibration M) : S.IsotopicTo S :=
  ⟨1, Subgroup.one_mem _, fun _ _ => Iff.rfl⟩

/-- Isotopy of fibrations is symmetric. -/
theorem IsotopicTo.symm {S S' : SeifertFibration M} (h : S.IsotopicTo S') : S'.IsotopicTo S := by
  obtain ⟨f, hf, hfib⟩ := h
  refine ⟨f⁻¹, Subgroup.inv_mem _ hf, fun x y => ?_⟩
  have key := hfib ((f : M ≃ₜ M).symm x) ((f : M ≃ₜ M).symm y)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at key
  exact key.symm

/-- Isotopy of fibrations is transitive. -/
theorem IsotopicTo.trans {S S' S'' : SeifertFibration M} (h : S.IsotopicTo S')
    (h' : S'.IsotopicTo S'') : S.IsotopicTo S'' := by
  obtain ⟨f, hf, hfib⟩ := h
  obtain ⟨g, hg, hgib⟩ := h'
  exact ⟨g * f, Subgroup.mul_mem _ hg hf, fun x y => (hfib x y).trans (hgib _ _)⟩

/-- Two fibrations carried to each other by isotopic homeomorphisms from a third are isotopic. -/
theorem isotopicTo_of_isotopicThrough_pair {S T T' : SeifertFibration M} {f g : M ≃ₜ M}
    (hfg : Homeomorph.IsotopicThrough ⊤ f g)
    (hf : ∀ x y, S.fibres x y ↔ T.fibres (f x) (f y))
    (hg : ∀ x y, S.fibres x y ↔ T'.fibres (g x) (g y)) : T.IsotopicTo T' := by
  refine isotopicTo_of_isotopicThrough (f := g * f⁻¹) ?_ fun x y => ?_
  · simpa using hfg.symm.mul (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top f⁻¹))
  · have key := (hf (f.symm x) (f.symm y)).symm.trans (hg (f.symm x) (f.symm y))
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at key
    exact key

end Manifold3.SeifertFibration
