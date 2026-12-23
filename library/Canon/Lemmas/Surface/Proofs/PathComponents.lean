/-
Mapping classes of surfaces as path components of the group of diffeomorphisms.
-/
import Canon.Lemmas.Surface.Proofs.FiniteTypeIsotopy

/-!
# Mapping classes and paths of diffeomorphisms

Birman and Brendle (p. 6) give the group `Diff⁺(S)` of a surface `S` of genus `g` with `b` boundary
components and `n` punctures the compact-open topology.  They define the mapping class group as
`π₀(Diff⁺(S))`, the quotient by the diffeomorphisms isotopic to the identity relative to the
boundary.  The isotopies of `Surface.Mod` are smooth in time and point together.  They give the same
classes as paths for the compact-open topology.

## Main results

* `Surface.mk_eq_mk_iff_exists_path`: two diffeomorphisms have one class in `Surface.Mod` exactly
  when a path of diffeomorphisms joins them.
* `Surface.mem_smoothIsotopicToOne_iff_exists_path`: the same for the diffeomorphisms isotopic to
  the identity.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

open Checks.MappingClassComponents

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- A path in the space of diffeomorphisms is a path of continuous maps all of which are
diffeomorphisms. -/
theorem joined_point_iff {f k : diffeoGroup o P} :
    Joined (point f) (point k) ↔ ∃ γ : C(unitInterval, C(S, S)),
      γ 0 = ((f : S ≃ₜ S) : C(S, S)) ∧ γ 1 = ((k : S ≃ₜ S) : C(S, S)) ∧
        ∀ t, ∃ h ∈ diffeoGroup o P, γ t = (h : C(S, S)) := by
  constructor
  · rintro ⟨γ⟩
    exact ⟨⟨fun t => (γ t : C(S, S)), by fun_prop⟩, congrArg Subtype.val γ.source,
      congrArg Subtype.val γ.target, fun t => (γ t).2.imp fun _ h => ⟨h.1, h.2.symm⟩⟩
  · rintro ⟨γ, h0, h1, h⟩
    have hγ : ∀ t, γ t ∈ diffeoSpace o P := fun t => (h t).imp fun _ h => ⟨h.1, h.2.symm⟩
    exact ⟨⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext h0, Subtype.ext h1⟩⟩

end Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {g b n : ℕ}

/-- **Mapping classes are path components.**  Let `S` be a surface of genus `g` with `b` boundary
circles and `n` punctures, and `P` a finite set of marked points.  Two members of
`Diff⁺(S, ∂S; P)` have the same class in `Surface.Mod o P` exactly when a path in `Diff⁺(S, ∂S; P)`
for the compact-open topology joins them. -/
theorem mk_eq_mk_iff_exists_path (hS : IsOfType S g b n) (hP : P.Finite)
    (hi : P ⊆ (𝓡∂ 2).interior S) (f k : diffeoGroup o P) :
    (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk k ↔ ∃ γ : C(unitInterval, C(S, S)),
      γ 0 = ((f : S ≃ₜ S) : C(S, S)) ∧ γ 1 = ((k : S ≃ₜ S) : C(S, S)) ∧
        ∀ t, ∃ h ∈ diffeoGroup o P, γ t = (h : C(S, S)) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  refine Iff.trans ⟨joined_of_mk_eq_mk, fun h => QuotientGroup.eq.2 ?_⟩ joined_point_iff
  have h' := (Homeomorph.IsotopicThrough.refl (inv_mem f.2)).mul (isotopicThrough_of_joined h).symm
  rw [inv_mul_cancel] at h'
  exact hS.smoothIsotopicThrough_one_of_isotopic hP hi (f⁻¹ * k).2
    (h'.of_le fun _ hm => ⟨hm.1.2, hm.2⟩)

/-- **Isotopic to the identity.**  Let `S` be a surface of genus `g` with `b` boundary circles and
`n` punctures, and `P` a finite set of marked points.  A member of `Diff⁺(S, ∂S; P)` is smoothly
isotopic to the identity exactly when a path in `Diff⁺(S, ∂S; P)` for the compact-open topology
joins it to the identity. -/
theorem mem_smoothIsotopicToOne_iff_exists_path (hS : IsOfType S g b n) (hP : P.Finite)
    (hi : P ⊆ (𝓡∂ 2).interior S) (f : diffeoGroup o P) :
    f ∈ smoothIsotopicToOne o P ↔ ∃ γ : C(unitInterval, C(S, S)),
      γ 0 = ((f : S ≃ₜ S) : C(S, S)) ∧ γ 1 = ContinuousMap.id S ∧
        ∀ t, ∃ h ∈ diffeoGroup o P, γ t = (h : C(S, S)) :=
  (QuotientGroup.eq_one_iff f).symm.trans (mk_eq_mk_iff_exists_path hS hP hi f 1)

end Surface
