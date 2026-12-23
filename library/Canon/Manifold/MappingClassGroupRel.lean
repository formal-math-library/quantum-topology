/-
The mapping class group of a smooth manifold relative to a framed sphere, and the forgetful map
to the mapping class group of the manifold, after Juhász, Defining and classifying TQFTs via
surgery.
-/
import Canon.Surface.MappingClassGroup

/-!
# Mapping class groups relative to a framed sphere

Let `M` be a smooth manifold and let `s : X → M` be a map into it, in the source a framed sphere
`S : Sᵏ × Dⁿ⁻ᵏ ↪ M`.  The diffeomorphisms `d` of `M` with `d ∘ s = s` form a group, and the
mapping class group of `M` relative to `s` is this group modulo isotopy through it.

## Main definitions

* `Manifold.diffeoGroupRel I s`: the group `Diff(M, s)` of the diffeomorphisms `d` of `M` with
  `d ∘ s = s`, as a subgroup of the group `M ≃ₜ M` of self-homeomorphisms.
* `Manifold.isotopicToOneRel I s`: its normal subgroup `Diff₀(M, s)` of the members joined to
  the identity by a smooth isotopy through `Manifold.diffeoGroupRel I s`.
* `Manifold.MCGRel I s`: the mapping class group `Diff(M, s) / Diff₀(M, s)` of `M` relative
  to `s`, bundled as a group.

## Main statements

* `Manifold.MCGRel.mk_eq_mk_iff`: two members of `Manifold.diffeoGroupRel I s` have the same
  class exactly when they are smoothly isotopic through the group.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type*} (s : X → M)

/-- The group `Diff(M, s)` of a smooth manifold `M` with a map `s : X → M`: the
self-homeomorphisms `d` of `M` that are smooth with smooth inverse and satisfy `d ∘ s = s`, so
that `d` fixes every point of the image of `s`.  No orientation enters. -/
def diffeoGroupRel : Subgroup (M ≃ₜ M) where
  carrier := {d | ContMDiff I I ∞ d ∧ ContMDiff I I ∞ d.symm ∧ ⇑d ∘ s = s}
  one_mem' := ⟨contMDiff_id, contMDiff_id, rfl⟩
  mul_mem' := fun {f g} hf hg =>
    ⟨hf.1.comp hg.1, hg.2.1.comp hf.2.1, by
      funext x
      change f (g (s x)) = s x
      rw [show g (s x) = s x from congrFun hg.2.2 x, show f (s x) = s x from congrFun hf.2.2 x]⟩
  inv_mem' := fun {f} hf =>
    ⟨hf.2.1, hf.1, by
      funext x
      change f.symm (s x) = s x
      rw [Homeomorph.symm_apply_eq]
      exact (congrFun hf.2.2 x).symm⟩

variable {I s}

/-- A member of `Manifold.diffeoGroupRel I s` is a smooth map. -/
theorem contMDiff_of_mem_diffeoGroupRel {d : M ≃ₜ M} (hd : d ∈ diffeoGroupRel I s) :
    ContMDiff I I ∞ d :=
  hd.1

/-- The inverse of a member of `Manifold.diffeoGroupRel I s` is a smooth map. -/
theorem contMDiff_symm_of_mem_diffeoGroupRel {d : M ≃ₜ M} (hd : d ∈ diffeoGroupRel I s) :
    ContMDiff I I ∞ d.symm :=
  hd.2.1

variable (I s)

/-- A diffeomorphism `d` of `M` with `d ∘ s = s` is in particular a diffeomorphism of `M`:
`Diff(M, s)` lies in the group `Diff(M)`, the group of the map with empty domain. -/
theorem diffeoGroupRel_le_empty :
    diffeoGroupRel I s ≤ diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) :=
  fun _ hd => ⟨hd.1, hd.2.1, funext fun x => x.elim⟩

/-- The subgroup `Diff₀(M, s)` of `Manifold.diffeoGroupRel I s`: its members joined to the
identity by a smooth isotopy every stage of which is a diffeomorphism `d` of `M` with
`d ∘ s = s`. -/
def isotopicToOneRel : Subgroup (diffeoGroupRel I s) where
  carrier := {g | Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) (g : M ≃ₜ M) 1}
  one_mem' := Surface.SmoothIsotopicThrough.refl (one_mem _) contMDiff_id
  mul_mem' := fun {f g} hf hg => by
    have h := Surface.SmoothIsotopicThrough.mul hf hg
    rwa [mul_one] at h
  inv_mem' := fun {g} hg => by
    have h1 : Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) ((g : M ≃ₜ M))⁻¹
        ((g : M ≃ₜ M))⁻¹ :=
      Surface.SmoothIsotopicThrough.refl (inv_mem g.2) (contMDiff_symm_of_mem_diffeoGroupRel g.2)
    have h2 := (Surface.SmoothIsotopicThrough.symm hg).mul h1
    simpa using h2

instance isotopicToOneRel_normal : (isotopicToOneRel I s).Normal where
  conj_mem := fun g hg k => by
    have h1 : Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) (k : M ≃ₜ M) k :=
      Surface.SmoothIsotopicThrough.refl k.2 (contMDiff_of_mem_diffeoGroupRel k.2)
    have h2 : Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) ((k : M ≃ₜ M))⁻¹
        ((k : M ≃ₜ M))⁻¹ :=
      Surface.SmoothIsotopicThrough.refl (inv_mem k.2) (contMDiff_symm_of_mem_diffeoGroupRel k.2)
    have h3 := (h1.mul hg).mul h2
    change Surface.SmoothIsotopicThrough I (diffeoGroupRel I s)
      ((k : M ≃ₜ M) * g * (k : M ≃ₜ M)⁻¹) 1
    simpa using h3

/-- The mapping class group `MCG(M, s) = Diff(M, s) / Diff₀(M, s)` of a smooth manifold `M`
relative to a map `s : X → M`, in the source a framed sphere `S : Sᵏ × Dⁿ⁻ᵏ ↪ M`: the group of
the diffeomorphisms `d` of `M` with `d ∘ s = s`, modulo its normal subgroup of the
diffeomorphisms joined to the identity by an isotopy through such diffeomorphisms.  Classes
multiply by composing representatives.  The group is bundled, so that the definition carries
its multiplication; it is used as a type through the coercion of `GrpCat` to types.

See more: juhasz-tqft-via-surgery p.45
See more: juhasz-tqft-via-surgery p.45
Convention: stated for a smooth manifold of any dimension, with or without boundary, and any map s from any type into it (the source: a framed sphere, an embedding of a product of a sphere and a disc into an oriented manifold); a diffeomorphism is a homeomorphism that is smooth with smooth inverse, and it is not asked to preserve an orientation; the identity component is taken as the set of members joined to the identity by a smooth isotopy through the group, smooth in time and point together, over all real times with the stages at times 0 and 1 prescribed. -/
abbrev MCGRel : GrpCat :=
  GrpCat.of (diffeoGroupRel I s ⧸ isotopicToOneRel I s)

variable {I s}

/-- Membership in `Manifold.isotopicToOneRel I s`, unfolded. -/
theorem mem_isotopicToOneRel {g : diffeoGroupRel I s} :
    g ∈ isotopicToOneRel I s ↔
      Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) (g : M ≃ₜ M) 1 :=
  Iff.rfl

/-- Two members of `Manifold.diffeoGroupRel I s` have the same class in `Manifold.MCGRel I s`
exactly when they are smoothly isotopic through `Manifold.diffeoGroupRel I s`. -/
theorem MCGRel.mk_eq_mk_iff {f g : diffeoGroupRel I s} :
    (QuotientGroup.mk f : MCGRel I s) = QuotientGroup.mk g ↔
      Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) (f : M ≃ₜ M) g := by
  rw [QuotientGroup.eq, mem_isotopicToOneRel]
  have hf : Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) (f : M ≃ₜ M) f :=
    Surface.SmoothIsotopicThrough.refl f.2 (contMDiff_of_mem_diffeoGroupRel f.2)
  have hf' : Surface.SmoothIsotopicThrough I (diffeoGroupRel I s) ((f : M ≃ₜ M))⁻¹
      ((f : M ≃ₜ M))⁻¹ :=
    Surface.SmoothIsotopicThrough.refl (inv_mem f.2) (contMDiff_symm_of_mem_diffeoGroupRel f.2)
  constructor
  · intro h
    have h1 := (hf.mul h).symm
    simpa using h1
  · intro h
    have h1 := (hf'.mul h).symm
    simpa using h1

variable (I s)

/-- A diffeomorphism isotopic to the identity through `Diff(M, s)` is isotopic to the identity
through `Diff(M)`: the inclusion of `Diff(M, s)` into `Diff(M)` maps `Diff₀(M, s)` into
`Diff₀(M)`. -/
theorem isotopicToOneRel_le_comap :
    isotopicToOneRel I s ≤ (isotopicToOneRel I (fun x : PEmpty.{1} => (x.elim : M))).comap
      (Subgroup.inclusion (diffeoGroupRel_le_empty I s)) := by
  rintro g ⟨F, hF, hs, h0, h1⟩
  exact ⟨F, fun t => diffeoGroupRel_le_empty I s (hF t), hs, h0, h1⟩

end Manifold
