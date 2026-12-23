/-
Spheres bounding balls in subsets of a space where spheres bound balls.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.RoundSphere
import Mathlib.Topology.Connected.Clopen

/-!
# Balls in subsets

Throughout, `E` is a normed space with compact balls; a *ball* in a space `M` is an embedding of
the closed unit ball of `E` that maps the open ball `{x | ‖x‖ < 1}` onto an open set, its
*boundary sphere* is the image of `{x | ‖x‖ = 1}`, and a *bicollared sphere* is the image of
`sphere 0 1 × {0}` under an open embedding `c : sphere 0 1 × ℝ → M`.  The statements are written
out in these terms, without reference to any definition of irreducibility, so that they apply to
every definition that unfolds to them.

## Main results

* `Manifold3.range_subset_of_image_sphere_subset`: let `U` be an open subset of a Hausdorff space
  whose complement is preconnected and not compact, for instance the complement of a line in
  three-space.  A ball whose boundary sphere lies in `U` lies in `U`: the complement of `U` is
  connected and misses the sphere, so it lies inside the open ball or outside the ball, and a
  closed subset of a compact ball would be compact.
* `Manifold3.forall_bicollar_exists_ball_subtype`: if every bicollared sphere of `M` bounds a
  ball, then so does every bicollared sphere of such an open subset `U`.
* `Manifold3.isOpenEmbedding_of_continuous_of_injective`: in a space locally homeomorphic to a
  normed space of the dimension of `E`, every injective continuous map from `sphere 0 1 × ℝ` is
  an open embedding (invariance of domain).
* `Manifold3.forall_bicollar_exists_ball_subset`: the same for an arbitrary subset `A` of such a
  locally Euclidean space `M`, for instance a compact domain with boundary, whose interior has
  preconnected and non-compact complement: the bicollar of a sphere of `A` lies in the interior
  of `A`.
* `Manifold3.forall_bicollar_exists_ball_of_homeomorph`: transport along a homeomorphism.
-/

open Set Metric Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

section Compact

variable [T2Space M]

/-- Let `f` be a continuous map from a compact space `B` to a Hausdorff space, let `O ⊆ B` have
open image, and let `U` be an open set whose complement is preconnected and not compact.  If `f`
maps the complement of `O` into `U`, then it maps all of `B` into `U`. -/
theorem range_subset_of_image_compl_subset {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {f : B → M} (hf : Continuous f) {O : Set B} (hO : IsOpen (f '' O)) {U : Set M}
    (hU : IsOpen U) (hK : IsPreconnected Uᶜ) (hK' : ¬ IsCompact Uᶜ) (hS : f '' Oᶜ ⊆ U) :
    range f ⊆ U := by
  have hcl : IsClosed (range f) := (isCompact_range hf).isClosed
  have hsub : Uᶜ ⊆ f '' O ∪ (range f)ᶜ := by
    intro y hy
    by_cases hr : y ∈ range f
    · obtain ⟨b, rfl⟩ := hr
      left
      by_cases hb : b ∈ O
      · exact mem_image_of_mem f hb
      · exact absurd (hS (mem_image_of_mem f hb)) hy
    · exact Or.inr hr
  have hdisj : Disjoint (f '' O) (range f)ᶜ :=
    disjoint_compl_right.mono_left (image_subset_range f O)
  rcases hK.subset_or_subset hO hcl.isOpen_compl hdisj hsub with h | h
  · exact absurd ((isCompact_range hf).of_isClosed_subset hU.isClosed_compl
      (h.trans (image_subset_range f O))) hK'
  · intro y hy
    by_contra hyU
    exact h hyU hy

end Compact

variable {E : Type*} [NormedAddCommGroup E]

/-- A ball in a Hausdorff space whose boundary sphere lies in the open set `U` lies in `U`, when
the complement of `U` is preconnected and not compact. -/
theorem range_subset_of_image_sphere_subset [ProperSpace E] [T2Space M]
    {f : closedBall (0 : E) 1 → M} (hf : Continuous f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1})) {U : Set M} (hU : IsOpen U)
    (hK : IsPreconnected Uᶜ) (hK' : ¬ IsCompact Uᶜ)
    (hS : f '' {x | ‖(x : E)‖ = 1} ⊆ U) : range f ⊆ U := by
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine range_subset_of_image_compl_subset hf hopen hU hK hK' ?_
  have hc : ({x : closedBall (0 : E) 1 | ‖(x : E)‖ < 1})ᶜ =
      {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} := by
    ext x
    have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    change ¬ ‖(x : E)‖ < 1 ↔ ‖(x : E)‖ = 1
    rw [not_lt]
    exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩
  rw [hc]
  exact hS

/-- A ball of `M` that lies in the subset `A` is a ball of `A`, with the same boundary sphere. -/
theorem exists_ball_subtype_of_range_subset {A : Set M} {S : Set A}
    {f : closedBall (0 : E) 1 → M} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hfS : f '' {x | ‖(x : E)‖ = 1} = Subtype.val '' S) (hsub : range f ⊆ A) :
    ∃ g : closedBall (0 : E) 1 → A, IsEmbedding g ∧ IsOpen (g '' {x | ‖(x : E)‖ < 1}) ∧
      g '' {x | ‖(x : E)‖ = 1} = S := by
  let g : closedBall (0 : E) 1 → A := fun x => ⟨f x, hsub (mem_range_self x)⟩
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
  have himage : ∀ B : Set (closedBall (0 : E) 1), Subtype.val '' (g '' B) = f '' B := by
    intro B
    rw [image_image]
  refine ⟨g, hg, ?_, ?_⟩
  · have : g '' {x | ‖(x : E)‖ < 1} = Subtype.val ⁻¹' (f '' {x | ‖(x : E)‖ < 1}) := by
      rw [← himage, preimage_image_eq _ Subtype.val_injective]
    rw [this]
    exact hopen.preimage continuous_subtype_val
  · apply Subtype.val_injective.image_injective
    rw [himage, hfS]

/-- If every bicollared sphere of a Hausdorff space `M` bounds a ball, then so does every
bicollared sphere of an open subset `U` whose complement is preconnected and not compact. -/
theorem forall_bicollar_exists_ball_subtype [ProperSpace E] [T2Space M] {U : Set M} (hU : IsOpen U)
    (hK : IsPreconnected Uᶜ) (hK' : ¬ IsCompact Uᶜ)
    (hM : ∀ c : sphere (0 : E) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : E) 1 → M, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
        f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0))
    (c : sphere (0 : E) 1 × ℝ → U) (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → U, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨f, hf, hopen, hfS⟩ := hM (fun p => (c p : M)) (hU.isOpenEmbedding_subtypeVal.comp hc)
  have hfS' : f '' {x | ‖(x : E)‖ = 1} = Subtype.val '' (range fun s => c (s, 0)) := by
    rw [hfS, ← range_comp]
    rfl
  refine exists_ball_subtype_of_range_subset hf hopen hfS' ?_
  refine range_subset_of_image_sphere_subset hf.continuous hopen hU hK hK' ?_
  rw [hfS']
  rintro _ ⟨s, -, rfl⟩
  exact s.2

/-- Transport along a homeomorphism: if every bicollared sphere of `M` bounds a ball, the same
holds in every space homeomorphic to `M`. -/
theorem forall_bicollar_exists_ball_of_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (hM : ∀ c : sphere (0 : E) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : E) 1 → M, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
        f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0))
    (c : sphere (0 : E) 1 × ℝ → N) (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → N, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨f, hf, hopen, hfS⟩ := hM (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc)
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.isOpenMap _ hopen
  · rw [image_comp, hfS, ← range_comp]
    congr 1
    ext s
    simp

section LocallyEuclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Invariance of domain for collars: in a space `M` locally homeomorphic to the normed space `F`,
an injective continuous map from `sphere 0 1 × ℝ` is an open embedding, the sphere being the unit
sphere of a normed space of the dimension of `F`. -/
theorem isOpenEmbedding_of_continuous_of_injective
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hcharts : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M F, q ∈ ψ.source)
    {c : sphere (0 : E) 1 × ℝ → M} (hc : Continuous c) (hinj : Function.Injective c) :
    IsOpenEmbedding c := by
  obtain ⟨h, -⟩ := RoundSphere.exists_homeomorph_radial E
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj ?_
  refine Brouwer.isOpenMap_of_continuous_of_injective hdim (ι := id) continuous_id
    Function.injective_id (fun p => ?_) hcharts hc hinj
  have : Nonempty (sphere (0 : E) 1 × ℝ) := ⟨p⟩
  exact ⟨((isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
    h.isOpenEmbedding).toOpenPartialHomeomorph _, mem_univ _⟩

/-- Let `M` be a Hausdorff space locally homeomorphic to a normed space of the dimension of `E`,
in which every bicollared sphere bounds a ball.  Then every bicollared sphere of a subset `A`
bounds a ball in `A`, provided the complement of the interior of `A` is preconnected and not
compact. -/
theorem forall_bicollar_exists_ball_subset [T2Space M] {A : Set M}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hcharts : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M F, q ∈ ψ.source)
    (hK : IsPreconnected (interior A)ᶜ) (hK' : ¬ IsCompact (interior A)ᶜ)
    (hM : ∀ c : sphere (0 : E) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : E) 1 → M, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
        f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0))
    (c : sphere (0 : E) 1 × ℝ → A) (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → A, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  let c₀ : sphere (0 : E) 1 × ℝ → M := fun p => (c p : M)
  have hemb : IsOpenEmbedding c₀ := isOpenEmbedding_of_continuous_of_injective hdim hcharts
    (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  have hRA : range c₀ ⊆ A := by
    rintro _ ⟨p, rfl⟩
    exact (c p).2
  have hRint : range c₀ ⊆ interior A := interior_maximal hRA hemb.isOpen_range
  obtain ⟨f, hf, hopen, hfS⟩ := hM c₀ hemb
  have hfS' : f '' {x | ‖(x : E)‖ = 1} = Subtype.val '' (range fun s => c (s, 0)) := by
    rw [hfS, ← range_comp]
    rfl
  refine exists_ball_subtype_of_range_subset hf hopen hfS' ?_
  refine (range_subset_of_image_sphere_subset hf.continuous hopen isOpen_interior hK hK' ?_).trans
    interior_subset
  rw [hfS]
  rintro _ ⟨s, rfl⟩
  exact hRint (mem_range_self (s, 0))

end LocallyEuclidean

end Manifold3
