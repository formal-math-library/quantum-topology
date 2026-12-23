/-
Orientations of a manifold with boundary by local homology classes of the whole manifold.
-/
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.Orientation

/-!
# Orientations by classes of the whole manifold

An orientation of a manifold `M` with boundary, in the sense of `TopManifold.Orientation`, is a
coherent choice of generators of the groups `H_n(M ∖ ∂M | x)` at the points `x` of the interior
`M ∖ ∂M`.  By excision these groups are the groups `H_n(M | x) = H_n(M, M ∖ {x})` of the whole
manifold, and coherent choices correspond to coherent choices.

## Main results

* `TopManifold.nonempty_orientation_iff_exists_homologyAlong`: a manifold with boundary is
  orientable exactly when the groups `H_n(M, M ∖ {x}; ℤ)` at its interior points have generators
  which near each interior point are the images of one class.
-/

open Set Topology

universe u v

namespace AlgebraicTopology

variable {R : Type v} [CommRing R] {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {i : ℕ}

/-- **A class pulled back along an open embedding.**  Let `g : W → X` be an open embedding into a
regular space with closed points, `ν` a family of classes of `X` and `μ` a family of classes of `W`
with `g_* μ_w = ν_(g w)` for every point `w`.  If the values of `ν` near `g w₀` are the images of
one class, then so are the values of `μ` near `w₀`. -/
theorem homologyAlong.exists_restrict_eq_of_map_eq [T1Space X] [RegularSpace X] (g : W → X)
    (hg : IsOpenEmbedding g) {ν : ∀ x : X, homologyAlong R ({x} : Set X) i}
    {μ : ∀ w : W, homologyAlong R ({w} : Set W) i}
    (hμν : ∀ w, (homologyAlong.map R g hg.continuous hg.injective w i).hom (μ w) = ν (g w))
    {w₀ : W} {U : Set X} (hU : U ∈ 𝓝 (g w₀)) (z : homologyAlong R U i)
    (hz : ∀ y (hy : y ∈ U), (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom z = ν y) :
    ∃ V : Set W, IsOpen V ∧ w₀ ∈ V ∧ ∃ z' : homologyAlong R V i, ∀ w (hw : w ∈ V),
      (homologyAlong.restrict R (singleton_subset_iff.2 hw) i).hom z' = μ w := by
  obtain ⟨A, ⟨hA, hAcl⟩, hAsub⟩ := (closed_nhds_basis (g w₀)).mem_iff.1
    (Filter.inter_mem hU (hg.isOpen_range.mem_nhds (mem_range_self w₀)))
  have hAU : A ⊆ U := fun a ha => (hAsub ha).1
  have hm : MapsTo (⟨g, hg.continuous⟩ : C(W, X)) (g ⁻¹' A)ᶜ Aᶜ := fun _ hw => hw
  have hiso := relativeHomology.isIso_map_of_isOpenEmbedding R (⟨g, hg.continuous⟩ : C(W, X)) hg
    hAcl (fun a ha => (hAsub ha).2) rfl hm i
  obtain ⟨z', hz'⟩ := (CategoryTheory.ConcreteCategory.bijective_of_isIso (relativeHomology.map R
    (⟨g, hg.continuous⟩ : C(W, X)) (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ) (mapsTo_univ _ _)
    hm i)).2 ((homologyAlong.restrict R hAU i).hom z)
  refine ⟨interior (g ⁻¹' A), isOpen_interior,
    mem_interior_iff_mem_nhds.2 (hg.continuous.continuousAt.preimage_mem_nhds hA),
    (homologyAlong.restrict R interior_subset i).hom z', fun w hw => ?_⟩
  have hwA : g w ∈ A := (interior_subset hw : w ∈ g ⁻¹' A)
  apply (homologyAlong.bijective_map R g hg w i).1
  rw [hμν w, ← hz (g w) (hAU hwA), homologyAlong.restrict_restrict,
    ← homologyAlong.restrict_restrict R hAU (singleton_subset_iff.2 hwA), ← hz']
  exact relativeHomology.map_map_eq_map_map R (ContinuousMap.id W) (⟨g, hg.continuous⟩ : C(W, X))
    (⟨g, hg.continuous⟩ : C(W, X)) (ContinuousMap.id X) rfl _ _ _ _ _ _ _ _ _ _ _ _ i z'

end AlgebraicTopology

open AlgebraicTopology

namespace TopManifold

/-- **Orientations by classes of the whole manifold.**  A manifold `M` of dimension `n`, with or
without boundary, is orientable exactly when there are generators `α_x` of the groups
`H_n(M, M ∖ {x}; ℤ)` for the points `x` of the interior of `M` such that every point of the interior
has an open neighbourhood `U` in the interior and a class `β` of `H_n(M, M ∖ U; ℤ)` which projects
to `α_y` for each `y` in `U`. -/
theorem nonempty_orientation_iff_exists_homologyAlong {M : Type} [TopologicalSpace M] [T3Space M]
    {n : ℕ} (hM : ∀ x ∈ manifoldInterior n M,
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    Nonempty (Orientation n M) ↔ ∃ α : ∀ x : M, homologyAlong ℤ ({x} : Set M) n,
      ∀ x ∈ manifoldInterior n M, Submodule.span ℤ {α x} = ⊤ ∧
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ manifoldInterior n M ∧
          ∃ β : homologyAlong ℤ U n, ∀ y (hy : y ∈ U),
            (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom β = α y := by
  have hopen : IsOpen (manifoldInterior n M) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨e, he⟩ := hM x hx
    filter_upwards [e.open_source.mem_nhds he] with y hy _
    exact notMem_boundary_of_mem_source e hy
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior n M) → M) :=
    hopen.isOpenEmbedding_subtypeVal
  constructor
  · rintro ⟨o⟩
    classical
    set α : ∀ x : M, homologyAlong ℤ ({x} : Set M) n := fun x =>
      if hx : x ∈ manifoldInterior n M then (homologyAlong.map ℤ Subtype.val continuous_subtype_val
        Subtype.val_injective (⟨x, hx⟩ : ↥(manifoldInterior n M)) n).hom (o.toFun ⟨x, hx⟩).val
      else 0
    have hα : ∀ w : ↥(manifoldInterior n M), (homologyAlong.map ℤ Subtype.val hemb.continuous
        hemb.injective w n).hom (o.toFun w).val = α w := fun w => by
      simp only [α]
      rw [dif_pos @w.2]
    have hc : IsLocallyConsistent ℤ n fun w => (o.toFun w).val := fun w => by
      obtain ⟨e, hw, het, r, hr, μB, -, hμB⟩ := o.locally_consistent w
      exact ⟨e.symm '' Metric.ball (e w) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨e w, Metric.mem_ball_self hr, e.left_inv hw⟩, μB, hμB⟩
    refine ⟨α, fun x hx => ⟨?_, ?_⟩⟩
    · rw [← hα ⟨x, hx⟩]
      exact (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ Subtype.val hemb
        ⟨x, hx⟩ n) _).2 (o.toFun ⟨x, hx⟩).span_eq_top
    · obtain ⟨U, hU, hxU, β, hβ⟩ := hc.exists_of_map_eq _ hemb hα ⟨x, hx⟩
      refine ⟨U ∩ manifoldInterior n M, hU.inter hopen, ⟨hxU, hx⟩, inter_subset_right,
        (homologyAlong.restrict ℤ inter_subset_left n).hom β, fun y hy => ?_⟩
      rw [homologyAlong.restrict_restrict]
      exact hβ y hy.1
  · rintro ⟨α, hα⟩
    obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq Subtype.val hemb α
    have hgen : ∀ w, Submodule.span ℤ {μ w} = ⊤ := fun w =>
      (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ Subtype.val hemb w n) _).1
        (by rw [hμ w]; exact (hα w.1 w.2).1)
    have hc : IsLocallyConsistent ℤ n μ := fun w => by
      obtain ⟨-, U, hU, hwU, -, β, hβ⟩ := hα w.1 w.2
      exact homologyAlong.exists_restrict_eq_of_map_eq _ hemb hμ (hU.mem_nhds hwU) β hβ
    refine ⟨⟨fun w => ⟨μ w, hgen w⟩, fun w => ?_⟩⟩
    obtain ⟨e₀, he₀⟩ := hM w.1 w.2
    have : Nonempty ↥(manifoldInterior n M) := ⟨w⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ
      ((hemb.toOpenPartialHomeomorph Subtype.val).trans e₀) (x := w) ⟨mem_univ w, he₀⟩
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ hc hgen e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

end TopManifold
