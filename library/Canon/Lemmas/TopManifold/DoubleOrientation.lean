/-
Orientations in singular homology under open embeddings, and the orientation of Euclidean space
as the double of the closed half-space.
-/
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.TopManifold.ROrientation

/-!
# Orientations of the two halves of Euclidean space

An `R`-orientation of a space restricts to every open subspace: an open embedding `g : W → X`
into a regular space with closed points pulls an `R`-orientation `ν` of `X` back to the
`R`-orientation `μ` of `W` with `g_* μ_w = ν_(g w)`.

Euclidean space `ℝⁿ` is two copies of the closed half-space `x₀ ≥ 0`, the half-space itself and
its mirror image.  The reflection `r` reverses every `R`-orientation `ν` of `ℝⁿ`, so if `μ` is the
restriction of `ν` to the open half-space, the inclusion of the open half-space carries `μ` to
`ν` and the reflected inclusion carries `μ` to `-ν`.  Over a ring with `-1 ≠ 1` the generators
`ν_x` differ from their negatives, so the reflected inclusion does not carry `μ` to `ν`.

The statements are about the maps `AlgebraicTopology.homologyAlong.map` of local homology, with
no notion of a double, so that tests of doubles and their counter-proofs can share them.

## Main results

* `TopManifold.ROrientation.exists_of_isLocallyConsistent`: a locally consistent family of
  generators is an `R`-orientation.
* `TopManifold.ROrientation.exists_map_eq`: the restriction of an `R`-orientation along an open
  embedding.
* `TopManifold.ROrientation.nonempty_euclideanSpace`: Euclidean space has an `R`-orientation.
* `TopManifold.ROrientation.map_reflect`: the reflection carries an `R`-orientation of `ℝⁿ` to
  its negative.
* `TopManifold.map_reflect_comp_halfSpace`: a class of the open half-space which the inclusion
  carries to `ν_x` is carried to `-ν_(r x)` by the reflected inclusion.
* `TopManifold.ROrientation.val_ne_neg_val`: over a ring with `-1 ≠ 1` the values of an
  `R`-orientation of `ℝⁿ` differ from their negatives.
* `TopManifold.ROrientation.exists_sum_of_boundary_eq_empty`: two copies of a space without
  boundary points carry independent orientations.
* `TopManifold.ROrientation.val_eq_of_glued`: an orientation of two copies of a manifold with
  boundary glued along the boundary is determined by its values on the interiors of the copies.
* `TopManifold.ROrientation.nonempty_of_subsingleton_units`,
  `TopManifold.ROrientation.map_eq_of_glued`: over a ring whose only unit is `1` every manifold
  has an orientation, and the orientations of a manifold with boundary and of two copies of it
  glued along the boundary correspond.
-/

open AlgebraicTopology Set Topology

universe u v

namespace TopManifold

section General

variable {R : Type v} [CommRing R] {n : ℕ}

/-- A bijective linear map carries generators to generators, and back. -/
theorem span_singleton_apply_eq_top_iff {H H' : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup H'] [Module R H'] (f : H →ₗ[R] H') (hf : Function.Bijective f) (z : H) :
    Submodule.span R {f z} = ⊤ ↔ Submodule.span R {z} = ⊤ := by
  have h : Submodule.span R {f z} = (Submodule.span R {z}).map f := by
    rw [Submodule.map_span, image_singleton]
  rw [h]
  constructor
  · intro htop
    rw [eq_top_iff]
    intro y _
    have hy : f y ∈ (Submodule.span R {z}).map f := htop ▸ Submodule.mem_top
    obtain ⟨y', hy', hyy'⟩ := hy
    exact hf.1 hyy' ▸ hy'
  · intro htop
    rw [htop, Submodule.map_top, LinearMap.range_eq_top]
    exact hf.2

variable {M : Type u} [TopologicalSpace M]

/-- The values of an `R`-orientation form a locally consistent family. -/
theorem ROrientation.isLocallyConsistent (μ : ROrientation R n M) :
    IsLocallyConsistent R n fun x => (μ.toFun x).val := by
  intro x
  obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
  exact ⟨U, hU, hxU, z, hz⟩

/-- A locally consistent family of generators is the family of values of an `R`-orientation. -/
theorem ROrientation.exists_of_isLocallyConsistent
    (μ : ∀ x : M, homologyAlong R ({x} : Set M) n) (hgen : ∀ x, Submodule.span R {μ x} = ⊤)
    (hμ : IsLocallyConsistent R n μ) :
    ∃ o : ROrientation R n M, ∀ x, (o.toFun x).val = μ x := by
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, fun x => rfl⟩
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  refine ⟨U, hU, hxU, z, fun y hy => ?_, hz⟩
  rw [hz y hy]
  exact hgen y

/-- The negative of an `R`-orientation is an `R`-orientation. -/
theorem ROrientation.exists_neg (μ : ROrientation R n M) :
    ∃ ν : ROrientation R n M, ∀ x, (ν.toFun x).val = -(μ.toFun x).val := by
  refine ROrientation.exists_of_isLocallyConsistent _ (fun x => ?_) μ.isLocallyConsistent.neg
  have h := (span_singleton_apply_eq_top_iff (LinearEquiv.neg R).toLinearMap
    (LinearEquiv.neg R).bijective (μ.toFun x).val).2 (μ.toFun x).span_eq_top
  exact h

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]

/-- **The restriction of an `R`-orientation along an open embedding.**  An open embedding
`g : W → X` into a regular space with closed points pulls every `R`-orientation `ν` of `X` back
to an `R`-orientation `μ` of `W`: the maps `g_*` of local homology send `μ_w` to `ν_(g w)`. -/
theorem ROrientation.exists_map_eq [T1Space X] [RegularSpace X] (g : W → X)
    (hg : IsOpenEmbedding g) (ν : ROrientation R n X) :
    ∃ μ : ROrientation R n W, ∀ w,
      (homologyAlong.map R g hg.continuous hg.injective w n).hom (μ.toFun w).val =
        (ν.toFun (g w)).val := by
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := R) g hg fun x => (ν.toFun x).val
  have hgen : ∀ w, Submodule.span R {μ w} = ⊤ := by
    intro w
    refine (span_singleton_apply_eq_top_iff
      (homologyAlong.map R g hg.continuous hg.injective w n).hom
      (homologyAlong.bijective_map R g hg w n) (μ w)).1 ?_
    rw [hμ w]
    exact (ν.toFun (g w)).span_eq_top
  obtain ⟨o, ho⟩ := ROrientation.exists_of_isLocallyConsistent μ hgen
    (ν.isLocallyConsistent.of_map_eq g hg hμ)
  exact ⟨o, fun w => by rw [ho w, hμ w]⟩

/-- The restriction of an `R`-orientation along an open embedding is unique: two classes with
the same image at a point are equal. -/
theorem homologyAlong.map_injective [T1Space X] (g : W → X) (hg : IsOpenEmbedding g) (w : W)
    (i : ℕ) {α β : homologyAlong R ({w} : Set W) i}
    (h : (homologyAlong.map R g hg.continuous hg.injective w i).hom α =
      (homologyAlong.map R g hg.continuous hg.injective w i).hom β) : α = β :=
  (homologyAlong.bijective_map R g hg w i).1 h

/-- **Two copies with independent orientations.**  Let `M` be a Hausdorff space without boundary
points, seen as a manifold of dimension `n`, and let `α` and `β` be `R`-orientations of `M`, given
on the complement of its empty boundary.  The disjoint union `M ⊕ M` has the `R`-orientation
which the inclusion of the first copy carries `α` to and the inclusion of the second copy carries
`β` to. -/
theorem ROrientation.exists_sum_of_boundary_eq_empty [NeZero n] {M : Type u} [TopologicalSpace M]
    [T2Space M] (hbd : boundary n M = ∅) (α β : ROrientation R n ↥(boundary n M)ᶜ)
    (hc₁ : Continuous ((Sum.inl : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₁ : Function.Injective ((Sum.inl : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hc₂ : Continuous ((Sum.inr : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₂ : Function.Injective ((Sum.inr : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M))) :
    ∃ ν : ROrientation R n (M ⊕ M),
      (∀ x : ↥(boundary n M)ᶜ, (homologyAlong.map R _ hc₁ hi₁ x n).hom (α.toFun x).val =
        (ν.toFun (Sum.inl x.1)).val) ∧
      ∀ x : ↥(boundary n M)ᶜ, (homologyAlong.map R _ hc₂ hi₂ x n).hom (β.toFun x).val =
        (ν.toFun (Sum.inr x.1)).val := by
  have hopen : IsOpen ((boundary n M)ᶜ : Set M) := by
    rw [hbd, compl_empty]
    exact isOpen_univ
  have hmem : ∀ x : M, x ∈ (boundary n M)ᶜ := fun x => by
    rw [hbd]
    exact fun h => h
  have ho₁ : IsOpenEmbedding ((Sum.inl : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) :=
    IsOpenEmbedding.inl.comp hopen.isOpenEmbedding_subtypeVal
  have ho₂ : IsOpenEmbedding ((Sum.inr : M → M ⊕ M) ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) :=
    IsOpenEmbedding.inr.comp hopen.isOpenEmbedding_subtypeVal
  let fam : ∀ p : M ⊕ M, homologyAlong R ({p} : Set (M ⊕ M)) n := fun p =>
    Sum.rec (motive := fun p => homologyAlong R ({p} : Set (M ⊕ M)) n)
      (fun x => (homologyAlong.map R _ hc₁ hi₁ ⟨x, hmem x⟩ n).hom (α.toFun ⟨x, hmem x⟩).val)
      (fun x => (homologyAlong.map R _ hc₂ hi₂ ⟨x, hmem x⟩ n).hom (β.toFun ⟨x, hmem x⟩).val) p
  have h₁ : ∀ x : ↥(boundary n M)ᶜ,
      (homologyAlong.map R _ hc₁ hi₁ x n).hom (α.toFun x).val = fam (Sum.inl x.1) := fun x => rfl
  have h₂ : ∀ x : ↥(boundary n M)ᶜ,
      (homologyAlong.map R _ hc₂ hi₂ x n).hom (β.toFun x).val = fam (Sum.inr x.1) := fun x => rfl
  have hgen : ∀ p, Submodule.span R {fam p} = ⊤ := by
    rintro (x | x)
    · exact (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map R _ ho₁ ⟨x, hmem x⟩ n) _).2 (α.toFun _).span_eq_top
    · exact (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map R _ ho₂ ⟨x, hmem x⟩ n) _).2 (β.toFun _).span_eq_top
  have hcons : IsLocallyConsistent R n fam := by
    rintro (x | x)
    · exact α.isLocallyConsistent.exists_of_map_eq _ ho₁ h₁ ⟨x, hmem x⟩
    · exact β.isLocallyConsistent.exists_of_map_eq _ ho₂ h₂ ⟨x, hmem x⟩
  obtain ⟨ν, hν⟩ := ROrientation.exists_of_isLocallyConsistent fam hgen hcons
  exact ⟨ν, fun x => (h₁ x).trans (hν (Sum.inl x.1)).symm,
    fun x => (h₂ x).trans (hν (Sum.inr x.1)).symm⟩

end General

section Unique

variable {R : Type v} [CommRing R] {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N] [T2Space M] {j₁ j₂ : M → N}

/-- **An orientation of two glued copies is determined on the interiors.**  Let `M` be a
Hausdorff manifold with boundary and let `N` be glued from two closed copies of `M` along the
boundary.  Two `R`-orientations of `N` which agree at the interior points of both copies are
equal: the interior points are dense, and an `R`-orientation is locally consistent. -/
theorem ROrientation.val_eq_of_glued
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M) (ν ν' : ROrientation R n N)
    (h1 : ∀ x : M, x ∉ boundary n M → (ν.toFun (j₁ x)).val = (ν'.toFun (j₁ x)).val)
    (h2 : ∀ x : M, x ∉ boundary n M → (ν.toFun (j₂ x)).val = (ν'.toFun (j₂ x)).val) (p : N) :
    (ν.toFun p).val = (ν'.toFun p).val := by
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have hN := exists_chart_of_glued hM h₁ h₂ hc hj
  have hd := dense_compl_boundary_of_forall_exists_chart hM
  have hD : Dense (j₁ '' (boundary n M)ᶜ ∪ j₂ '' (boundary n M)ᶜ) := by
    intro q
    have hq : q ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ q
    rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine closure_mono subset_union_left
        (image_closure_subset_closure_image h₁.continuous ⟨x, ?_, rfl⟩)
      rw [hd.closure_eq]
      exact mem_univ x
    · refine closure_mono subset_union_right
        (image_closure_subset_closure_image h₂.continuous ⟨x, ?_, rfl⟩)
      rw [hd.closure_eq]
      exact mem_univ x
  refine IsLocallyConsistent.eq_of_eqOn_dense hN ν.isLocallyConsistent ν'.isLocallyConsistent hD
    ?_ p
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact h1 x hx
  · exact h2 x hx

end Unique

section UniqueUnit

variable {R : Type v} [CommRing R] [Subsingleton Rˣ] {n : ℕ} {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N]

/-- Over a ring whose only unit is `1`, for instance over `ℤ/2`, the local homology
`H_n(M | x; R)` at a point of a chart domain of a Hausdorff space has only one generator. -/
theorem eq_of_span_singleton_eq_top [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {x : M} (hx : x ∈ e.source)
    {g g' : homologyAlong R ({x} : Set M) n} (hg : Submodule.span R {g} = ⊤)
    (hg' : Submodule.span R {g'} = ⊤) : g = g' := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e hx
    finrank_euclideanSpace_fin
  obtain ⟨u, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ g).1 hg
  obtain ⟨u', rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ g').1 hg'
  rw [Subsingleton.elim u u']

/-- **Over a ring whose only unit is `1`, every manifold is oriented.**  If every point of a
Hausdorff space `M` lies in the domain of an open partial homeomorphism to `ℝⁿ`, then `M` has an
`R`-orientation: the family of the generators of the local homology groups, of which there is one
at each point. -/
theorem ROrientation.nonempty_of_subsingleton_units [T2Space M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    Nonempty (ROrientation R n M) := by
  have hgen : ∀ x : M, ∃ g : homologyAlong R ({x} : Set M) n, Submodule.span R {g} = ⊤ := by
    intro x
    obtain ⟨e, he⟩ := hchart x
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e he
      finrank_euclideanSpace_fin
    exact ⟨μ₀, (span_singleton_eq_top_iff_bijective_smul h₀ μ₀).2 h₀⟩
  choose g hg using hgen
  have hcons : IsLocallyConsistent R n g := by
    intro x
    obtain ⟨e, he⟩ := hchart x
    obtain ⟨A, hA, -, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict R e he
      (Filter.univ_mem : (univ : Set M) ∈ 𝓝 x)
    have hxA : x ∈ A := mem_of_mem_nhds hA
    have hbij : ∀ y (hy : y ∈ A),
        Function.Bijective (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom := by
      intro y hy
      have := hiso y hy n
      exact CategoryTheory.ConcreteCategory.bijective_of_isIso _
    obtain ⟨z, hz⟩ := (hbij x hxA).2 (g x)
    have hzgen : Submodule.span R {z} = ⊤ := by
      refine (span_singleton_apply_eq_top_iff _ (hbij x hxA) z).1 ?_
      rw [hz]
      exact hg x
    refine ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.2 hA,
      (homologyAlong.restrict R interior_subset n).hom z, fun y hy => ?_⟩
    rw [homologyAlong.restrict_restrict]
    obtain ⟨e', he'⟩ := hchart y
    exact eq_of_span_singleton_eq_top e' he'
      ((span_singleton_apply_eq_top_iff _ (hbij y (interior_subset hy)) z).2 hzgen) (hg y)
  obtain ⟨o, -⟩ := ROrientation.exists_of_isLocallyConsistent g hg hcons
  exact ⟨o⟩

/-- **Orientations of two glued copies over a ring whose only unit is `1`.**  Let `M` be a
Hausdorff manifold with boundary and let `N` be glued from two closed copies of `M` along the
boundary.  Over a ring whose only unit is `1`, for instance over `ℤ/2`, the interior of `M` and
the space `N` have `R`-orientations. -/
theorem nonempty_rOrientation_of_glued [NeZero n] [T2Space M] {j₁ j₂ : M → N}
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M) :
    Nonempty (ROrientation R n ↥(boundary n M)ᶜ) ∧ Nonempty (ROrientation R n N) := by
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have hN := exists_chart_of_glued hM h₁ h₂ hc hj
  have ho₁ := GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj
  have hI : ∀ x : ↥(boundary n M)ᶜ,
      ∃ e : OpenPartialHomeomorph ↥(boundary n M)ᶜ (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
    intro x
    have : Nonempty ↥(boundary n M)ᶜ := ⟨x⟩
    obtain ⟨Ψ, hΨ⟩ := hN (j₁ x.1)
    refine ⟨(ho₁.toOpenPartialHomeomorph _).trans Ψ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ x, hΨ⟩
  exact ⟨ROrientation.nonempty_of_subsingleton_units hI,
    ROrientation.nonempty_of_subsingleton_units hN⟩

/-- Over a ring whose only unit is `1`, any `R`-orientations `μ` of the interior of a Hausdorff
manifold with boundary `M` and `ν` of a space `N` glued from two closed copies of `M` along the
boundary correspond: the inclusion of the interior in the first copy carries `μ` to `ν`, and the
inclusion in the second copy carries `μ` to `-ν = ν`. -/
theorem ROrientation.map_eq_of_glued [NeZero n] [T2Space M] {j₁ j₂ : M → N}
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M)
    (hc₁ : Continuous (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₁ : Function.Injective (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hc₂ : Continuous (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₂ : Function.Injective (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (μ : ROrientation R n ↥(boundary n M)ᶜ) (ν : ROrientation R n N) :
    (∀ x, (homologyAlong.map R _ hc₁ hi₁ x n).hom (μ.toFun x).val = (ν.toFun (j₁ x)).val) ∧
      ∀ x, (homologyAlong.map R _ hc₂ hi₂ x n).hom (μ.toFun x).val = -(ν.toFun (j₂ x)).val := by
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have hN := exists_chart_of_glued hM h₁ h₂ hc hj
  have ho₁ := GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj
  have ho₂ := GluedCopies.isOpenEmbedding_comp_val' h₁ h₂ hc hj
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hN (j₁ x.1)
    exact eq_of_span_singleton_eq_top Ψ hΨ
      ((span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map R _ ho₁ x n) _).2
        (μ.toFun x).span_eq_top) (ν.toFun (j₁ x.1)).span_eq_top
  · obtain ⟨Ψ, hΨ⟩ := hN (j₂ x.1)
    refine eq_of_span_singleton_eq_top Ψ hΨ
      ((span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map R _ ho₂ x n) _).2
        (μ.toFun x).span_eq_top) ?_
    exact (span_singleton_apply_eq_top_iff (LinearEquiv.neg R).toLinearMap
      (LinearEquiv.neg R).bijective (ν.toFun (j₂ x.1)).val).2 (ν.toFun (j₂ x.1)).span_eq_top

end UniqueUnit

section HalfSpace

open DoubleModels

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

/-- **The reflection reverses the orientations of Euclidean space.**  For an `R`-orientation `ν`
of `ℝⁿ` and the reflection `r : x₀ ↦ -x₀`, the induced map of local homology sends `ν_x` to
`-ν_(r x)`. -/
theorem ROrientation.map_reflect (ν : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (homologyAlong.map R (reflect n) (continuous_reflect n) (reflect_injective n) x n).hom
        (ν.toFun x).val = -(ν.toFun (reflect n x)).val :=
  ν.isLocallyConsistent.map_reflect x

omit [NeZero n] in
/-- Over a ring with `-1 ≠ 1`, for instance over the integers, a generator of the local homology
`H_n(W | w; R)` of an open subspace `W` of `ℝⁿ` differs from its negative. -/
theorem ne_neg_of_span_singleton_eq_top {W : Type} [TopologicalSpace W]
    (g : W → EuclideanSpace ℝ (Fin n)) (hg : IsOpenEmbedding g) (h2 : (-1 : R) ≠ 1) {w : W}
    {α : homologyAlong R ({w} : Set W) n} (hα : Submodule.span R {α} = ⊤) : α ≠ -α := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ (g w))
    finrank_euclideanSpace_fin
  have hgen := (span_singleton_apply_eq_top_iff
    (homologyAlong.map R g hg.continuous hg.injective w n).hom
    (homologyAlong.bijective_map R g hg w n) α).2 hα
  have hb := (span_singleton_eq_top_iff_bijective_smul h₀ _).1 hgen
  intro h
  refine neg_ne_self_of_bijective_smul hb h2 ?_
  rw [← map_neg]
  exact congrArg _ h.symm

omit [NeZero n] in
/-- Over a ring with `-1 ≠ 1`, for instance over the integers, the values of an `R`-orientation
of `ℝⁿ` differ from their negatives. -/
theorem ROrientation.val_ne_neg_val (h2 : (-1 : R) ≠ 1)
    (ν : ROrientation R n (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    (ν.toFun x).val ≠ -(ν.toFun x).val := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ x)
    finrank_euclideanSpace_fin
  have hb := (span_singleton_eq_top_iff_bijective_smul h₀ (ν.toFun x).val).1
    (ν.toFun x).span_eq_top
  exact fun h => neg_ne_self_of_bijective_smul hb h2 h.symm

/-- Euclidean space has an `R`-orientation, over every ring. -/
theorem ROrientation.nonempty_euclideanSpace (R : Type) [CommRing R] (n : ℕ) :
    Nonempty (ROrientation R n (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨μ, hb, hμ⟩ := homologyAlong.exists_isLocallyConsistent_euclideanSpace R n
  obtain ⟨o, -⟩ := ROrientation.exists_of_isLocallyConsistent μ
    (fun x => (span_singleton_eq_top_iff_bijective_smul (hb x) (μ x)).2 (hb x)) hμ
  exact ⟨o⟩

/-- A point of the closed half-space is a boundary point exactly when it lies on the bounding
hyperplane. -/
theorem mem_boundary_halfSpace_iff (y : EuclideanHalfSpace n) :
    y ∈ boundary n (EuclideanHalfSpace n) ↔ y.1 0 = 0 := by
  rw [boundary_halfSpace]
  rfl

/-- The interior of the closed half-space, as a manifold with boundary, is the open half-space:
its inclusion in Euclidean space is an open embedding. -/
theorem isOpenEmbedding_interior_halfSpace :
    IsOpenEmbedding ((fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have hr : range ((fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)) =
      {y | 0 < y 0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x.1.1 0 ≠ 0 := fun h0 => x.2 ((mem_boundary_halfSpace_iff x.1).2 h0)
      exact lt_of_le_of_ne x.1.2 (Ne.symm hx)
    · intro hy
      refine ⟨⟨⟨y, le_of_lt hy⟩, ?_⟩, rfl⟩
      rw [mem_compl_iff, boundary_halfSpace]
      exact ne_of_gt hy
  rw [hr]
  exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)

/-- The closed half-space has interior points. -/
theorem nonempty_interior_halfSpace : Nonempty ↥(boundary n (EuclideanHalfSpace n))ᶜ := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩⟩
  rw [mem_compl_iff, boundary_halfSpace]
  simp

/-- **The two copies of the open half-space in Euclidean space.**  Let `ν` be an `R`-orientation
of `ℝⁿ` and `α` a class of the local homology of the open half-space at a point `x`.  If the
inclusion carries `α` to `ν_x`, then the reflected inclusion carries `α` to `-ν_(r x)`. -/
theorem map_reflect_comp_halfSpace (ν : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (x : ↥(boundary n (EuclideanHalfSpace n))ᶜ)
    (α : homologyAlong R ({x} : Set ↥(boundary n (EuclideanHalfSpace n))ᶜ) n)
    (hc₁ : Continuous ((fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hi₁ : Function.Injective ((fun x : EuclideanHalfSpace n =>
      (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hc₂ : Continuous ((fun x : EuclideanHalfSpace n => reflect n x.1) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hi₂ : Function.Injective ((fun x : EuclideanHalfSpace n => reflect n x.1) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (h : (homologyAlong.map R _ hc₁ hi₁ x n).hom α = (ν.toFun x.1.1).val) :
    (homologyAlong.map R _ hc₂ hi₂ x n).hom α = -(ν.toFun (reflect n x.1.1)).val := by
  have h1 := homologyAlong.map_map R _ hc₁ hi₁ (reflect n) (continuous_reflect n)
    (reflect_injective n) x n α
  have h2 : (homologyAlong.map R _ hc₂ hi₂ x n).hom α =
      (homologyAlong.map R (reflect n) (continuous_reflect n) (reflect_injective n) x.1.1 n).hom
        ((homologyAlong.map R _ hc₁ hi₁ x n).hom α) := h1.symm
  rw [h2, h, ν.map_reflect]

/-- If the inclusion of the open half-space carries a class `α` to `-ν_x`, then the reflected
inclusion carries `α` to `ν_(r x)`. -/
theorem map_reflect_comp_halfSpace_of_neg (ν : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (x : ↥(boundary n (EuclideanHalfSpace n))ᶜ)
    (α : homologyAlong R ({x} : Set ↥(boundary n (EuclideanHalfSpace n))ᶜ) n)
    (hc₁ : Continuous ((fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hi₁ : Function.Injective ((fun x : EuclideanHalfSpace n =>
      (x.1 : EuclideanSpace ℝ (Fin n))) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hc₂ : Continuous ((fun x : EuclideanHalfSpace n => reflect n x.1) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (hi₂ : Function.Injective ((fun x : EuclideanHalfSpace n => reflect n x.1) ∘
      (Subtype.val : ↥(boundary n (EuclideanHalfSpace n))ᶜ → EuclideanHalfSpace n)))
    (h : (homologyAlong.map R _ hc₁ hi₁ x n).hom α = -(ν.toFun x.1.1).val) :
    (homologyAlong.map R _ hc₂ hi₂ x n).hom α = (ν.toFun (reflect n x.1.1)).val := by
  have h1 := homologyAlong.map_map R _ hc₁ hi₁ (reflect n) (continuous_reflect n)
    (reflect_injective n) x n α
  have h2 : (homologyAlong.map R _ hc₂ hi₂ x n).hom α =
      (homologyAlong.map R (reflect n) (continuous_reflect n) (reflect_injective n) x.1.1 n).hom
        ((homologyAlong.map R _ hc₁ hi₁ x n).hom α) := h1.symm
  rw [h2, h, map_neg, ν.map_reflect, neg_neg]

end HalfSpace

end TopManifold
