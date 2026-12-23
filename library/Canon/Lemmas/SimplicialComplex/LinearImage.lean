/-
The image of a simplicial complex under a linear map that is injective on its polyhedron.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite

/-!
# Linear images of simplicial complexes, and maps that are affine on each face

Let `Φ : E → F` be a linear map of real vector spaces.

* `Convex.exists_affineMap_leftInverse_of_injOn`: if `Φ` is injective on a convex set `C`, some
  affine map `F → E` inverts it on `C`.
* `Geometry.SimplicialComplex.imageOfInjOn`: if `Φ` is injective on the polyhedron of a complex
  `K`, the images of the faces of `K` are the faces of a complex in `F`, whose polyhedron is the
  image of the polyhedron of `K`.
* `Geometry.SimplicialComplex.continuous_of_forall_faces_exists_affineMap`: a map on the
  polyhedron of a finite complex that agrees with an affine map on the convex hull of each face
  is continuous, for Hausdorff vector topologies.

The file depends on Mathlib alone.
-/

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A linear map that is injective on a convex set `C` has an affine left inverse on `C`. -/
theorem Convex.exists_affineMap_leftInverse_of_injOn {C : Set E} (hC : Convex ℝ C)
    (Φ : E →ₗ[ℝ] F) (hΦ : InjOn Φ C) : ∃ g : F →ᵃ[ℝ] E, ∀ x ∈ C, g (Φ x) = x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨AffineMap.const ℝ F 0, fun x hx => absurd hx (notMem_empty x)⟩
  -- the span of the differences `x - c`, and its elements as multiples of differences in `C`
  let W : Submodule ℝ E := Submodule.span ℝ ((fun x => x - c) '' C)
  have hW : ∀ w ∈ W, ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ C, ∃ y ∈ C, w = t • (x - y) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨1, zero_le_one, x, hx, c, hc, (one_smul ℝ _).symm⟩
    | zero => exact ⟨0, le_rfl, c, hc, c, hc, (zero_smul ℝ _).symm⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨t₁, ht₁, x₁, hx₁, y₁, hy₁, rfl⟩ := h₁
      obtain ⟨t₂, ht₂, x₂, hx₂, y₂, hy₂, rfl⟩ := h₂
      rcases (add_nonneg ht₁ ht₂).eq_or_lt with h0 | hpos
      · have h1 : t₁ = 0 := le_antisymm ((le_add_of_nonneg_right ht₂).trans_eq h0.symm) ht₁
        have h2 : t₂ = 0 := le_antisymm ((le_add_of_nonneg_left ht₁).trans_eq h0.symm) ht₂
        exact ⟨0, le_rfl, c, hc, c, hc, by rw [h1, h2]; simp⟩
      · have hsum : t₁ / (t₁ + t₂) + t₂ / (t₁ + t₂) = 1 := by
          rw [← add_div, div_self hpos.ne']
        have e₁ : (t₁ + t₂) * (t₁ / (t₁ + t₂)) = t₁ := mul_div_cancel₀ t₁ hpos.ne'
        have e₂ : (t₁ + t₂) * (t₂ / (t₁ + t₂)) = t₂ := mul_div_cancel₀ t₂ hpos.ne'
        refine ⟨t₁ + t₂, hpos.le, _,
          hC hx₁ hx₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) hsum, _,
          hC hy₁ hy₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) hsum, ?_⟩
        simp only [smul_sub, smul_add, smul_smul, e₁, e₂]
        abel
    | smul a w _ h =>
      obtain ⟨t, ht, x, hx, y, hy, rfl⟩ := h
      rcases le_total 0 a with ha | ha
      · exact ⟨a * t, mul_nonneg ha ht, x, hx, y, hy, smul_smul a t _⟩
      · refine ⟨-a * t, mul_nonneg (neg_nonneg.2 ha) ht, y, hy, x, hx, ?_⟩
        rw [smul_smul, ← neg_sub x y, smul_neg, neg_mul, neg_smul, neg_neg]
  -- `Φ` is injective on that span, so it has a linear left inverse there
  have hker : LinearMap.ker (Φ ∘ₗ W.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    obtain ⟨t, -, x, hx, y, hy, hwt⟩ := hW w w.2
    have h0 : t • (Φ x - Φ y) = 0 := by
      have : Φ (w : E) = 0 := hw
      rwa [hwt, map_smul, map_sub] at this
    rcases smul_eq_zero.1 h0 with h | h
    · exact Subtype.ext (by rw [hwt, h, zero_smul]; rfl)
    · exact Subtype.ext (by rw [hwt, hΦ hx hy (sub_eq_zero.1 h), sub_self, smul_zero]; rfl)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨⟨fun y => (ψ (y - Φ c) : E) + c, W.subtype ∘ₗ ψ, fun p v => ?_⟩, fun x hx => ?_⟩
  · simp only [vadd_eq_add, LinearMap.comp_apply, Submodule.subtype_apply, add_sub_assoc, map_add,
      Submodule.coe_add, add_assoc]
  · have hxW : x - c ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
    have h := congrArg (fun l : W →ₗ[ℝ] W => ((l ⟨x - c, hxW⟩ : W) : E)) hψ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h
    show (ψ (Φ x - Φ c) : E) + c = x
    rw [← map_sub, h, sub_add_cancel]

namespace Geometry.SimplicialComplex

/-- The image of the complex `K` under a linear map `Φ` that is injective on the polyhedron of
`K`: its faces are the images of the faces of `K`. -/
def imageOfInjOn [DecidableEq F] (K : SimplicialComplex ℝ E) (Φ : E →ₗ[ℝ] F)
    (hΦ : InjOn Φ K.space) : SimplicialComplex ℝ F where
  faces := (fun s : Finset E => s.image Φ) '' K.faces
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).image Φ, fun u hu hne => ?_⟩
    obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hu
    exact ⟨s', K.down_closed hs hs' (Finset.image_nonempty.1 hne), rfl⟩
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := (convex_convexHull ℝ (s : Set E)).exists_affineMap_leftInverse_of_injOn Φ
      (hΦ.mono (K.convexHull_subset_space hs))
    have hgs : ∀ x ∈ s, g (Φ x) = x := fun x hx => hg x (subset_convexHull ℝ _ hx)
    have hmem : ∀ y : (s.image Φ : Finset F), g y ∈ s := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [hgs x hx]
      exact hx
    have hinj : Function.Injective fun y : (s.image Φ : Finset F) => (⟨g y, hmem y⟩ : s) := by
      intro y y' h
      exact Subtype.ext (by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.2
        obtain ⟨x', hx', hxy'⟩ := Finset.mem_image.1 y'.2
        have h' : g (y : F) = g (y' : F) := congrArg Subtype.val h
        rw [← hxy, ← hxy', hgs x hx, hgs x' hx'] at h'
        rw [← hxy, ← hxy', h'])
    exact AffineIndependent.of_comp g ((K.indep hs).comp_embedding ⟨_, hinj⟩)
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [Finset.coe_image, Finset.coe_image, ← Φ.image_convexHull, ← Φ.image_convexHull]
    rintro _ ⟨⟨x, hx, rfl⟩, x', hx', hxx'⟩
    obtain rfl := hΦ (K.convexHull_subset_space ht hx') (K.convexHull_subset_space hs hx) hxx'
    have h := K.inter_subset_convexHull hs ht ⟨hx, hx'⟩
    have hsub : Φ '' convexHull ℝ ((s : Set E) ∩ t) ⊆ convexHull ℝ (Φ '' s ∩ Φ '' t) := by
      rw [Φ.image_convexHull]
      exact convexHull_mono (image_inter_subset _ _ _)
    exact hsub (mem_image_of_mem Φ h)

variable [DecidableEq F] (K : SimplicialComplex ℝ E) (Φ : E →ₗ[ℝ] F) (hΦ : InjOn Φ K.space)

/-- The faces of the image complex are the images of the faces. -/
theorem mem_faces_imageOfInjOn {t : Finset F} :
    t ∈ (K.imageOfInjOn Φ hΦ).faces ↔ ∃ s ∈ K.faces, s.image Φ = t :=
  Iff.rfl

/-- The polyhedron of the image complex is the image of the polyhedron. -/
theorem space_imageOfInjOn : (K.imageOfInjOn Φ hΦ).space = Φ '' K.space := by
  ext y
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    rw [Finset.coe_image, ← Φ.image_convexHull] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact mem_image_of_mem Φ (K.convexHull_subset_space hs hx)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine ⟨s.image Φ, ⟨s, hs, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← Φ.image_convexHull]
    exact mem_image_of_mem Φ hxs

/-- The image of a complex with finitely many faces has finitely many faces. -/
theorem finite_faces_imageOfInjOn (hK : K.faces.Finite) : (K.imageOfInjOn Φ hΦ).faces.Finite :=
  hK.image _

end Geometry.SimplicialComplex

/-! ### Continuity of maps that are affine on each face -/

section Continuity

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- An affine map between real topological vector spaces, the source Hausdorff, is continuous
on the convex hull of a finite set, even if it is not continuous: the hull lies in a subspace of
finite dimension. -/
theorem AffineMap.continuousOn_convexHull_finset (g : E →ᵃ[ℝ] F) (s : Finset E) :
    ContinuousOn g (convexHull ℝ (s : Set E)) := by
  let V : Submodule ℝ E := Submodule.span ℝ (s : Set E)
  have hV : convexHull ℝ (s : Set E) ⊆ V := convexHull_min Submodule.subset_span V.convex
  have hlin : Continuous (g.linear ∘ₗ V.subtype) := LinearMap.continuous_of_finiteDimensional _
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (convexHull ℝ (s : Set E)).domRestrict g =
      fun x : convexHull ℝ (s : Set E) => (g.linear ∘ₗ V.subtype) ⟨x, hV x.2⟩ + g 0 := by
    funext x
    exact congrFun g.decomp x
  rw [heq]
  exact (hlin.comp (continuous_subtype_val.subtype_mk _)).add continuous_const

namespace Geometry.SimplicialComplex

/-- A map on a set `A` that is the polyhedron of a complex `T` with finitely many faces, and that
agrees on the convex hull of each face of `T` with an affine map, is continuous. -/
theorem continuous_of_forall_faces_exists_affineMap (T : SimplicialComplex ℝ E)
    (hT : T.faces.Finite) {A : Set E} (hA : T.space = A) (f : A → F)
    (hf : ∀ s ∈ T.faces, ∃ g : E →ᵃ[ℝ] F,
      ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = g x) :
    Continuous f := by
  have : Finite T.faces := hT.to_subtype
  refine (locallyFinite_of_finite fun s : T.faces =>
    (Subtype.val : A → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    have hx : (x : E) ∈ T.space := by
      rw [hA]
      exact x.2
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · intro s
    exact ((s : Finset E).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
      continuous_subtype_val
  · intro s
    obtain ⟨g, hg⟩ := hf s s.2
    exact ((g.continuousOn_convexHull_finset s).comp continuous_subtype_val.continuousOn
      fun _ hx => hx).congr fun x hx => hg x hx

end Geometry.SimplicialComplex

end Continuity
