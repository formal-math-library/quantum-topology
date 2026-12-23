/-
Naturality of the triangular decomposition of stated skein algebras under diffeomorphisms that
carry faces to faces.
-/
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace

/-!
# The triangular decomposition is natural

Let the surface `S₁` be cut into copies of a surface `D₁` by maps `χ₁ f : D₁ → S₁` and the
surface `S₂` into copies of `D₂` by maps `χ₂ g : D₂ → S₂`, and let a diffeomorphism
`j : S₁ → S₂` carry the pieces of the first cut to the pieces of the second:
`χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for a bijection `τ` of the indices and diffeomorphisms `b f` from
`D₁` onto `D₂`.  Then the cuts of `S₂` are the images of the cuts of `S₁`, and two homomorphisms
`ρ₁`, `ρ₂` that are given by the state sums of the two cuts are intertwined by the
isomorphisms of stated skein algebras induced by `j` and by the `b f`.

For two smoothly triangulated surfaces and an orientation-preserving diffeomorphism between them
which carries every face of the first triangulation onto a face of the second one, this says
that the triangular decompositions of the two stated skein algebras correspond.  The faces need
not be matched in barycentric coordinates, and the two triangulations may be read on two
different ideal triangles.  In particular one of the two decompositions is injective if the
other one is: this is how injectivity is carried from the glued space of the triangles of a
triangulation, with its flat structure, to the triangulated surface itself.

## Main results

* `Skein.IsTriangularDecomposition.range_cut_subset_range_image`: the cuts correspond.
* `Skein.IsTriangularDecomposition.StateSum.apply_mk_mapEmbedding`: the state sum of the image
  of a stated tangle, as a sum over the lifts of the tangle.
* `Skein.IsTriangularDecomposition.StateSum.apply_mk_mapEmbedding_eq_reindex`: two state sum
  homomorphisms are intertwined by the isomorphisms of the pieces and the re-indexing of the
  tensor factors.
* `Skein.IsTriangularDecomposition.exists_algEquiv_apply_mk_mapEmbedding`: the triangular
  decompositions of two smoothly triangulated surfaces related by a diffeomorphism that carries
  faces to faces are intertwined by isomorphisms of the stated skein algebras of the triangles,
  one for every face, and the re-indexing of the tensor factors.
* `Skein.IsTriangularDecomposition.injective_of_faceMap`: injectivity of the triangular
  decomposition passes through such a diffeomorphism.
-/

open Set Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Skein

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ D₁ D₂ : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace D₁] [ChartedSpace H D₁] [IsManifold I ∞ D₁]
  [TopologicalSpace D₂] [ChartedSpace H D₂] [IsManifold I ∞ D₂]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o₁' : Manifold.Orientation I D₁} {o₂' : Manifold.Orientation I D₂} {F₁ F₂ : Type*}
  {χ₁ : F₁ → D₁ → S₁} {χ₂ : F₂ → D₂ → S₂}
  (τ : F₁ ≃ F₂) {j : S₁ → S₂} {k : S₂ → S₁} {b : F₁ → D₁ → D₂} {c : F₁ → D₂ → D₁}
  {R : Type*} [CommRing R] {r : Rˣ}

omit [FiniteDimensional ℝ E] in
/-- **The cuts of the second surface are the images of the cuts of the first.**  Let a map `j`
carry the pieces of a cut of `S₁` to the pieces of a cut of `S₂`: `χ₂ (τ f) ∘ b f = j ∘ χ₁ f`
for diffeomorphisms `b f` from the model `D₁` of the pieces of the first cut onto the model `D₂`
of the pieces of the second one, with inverses `c f`.  Then every cut of `S₂`, the image under
some `χ₂ g` of a boundary component of `D₂` that does not go to the boundary, is the image under
`j` of a cut of `S₁`. -/
theorem IsTriangularDecomposition.range_cut_subset_range_image
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hc : ∀ f, IsMarkedEmbedding o₂' o₁' (I.boundary D₂) (I.boundary D₁) (c f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y)) :
    (range fun e : {e : F₂ × D₂ // e.2 ∈ I.boundary D₂ ∧ χ₂ e.1 e.2 ∉ I.boundary S₂} =>
        χ₂ e.1.1 '' connectedComponentIn (I.boundary D₂) e.1.2) ⊆
      range fun e : {e : F₁ × D₁ // e.2 ∈ I.boundary D₁ ∧ χ₁ e.1 e.2 ∉ I.boundary S₁} =>
        j '' (χ₁ e.1.1 '' connectedComponentIn (I.boundary D₁) e.1.2) := by
  rintro _ ⟨⟨⟨g, y'⟩, hy', hg⟩, rfl⟩
  obtain ⟨f, rfl⟩ := τ.surjective g
  have hy : c f y' ∈ I.boundary D₁ := (hc f).boundary _ hy'
  have hf : χ₁ f (c f y') ∉ I.boundary S₁ := fun h => hg (by
    have h3 := hj.boundary _ h
    rwa [← hcomm, hb2] at h3)
  refine ⟨⟨(f, c f y'), hy, hf⟩, ?_⟩
  let e : D₁ ≃ₜ D₂ :=
    ⟨⟨b f, c f, hb1 f, hb2 f⟩, (hb f).contMDiff.continuous, (hc f).contMDiff.continuous⟩
  have himg : e '' I.boundary D₁ = I.boundary D₂ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hb f).boundary x hx
    · intro hz
      exact ⟨c f z, (hc f).boundary z hz, hb2 f z⟩
  have hcc : b f '' connectedComponentIn (I.boundary D₁) (c f y') =
      connectedComponentIn (I.boundary D₂) y' := by
    have h3 := e.image_connectedComponentIn hy
    rw [himg] at h3
    have h4 : e (c f y') = y' := hb2 f y'
    rw [h4] at h3
    exact h3
  change j '' (χ₁ f '' connectedComponentIn (I.boundary D₁) (c f y')) =
    χ₂ (τ f) '' connectedComponentIn (I.boundary D₂) y'
  rw [← hcc, image_image, image_image]
  exact image_congr fun y _ => (hcomm f y).symm

variable {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o₁' R r}
  {ρ₂ : StatedSkein o₂ R r →ₐ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r}

/-- **The state sum of the image of a stated tangle.**  Let a diffeomorphism `j`, with inverse
`k`, carry the pieces of a cut of `S₁` to the pieces of a cut of `S₂`:
`χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for diffeomorphisms `b f` from the model `D₁` of the pieces of the
first cut onto the model `D₂` of the pieces of the second one, with inverses `c f`; and let `ρ₂`
be given by the state sum of the second cut.  Then for a stated tangle `K` of `S₁` that is
vertically transverse to all the cuts of `S₁` at once, the value of `ρ₂` at the class of the
image of `K` under `j` is the sum, over the lifts of `K` to the pieces of the first cut, of the
tensor product of the classes of the images of the pieces under the `b f`. -/
theorem IsTriangularDecomposition.StateSum.apply_mk_mapEmbedding
    (hρ₂ : IsTriangularDecomposition.StateSum χ₂ ρ₂) (h1 : ∀ x, k (j x) = x)
    (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hk : IsMarkedEmbedding o₂ o₁ (I.boundary S₂) (I.boundary S₁) k)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hc : ∀ f, IsMarkedEmbedding o₂' o₁' (I.boundary D₂) (I.boundary D₁) (c f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y)) {K : StatedSurfaceTangle I S₁}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : F₁ × D₁ // e.2 ∈ I.boundary D₁ ∧ χ₁ e.1 e.2 ∉ I.boundary S₁} =>
        χ₁ e.1.1 '' connectedComponentIn (I.boundary D₁) e.1.2) :
    ρ₂ (StatedSkein.mk o₂ R r (K.mapEmbedding hj)) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ₁ K,
        PiTensorProduct.tprod R fun g =>
          StatedSkein.mk o₂' R r ((T₀ (τ.symm g)).mapEmbedding (hb (τ.symm g))) := by
  let Φ : S₁ ≃ₘ^∞⟮I, I⟯ S₂ := ⟨⟨j, k, h1, h2⟩, hj.contMDiff, hk.contMDiff⟩
  have hJ := StatedTangle.IsJointlyVerticallyTransverse.mapEmbedding_diffeomorph Φ
    (o := o₁) (o' := o₂) hj hK
  rw [hρ₂.2 _ (hJ.of_range_subset
    (IsTriangularDecomposition.range_cut_subset_range_image τ hj hb1 hb2 hb hc hcomm))]
  exact IsTriangularDecomposition.finsum_lifts_mapEmbedding τ h1 h2 hj hk hb1 hb2 hb hc hcomm K _

/-- **Two state sum homomorphisms are intertwined by a diffeomorphism that carries pieces to
pieces.**  Let a diffeomorphism `j`, with inverse `k`, carry the pieces of a cut of `S₁` to the
pieces of a cut of `S₂`: `χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for diffeomorphisms `b f` from the model
`D₁` of the pieces of the first cut onto the model `D₂` of the pieces of the second one, with
inverses `c f`; let `ρ₁` and `ρ₂` be given by the state sums of the two cuts, and let `B f` be
linear isomorphisms of the stated skein modules of the two models which send the class of every
stated tangle to the class of its image under `b f`.  Then for every stated tangle `K` of `S₁`
that is vertically transverse to all the cuts of `S₁` at once, the value of `ρ₂` at the class
of the image of `K` under `j` is obtained from the value of `ρ₁` at the class of `K` by
applying `B f` in the factor of every piece `f` and re-indexing the factors through `τ`. -/
theorem IsTriangularDecomposition.StateSum.apply_mk_mapEmbedding_eq_reindex
    (hρ₁ : IsTriangularDecomposition.StateSum χ₁ ρ₁)
    (hρ₂ : IsTriangularDecomposition.StateSum χ₂ ρ₂) (h1 : ∀ x, k (j x) = x)
    (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hk : IsMarkedEmbedding o₂ o₁ (I.boundary S₂) (I.boundary S₁) k)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hc : ∀ f, IsMarkedEmbedding o₂' o₁' (I.boundary D₂) (I.boundary D₁) (c f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y))
    {B : F₁ → StatedSkein o₁' R r ≃ₗ[R] StatedSkein o₂' R r}
    (hB : ∀ (f : F₁) (T : StatedSurfaceTangle I D₁),
      B f (StatedSkein.mk o₁' R r T) = StatedSkein.mk o₂' R r (T.mapEmbedding (hb f)))
    {K : StatedSurfaceTangle I S₁}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : F₁ × D₁ // e.2 ∈ I.boundary D₁ ∧ χ₁ e.1 e.2 ∉ I.boundary S₁} =>
        χ₁ e.1.1 '' connectedComponentIn (I.boundary D₁) e.1.2) :
    ρ₂ (StatedSkein.mk o₂ R r (K.mapEmbedding hj)) =
      PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R r) τ
        (PiTensorProduct.congr B (ρ₁ (StatedSkein.mk o₁ R r K))) := by
  set L : (⨂[R] _ : F₁, StatedSkein o₁' R r) ≃ₗ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r :=
    (PiTensorProduct.congr B).trans
      (PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R r) τ) with hL
  have hLt : ∀ v : F₁ → StatedSkein o₁' R r,
      L (PiTensorProduct.tprod R v) =
        PiTensorProduct.tprod R fun g => B (τ.symm g) (v (τ.symm g)) := fun v => by
    rw [hL, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, PiTensorProduct.reindex_tprod]
  change _ = L (ρ₁ (StatedSkein.mk o₁ R r K))
  rw [hρ₂.apply_mk_mapEmbedding τ h1 h2 hj hk hb1 hb2 hb hc hcomm hK, hρ₁.2 K hK]
  refine Eq.trans ?_ (AddEquiv.map_finsum_mem_of_equiv L.toAddEquiv _ _).symm
  refine finsum_mem_congr rfl fun T₀ _ => ?_
  change _ = L (PiTensorProduct.tprod R fun f => StatedSkein.mk _ R r (T₀ f))
  rw [hLt]
  refine congrArg _ (funext fun g => ?_)
  rw [hB]

end Cut

section Triangulation

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {r : Rˣ}
  {S₁ S₂ D₁ D₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace D₁] [ChartedSpace (EuclideanHalfSpace 2) D₁]
  [IsManifold (𝓡∂ 2) ∞ D₁] [TopologicalSpace D₂] [ChartedSpace (EuclideanHalfSpace 2) D₂]
  [IsManifold (𝓡∂ 2) ∞ D₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o₁' : Manifold.Orientation (𝓡∂ 2) D₁}
  {o₂' : Manifold.Orientation (𝓡∂ 2) D₂} {F₁ E₁ F₂ E₂ : Type*}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {τ₁ : IdealTriangulation D₁ Unit (Fin 3)} {τ₂ : IdealTriangulation D₂ Unit (Fin 3)}
  {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o₁' R r}
  {ρ₂ : StatedSkein o₂ R r →ₐ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r}
  {j : S₁ → S₂} {k : S₂ → S₁}

/-- **The triangular decomposition is natural under diffeomorphisms that carry faces to
faces.**  Let `j` be an orientation-preserving diffeomorphism, with inverse `k`, between two
surfaces with the smooth ideal triangulations `lam₁` and `lam₂`, and suppose that `j` carries
every face `f` of `lam₁` to the face `σ f` of `lam₂`, the two faces being matched by a
homeomorphism `β f` of the ideal triangle.  Let `ρ₁` and `ρ₂` be the triangular decompositions
of the stated skein algebras for `lam₁` and `lam₂`, read on two ideal triangles `D₁` and `D₂`.
Then there are diffeomorphisms `b f` from `D₁` onto `D₂`, one for every face, which are the
`β f` read through the parametrisations of the two triangles, and isomorphisms `B f` of the
stated skein algebras of the two triangles, sending the class of every stated tangle to the
class of its image under `b f`, such that the value of `ρ₂` at the class of the image under `j`
of a stated tangle `K` is obtained from the value of `ρ₁` at the class of `K` by applying `B f`
in the factor of every face `f` and re-indexing the factors through `σ`. -/
theorem IsTriangularDecomposition.exists_algEquiv_apply_mk_mapEmbedding
    (hρ₁ : IsTriangularDecomposition lam₁ τ₁ ρ₁) (hρ₂ : IsTriangularDecomposition lam₂ τ₂ ρ₂)
    (σ : F₁ ≃ F₂) (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k)
    (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (β : F₁ → idealTriangle ≃ₜ idealTriangle)
    (hβ : ∀ f x, j (lam₁.faceMap f x) = lam₂.faceMap (σ f) (β f x)) :
    ∃ (b : F₁ → D₁ → D₂)
      (hb : ∀ f, IsMarkedEmbedding o₁' o₂' ((𝓡∂ 2).boundary D₁) ((𝓡∂ 2).boundary D₂) (b f))
      (B : F₁ → StatedSkein o₁' R r ≃ₐ[R] StatedSkein o₂' R r),
      (∀ f x, b f (τ₁.faceMap () x) = τ₂.faceMap () (β f x)) ∧
      (∀ (f : F₁) (T : StatedSurfaceTangle (𝓡∂ 2) D₁),
        B f (StatedSkein.mk o₁' R r T) = StatedSkein.mk o₂' R r (T.mapEmbedding (hb f))) ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S₁,
        ρ₂ (StatedSkein.mk o₂ R r
            (K.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho'))) =
          PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R r) σ
            (PiTensorProduct.congr (fun f => (B f).toLinearEquiv)
              (ρ₁ (StatedSkein.mk o₁ R r K))) := by
  obtain ⟨hsm₁, hτ₁, χ₁, hχ₁, hsum₁⟩ := hρ₁
  obtain ⟨hsm₂, hτ₂, χ₂, hχ₂, hsum₂⟩ := hρ₂
  -- the two triangles are matched by a diffeomorphism
  obtain ⟨δ, δ', hδ1, hδ2, hδm, hδm', hδf, -⟩ := exists_markedEmbedding_pair hτ₁ hτ₂ ()
    (side_unit_injective τ₁) () (side_unit_injective τ₂)
  -- the faces of the second triangulation read on the first triangle
  have hχ₂' : lam₂.IsFaceMapFamily τ₁ fun f y => χ₂ f (δ y) := fun f x => by
    change χ₂ f (δ (τ₁.faceMap () x)) = _
    rw [hδf, hχ₂ f x]
  -- the diffeomorphism read on the first triangle, face by face
  choose b c hb1 hb2 hbs hcs hbo hco hcomm hbβ using fun f =>
    IsFaceMapFamily.exists_faceDiffeomorph hχ₁ hχ₂' hτ₁ hsm₁ hsm₂ h1 hj hk ho ho' f (σ f) (β f)
      (hβ f)
  have hjm : IsMarkedEmbedding o₁ o₂ ((𝓡∂ 2).boundary S₁) ((𝓡∂ 2).boundary S₂) j :=
    .of_inverse h1 h2 hj hk ho ho'
  have hkm : IsMarkedEmbedding o₂ o₁ ((𝓡∂ 2).boundary S₂) ((𝓡∂ 2).boundary S₁) k :=
    .of_inverse h2 h1 hk hj ho' ho
  have hbm : ∀ f, IsMarkedEmbedding o₁' o₂' ((𝓡∂ 2).boundary D₁) ((𝓡∂ 2).boundary D₂)
      fun y => δ (b f y) := fun f =>
    .of_inverse (k := fun z => c f (δ' z)) (fun y => by simp [hδ1, hb1]) (fun z => by
      simp [hδ2, hb2]) (hδm.contMDiff.comp (hbs f)) ((hcs f).comp hδm'.contMDiff)
      (Manifold.Orientation.Preserves.comp hδm.preserves (hbo f)
        (hδm.contMDiff.mdifferentiable (by simp)) ((hbs f).mdifferentiable (by simp)))
      (Manifold.Orientation.Preserves.comp (hco f) hδm'.preserves
        ((hcs f).mdifferentiable (by simp)) (hδm'.contMDiff.mdifferentiable (by simp)))
  have hcm : ∀ f, IsMarkedEmbedding o₂' o₁' ((𝓡∂ 2).boundary D₂) ((𝓡∂ 2).boundary D₁)
      fun z => c f (δ' z) := fun f =>
    .of_inverse (k := fun y => δ (b f y)) (fun z => by simp [hδ2, hb2]) (fun y => by
      simp [hδ1, hb1]) ((hcs f).comp hδm'.contMDiff) (hδm.contMDiff.comp (hbs f))
      (Manifold.Orientation.Preserves.comp (hco f) hδm'.preserves
        ((hcs f).mdifferentiable (by simp)) (hδm'.contMDiff.mdifferentiable (by simp)))
      (Manifold.Orientation.Preserves.comp hδm.preserves (hbo f)
        (hδm.contMDiff.mdifferentiable (by simp)) ((hbs f).mdifferentiable (by simp)))
  choose B hB _ using fun f =>
    StatedSkein.exists_algEquiv_mapEmbedding (hbm f) (hcm f) (fun y => by simp [hδ1, hb1])
      (fun z => by simp [hδ2, hb2]) R r
  refine ⟨fun f y => δ (b f y), hbm, B, fun f x => ?_, hB, fun K => ?_⟩
  · change δ (b f (τ₁.faceMap () x)) = _
    rw [hbβ, hδf]
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges hsm₁ K
  rw [StatedSkein.mk_eq_of_isotopic hKK', StatedSkein.mk_eq_of_isotopic (hKK'.mapEmbedding hjm)]
  exact hsum₁.apply_mk_mapEmbedding_eq_reindex σ hsum₂ h1 h2 hjm hkm
    (b := fun f y => δ (b f y)) (c := fun f z => c f (δ' z)) (fun f y => by simp [hδ1, hb1])
    (fun f z => by simp [hδ2, hb2]) hbm hcm hcomm (B := fun f => (B f).toLinearEquiv) hB
    ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₁.range_cut).2 hK')

/-- **Injectivity of the triangular decomposition passes through a diffeomorphism that carries
faces to faces.**  Let `j` be an orientation-preserving diffeomorphism, with inverse `k`,
between two surfaces with the smooth ideal triangulations `lam₁` and `lam₂`, which carries every
face `f` of `lam₁` to the face `σ f` of `lam₂`, the two faces being matched by a homeomorphism of
the ideal triangle.  If the triangular decomposition of the stated skein algebra for `lam₁` is
injective, then so is the one for `lam₂`; the two may be read on two different ideal
triangles. -/
theorem IsTriangularDecomposition.injective_of_faceMap
    (hρ₁ : IsTriangularDecomposition lam₁ τ₁ ρ₁) (hρ₂ : IsTriangularDecomposition lam₂ τ₂ ρ₂)
    (σ : F₁ ≃ F₂) (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k)
    (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      ∀ x, j (lam₁.faceMap f x) = lam₂.faceMap (σ f) (β x))
    (hinj : Injective ρ₁) : Injective ρ₂ := by
  choose β hβ using hface
  obtain ⟨-, -, B, -, -, hL⟩ :=
    hρ₁.exists_algEquiv_apply_mk_mapEmbedding hρ₂ σ h1 h2 hj hk ho ho' β hβ
  set L : (⨂[R] _ : F₁, StatedSkein o₁' R r) ≃ₗ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r :=
    (PiTensorProduct.congr fun f => (B f).toLinearEquiv).trans
      (PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R r) σ)
  have hjm : IsMarkedEmbedding o₁ o₂ ((𝓡∂ 2).boundary S₁) ((𝓡∂ 2).boundary S₂) j :=
    .of_inverse h1 h2 hj hk ho ho'
  have hkm : IsMarkedEmbedding o₂ o₁ ((𝓡∂ 2).boundary S₂) ((𝓡∂ 2).boundary S₁) k :=
    .of_inverse h2 h1 hk hj ho' ho
  obtain ⟨J, hJ, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding hjm hkm h1 h2 R r
  have key : ρ₂.toLinearMap ∘ₗ J.toLinearMap = L.toLinearMap ∘ₗ ρ₁.toLinearMap :=
    LinearMap.ext_on_range (StatedSkein.span_range_mk o₁ R r) fun K => by
      change ρ₂ (J (StatedSkein.mk o₁ R r K)) = L (ρ₁ (StatedSkein.mk o₁ R r K))
      rw [hJ]
      exact hL K
  intro y y' hyy'
  obtain ⟨x, rfl⟩ := J.surjective y
  obtain ⟨x', rfl⟩ := J.surjective y'
  have h3 : L (ρ₁ x) = L (ρ₁ x') :=
    (LinearMap.congr_fun key x).symm.trans (hyy'.trans (LinearMap.congr_fun key x'))
  rw [hinj (L.injective h3)]

end Triangulation

end Skein
