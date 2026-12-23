/-
Naturality of the face trace under diffeomorphisms that carry faces to faces.
-/
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.QuantumTrace.Naturality.Relabel
import Canon.Lemmas.QuantumTrace.Naturality.Transport
import Canon.Lemmas.QuantumTrace.Naturality.Triangle

/-!
# The face trace is natural

Let `j : S₁ → S₂` be an orientation-preserving diffeomorphism between two smoothly triangulated
surfaces which carries every face `f` of the first triangulation `lam₁` onto the face `τ f` of
the second one `lam₂`, moving the side `k` of `f` onto the side `k + r f` of `τ f`, the edges
corresponding through a bijection `σ`.  Then the face traces of the two triangulations
correspond: the face trace of `lam₂` at the image under `j` of a stated tangle is the image of
the face trace of `lam₁` at the tangle under the relabelling map
`Skein.ChekhovFock.relabel` of the Chekhov–Fock algebras.

The faces need not be matched in barycentric coordinates: a homeomorphism of the ideal triangle
for every face is allowed, which is what makes the statement usable for the comparison of a
smooth triangulation with the flat structure of its glued triangles, and for triangulations
that are isotopic to each other.

## Main results

* `Surface.IdealTriangulation.isBoundaryEdge_relabel_iff`,
  `Surface.IdealTriangulation.image_edgeSet_of_faceMap`: the edges correspond.
* `Skein.IsFaceTrace.coe_apply_mapEmbedding`: the naturality of the face trace.
-/

open Set Function MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v t v' t'

/-- An isomorphism of additive monoids commutes with sums over a set, finite or not. -/
theorem AddEquiv.map_finsum_mem_of_equiv {M N α : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (g : M ≃+ N) (f : α → M) (s : Set α) : g (∑ᶠ i ∈ s, f i) = ∑ᶠ i ∈ s, g (f i) := by
  rw [g.map_finsum]
  exact finsum_congr fun i => g.toAddMonoidHom.map_finsum_Prop _

namespace Surface.IdealTriangulation

variable {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂] {F₁ E₁ F₂ E₂ : Type*}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂} (σ : E₁ ≃ E₂)
  (τ : F₁ ≃ F₂) (r : F₁ → Fin 3) (hside : ∀ f k, lam₂.side (τ f) (k + r f) = σ (lam₁.side f k))

include hside in
/-- When the faces of `lam₂` are those of `lam₁` re-indexed through `τ`, with their sides
renumbered cyclically and their edges re-indexed through `σ`, the boundary edges of the two
triangulations correspond. -/
theorem isBoundaryEdge_relabel_iff (e : E₁) :
    lam₂.IsBoundaryEdge (σ e) ↔ lam₁.IsBoundaryEdge e := by
  let φ : F₁ × Fin 3 ≃ F₂ × Fin 3 :=
    { toFun := fun p => (τ p.1, p.2 + r p.1)
      invFun := fun p => (τ.symm p.1, p.2 - r (τ.symm p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  unfold IsBoundaryEdge
  rw [φ.bijective.existsUnique_iff]
  refine existsUnique_congr fun p => ?_
  change lam₂.side (τ p.1) (p.2 + r p.1) = σ e ↔ _
  rw [hside, σ.apply_eq_iff_eq]

include hside in
/-- **A map that carries faces to faces carries edges to edges.**  Let `j` carry every face `f`
of `lam₁` to the face `τ f` of `lam₂`, the two faces being matched by a homeomorphism `β f` of
the ideal triangle under which the side `k` corresponds to the side `k + r f`.  Then the image
under `j` of the edge `e` is the edge `σ e`. -/
theorem image_edgeSet_of_faceMap {j : S₁ → S₂} {β : F₁ → idealTriangle ≃ₜ idealTriangle}
    (hβ : ∀ f x, j (lam₁.faceMap f x) = lam₂.faceMap (τ f) (β f x))
    (hβside : ∀ (f : F₁) (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β f x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0) (e : E₁) :
    j '' lam₁.edgeSet e = lam₂.edgeSet (σ e) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, i, x, rfl, hx, rfl⟩, rfl⟩
    refine ⟨τ f, i + r f, β f x, hside f i, ?_, (hβ f x).symm⟩
    rw [add_right_comm]
    exact (hβside f (i + 2) x).1 hx
  · rintro ⟨g, i', x', hg, hx', rfl⟩
    obtain ⟨f, rfl⟩ := τ.surjective g
    obtain ⟨i, rfl⟩ : ∃ i, i' = i + r f := ⟨i' - r f, (sub_add_cancel i' (r f)).symm⟩
    refine ⟨lam₁.faceMap f ((β f).symm x'), ⟨f, i, (β f).symm x', ?_, ?_, rfl⟩, ?_⟩
    · rw [hside] at hg
      exact σ.injective hg
    · rw [hβside f (i + 2), (β f).apply_symm_apply, add_right_comm]
      exact hx'
    · rw [hβ, (β f).apply_symm_apply]

end Surface.IdealTriangulation

namespace Skein

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {S₁ S₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {F₁ : Type v} {E₁ : Type t} {F₂ : Type v'}
  {E₂ : Type t'} [Fintype F₁] [Fintype F₂] {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {T₁ : (CoarseStatedSkein o₁ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₁.side}
  {T₂ : (CoarseStatedSkein o₂ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₂.side}
  {j : S₁ → S₂} {k : S₂ → S₁}

/-- The naturality of the face trace, for a stated tangle that is vertically transverse to all
the interior edges of the first triangulation at once. -/
theorem IsFaceTrace.coe_apply_mapEmbedding_of_isJointlyVerticallyTransverse
    (hT₁ : IsFaceTrace w o₁ lam₁ T₁) (hT₂ : IsFaceTrace w o₂ lam₂ T₂) (σ : E₁ ≃ E₂)
    (τ : F₁ ≃ F₂) (r : F₁ → Fin 3)
    (hside : ∀ f i, lam₂.side (τ f) (i + r f) = σ (lam₁.side f i))
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k) (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, j (lam₁.faceMap f x) = lam₂.faceMap (τ f) (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0)
    {K : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) :
    (T₂ (op (CoarseStatedSkein.mk o₂ R _
        (K.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho')))) :
        ChekhovFock R w lam₂.side) =
      ChekhovFock.relabel w lam₁.side lam₂.side σ τ r hside
        (T₁ (op (CoarseStatedSkein.mk o₁ R _ K)) : ChekhovFock R w lam₁.side) := by
  obtain ⟨ρ₁, ψ, hρ₁, hψ, hform₁⟩ := hT₁
  obtain ⟨ρ₂, hρ₂, hform₂⟩ := hT₂.exists_faceSplit_eq hψ
  obtain ⟨hsm₁, hτ₀, χ₁, hχ₁, -, hsum₁⟩ := hρ₁
  obtain ⟨hsm₂, -, χ₂, hχ₂, -, hsum₂⟩ := hρ₂
  choose β hβ hβside using hface
  -- the diffeomorphism read on the model triangle, face by face
  choose b c hb1 hb2 hbs hcs hbo hco hcomm hbβ using fun f =>
    IsFaceMapFamily.exists_faceDiffeomorph hχ₁ hχ₂ hτ₀ hsm₁ hsm₂ h1 hj hk ho ho' f (τ f) (β f)
      (hβ f)
  have hbm : ∀ f, IsMarkedEmbedding ModelTriangle.orientation.{u} ModelTriangle.orientation.{u}
      ((𝓡∂ 2).boundary ModelTriangle.{u}) ((𝓡∂ 2).boundary ModelTriangle.{u}) (b f) := fun f =>
    .of_inverse (hb1 f) (hb2 f) (hbs f) (hcs f) (hbo f) (hco f)
  have hcm : ∀ f, IsMarkedEmbedding ModelTriangle.orientation.{u} ModelTriangle.orientation.{u}
      ((𝓡∂ 2).boundary ModelTriangle.{u}) ((𝓡∂ 2).boundary ModelTriangle.{u}) (c f) := fun f =>
    .of_inverse (hb2 f) (hb1 f) (hcs f) (hbs f) (hco f) (hbo f)
  have hjm : IsMarkedEmbedding o₁ o₂ ((𝓡∂ 2).boundary S₁) ((𝓡∂ 2).boundary S₂) j :=
    .of_inverse h1 h2 hj hk ho ho'
  have hkm : IsMarkedEmbedding o₂ o₁ ((𝓡∂ 2).boundary S₂) ((𝓡∂ 2).boundary S₁) k :=
    .of_inverse h2 h1 hk hj ho' ho
  choose B hB _ using fun f =>
    StatedSkein.exists_algEquiv_mapEmbedding (hbm f) (hcm f) (hb1 f) (hb2 f) R w⁻¹
  have hs : Function.Bijective (ModelTriangle.triangulation.{u}.side ()) :=
    ⟨side_unit_injective _, Finite.injective_iff_surjective.1 (side_unit_injective _)⟩
  -- the diffeomorphisms of the triangle rotate its sides
  have hsideb : ∀ (f : F₁) (i : Fin 3) (y : ModelTriangle.{u}),
      y ∈ ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () i) →
      b f y ∈ ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () (i + r f)) := by
    rintro f i _ ⟨u, i', x, hi', hx, rfl⟩
    obtain rfl : i' = i := hs.1 hi'
    rw [hbβ]
    refine faceMap_mem_edgeSet _ ?_
    rw [add_right_comm]
    exact (hβside f (i' + 2) x).1 hx
  have htt : ∀ (f : F₁) (x : StatedSkein ModelTriangle.orientation.{u} R w⁻¹),
      triangleTrace w ψ (B f x) = ChekhovFock.rotate w hs (r f) (triangleTrace w ψ x) :=
    fun f x => triangleTrace_mapEmbedding w (hbm f) (r f) (hsideb f) hψ
      (B := (B f).toAlgHom) (hB f) hs x
  -- the two sums over the lifts
  have hρ₁K := hsum₁ K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₁.range_cut).2 hK)
  have hK₂ : (K.mapEmbedding hjm).IsJointlyVerticallyTransverse
      fun e : {e : E₂ // ¬ lam₂.IsBoundaryEdge e} => lam₂.edgeSet e.1 := by
    let Φ : S₁ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S₂ := ⟨⟨j, k, h1, h2⟩, hj, hk⟩
    have hJ := StatedTangle.IsJointlyVerticallyTransverse.mapEmbedding_diffeomorph Φ
      (o := o₁) (o' := o₂) hjm hK
    refine hJ.of_range_subset ?_
    rintro _ ⟨⟨e₂, he₂⟩, rfl⟩
    refine ⟨⟨σ.symm e₂, ?_⟩, ?_⟩
    · rwa [← isBoundaryEdge_relabel_iff σ τ r hside, σ.apply_symm_apply]
    · change j '' lam₁.edgeSet (σ.symm e₂) = lam₂.edgeSet e₂
      rw [image_edgeSet_of_faceMap σ τ r hside hβ hβside, σ.apply_symm_apply]
  have hρ₂K := hsum₂ _ ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₂.range_cut).2 hK₂)
  rw [IsTriangularDecomposition.finsum_lifts_mapEmbedding τ h1 h2 hjm hkm hb1 hb2 hbm hcm hcomm K]
    at hρ₂K
  -- the action of the diffeomorphism on the tensor power over the faces
  set L : (⨂[R] _ : F₁, StatedSkein ModelTriangle.orientation.{u} R w⁻¹) ≃ₗ[R]
      ⨂[R] _ : F₂, StatedSkein ModelTriangle.orientation.{u} R w⁻¹ :=
    (PiTensorProduct.congr fun f => (B f).toLinearEquiv).trans
      (PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
        τ) with hL
  have hLt : ∀ v : F₁ → StatedSkein ModelTriangle.orientation.{u} R w⁻¹,
      L (PiTensorProduct.tprod R v) =
        PiTensorProduct.tprod R fun g => B (τ.symm g) (v (τ.symm g)) := fun v => by
    rw [hL, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, PiTensorProduct.reindex_tprod]
    rfl
  have hρ₂K' : ρ₂ (StatedSkein.mk o₂ R w⁻¹ (K.mapEmbedding hjm)) =
      L (ρ₁ (StatedSkein.mk o₁ R w⁻¹ K)) := by
    rw [hρ₂K, hρ₁K]
    refine Eq.trans ?_ (AddEquiv.map_finsum_mem_of_equiv L.toAddEquiv _ _).symm
    refine finsum_mem_congr rfl fun T₀ _ => ?_
    change _ = L (PiTensorProduct.tprod R fun f => StatedSkein.mk _ R w⁻¹ (T₀ f))
    rw [hLt]
    refine congrArg _ (funext fun g => ?_)
    rw [hB]
  -- the splitting map is injective
  apply ChekhovFock.faceSplit_injective w lam₂.side hs.1 lam₂.side_surjective
  rw [hform₂, hρ₂K', ChekhovFock.faceSplit_relabel w lam₁.side lam₂.side σ τ r hside hs, hform₁]
  generalize ρ₁ (StatedSkein.mk o₁ R w⁻¹ K) = z
  have hlin : PiTensorProduct.map (fun _ : F₂ => triangleTrace w ψ) ∘ₗ L.toLinearMap =
      (PiTensorProduct.reindex R
        (fun _ : F₁ => ChekhovFock R w ModelTriangle.triangulation.{u}.side) τ).toLinearMap ∘ₗ
        PiTensorProduct.map (fun f : F₁ => (ChekhovFock.rotate (R := R) w hs (r f)).toLinearMap) ∘ₗ
          PiTensorProduct.map (fun _ : F₁ => triangleTrace w ψ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, comp_apply,
      LinearEquiv.coe_coe]
    rw [hLt, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      PiTensorProduct.reindex_tprod]
    refine congrArg _ (funext fun g => ?_)
    exact htt _ _
  exact LinearMap.congr_fun hlin z

/-- **The face trace is natural under diffeomorphisms that carry faces to faces.**  Let `j` be
an orientation-preserving diffeomorphism, with inverse `k`, between two surfaces with the ideal
triangulations `lam₁` and `lam₂`, and suppose that `j` carries every face `f` of `lam₁` to the
face `τ f` of `lam₂`, the two faces being matched by a homeomorphism of the ideal triangle under
which the side `i` corresponds to the side `i + r f`, while the edges correspond through `σ`.
Then for face traces `T₁` of `lam₁` and `T₂` of `lam₂`, and every stated tangle `K` of the first
surface, the value of `T₂` at the class of the image of `K` under `j` is the image of the value
of `T₁` at the class of `K` under the relabelling map of the Chekhov–Fock algebras. -/
theorem IsFaceTrace.coe_apply_mapEmbedding
    (hT₁ : IsFaceTrace w o₁ lam₁ T₁) (hT₂ : IsFaceTrace w o₂ lam₂ T₂) (σ : E₁ ≃ E₂)
    (τ : F₁ ≃ F₂) (r : F₁ → Fin 3)
    (hside : ∀ f i, lam₂.side (τ f) (i + r f) = σ (lam₁.side f i))
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k) (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, j (lam₁.faceMap f x) = lam₂.faceMap (τ f) (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0)
    (K : StatedSurfaceTangle (𝓡∂ 2) S₁) :
    (T₂ (op (CoarseStatedSkein.mk o₂ R _
        (K.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho')))) :
        ChekhovFock R w lam₂.side) =
      ChekhovFock.relabel w lam₁.side lam₂.side σ τ r hside
        (T₁ (op (CoarseStatedSkein.mk o₁ R _ K)) : ChekhovFock R w lam₁.side) := by
  have hsm₁ : lam₁.IsSmooth (𝓡∂ 2) o₁ := by
    obtain ⟨ρ₁, ψ, hρ₁, -, -⟩ := hT₁
    exact hρ₁.1
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges hsm₁ K
  have e1 : CoarseStatedSkein.mk o₁ R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o₁ R (w⁻¹ ^ 2) K' :=
    TangleSkein.mk_eq_of_isotopicB _ _ _ _ _ hKK'
  have e2 : CoarseStatedSkein.mk o₂ R (w⁻¹ ^ 2)
        (K.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho')) =
      CoarseStatedSkein.mk o₂ R (w⁻¹ ^ 2)
        (K'.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho')) :=
    TangleSkein.mk_eq_of_isotopicB _ _ _ _ _ (hKK'.mapEmbedding _)
  rw [e1, e2]
  exact hT₁.coe_apply_mapEmbedding_of_isJointlyVerticallyTransverse hT₂ σ τ r hside h1 h2 hj hk
    ho ho' hface hK'

end Skein
