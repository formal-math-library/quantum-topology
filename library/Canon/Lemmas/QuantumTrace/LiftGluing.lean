/-
The lifts of a stated tangle to the faces of a glued triangulated surface.
-/
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Skein.GluingFinite
import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Skein.Splitting

/-!
# Lifts to the faces of a glued triangulated surface

Let the triangulated surface `(S, lam)` be glued from `(S₁, lam₁)` and `(S₂, lam₂)` along a
boundary edge of each (`Surface.IdealTriangulation.Gluing`), or from `(S₁, lam₁)` by gluing two
of its boundary edges (`Surface.IdealTriangulation.SelfGluing`), and let the faces of the
triangulations be read on one ideal triangle `D` (`Surface.IdealTriangulation.IsFaceMapFamily`).
A stated tangle `K` of `S` that is cut along the glued edge can be lifted to the faces of `lam`
at once, or first be cut into pieces and the pieces be lifted to the faces of `lam₁` and `lam₂`.
This file shows that the two procedures give the same families of stated tangles of the
triangle, and hence the same state sums: the sum over the lifts of `K` to the faces of `lam` of
the tensor product over the faces is the sum, over the pieces of `K` with compatible states, of
the tensor product of the state sums of the pieces, under the identification of the tensor
powers over the faces (`Surface.IdealTriangulation.Gluing.faceTensorEquiv`,
`Surface.IdealTriangulation.SelfGluing.faceTensorEquiv`).  The tangles are cut as they stand; no
isotopy and no transversality occur.

## Main results

* `Surface.IdealTriangulation.IsFaceMapFamily.exists_eq`,
  `Surface.IdealTriangulation.IsFaceMapFamily.mem_boundary_of_mem_boundary`: the characteristic
  maps of the faces cover the surface and send only boundary points of the triangle to boundary
  points.
* `Surface.IdealTriangulation.Gluing.isFaceLift_of_isGluing`,
  `Surface.IdealTriangulation.Gluing.exists_isGluing_of_isFaceLift`,
  `Surface.IdealTriangulation.Gluing.faceTensorEquiv_finsum_lifts`: lifts of lifts for a gluing
  of two surfaces, and the identity of state sums.
* `Surface.IdealTriangulation.SelfGluing.isFaceLift_of_isSelfGluing`,
  `Surface.IdealTriangulation.SelfGluing.exists_isSelfGluing_of_isFaceLift`,
  `Surface.IdealTriangulation.SelfGluing.faceTensorEquiv_finsum_lifts`: the same for a
  self-gluing.
-/

open scoped Manifold ContDiff TensorProduct
open Set

universe u v w

namespace Surface.IdealTriangulation

open Skein

variable {S₁ S₂ S D : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {χ₁ : F₁ → D → S₁} {χ₂ : F₂ → D → S₂} {χ : F → D → S}

/-! ### The characteristic maps of the faces -/

omit [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) D] in
/-- The characteristic maps of the faces cover the surface. -/
theorem IsFaceMapFamily.exists_eq (h : lam.IsFaceMapFamily τ χ) (x : S) : ∃ f d, χ f d = x := by
  obtain ⟨f, y, rfl⟩ := lam.exists_faceMap_eq x
  exact ⟨f, τ.faceMap () y, h f y⟩

/-- A point of the triangle that the characteristic map of a face sends to the boundary of the
surface is a boundary point of the triangle. -/
theorem IsFaceMapFamily.mem_boundary_of_mem_boundary (h : lam.IsFaceMapFamily τ χ) {f : F}
    {d : D} (hd : χ f d ∈ (𝓡∂ 2).boundary S) : d ∈ (𝓡∂ 2).boundary D := by
  obtain ⟨y, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h f y] at hd
  obtain ⟨e, -, he⟩ := mem_boundary_iff.1 hd
  have hpos : ¬ ∀ i, 0 < (y : Fin 3 → ℝ) i := fun hpos =>
    lam.faceMap_notMem_edgeSet_of_pos hpos e he
  obtain ⟨i, hi⟩ := not_forall.1 hpos
  have hi0 : (y : Fin 3 → ℝ) i = 0 := le_antisymm (not_lt.1 hi) (idealTriangle_nonneg y.2 i)
  rw [mem_boundary_unit_iff]
  refine ⟨i + 1, y, ?_, rfl⟩
  have hi3 : i + 1 + 2 = i := by
    fin_cases i <;> rfl
  rw [hi3]
  exact hi0

/-! ### A gluing of two triangulated surfaces -/

section Gluing

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) D] in
/-- The characteristic map of a face of the first surface, followed by the first inclusion, is
the characteristic map of the corresponding face of the glued surface. -/
theorem Gluing.faceMapFamily_map₁ (G : Gluing lam₁ lam₂ lam) (h₁ : lam₁.IsFaceMapFamily τ χ₁)
    (h : lam.IsFaceMapFamily τ χ) (f : F₁) (d : D) : χ (G.faceMap₁ f) d = G.map₁ (χ₁ f d) := by
  obtain ⟨y, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h, h₁, G.map₁_faceMap]

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) D] in
/-- The characteristic map of a face of the second surface, followed by the second inclusion, is
the characteristic map of the corresponding face of the glued surface. -/
theorem Gluing.faceMapFamily_map₂ (G : Gluing lam₁ lam₂ lam) (h₂ : lam₂.IsFaceMapFamily τ χ₂)
    (h : lam.IsFaceMapFamily τ χ) (f : F₂) (d : D) : χ (G.faceMap₂ f) d = G.map₂ (χ₂ f d) := by
  obtain ⟨y, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h, h₂, G.map₂_faceMap]

/-- The faces of a surface glued from two triangulated surfaces are the faces of the two
surfaces. -/
noncomputable def Gluing.faceEquiv (G : Gluing lam₁ lam₂ lam) : F₁ ⊕ F₂ ≃ F :=
  Equiv.ofBijective (Sum.elim G.faceMap₁ G.faceMap₂) G.faceMap_bijective

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
@[simp]
theorem Gluing.faceEquiv_symm_faceMap₁ (G : Gluing lam₁ lam₂ lam) (f : F₁) :
    G.faceEquiv.symm (G.faceMap₁ f) = Sum.inl f :=
  G.faceEquiv.symm_apply_eq.2 rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
@[simp]
theorem Gluing.faceEquiv_symm_faceMap₂ (G : Gluing lam₁ lam₂ lam) (f : F₂) :
    G.faceEquiv.symm (G.faceMap₂ f) = Sum.inr f :=
  G.faceEquiv.symm_apply_eq.2 rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A family indexed by the faces of the glued surface is given by its restrictions to the
faces of the two surfaces. -/
theorem Gluing.sumElim_comp_faceEquiv_symm (G : Gluing lam₁ lam₂ lam) {α : Type*} (c : F → α) :
    Sum.elim (c ∘ G.faceMap₁) (c ∘ G.faceMap₂) ∘ G.faceEquiv.symm = c := by
  funext f
  obtain ⟨x, rfl⟩ := G.faceEquiv.surjective f
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

variable {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
  {T₀ : F → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ}

/-- **Lifts of the pieces form a lift.**  If the stated tangle `K` of the glued surface is glued
from `L₁` and `L₂`, a family of stated tangles of the triangle indexed by the faces of the glued
surface whose restrictions to the faces of the two surfaces are lifts of `L₁` and of `L₂` is a
lift of `K`. -/
theorem Gluing.isFaceLift_of_isGluing (G : Gluing lam₁ lam₂ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h₂ : lam₂.IsFaceMapFamily τ χ₂)
    (h : lam.IsFaceMapFamily τ χ) {L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ}
    {L₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) ℤˣ} (hK : K.IsGluing G.map₁ G.map₂ L₁ L₂)
    (hT₁ : StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ G.faceMap₁))
    (hT₂ : StatedTangle.IsFaceLift χ₂ L₂ (T₀ ∘ G.faceMap₂)) : StatedTangle.IsFaceLift χ K T₀ :=
  hK.isFaceLift_of_pieces (exists_faceMap G) (G.faceMapFamily_map₁ h₁ h)
    (G.faceMapFamily_map₂ h₂ h) hT₁ hT₂

/-- **Every lift comes from lifts of the pieces.**  If the stated tangle `K` of the glued
surface can be cut along the glued edge, then for every lift `T₀` of `K` to the faces of the
glued surface the pieces of `K` carry states with which they glue to `K` and have the
restrictions of `T₀` to the faces of the two surfaces as lifts. -/
theorem Gluing.exists_isGluing_of_isFaceLift (G : Gluing lam₁ lam₂ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h₂ : lam₂.IsFaceMapFamily τ χ₂)
    (h : lam.IsFaceMapFamily τ χ) {K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ}
    {K₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) ℤˣ} (hK : K.IsGluing G.map₁ G.map₂ K₁ K₂)
    (hT₀ : StatedTangle.IsFaceLift χ K T₀) :
    ∃ (L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ)
      (L₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) ℤˣ),
      K.IsGluing G.map₁ G.map₂ L₁ L₂ ∧ StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ G.faceMap₁) ∧
        StatedTangle.IsFaceLift χ₂ L₂ (T₀ ∘ G.faceMap₂) :=
  hK.exists_pieces_of_isFaceLift h₁.exists_eq (fun _ _ => h₁.mem_boundary_of_mem_boundary)
    h₂.exists_eq (fun _ _ => h₂.mem_boundary_of_mem_boundary) (G.faceMapFamily_map₁ h₁ h)
    (G.faceMapFamily_map₂ h₂ h) hT₀

variable [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S₂] [IsManifold (𝓡∂ 2) ∞ S]
  [IsManifold (𝓡∂ 2) ∞ D] {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- **The state sum over the faces of a glued surface.**  Let `(S, lam)` be glued from
`(S₁, lam₁)` and `(S₂, lam₂)`, let `K` be a stated tangle of `S` that can be cut along the glued
edge, and let `m` be a function from the stated tangles of the triangle to a module `M`.  The
identification of the tensor powers over the faces sends the sum, over the lifts `T₀` of `K` to
the faces of `lam`, of the tensor products of the `m (T₀ f)` to the sum, over the pairs
`(L₁, L₂)` that glue to `K`, of the tensor product of the corresponding sums for `L₁` and the
faces of `lam₁` and for `L₂` and the faces of `lam₂`. -/
theorem Gluing.faceTensorEquiv_finsum_lifts (G : Gluing lam₁ lam₂ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h₂ : lam₂.IsFaceMapFamily τ χ₂)
    (h : lam.IsFaceMapFamily τ χ) (m : StatedSurfaceTangle (𝓡∂ 2) D → M)
    {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂}
    (hK : K.IsGluing G.map₁ G.map₂ K₁ K₂) :
    G.faceTensorEquiv R M (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f)) =
      ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
          (_ : K.IsGluing G.map₁ G.map₂ q.1 q.2),
        (∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ q.1,
            PiTensorProduct.tprod R fun f => m (T₁ f)) ⊗ₜ[R]
          ∑ᶠ T₂ ∈ IsTriangularDecomposition.lifts χ₂ q.2,
            PiTensorProduct.tprod R fun f => m (T₂ f) := by
  classical
  have := lam₁.finite_faces
  have := lam₂.finite_faces
  set A : Set (StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂) :=
    {q | K.IsGluing G.map₁ G.map₂ q.1 q.2} with hA
  have hAfin : A.Finite := StatedTangle.finite_setOf_isGluing G.map₁ G.map₂ K
  have hB₁ : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (IsTriangularDecomposition.lifts χ₁ L₁).Finite := fun L₁ =>
    StatedTangle.finite_setOf_isFaceLift χ₁ L₁
  have hB₂ : ∀ L₂ : StatedSurfaceTangle (𝓡∂ 2) S₂,
      (IsTriangularDecomposition.lifts χ₂ L₂).Finite := fun L₂ =>
    StatedTangle.finite_setOf_isFaceLift χ₂ L₂
  -- the families assembled from lifts of the pieces
  set ε : (F₁ → StatedSurfaceTangle (𝓡∂ 2) D) × (F₂ → StatedSurfaceTangle (𝓡∂ 2) D) →
      F → StatedSurfaceTangle (𝓡∂ 2) D := fun x => Sum.elim x.1 x.2 ∘ G.faceEquiv.symm with hε
  have hε₁ : ∀ x, ε x ∘ G.faceMap₁ = x.1 := fun x => by
    funext f
    simp only [hε, Function.comp_apply, G.faceEquiv_symm_faceMap₁, Sum.elim_inl]
  have hε₂ : ∀ x, ε x ∘ G.faceMap₂ = x.2 := fun x => by
    funext f
    simp only [hε, Function.comp_apply, G.faceEquiv_symm_faceMap₂, Sum.elim_inr]
  have hεinj : Function.Injective ε := fun x y hxy =>
    Prod.ext (by rw [← hε₁ x, ← hε₁ y, hxy]) (by rw [← hε₂ x, ← hε₂ y, hxy])
  set Λ : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂ →
      Set (F → StatedSurfaceTangle (𝓡∂ 2) D) := fun q =>
    ε '' (IsTriangularDecomposition.lifts χ₁ q.1 ×ˢ IsTriangularDecomposition.lifts χ₂ q.2)
    with hΛ
  have hΛfin : ∀ q, (Λ q).Finite := fun q => ((hB₁ q.1).prod (hB₂ q.2)).image _
  -- the lifts of `K` are the disjoint union of these sets of families
  have hunion : IsTriangularDecomposition.lifts χ K = ⋃ q ∈ A, Λ q := by
    ext T₀
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hT₀
      obtain ⟨L₁, L₂, hL, hT₁, hT₂⟩ := G.exists_isGluing_of_isFaceLift h₁ h₂ h hK hT₀
      refine ⟨(L₁, L₂), hL, (T₀ ∘ G.faceMap₁, T₀ ∘ G.faceMap₂), ⟨hT₁, hT₂⟩, ?_⟩
      exact G.sumElim_comp_faceEquiv_symm T₀
    · rintro ⟨q, hq, x, ⟨hx₁, hx₂⟩, rfl⟩
      refine G.isFaceLift_of_isGluing h₁ h₂ h hq ?_ ?_
      · rw [hε₁]
        exact hx₁
      · rw [hε₂]
        exact hx₂
  have hdisj : A.PairwiseDisjoint Λ := by
    intro q hq q' hq' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro T₀ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩ ⟨y, ⟨hy₁, hy₂⟩, hxy⟩
    have hxy' := hεinj hxy
    subst hxy'
    exact hne (Prod.ext (StatedTangle.IsFaceLift.eq_of_cover hx₁ hy₁ h₁.exists_eq)
      (StatedTangle.IsFaceLift.eq_of_cover hx₂ hy₂ h₂.exists_eq))
  -- the tensor product of the two state sums of a pair of pieces
  have hpair : ∀ q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂,
      (∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ q.1,
          PiTensorProduct.tprod R fun f => m (T₁ f)) ⊗ₜ[R]
        (∑ᶠ T₂ ∈ IsTriangularDecomposition.lifts χ₂ q.2,
          PiTensorProduct.tprod R fun f => m (T₂ f)) =
        ∑ᶠ T₀ ∈ Λ q, G.faceTensorEquiv R M (PiTensorProduct.tprod R fun f => m (T₀ f)) := by
    intro q
    have hprod : ((hB₁ q.1).prod (hB₂ q.2)).toFinset =
        (hB₁ q.1).toFinset ×ˢ (hB₂ q.2).toFinset := (Set.Finite.toFinset_prod _ _).symm
    rw [hΛ, finsum_mem_image hεinj.injOn,
      finsum_mem_eq_finite_toFinset_sum _ ((hB₁ q.1).prod (hB₂ q.2)),
      finsum_mem_eq_finite_toFinset_sum _ (hB₁ q.1), finsum_mem_eq_finite_toFinset_sum _ (hB₂ q.2),
      TensorProduct.sum_tmul, hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun T₂ _ => ?_
    rw [G.faceTensorEquiv_tprod]
    congr 2 <;> funext f
    · exact congrArg m (congrFun (hε₁ (T₁, T₂)) f).symm
    · exact congrArg m (congrFun (hε₂ (T₁, T₂)) f).symm
  rw [hunion]
  refine (AddMonoidHom.map_finsum_mem _ (G.faceTensorEquiv R M).toLinearMap.toAddMonoidHom
    (hAfin.biUnion fun q _ => hΛfin q)).trans ?_
  refine (finsum_mem_biUnion hdisj hAfin fun q _ => hΛfin q).trans ?_
  exact finsum_mem_congr rfl fun q _ => (hpair q).symm

end Gluing

/-! ### A self-gluing of a triangulated surface -/

section SelfGluing

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S]
  [ChartedSpace (EuclideanHalfSpace 2) D] in
/-- The characteristic map of a face, followed by the quotient map of a self-gluing, is the
characteristic map of the corresponding face of the glued surface. -/
theorem SelfGluing.faceMapFamily_map (G : SelfGluing lam₁ lam) (h₁ : lam₁.IsFaceMapFamily τ χ₁)
    (h : lam.IsFaceMapFamily τ χ) (f : F₁) (d : D) : χ (G.faceMap f) d = G.map (χ₁ f d) := by
  obtain ⟨y, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h, h₁, G.map_faceMap]

/-- The faces of a surface obtained by a self-gluing are the faces of the surface that is
glued. -/
noncomputable def SelfGluing.faceEquiv (G : SelfGluing lam₁ lam) : F₁ ≃ F :=
  Equiv.ofBijective G.faceMap G.faceMap_bijective

variable {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
  {T₀ : F → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ}

/-- **A lift of the cut tangle is a lift.**  If the stated tangle `K` of the glued surface is
cut open into `L₁`, a family of stated tangles of the triangle indexed by the faces of the glued
surface whose restriction to the faces of the surface is a lift of `L₁` is a lift of `K`. -/
theorem SelfGluing.isFaceLift_of_isSelfGluing (G : SelfGluing lam₁ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h : lam.IsFaceMapFamily τ χ)
    {L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ} (hK : K.IsSelfGluing G.map L₁)
    (hT₁ : StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ G.faceMap)) : StatedTangle.IsFaceLift χ K T₀ :=
  StatedTangle.IsFaceLift.of_piece G.faceMap_bijective.2 (G.faceMapFamily_map h₁ h)
    (fun _ _ hxy => hK.1.eq_or_mem_boundary hxy)
    (StatedTangle.isSelfGluing_iff_isFaceLift.1 hK).2 hT₁

/-- **Every lift comes from a lift of the cut tangle.**  If the stated tangle `K` of the glued
surface can be cut open along the glued edge, then for every lift `T₀` of `K` to the faces of
the glued surface the cut tangle carries a state with which it glues to `K` and has the
restriction of `T₀` as a lift. -/
theorem SelfGluing.exists_isSelfGluing_of_isFaceLift (G : SelfGluing lam₁ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h : lam.IsFaceMapFamily τ χ)
    {K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ} (hK : K.IsSelfGluing G.map K₁)
    (hT₀ : StatedTangle.IsFaceLift χ K T₀) :
    ∃ L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ,
      K.IsSelfGluing G.map L₁ ∧ StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ G.faceMap) := by
  obtain ⟨L₁, hL₁, hT₁⟩ := StatedTangle.IsFaceLift.exists_piece h₁.exists_eq
    (fun _ _ => h₁.mem_boundary_of_mem_boundary) (G.faceMapFamily_map h₁ h)
    (fun _ _ hxy => hK.1.eq_or_mem_boundary hxy)
    (StatedTangle.isSelfGluing_iff_isFaceLift.1 hK).2 hT₀
  exact ⟨L₁, StatedTangle.isSelfGluing_iff_isFaceLift.2 ⟨hK.1, hL₁⟩, hT₁⟩

variable [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D]
  {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- **The state sum over the faces of a self-glued surface.**  Let `(S, lam)` be obtained from
`(S₁, lam₁)` by gluing two boundary edges, let `K` be a stated tangle of `S` that can be cut
open along the glued edge, and let `m` be a function from the stated tangles of the triangle to
a module `M`.  The identification of the tensor powers over the faces sends the sum, over the
lifts `T₀` of `K` to the faces of `lam`, of the tensor products of the `m (T₀ f)` to the sum,
over the stated tangles `L₁` that glue to `K`, of the corresponding sums for `L₁` and the faces
of `lam₁`. -/
theorem SelfGluing.faceTensorEquiv_finsum_lifts (G : SelfGluing lam₁ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h : lam.IsFaceMapFamily τ χ)
    (m : StatedSurfaceTangle (𝓡∂ 2) D → M) {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : K.IsSelfGluing G.map K₁) :
    G.faceTensorEquiv R M (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f)) =
      ∑ᶠ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L₁),
        ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L₁,
          PiTensorProduct.tprod R fun f => m (T₁ f) := by
  classical
  have := lam₁.finite_faces
  set A : Set (StatedSurfaceTangle (𝓡∂ 2) S₁) := {L₁ | K.IsSelfGluing G.map L₁} with hA
  have hAfin : A.Finite := StatedTangle.finite_setOf_isSelfGluing G.map K
  have hB₁ : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (IsTriangularDecomposition.lifts χ₁ L₁).Finite := fun L₁ =>
    StatedTangle.finite_setOf_isFaceLift χ₁ L₁
  set ε : (F₁ → StatedSurfaceTangle (𝓡∂ 2) D) → F → StatedSurfaceTangle (𝓡∂ 2) D :=
    fun x => x ∘ G.faceEquiv.symm with hε
  have hε₁ : ∀ x, ε x ∘ G.faceMap = x := fun x => by
    funext f
    rw [hε]
    exact congrArg x (G.faceEquiv.symm_apply_apply f)
  have hε₂ : ∀ T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D, ε (T₀ ∘ G.faceMap) = T₀ := fun T₀ => by
    funext f
    rw [hε]
    exact congrArg T₀ (G.faceEquiv.apply_symm_apply f)
  have hεinj : Function.Injective ε := fun x y hxy => by rw [← hε₁ x, ← hε₁ y, hxy]
  set Λ : StatedSurfaceTangle (𝓡∂ 2) S₁ → Set (F → StatedSurfaceTangle (𝓡∂ 2) D) := fun L₁ =>
    ε '' IsTriangularDecomposition.lifts χ₁ L₁ with hΛ
  have hΛfin : ∀ L₁, (Λ L₁).Finite := fun L₁ => (hB₁ L₁).image _
  have hunion : IsTriangularDecomposition.lifts χ K = ⋃ L₁ ∈ A, Λ L₁ := by
    ext T₀
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hT₀
      obtain ⟨L₁, hL, hT₁⟩ := G.exists_isSelfGluing_of_isFaceLift h₁ h hK hT₀
      exact ⟨L₁, hL, T₀ ∘ G.faceMap, hT₁, hε₂ T₀⟩
    · rintro ⟨L₁, hL, x, hx, rfl⟩
      refine G.isFaceLift_of_isSelfGluing h₁ h hL ?_
      rw [hε₁]
      exact hx
  have hdisj : A.PairwiseDisjoint Λ := by
    intro L₁ _ L₁' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro T₀ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' := hεinj hxy
    subst hxy'
    exact hne (StatedTangle.IsFaceLift.eq_of_cover hx hy h₁.exists_eq)
  have hpiece : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L₁,
          PiTensorProduct.tprod R fun f => m (T₁ f)) =
        ∑ᶠ T₀ ∈ Λ L₁, G.faceTensorEquiv R M (PiTensorProduct.tprod R fun f => m (T₀ f)) := by
    intro L₁
    rw [hΛ, finsum_mem_image hεinj.injOn]
    refine finsum_mem_congr rfl fun T₁ _ => ?_
    rw [G.faceTensorEquiv_tprod]
    congr 1
    funext f
    exact congrArg m (congrFun (hε₁ T₁) f).symm
  rw [hunion]
  refine (AddMonoidHom.map_finsum_mem _ (G.faceTensorEquiv R M).toLinearMap.toAddMonoidHom
    (hAfin.biUnion fun L₁ _ => hΛfin L₁)).trans ?_
  refine (finsum_mem_biUnion hdisj hAfin fun L₁ _ => hΛfin L₁).trans ?_
  exact finsum_mem_congr rfl fun L₁ _ => (hpiece L₁).symm

end SelfGluing

end Surface.IdealTriangulation
