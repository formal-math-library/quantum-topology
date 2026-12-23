import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.VertexThickening
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SmoothPiece

/-!
# Slabs of elements of the bordisms in one direction

The member over the point of an element is a manifold in `ℝ^N × ℝ` without boundary. Where near two
times it is the product with embedded closed manifolds, its part between the two times is a piece
of it, with collars running straight along the time.

## Main definitions

* `Canon.Bordism.IsProductBand`: near one time, on one side, the element is a product.
* `Canon.Bordism.BordismFamilyOfDim.memberSurface`: the member on the model of collars.
* `Canon.Bordism.IsProductBand.slabPiece`: the part between two bands, with straight collars.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {k : Fin 1 → ℕ}

/-- On the side `σ` of the time `c`, less far from it than `δ`, the element `v` is the product of
the manifold embedded by `e` with time, and those times lie in the grid. -/
structure IsProductBand (v : BordismFamilyOfDim (d + 1) 1 1 k 0) {Z : ClosedManifold d}
    (e : Z.carrier → ℕ → ℝ) (c σ δ : ℝ) : Prop where
  pos : 0 < δ
  mul_self : σ * σ = 1
  exists_embedding : ∃ K, (∀ x j, K ≤ j → e x j = 0) ∧
    _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin K → ℝ) ∞ fun x (j : Fin K) ↦ e x j
  time_mem : ∀ s ∈ Ico 0 δ, c + σ * s ∈
    Ioo ((v.intervals 0).lo 0 (stdSimplex.vertex 0))
      ((v.intervals 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0))
  mem_part_iff : ∀ p : Point 1 0, timeParam p ∈ v.intervals.box → σ * (p.1.2 0 - c) < δ →
    (p ∈ v.part 0 ↔ p.1.1 ∈ range e)

namespace BordismFamilyOfDim

variable (v : BordismFamilyOfDim (d + 1) 1 1 k 0)

/-- The number of coordinates in which the chosen charts see the element. -/
def memberBound : ℕ := (v.isBordismFamily 0).exists_chart.choose

/-- Beyond the member bound the coordinates of the points of the element vanish. -/
theorem eq_zero_of_memberBound_le {p : Point 1 0} (hp : p ∈ v.part 0) {j : ℕ}
    (hj : v.memberBound ≤ j) : p.1.1 j = 0 :=
  (v.isBordismFamily 0).exists_chart.choose_spec.1 p hp j hj

/-- The member over the point, in `ℝ^N × ℝ`. -/
def memberSubmanifold :
    SignedSubmanifold Unit (d + 1) ((Fin v.memberBound → ℝ) × (Fin 1 → ℝ)) :=
  .ofUnique ((v.isBordismFamily 0).exists_chart.choose_spec.2.isSubmanifold_fibre
    (stdSimplex.vertex 0))

/-- The member consists of the places of the points of the element over the vertex. -/
theorem mem_memberSubmanifold {x : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ)} :
    x ∈ v.memberSubmanifold.carrier ↔
      inclPoint v.memberBound (x, stdSimplex.vertex 0) ∈ v.part 0 := Iff.rfl

/-- The member as a manifold on the model of collars. -/
def memberSurface : Type := Remodelled v.memberSubmanifold.Space (interiorModel d)

instance : TopologicalSpace v.memberSurface :=
  inferInstanceAs (TopologicalSpace (Remodelled v.memberSubmanifold.Space (interiorModel d)))

instance : T2Space v.memberSurface :=
  inferInstanceAs (T2Space (Remodelled v.memberSubmanifold.Space (interiorModel d)))

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
    v.memberSurface :=
  Remodelled.chartedSpace (M := v.memberSubmanifold.Space) rfl

instance : IsManifold (collarModel d) ∞ v.memberSurface :=
  Remodelled.isManifold (M := v.memberSubmanifold.Space) rfl (contMDiff_interiorModel d)
    (contMDiffOn_interiorModel_symm d)

/-- The member and its copy on the model of collars are diffeomorphic. -/
def surfaceEquiv : v.memberSubmanifold.Space ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ v.memberSurface :=
  (Remodelled.exists_diffeomorph (M := v.memberSubmanifold.Space) (e := interiorModel d) rfl
    (contMDiff_interiorModel d) (contMDiffOn_interiorModel_symm d)).choose

/-- The place of a point of the member. -/
def surfaceVal (z : v.memberSurface) : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ) :=
  v.memberSubmanifold.incl (v.surfaceEquiv.symm z)

/-- The place of the copy of a point of the member is that point. -/
theorem surfaceVal_surfaceEquiv (q : v.memberSubmanifold.Space) :
    v.surfaceVal (v.surfaceEquiv q) = v.memberSubmanifold.incl q := by
  rw [surfaceVal, Diffeomorph.symm_apply_apply]

/-- The place is an embedding of the member. -/
theorem isEmbedding_surfaceVal : IsEmbedding v.surfaceVal :=
  v.memberSubmanifold.isEmbedding_incl.comp v.surfaceEquiv.symm.toHomeomorph.isEmbedding

/-- The place of a point of the member depends smoothly on it. -/
theorem contMDiff_surfaceVal :
    ContMDiff (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ)) ∞ v.surfaceVal :=
  v.memberSubmanifold.contMDiff_incl.comp v.surfaceEquiv.symm.contMDiff

/-- The places fill exactly the member. -/
theorem range_surfaceVal : range v.surfaceVal = v.memberSubmanifold.carrier := by
  rw [show v.surfaceVal = v.memberSubmanifold.incl ∘ v.surfaceEquiv.symm from rfl, range_comp,
    show range v.surfaceEquiv.symm = univ from v.surfaceEquiv.symm.surjective.range_eq, image_univ,
    SignedSubmanifold.range_incl]

/-- The place of a point of the member lies in the element. -/
theorem surfaceVal_mem (z : v.memberSurface) :
    inclPoint v.memberBound (v.surfaceVal z, stdSimplex.vertex 0) ∈ v.part 0 :=
  (mem_memberSubmanifold v).1 (v.range_surfaceVal ▸ mem_range_self z)

/-- The place has injective differential. -/
theorem injective_mfderiv_surfaceVal (z : v.memberSurface) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ))
      v.surfaceVal z) := by
  rw [show v.surfaceVal = v.memberSubmanifold.incl ∘ v.surfaceEquiv.symm from rfl,
    mfderiv_comp z ((v.memberSubmanifold.contMDiff_incl _).mdifferentiableAt (by simp))
      ((v.surfaceEquiv.symm.contMDiff z).mdifferentiableAt (by simp))]
  exact (v.memberSubmanifold.injective_tangentMap _).comp
    (v.surfaceEquiv.symm.mfderivToContinuousLinearEquiv (by simp) z).injective

/-- Every point of the member is an interior point on the model of collars. -/
theorem isInteriorPoint_memberSurface (z : v.memberSurface) :
    (collarModel d).IsInteriorPoint z := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h ↦ ?_
  have h' : z ∈ (collarModel d).boundary v.memberSurface := h
  rw [← v.surfaceEquiv.image_boundary (by simp),
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty] at h'
  exact h'

/-- The points of the member over a closed interval of times inside the grid are compact. -/
theorem isCompact_preimage_Icc {a b : ℝ} (ha : (v.intervals 0).lo 0 (stdSimplex.vertex 0) < a)
    (hb : b < (v.intervals 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0)) :
    IsCompact (v.surfaceVal ⁻¹' {x | x.2 0 ∈ Icc a b}) := by
  set K : Set ((Fin 1 → ℝ) × TopologicalSimplex 0) :=
    univ.pi (fun _ ↦ Icc a b) ×ˢ {stdSimplex.vertex 0}
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_singleton
  have hKb : K ⊆ v.intervals.box := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    obtain rfl : s = (stdSimplex.vertex 0) := hs
    exact (mem_box_iff v (p := ((fun _ ↦ 0, t), stdSimplex.vertex 0))).2
      ⟨ha.trans_le (ht 0 trivial).1, (ht 0 trivial).2.trans_lt hb⟩
  have h := ((v.isBordismFamily 0).proper K hK hKb).image
    (f := fun p : Point 1 0 ↦ projLinear 1 v.memberBound p.1)
    ((projLinear 1 v.memberBound).continuous.comp continuous_fst)
  rw [v.isEmbedding_surfaceVal.isCompact_iff, image_preimage_eq_inter_range, v.range_surfaceVal]
  convert h using 1
  refine Subset.antisymm (fun x ⟨(hx : x.2 0 ∈ Icc a b), hxm⟩ ↦
    ⟨_, ⟨(mem_memberSubmanifold v).1 hxm, fun i _ ↦ ?_, rfl⟩, ?_⟩) ?_
  · rw [Subsingleton.elim i 0]
    exact hx
  · rw [inclPoint_eq]
    exact projLinear_inclLinear x
  · rintro _ ⟨p, ⟨hp, ht, -⟩, rfl⟩
    refine ⟨ht 0 trivial, ?_⟩
    rw [mem_memberSubmanifold, ← Subsingleton.elim p.2 (stdSimplex.vertex 0),
      inclPoint_projLinear fun j hj ↦ v.eq_zero_of_memberBound_le hp hj]
    exact hp

end BordismFamilyOfDim

/-- The time along the collar which starts at `c` and runs with sign `σ` less far than `δ`. -/
def collarTime (c σ δ : ℝ) (z : EuclideanHalfSpace 1) : Fin 1 → ℝ :=
  fun _ ↦ c + σ * halfLineCoord (shrinkCoord δ z)

/-- The time along a collar has injective differential. -/
theorem injective_mfderiv_collarTime {c σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ)
    (z : EuclideanHalfSpace 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, Fin 1 → ℝ) (collarTime c σ δ) z) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ ↦ σ • EuclideanSpace.proj (0 : Fin 1)
  have hL : Injective L := fun u w h ↦ PiLp.ext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact mul_left_cancel₀ hσ (congrFun h 0)
  have hs := ((isLocalDiffeomorph_shrinkCoord hδ z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, Fin 1 → ℝ)
      (fun y : EuclideanHalfSpace 1 ↦ fun _ : Fin 1 ↦ c + σ * halfLineCoord y) (shrinkCoord δ z)
      L := by
    have h := ((L.hasFDerivAt (x := (shrinkCoord δ z).1)).const_add
      (fun _ : Fin 1 ↦ c)).hasMFDerivAt.comp (shrinkCoord δ z) (𝓡∂ 1).hasMFDerivAt
    exact (h.congr_mfderiv (ContinuousLinearMap.comp_id L)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ funext fun _ ↦ rfl)
  have h := hc.comp z hs
  rw [show collarTime c σ δ = (fun y : EuclideanHalfSpace 1 ↦ fun _ : Fin 1 ↦
    c + σ * halfLineCoord y) ∘ shrinkCoord δ from rfl, h.mfderiv]
  exact hL.comp ((isLocalDiffeomorph_shrinkCoord hδ z).mfderivToContinuousLinearEquiv
    (by simp)).injective

/-- The time along a collar is smooth. -/
theorem contMDiff_collarTime (c σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, Fin 1 → ℝ) ∞ (collarTime c σ δ) :=
  contMDiff_pi_space.2 fun _ ↦
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
      (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrinkCoord hδ).contMDiff) :)

/-- The time along a collar is an embedding of the half-line. -/
theorem isEmbedding_collarTime (c : ℝ) {σ δ : ℝ} (hσ : σ * σ = 1) (hδ : 0 < δ) :
    IsEmbedding (collarTime c σ δ) := by
  have h : LeftInverse (fun t : Fin 1 → ℝ ↦ halfLineMk (σ * (t 0 - c)))
      fun y : EuclideanHalfSpace 1 ↦ fun _ : Fin 1 ↦ c + σ * halfLineCoord y := fun y ↦ by
    show halfLineMk (σ * (c + σ * halfLineCoord y - c)) = y
    rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul, halfLineMk_coord]
  exact (h.isEmbedding (continuous_halfLineMk.comp (by fun_prop))
    (continuous_pi fun _ ↦ continuous_const.add
      (continuous_const.mul continuous_halfLineCoord))).comp
    ((isLocalDiffeomorph_shrinkCoord hδ).isOpenEmbedding (shrinkCoord_injective hδ)).isEmbedding

namespace IsProductBand

variable {v : BordismFamilyOfDim (d + 1) 1 1 k 0} {Z : ClosedManifold d}
  {e : Z.carrier → ℕ → ℝ} {c σ δ : ℝ} (h : IsProductBand v e c σ δ)
include h

/-- The sign of a band is its own inverse on times measured from the end. -/
theorem sign_mul (s : ℝ) : σ * (c + σ * s - c) = s := by
  rw [add_sub_cancel_left, ← mul_assoc, h.mul_self, one_mul]

/-- The sign of a band is not zero. -/
theorem sign_ne_zero : σ ≠ 0 := fun h0 ↦ by simpa [h0] using h.mul_self

/-- A point over the end less far than `δ` from it lies in the element. -/
theorem mem_part (x : Z.carrier) {s : ℝ} (hs : s ∈ Ico 0 δ) :
    (((e x, fun _ ↦ c + σ * s), stdSimplex.vertex 0) : Point 1 0) ∈ v.part 0 :=
  (h.mem_part_iff _ ((BordismFamilyOfDim.mem_box_iff v).2 (h.time_mem s hs))
    (by rw [h.sign_mul]; exact hs.2)).2 ⟨x, rfl⟩

/-- The embedding at a band vanishes beyond the member bound. -/
theorem eq_zero (x : Z.carrier) {j : ℕ} (hj : v.memberBound ≤ j) : e x j = 0 :=
  v.eq_zero_of_memberBound_le (h.mem_part x ⟨le_rfl, h.pos⟩) hj

/-- The embedding at a band is determined by its coordinates below the member bound. -/
theorem extendByZero_coords (x : Z.carrier) :
    extendByZero (fun j : Fin v.memberBound ↦ e x j) = e x := funext fun j ↦ by
  by_cases hj : j < v.memberBound
  · simp [extendByZero, hj]
  · simp [extendByZero, hj, h.eq_zero x (not_lt.1 hj)]

/-- The coordinates of the embedding at a band are injective. -/
theorem injective_coords : Injective fun x (j : Fin v.memberBound) ↦ e x j := fun x y hxy ↦ by
  obtain ⟨K, -, hK⟩ := h.exists_embedding
  have he : e x = e y := by
    rw [← h.extendByZero_coords x, ← h.extendByZero_coords y]; exact congrArg extendByZero hxy
  exact hK.isEmbedding.injective (funext fun j ↦ congrFun he j)

/-- The coordinates of the embedding at a band are smooth. -/
theorem contMDiff_coords :
    ContMDiff (𝓡 d) 𝓘(ℝ, Fin v.memberBound → ℝ) ∞ fun x (j : Fin v.memberBound) ↦ e x j := by
  obtain ⟨K, hz, hK⟩ := h.exists_embedding
  refine contMDiff_pi_space.2 fun j ↦ ?_
  by_cases hj : (j : ℕ) < K
  · exact contMDiff_pi_space.1 hK.contMDiff ⟨j, hj⟩
  · simp only [hz _ _ (not_lt.1 hj)]
    exact contMDiff_const

/-- The coordinates of the embedding at a band have injective differential. -/
theorem injective_mfderiv_coords (x : Z.carrier) :
    Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin v.memberBound → ℝ)
      (fun x (j : Fin v.memberBound) ↦ e x j) x) := by
  obtain ⟨K, -, hK⟩ := h.exists_embedding
  let A : (Fin v.memberBound → ℝ) →L[ℝ] Fin K → ℝ := ContinuousLinearMap.pi fun i ↦
    if hi : (i : ℕ) < v.memberBound then ContinuousLinearMap.proj ⟨i, hi⟩ else 0
  have hA : (fun x (i : Fin K) ↦ e x i) = A ∘ fun x (j : Fin v.memberBound) ↦ e x j :=
    funext fun y ↦ funext fun i ↦ by
      by_cases hi : (i : ℕ) < v.memberBound
      · simp [A, hi]
      · simp [A, hi, h.eq_zero y (not_lt.1 hi)]
  have hd := injective_mfderiv_of_isImmersionAt (hK.isImmersion.isImmersionAt x) (by simp)
  rw [hA, (A.hasFDerivAt.hasMFDerivAt.comp x
    ((h.contMDiff_coords x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at hd
  exact fun a b hab ↦ hd (congrArg A hab)

/-- The collar read in `ℝ^N × ℝ`. -/
theorem collar_mem (p : Z.Collar) :
    ((fun j : Fin v.memberBound ↦ e p.1 j), collarTime c σ δ p.2) ∈
      v.memberSubmanifold.carrier := by
  rw [BordismFamilyOfDim.mem_memberSubmanifold]
  convert h.mem_part p.1 ⟨halfLineCoord_nonneg _, halfLineCoord_shrinkCoord_lt h.pos p.2⟩ using 1
  exact Prod.ext (Prod.ext (h.extendByZero_coords p.1) rfl) rfl

/-- The straight collar in the member. -/
def collar (p : Z.Collar) : v.memberSurface :=
  v.surfaceEquiv (v.memberSubmanifold.point _ (h.collar_mem p))

/-- The place of a point of the collar is the embedded point at the time along the collar. -/
theorem surfaceVal_collar (p : Z.Collar) :
    v.surfaceVal (h.collar p) =
      ((fun j : Fin v.memberBound ↦ e p.1 j), collarTime c σ δ p.2) := by
  rw [collar, v.surfaceVal_surfaceEquiv, SignedSubmanifold.incl_point]

/-- The collar of a band is an embedding. -/
theorem isEmbedding_collar : IsEmbedding h.collar := by
  refine (IsEmbedding.of_comp_iff v.isEmbedding_surfaceVal).1 ?_
  rw [show v.surfaceVal ∘ h.collar = Prod.map (fun x (j : Fin v.memberBound) ↦ e x j)
    (collarTime c σ δ) from funext h.surfaceVal_collar]
  exact (h.contMDiff_coords.continuous.isClosedEmbedding h.injective_coords).isEmbedding.prodMap
    (isEmbedding_collarTime c h.mul_self h.pos)

/-- The place along the collar is smooth. -/
theorem contMDiff_surfaceVal_collar : ContMDiff (collarModel d)
    𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ)) ∞ fun p ↦ v.surfaceVal (h.collar p) := by
  simp only [h.surfaceVal_collar]
  exact (h.contMDiff_coords.comp contMDiff_fst).prodMk_space
    ((contMDiff_collarTime c σ h.pos).comp contMDiff_snd)

/-- The collar of a band is smooth into the member. -/
theorem contMDiff_collar : ContMDiff (collarModel d) (collarModel d) ∞ h.collar :=
  v.surfaceEquiv.contMDiff.comp (v.memberSubmanifold.contMDiff_of_incl
    (g := fun p ↦ v.memberSubmanifold.point _ (h.collar_mem p))
    ((h.contMDiff_coords.comp contMDiff_fst).prodMk_space
      ((contMDiff_collarTime c σ h.pos).comp contMDiff_snd)))

/-- The place along the collar has injective differential. -/
theorem injective_mfderiv_surfaceVal_collar (p : Z.Collar) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ))
      (fun p ↦ v.surfaceVal (h.collar p)) p) := by
  set E := fun x (j : Fin v.memberBound) ↦ e x j
  have hf := ((h.contMDiff_surfaceVal_collar p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ (Fin v.memberBound → ℝ)
    (Fin 1 → ℝ)).hasFDerivAt.hasMFDerivAt.comp p hf
  have h2 := (ContinuousLinearMap.snd ℝ (Fin v.memberBound → ℝ)
    (Fin 1 → ℝ)).hasFDerivAt.hasMFDerivAt.comp p hf
  have h1' := ((h.contMDiff_coords p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡 d) (I' := 𝓡∂ 1) p)
  have h2' := ((contMDiff_collarTime c σ h.pos p.2).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p)
  have e1 := ((h1.congr_of_eventuallyEq (f₁ := E ∘ Prod.fst)
    (Eventually.of_forall fun q ↦ by simp [E, h.surfaceVal_collar])).mfderiv).symm.trans
      h1'.mfderiv
  have e2 := ((h2.congr_of_eventuallyEq (f₁ := collarTime c σ δ ∘ Prod.snd)
    (Eventually.of_forall fun q ↦ by simp [h.surfaceVal_collar])).mfderiv).symm.trans
      h2'.mfderiv
  intro a b hab
  refine Prod.ext (h.injective_mfderiv_coords p.1 ?_)
    (injective_mfderiv_collarTime (c := c) h.sign_ne_zero h.pos p.2 ?_)
  · exact ((DFunLike.congr_fun e1 a).symm.trans (congrArg Prod.fst hab)).trans
      (DFunLike.congr_fun e1 b)
  · exact ((DFunLike.congr_fun e2 a).symm.trans (congrArg Prod.snd hab)).trans
      (DFunLike.congr_fun e2 b)

/-- The collar is a local diffeomorphism away from the end. -/
theorem isLocalDiffeomorphAt_collar {p : Z.Collar} (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ h.collar p := by
  have hp' : (collarModel d).IsInteriorPoint p := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb ↦ hp.ne' ?_
    exact (Set.ext_iff.1 boundary_prod_halfLine p).1 hb
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hp'
    (v.isInteriorPoint_memberSurface _) univ_mem h.contMDiff_collar.contMDiffOn ?_
  have hinj : Injective (mfderiv (collarModel d) (collarModel d) h.collar p) := by
    have hd := h.injective_mfderiv_surfaceVal_collar p
    rw [show (fun p ↦ v.surfaceVal (h.collar p)) = v.surfaceVal ∘ h.collar from rfl,
      mfderiv_comp p ((v.contMDiff_surfaceVal _).mdifferentiableAt (by simp))
        ((h.contMDiff_collar p).mdifferentiableAt (by simp))] at hd
    exact Injective.of_comp hd
  let D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (collarModel d) (collarModel d) h.collar p
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

/-- The points of the member less far than `δ` from the end are those of the collar. -/
theorem mem_range_collar_iff {z : v.memberSurface} (hz : 0 ≤ σ * ((v.surfaceVal z).2 0 - c)) :
    z ∈ range h.collar ↔ σ * ((v.surfaceVal z).2 0 - c) < δ := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    rw [h.surfaceVal_collar]
    show σ * (c + σ * halfLineCoord (shrinkCoord δ p.2) - c) < δ
    rw [h.sign_mul]
    exact halfLineCoord_shrinkCoord_lt h.pos p.2
  · set q := inclPoint v.memberBound (v.surfaceVal z, stdSimplex.vertex 0)
    have hq : q ∈ v.part 0 := v.surfaceVal_mem z
    obtain ⟨x, hx⟩ := (h.mem_part_iff q ((v.isBordismFamily 0).mem_box _ hq) hlt).1 hq
    set P := shrinkPartialDiffeomorph h.pos
    set y := halfLineMk (σ * ((v.surfaceVal z).2 0 - c)) with hy
    have hyc : halfLineCoord y = σ * ((v.surfaceVal z).2 0 - c) := by
      rw [hy, halfLineCoord_mk, max_eq_left hz]
    have hyt : y ∈ P.target := show halfLineCoord y < δ by rwa [hyc]
    refine ⟨(x, P.symm y), v.isEmbedding_surfaceVal.injective ?_⟩
    rw [h.surfaceVal_collar]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · show e x j = _
      rw [hx]
      simp [q, inclPoint]
    · show c + σ * halfLineCoord (P (P.symm y)) = _
      rw [show P (P.symm y) = y from P.right_inv hyt, hyc, ← mul_assoc, h.mul_self, one_mul,
        Subsingleton.elim i 0,
        add_sub_cancel]

/-- In a set over the times on the side `σ` of the end, the collar is an open embedding. -/
theorem isOpenEmbedding_collar {A : Set v.memberSurface} (hmem : ∀ p, h.collar p ∈ A)
    (hA : ∀ z ∈ A, 0 ≤ σ * ((v.surfaceVal z).2 0 - c)) :
    IsOpenEmbedding fun p ↦ (⟨h.collar p, hmem p⟩ : A) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 h.isEmbedding_collar, ?_⟩
  have hr : range (fun p ↦ (⟨h.collar p, hmem p⟩ : A)) =
      {z : A | σ * ((v.surfaceVal z).2 0 - c) < δ} := by
    ext z
    rw [mem_ofPred_eq, ← h.mem_range_collar_iff (hA _ z.2)]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  rw [hr]
  have hc : Continuous fun z : A ↦ σ * ((v.surfaceVal z).2 0 - c) := by
    have := v.isEmbedding_surfaceVal.continuous
    fun_prop
  exact isOpen_lt hc continuous_const

/-- The zero section consists of the points at the time of the end. -/
theorem mem_zeroSection_iff {z : v.memberSurface} :
    z ∈ h.collar '' {p | p.2 = 0} ↔ (v.surfaceVal z).2 0 = c := by
  constructor
  · rintro ⟨p, (hp : p.2 = 0), rfl⟩
    simp [h.surfaceVal_collar, collarTime, hp, shrinkCoord_zero h.pos]
  · intro hz
    obtain ⟨p, rfl⟩ := (h.mem_range_collar_iff (z := z) (by simp [hz])).2
      (by simpa [hz] using h.pos)
    refine ⟨p, shrinkCoord_injective h.pos ?_, rfl⟩
    rw [h.surfaceVal_collar] at hz
    have h0 : σ * halfLineCoord (shrinkCoord δ p.2) = 0 := add_eq_left.1 hz
    rw [shrinkCoord_zero h.pos]
    exact halfLineCoord_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left h.sign_ne_zero)

/-- The collar runs between the end and the times at the distance `δ` from it. -/
theorem sign_mul_collar_mem (p : Z.Collar) :
    σ * ((v.surfaceVal (h.collar p)).2 0 - c) ∈ Ico 0 δ := by
  rw [h.surfaceVal_collar]
  show σ * (c + σ * halfLineCoord (shrinkCoord δ p.2) - c) ∈ Ico 0 δ
  rw [h.sign_mul]
  exact ⟨halfLineCoord_nonneg _, halfLineCoord_shrinkCoord_lt h.pos p.2⟩

end IsProductBand

variable {v : BordismFamilyOfDim (d + 1) 1 1 k 0} {M N : ClosedManifold d}
  {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {c₀ c₁ δ : ℝ}

/-- The collar at the lower band runs inside the times between the two bands. -/
theorem IsProductBand.collar_mem_Icc_in (h₀ : IsProductBand v e₀ c₀ 1 δ) (hc : c₀ + δ ≤ c₁ - δ)
    (p : M.Collar) : h₀.collar p ∈ v.surfaceVal ⁻¹' {x | x.2 0 ∈ Icc c₀ c₁} := by
  obtain ⟨h, h'⟩ := h₀.sign_mul_collar_mem p
  exact ⟨by linarith, by linarith [h₀.pos]⟩

/-- The collar at the upper band runs inside the times between the two bands. -/
theorem IsProductBand.collar_mem_Icc_out (h₁ : IsProductBand v e₁ c₁ (-1) δ)
    (hc : c₀ + δ ≤ c₁ - δ) (p : N.Collar) :
    h₁.collar p ∈ v.surfaceVal ⁻¹' {x | x.2 0 ∈ Icc c₀ c₁} := by
  obtain ⟨h, h'⟩ := h₁.sign_mul_collar_mem p
  exact ⟨by linarith [h₁.pos], by linarith⟩

/-- The part of the member between two bands, with straight collars. -/
def IsProductBand.slabPiece (h₀ : IsProductBand v e₀ c₀ 1 δ) (h₁ : IsProductBand v e₁ c₁ (-1) δ)
    (hc : c₀ + δ ≤ c₁ - δ) : SmoothPiece (d := d) v.memberSurface M.carrier N.carrier where
  carrier := v.surfaceVal ⁻¹' {x | x.2 0 ∈ Icc c₀ c₁}
  inMap := h₀.collar
  outMap := h₁.collar
  isCompact_carrier := by
    have hl := (h₀.time_mem 0 ⟨le_rfl, h₀.pos⟩).1
    have hr := (h₁.time_mem 0 ⟨le_rfl, h₁.pos⟩).2
    rw [mul_zero, add_zero] at hl hr
    exact v.isCompact_preimage_Icc hl hr
  inMap_mem := h₀.collar_mem_Icc_in hc
  outMap_mem := h₁.collar_mem_Icc_out hc
  isOpenEmbedding_inMap := h₀.isOpenEmbedding_collar (h₀.collar_mem_Icc_in hc) fun z hz ↦ by
    have h : (v.surfaceVal z).2 0 ∈ Icc c₀ c₁ := hz
    linarith [h.1]
  isOpenEmbedding_outMap := h₁.isOpenEmbedding_collar (h₁.collar_mem_Icc_out hc) fun z hz ↦ by
    have h : (v.surfaceVal z).2 0 ∈ Icc c₀ c₁ := hz
    linarith [h.2]
  contMDiff_inMap := h₀.contMDiff_collar
  contMDiff_outMap := h₁.contMDiff_collar
  isLocalDiffeomorphAt_inMap _ hp := h₀.isLocalDiffeomorphAt_collar hp
  isLocalDiffeomorphAt_outMap _ hp := h₁.isLocalDiffeomorphAt_collar hp
  disjoint_maps := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg (fun z ↦ (v.surfaceVal z).2 0) hq
    simp only [h₀.surfaceVal_collar, h₁.surfaceVal_collar, collarTime] at h
    linarith [halfLineCoord_shrinkCoord_lt h₀.pos p.2, halfLineCoord_shrinkCoord_lt h₀.pos q.2]
  isOpen_inner := by
    convert (isOpen_Ioo (a := c₀) (b := c₁)).preimage (((continuous_apply 0).comp
      continuous_snd).comp v.isEmbedding_surfaceVal.continuous) using 1
    ext z
    simp only [Set.mem_sdiff, mem_union, h₀.mem_zeroSection_iff, h₁.mem_zeroSection_iff,
      mem_preimage, mem_ofPred_eq, mem_Icc, mem_Ioo, comp_apply, not_or]
    exact ⟨fun ⟨⟨ha, hb⟩, ha', hb'⟩ ↦ ⟨ha.lt_of_ne' ha', hb.lt_of_ne hb'⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨ha.le, hb.le⟩, ha.ne', hb.ne⟩⟩
  isInteriorPoint w _ := v.isInteriorPoint_memberSurface w

end Canon.Bordism
