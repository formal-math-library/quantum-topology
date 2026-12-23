/-
Projector coordinates of subspaces and of nested pairs of ideals.
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Matrices
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational

/-!
# Coordinates of subspaces

A point of a complex Grassmannian has as coordinates the real and imaginary parts of the entries
of its orthogonal projector.  They embed the Grassmannian with its classical topology as a closed
set, and every incidence `T W ⊆ W'` becomes an equation in them.  So the coordinates of the nested
punctual Hilbert schemes form compact algebraic sets with the same Euler characteristic.

## Main definitions

* `SkeinStructure.Constructible.grassmannianCoord`: the coordinates of a subspace.
* `SkeinStructure.Constructible.grassmannianPairCoord`: the coordinates of a pair of subspaces.

## Main results

* `SkeinStructure.Constructible.map_le_iff_toMatrix`: incidences in coordinates.
* `SkeinStructure.Constructible.isAlgebraic_image_nestedHilbertImage`.
* `SkeinStructure.Constructible.eulerCharacteristic_image_nestedHilbertImage`.
-/

open Set Topology AlgebraicTopology Module Matrix MvPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] Module.Grassmannian.classicalTopology

noncomputable section

namespace SkeinStructure.Constructible

/-- An incidence between two matrices of coordinates is an algebraic condition. -/
theorem isAlgebraic_setOf_mul_mul_eq_zero {σ : Type} {D : ℕ} (s t : Fin D × Fin D × Bool → σ)
    (M : Matrix (Fin D) (Fin D) ℂ) :
    IsAlgebraic {x : σ → ℝ | toMatrix (x ∘ s) * M * (1 - toMatrix (x ∘ t)) = 0} := by
  let gen : (Fin D × Fin D × Bool → σ) → Matrix (Fin D) (Fin D) (MvPolynomial σ ℂ) := fun u =>
    (genericMatrix (Fin D) (Fin D)).map (rename u)
  let G : Matrix (Fin D) (Fin D) (MvPolynomial σ ℂ) := gen s * M.map C * (1 - gen t)
  convert isAlgebraic_setOf_forall_eval_eq_zero fun p : Fin D × Fin D => G p.1 p.2 using 1
  ext x
  have hgen : ∀ u, (gen u).map (eval fun i => (x i : ℂ)) = toMatrix (x ∘ u) := fun u => by
    rw [← map_genericMatrix (x ∘ u)]
    ext i k
    simp [gen, eval_rename, Function.comp_def]
  have hG : G.map (eval fun i => (x i : ℂ)) =
      toMatrix (x ∘ s) * M * (1 - toMatrix (x ∘ t)) := by
    have hM : (M.map C).map (eval fun i => (x i : ℂ)) = M := Matrix.ext fun i k => by simp
    rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_sub, map_one, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hgen, hgen, hM]
  simp only [mem_ofPred_eq, Prod.forall, ← hG]
  rw [← Matrix.ext_iff]
  rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D a b c : ℕ} (B : Basis (Fin D) ℂ V)

/-- The real coordinates of a complex matrix. -/
def matrixCoord {ι κ : Type} (p : Matrix ι κ ℂ) : ι × κ × Bool → ℝ :=
  fun t => if t.2.2 then (p t.1 t.2.1).im else (p t.1 t.2.1).re

/-- The matrix is read back from its coordinates. -/
theorem toMatrix_matrixCoord {ι κ : Type} (p : Matrix ι κ ℂ) : toMatrix (matrixCoord p) = p :=
  rfl

/-- The coordinates are read back from the matrix. -/
theorem matrixCoord_toMatrix {ι κ : Type} (x : ι × κ × Bool → ℝ) :
    matrixCoord (toMatrix x) = x := by
  funext t
  rcases t with ⟨i, k, _ | _⟩ <;> rfl

/-- The coordinates of a matrix depend continuously on it. -/
theorem continuous_matrixCoord {ι κ : Type} :
    Continuous (matrixCoord : Matrix ι κ ℂ → ι × κ × Bool → ℝ) := by
  refine continuous_pi fun t => ?_
  rcases t with ⟨i, k, _ | _⟩
  · exact Complex.continuous_re.comp (continuous_id.matrix_elem i k)
  · exact Complex.continuous_im.comp (continuous_id.matrix_elem i k)

/-- The coordinates of a subspace: those of its orthogonal projector in the basis `B`. -/
def grassmannianCoord (W : Grassmannian ℂ V c) : Fin D × Fin D × Bool → ℝ :=
  matrixCoord ((Grassmannian.exists_homeomorph_projectors B c).choose W :
    Matrix (Fin D) (Fin D) ℂ)

/-- The coordinates of a point of the Grassmannian are those of a projector. -/
theorem isProjector_toMatrix_grassmannianCoord (W : Grassmannian ℂ V c) :
    Grassmannian.IsProjector B W (toMatrix (grassmannianCoord B W)) :=
  (Grassmannian.exists_homeomorph_projectors B c).choose_spec W

/-- The coordinates embed a Grassmannian with its classical topology as a closed set. -/
theorem isClosedEmbedding_grassmannianCoord :
    IsClosedEmbedding (grassmannianCoord B : Grassmannian ℂ V c → Fin D × Fin D × Bool → ℝ) := by
  let e := (Grassmannian.exists_homeomorph_projectors B c).choose
  have := isCompact_iff_compactSpace.1 (Grassmannian.isCompact_projectorSet D c)
  have : CompactSpace (Grassmannian ℂ V c) := e.symm.compactSpace
  refine Continuous.isClosedEmbedding
    (continuous_matrixCoord.comp (continuous_subtype_val.comp e.continuous)) fun W W' h => ?_
  exact e.injective (Subtype.ext (congrArg toMatrix h))

/-- The coordinates of the points of a Grassmannian fill the set of projectors. -/
theorem range_grassmannianCoord :
    range (grassmannianCoord B : Grassmannian ℂ V c → Fin D × Fin D × Bool → ℝ) =
      grassmannianSet D c := by
  let e := (Grassmannian.exists_homeomorph_projectors B c).choose
  refine Subset.antisymm (range_subset_iff.2 fun W => (e W).2) fun x hx => ?_
  refine ⟨e.symm ⟨toMatrix x, hx⟩, ?_⟩
  show matrixCoord (e (e.symm _) : Matrix (Fin D) (Fin D) ℂ) = x
  rw [Homeomorph.apply_symm_apply]
  exact matrixCoord_toMatrix x

/-- A linear map carries one subspace into another exactly when the equation in the coordinates
holds. -/
theorem map_le_iff_toMatrix (T : V →ₗ[ℂ] V) (W : Grassmannian ℂ V a) (W' : Grassmannian ℂ V b) :
    (∀ w ∈ W.toSubmodule, T w ∈ W'.toSubmodule) ↔
      toMatrix (grassmannianCoord B W') * LinearMap.toMatrix B B T *
        (1 - toMatrix (grassmannianCoord B W)) = 0 := by
  set p := toMatrix (grassmannianCoord B W)
  set q := toMatrix (grassmannianCoord B W')
  have hp : Grassmannian.IsProjector B W p := isProjector_toMatrix_grassmannianCoord B W
  have hq : Grassmannian.IsProjector B W' q := isProjector_toMatrix_grassmannianCoord B W'
  have hT : ∀ x, B.equivFun (T x) = LinearMap.toMatrix B B T *ᵥ B.equivFun x := fun x => by
    simp only [Basis.equivFun_apply]
    exact (LinearMap.toMatrix_mulVec_repr B B T x).symm
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    have hx : B.equivFun.symm ((1 - p) *ᵥ y) ∈ W.toSubmodule := by
      rw [hp.2.2, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, mul_sub, mul_one, hp.1,
        sub_self, Matrix.zero_mulVec]
    have hqx := (hq.2.2 _).1 (h _ hx)
    rw [hT, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at hqx
    simpa only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply] using hqx
  · intro h w hw
    have hw0 : (1 - p) *ᵥ B.equivFun w = B.equivFun w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, (hp.2.2 w).1 hw, sub_zero]
    rw [hq.2.2, hT, ← hw0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]

/-- The coordinates of a pair of subspaces, those of the two points side by side. -/
def grassmannianPairCoord (W : Grassmannian ℂ V a × Grassmannian ℂ V b) :
    (Fin D × Fin D × Bool) ⊕ (Fin D × Fin D × Bool) → ℝ :=
  Sum.elim (grassmannianCoord B W.1) (grassmannianCoord B W.2)

/-- The coordinates embed a product of two Grassmannians as a closed set. -/
theorem isClosedEmbedding_grassmannianPairCoord :
    IsClosedEmbedding (grassmannianPairCoord B :
      Grassmannian ℂ V a × Grassmannian ℂ V b →
        (Fin D × Fin D × Bool) ⊕ (Fin D × Fin D × Bool) → ℝ) :=
  (Homeomorph.sumArrowHomeomorphProdArrow.symm.isClosedEmbedding).comp
    ((isClosedEmbedding_grassmannianCoord B).prodMap (isClosedEmbedding_grassmannianCoord B))

open _root_.PlaneCurve in
/-- The coordinates of a nested punctual Hilbert scheme form a compact algebraic set. -/
theorem isAlgebraic_image_nestedHilbertImage {f : convergentSeries} {l m N : ℕ} (hN : l + m ≤ N)
    {D : ℕ} (B : Basis (Fin D) ℂ (Truncation f N)) :
    IsAlgebraic (grassmannianPairCoord B '' nestedHilbertImage f l m N) ∧
      IsCompact (grassmannianPairCoord B '' nestedHilbertImage f l m N) := by
  have := finite_truncation f N
  refine ⟨?_, (Grassmannian.IsZariskiClosedPair.compactSpace
    (isZariskiClosedPair_nestedHilbertImage hN) |> isCompact_iff_compactSpace.2).image
    (isClosedEmbedding_grassmannianPairCoord B).continuous⟩
  convert (((isAlgebraic_grassmannianSet D l).coordProd
    (isAlgebraic_grassmannianSet D (l + m))).inter
    (isAlgebraic_setOf_mul_mul_eq_zero Sum.inl Sum.inr (LinearMap.toMatrix B B LinearMap.id))).inter
    (IsAlgebraic.iInter_finset Finset.univ fun k _ => isAlgebraic_setOf_mul_mul_eq_zero Sum.inr
      Sum.inl (LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N k)))) using 1
  ext z
  simp only [mem_inter_iff, mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq, coordProd,
    ← range_grassmannianCoord B]
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨h₁, h₂⟩ := (mem_nestedHilbertImage_iff hN W).1 hW
    exact ⟨⟨⟨⟨W.1, rfl⟩, W.2, rfl⟩,
        (map_le_iff_toMatrix B LinearMap.id W.2 W.1).1 fun w hw => h₁ hw⟩,
      fun k => (map_le_iff_toMatrix B (LinearMap.mulLeft ℂ _) W.1 W.2).1 fun w hw => h₂ k w hw⟩
  · rintro ⟨⟨⟨⟨W₁, h₁⟩, W₂, h₂⟩, h₃⟩, h₄⟩
    rw [← h₁, ← h₂] at h₃ h₄
    refine ⟨(W₁, W₂), (mem_nestedHilbertImage_iff hN _).2
      ⟨(map_le_iff_toMatrix B LinearMap.id W₂ W₁).2 h₃,
        fun k => (map_le_iff_toMatrix B (LinearMap.mulLeft ℂ _) W₁ W₂).2 (h₄ k)⟩, ?_⟩
    funext t
    rcases t with t | t
    · exact congrFun h₁ t
    · exact congrFun h₂ t

open _root_.PlaneCurve in
/-- The coordinates of a nested punctual Hilbert scheme have its Euler characteristic. -/
theorem eulerCharacteristic_image_nestedHilbertImage {f : convergentSeries} {l m N D : ℕ}
    (hN : l + m ≤ N) (B : Basis (Fin D) ℂ (Truncation f N)) :
    eulerCharacteristic ↥(grassmannianPairCoord B '' nestedHilbertImage f l m N) =
      eulerCharacteristic (nestedHilbertSpaceAt f l m N) := by
  rw [nestedHilbertSpaceAt_eq hN]
  exact (eulerCharacteristic_eq_of_homeomorph
    ((isClosedEmbedding_grassmannianPairCoord B).isEmbedding.homeomorphImage
      (nestedHilbertImage f l m N))).symm

end SkeinStructure.Constructible

end
