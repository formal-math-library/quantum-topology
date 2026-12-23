/-
Sets of subspaces in the coordinates of their orthogonal projectors.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelProjector
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega

/-!
# Sets of subspaces

The coordinates of a subspace of `ι → ℂ` are those of the orthogonal projector onto it, so they
determine it, and all subspaces fill the algebraic set of the Hermitian idempotents.  The image
under a matrix injective on the subspace has the image projector, so linear equivalences act
regularly, and the Euler characteristic of sets of subspaces is additive and invariant.

## Main results

* `SkeinStructure.PlaneCurve.subspaceCoord_eq_matrixCoord`: uniqueness of the projector.
* `SkeinStructure.PlaneCurve.range_subspaceCoord`: the coordinates that occur.
* `SkeinStructure.PlaneCurve.subspaceCoord_map`: the coordinates of an image.
* `SkeinStructure.PlaneCurve.isConstructible_setOf_map_le`: invariant subspaces of one dimension.
* `SkeinStructure.PlaneCurve.chi_subspaceCoord_eq_of_bijOn`,
  `SkeinStructure.PlaneCurve.subspaceChi_union`,
  `SkeinStructure.PlaneCurve.subspaceSum_eq_sum`,
  `SkeinStructure.PlaneCurve.subspaceChi_image_linearEquiv`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ))

/-- The matrix of the coordinates is that of the orthogonal projection. -/
theorem toMatrix_subspaceCoord_mulVec_eq (v : ι → ℂ) :
    toMatrix (subspaceCoord W) *ᵥ v =
      ((W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap).starProjection
        (WithLp.toLp 2 v)).ofLp := by
  have hv : WithLp.toLp 2 v = ∑ k, v k • EuclideanSpace.single k (1 : ℂ) := by
    ext i
    simp [Pi.single_apply]
  funext i
  rw [hv]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The projector fixes exactly the points of the subspace. -/
theorem toMatrix_subspaceCoord_mulVec_eq_self_iff (v : ι → ℂ) :
    toMatrix (subspaceCoord W) *ᵥ v = v ↔ v ∈ W := by
  set W' := W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  rw [toMatrix_subspaceCoord_mulVec_eq]
  have h : WithLp.toLp 2 v ∈ W' ↔ v ∈ W := by
    simp [W']
  rw [← h, ← Submodule.starProjection_eq_self_iff]
  exact ⟨fun h => WithLp.ofLp_injective 2 h, fun h => congrArg WithLp.ofLp h⟩

/-- The projector of a subspace takes values in it. -/
theorem toMatrix_subspaceCoord_mulVec_mem (v : ι → ℂ) :
    toMatrix (subspaceCoord W) *ᵥ v ∈ W := by
  rw [toMatrix_subspaceCoord_mulVec_eq]
  obtain ⟨w, hw, h⟩ := Submodule.mem_map.1
    (Submodule.starProjection_apply_mem (W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap)
      (WithLp.toLp 2 v))
  rw [← h]
  simpa using hw

/-- A subspace is the range of its projector. -/
theorem range_toMatrix_subspaceCoord (W : Submodule ℂ (ι → ℂ)) :
    LinearMap.range (toMatrix (subspaceCoord W)).toLin' = W := by
  refine le_antisymm ?_ fun w hw => ⟨w, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact toMatrix_subspaceCoord_mulVec_mem W v
  · exact (toMatrix_subspaceCoord_mulVec_eq_self_iff W w).2 hw

/-- A subspace is the kernel of the complementary projector. -/
theorem ker_one_sub_toMatrix_subspaceCoord (W : Submodule ℂ (ι → ℂ)) :
    LinearMap.ker (1 - toMatrix (subspaceCoord W)).toLin' = W := by
  ext v
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm, toMatrix_subspaceCoord_mulVec_eq_self_iff]

/-- The projector of a subspace is idempotent. -/
theorem toMatrix_subspaceCoord_mul_self :
    toMatrix (subspaceCoord W) * toMatrix (subspaceCoord W) = toMatrix (subspaceCoord W) :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    exact (toMatrix_subspaceCoord_mulVec_eq_self_iff W _).2 (toMatrix_subspaceCoord_mulVec_mem W v)

/-- The projector of a subspace is Hermitian. -/
theorem conjTranspose_toMatrix_subspaceCoord :
    (toMatrix (subspaceCoord W))ᴴ = toMatrix (subspaceCoord W) := by
  ext i k
  set K := W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  have h : ∀ i k, toMatrix (subspaceCoord W) i k =
      inner ℂ (EuclideanSpace.single i (1 : ℂ)) (K.starProjection (EuclideanSpace.single k 1)) :=
    fun i k => by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rfl
  rw [conjTranspose_apply, h, h, Complex.star_def, inner_conj_symm,
    Submodule.inner_starProjection_left_eq_right]

/-- An orthogonal projector that fixes exactly the points of `W` is that of `W`. -/
theorem subspaceCoord_eq_matrixCoord {q : Matrix ι ι ℂ} (hq : q * q = q) (hqH : qᴴ = q)
    (hfix : ∀ v, q *ᵥ v = v ↔ v ∈ W) : subspaceCoord W = matrixCoord q := by
  set p := toMatrix (subspaceCoord W)
  have hpq : p = q := by
    refine eq_of_mul_eq_of_mul_eq (conjTranspose_toMatrix_subspaceCoord W) hqH ?_ ?_
    · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      exact (toMatrix_subspaceCoord_mulVec_eq_self_iff W _).2
        ((hfix _).1 (by rw [Matrix.mulVec_mulVec, hq]))
    · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      exact (hfix _).2 (toMatrix_subspaceCoord_mulVec_mem W v)
  rw [← hpq]
  exact (matrixCoord_toMatrix _).symm

/-- The coordinates determine the subspace. -/
theorem subspaceCoord_injective :
    Function.Injective (subspaceCoord : Submodule ℂ (ι → ℂ) → ι × ι × Bool → ℝ) := fun W W' h =>
  Submodule.ext fun v => by
    rw [← toMatrix_subspaceCoord_mulVec_eq_self_iff W, h,
      toMatrix_subspaceCoord_mulVec_eq_self_iff W']

/-- The trace of the projector is the dimension. -/
theorem trace_toMatrix_subspaceCoord :
    (toMatrix (subspaceCoord W)).trace = (finrank ℂ W : ℂ) := by
  have hproj : LinearMap.IsProj W (toMatrix (subspaceCoord W)).toLin' :=
    ⟨fun v => toMatrix_subspaceCoord_mulVec_mem W v,
      fun v hv => (toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv⟩
  rw [← Matrix.trace_toLin'_eq, hproj.trace]

/-- The coordinates of all subspaces fill the orthogonal projectors. -/
theorem range_subspaceCoord :
    range (subspaceCoord : Submodule ℂ (ι → ℂ) → ι × ι × Bool → ℝ) =
      {x | toMatrix x * toMatrix x = toMatrix x ∧ (toMatrix x)ᴴ = toMatrix x} := by
  refine Subset.antisymm (range_subset_iff.2 fun W => ⟨toMatrix_subspaceCoord_mul_self W,
    conjTranspose_toMatrix_subspaceCoord W⟩) fun x hx => ?_
  refine ⟨LinearMap.range (toMatrix x).toLin', ?_⟩
  rw [subspaceCoord_eq_matrixCoord (q := toMatrix x) _ hx.1 hx.2 fun v => ?_, matrixCoord_toMatrix]
  refine ⟨fun h => ⟨v, by rw [Matrix.toLin'_apply, h]⟩, ?_⟩
  rintro ⟨u, rfl⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hx.1]

/-- The image under a matrix injective on the subspace has the image projector. -/
theorem subspaceCoord_map {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℂ)
    (hA : ∀ v ∈ W, A *ᵥ v = 0 → v = 0) :
    subspaceCoord (W.map A.toLin') =
      matrixCoord (imageProjector A (toMatrix (subspaceCoord W))) := by
  set p := toMatrix (subspaceCoord W)
  have hA' : ∀ v, (A * p) *ᵥ v = 0 → p *ᵥ v = 0 := fun v hv =>
    hA _ (toMatrix_subspaceCoord_mulVec_mem W v) (by rw [Matrix.mulVec_mulVec, hv])
  obtain ⟨h1, h2, -, hfix, X, hX⟩ := imageProjector_spec (toMatrix_subspaceCoord_mul_self W)
    (conjTranspose_toMatrix_subspaceCoord W) hA'
  refine subspaceCoord_eq_matrixCoord _ h1 h2 fun v => ⟨fun h => ?_, ?_⟩
  · refine Submodule.mem_map.2 ⟨p *ᵥ (X *ᵥ v), toMatrix_subspaceCoord_mulVec_mem W _, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hX, h]
  · rintro ⟨w, hw, rfl⟩
    rw [Matrix.toLin'_apply, ← (toMatrix_subspaceCoord_mulVec_eq_self_iff W w).2 hw,
      Matrix.mulVec_mulVec w, Matrix.mulVec_mulVec w]
    exact congrArg (· *ᵥ w) hfix

/-- The kernel of a matrix has the kernel projector. -/
theorem subspaceCoord_ker {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) :
    subspaceCoord (LinearMap.ker M.toLin') = matrixCoord (kernelProjector M) :=
  subspaceCoord_eq_matrixCoord _ (kernelProjector_mul_self M) (conjTranspose_kernelProjector M)
    fun v => by rw [kernelProjector_mulVec_eq_self_iff, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- An equation between two matrices of complex polynomials in real variables is algebraic. -/
theorem isAlgebraic_setOf_map_eq {σ κ μ : Type} [Fintype κ] [Fintype μ]
    (G H : Matrix κ μ (MvPolynomial σ ℂ)) :
    IsAlgebraic {x : σ → ℝ | G.map (MvPolynomial.eval fun i => (x i : ℂ)) =
      H.map (MvPolynomial.eval fun i => (x i : ℂ))} := by
  convert isAlgebraic_setOf_forall_eval_eq_zero fun t : κ × μ => G t.1 t.2 - H t.1 t.2 using 1
  ext x
  simp only [mem_ofPred_eq, Prod.forall, map_sub, sub_eq_zero, ← Matrix.ext_iff, Matrix.map_apply]

/-- The coordinates of all subspaces form an algebraic set. -/
theorem isAlgebraic_range_subspaceCoord :
    IsAlgebraic (range (subspaceCoord : Submodule ℂ (ι → ℂ) → ι × ι × Bool → ℝ)) := by
  convert (isAlgebraic_setOf_map_eq (genericMatrix ι ι * genericMatrix ι ι)
    (genericMatrix ι ι)).inter (isAlgebraic_setOf_map_eq (genericAdjoint ι ι) (genericMatrix ι ι))
    using 1
  ext x
  simp only [range_subspaceCoord, mem_inter_iff, mem_ofPred_eq, Matrix.map_mul, map_genericMatrix,
    map_genericAdjoint]

/-- The subspaces of dimension `c` form an algebraic set. -/
theorem isAlgebraic_image_setOf_finrank_eq (c : ℕ) :
    IsAlgebraic (subspaceCoord '' {W : Submodule ℂ (ι → ℂ) | finrank ℂ W = c}) := by
  convert isAlgebraic_range_subspaceCoord.inter (isAlgebraic_setOf_forall_eval_eq_zero
    fun _ : Unit => (genericMatrix ι ι).trace - MvPolynomial.C (c : ℂ)) using 1
  ext x
  have ht : MvPolynomial.eval (fun i => (x i : ℂ)) (genericMatrix ι ι).trace =
      (toMatrix x).trace := by
    rw [← map_genericMatrix x]
    exact map_sum _ _ _
  simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_range, forall_const, map_sub,
    MvPolynomial.eval_C, sub_eq_zero, ht]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨⟨W, rfl⟩, by rw [trace_toMatrix_subspaceCoord, hW]⟩
  · rintro ⟨⟨W, rfl⟩, h⟩
    rw [trace_toMatrix_subspaceCoord] at h
    exact ⟨W, by exact_mod_cast h, rfl⟩

variable {W} in
/-- Invariance under a linear map is one matrix equation. -/
theorem map_le_iff_toMatrix_subspaceCoord (T : (ι → ℂ) →ₗ[ℂ] ι → ℂ) :
    W.map T ≤ W ↔
      toMatrix (subspaceCoord W) * LinearMap.toMatrix' T * toMatrix (subspaceCoord W) =
        LinearMap.toMatrix' T * toMatrix (subspaceCoord W) := by
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact (toMatrix_subspaceCoord_mulVec_eq_self_iff W _).2
      (h (Submodule.mem_map_of_mem (toMatrix_subspaceCoord_mulVec_mem W v)))
  · rintro h _ ⟨w, hw, rfl⟩
    rw [← toMatrix_subspaceCoord_mulVec_eq_self_iff W]
    conv_lhs => rw [← (toMatrix_subspaceCoord_mulVec_eq_self_iff W w).2 hw]
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      ← Matrix.mulVec_mulVec, (toMatrix_subspaceCoord_mulVec_eq_self_iff W w).2 hw,
      LinearMap.toMatrix'_mulVec]

/-- The invariant subspaces of one dimension form a constructible set. -/
theorem isConstructible_setOf_map_le (T : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (c : ℕ) :
    IsConstructible
      (subspaceCoord '' {W : Submodule ℂ (ι → ℂ) | W.map T ≤ W ∧ finrank ℂ W = c}) := by
  refine IsAlgebraic.isConstructible ?_
  convert (isAlgebraic_image_setOf_finrank_eq (ι := ι) c).inter (isAlgebraic_setOf_map_eq
    (genericMatrix ι ι * (LinearMap.toMatrix' T).map MvPolynomial.C * genericMatrix ι ι)
    ((LinearMap.toMatrix' T).map MvPolynomial.C * genericMatrix ι ι)) using 1
  ext x
  have hC : ((LinearMap.toMatrix' T).map MvPolynomial.C).map
      (MvPolynomial.eval fun i => (x i : ℂ)) = LinearMap.toMatrix' T :=
    Matrix.ext fun i k => by simp
  simp only [mem_image, mem_ofPred_eq, mem_inter_iff, Matrix.map_mul, map_genericMatrix, hC]
  constructor
  · rintro ⟨W, ⟨h, hc⟩, rfl⟩
    exact ⟨⟨W, hc, rfl⟩, (map_le_iff_toMatrix_subspaceCoord T).1 h⟩
  · rintro ⟨⟨W, hc, rfl⟩, h⟩
    exact ⟨W, ⟨(map_le_iff_toMatrix_subspaceCoord T).2 h, hc⟩, rfl⟩

/-- A regular bijection with regular inverse preserves the Euler characteristic. -/
theorem chi_subspaceCoord_eq_of_bijOn {S : Set (Submodule ℂ (ι → ℂ))} {σ : Type} [Fintype σ]
    {Y : Set (σ → ℝ)} (e : Submodule ℂ (ι → ℂ) → σ → ℝ)
    (hS : IsConstructible (subspaceCoord '' S)) (hY : IsConstructible Y) (he : BijOn e S Y)
    (hreg : ∃ f, IsRegularOn f (subspaceCoord '' S) ∧ ∀ W ∈ S, f (subspaceCoord W) = e W)
    (hinv : ∃ g, IsRegularOn g Y ∧ ∀ W ∈ S, g (e W) = subspaceCoord W) :
    subspaceChi S = chi Y := by
  obtain ⟨f, hf, hfe⟩ := hreg
  obtain ⟨g, hg, hge⟩ := hinv
  refine chi_eq_of_bijOn hS hY f g hf hg ⟨?_, fun y hy => ?_⟩ ?_ fun y hy => ?_
  · rintro _ ⟨W, hW, rfl⟩
    rw [hfe W hW, hge W hW]
  · obtain ⟨W, hW, rfl⟩ := he.surjOn hy
    rw [hge W hW, hfe W hW]
  · rintro _ ⟨W, hW, rfl⟩
    rw [hfe W hW]
    exact he.mapsTo hW
  · obtain ⟨W, hW, rfl⟩ := he.surjOn hy
    exact ⟨W, hW, (hge W hW).symm⟩

/-- The Euler characteristic of sets of subspaces is additive. -/
theorem subspaceChi_union {S T : Set (Submodule ℂ (ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S)) (hT : IsConstructible (subspaceCoord '' T))
    (h : Disjoint S T) : subspaceChi (S ∪ T) = subspaceChi S + subspaceChi T := by
  have := chi_union_add_inter hS hT
  rw [disjoint_iff_inter_eq_empty.1 ((disjoint_image_iff subspaceCoord_injective).2 h), chi_empty,
    add_zero, ← image_union] at this
  exact this

/-- The sum of a function constant on the pieces of a finite constructible partition. -/
theorem subspaceSum_eq_sum {A : Type*} [AddCommGroup A] {S : Set (Submodule ℂ (ι → ℂ))}
    {φ : Submodule ℂ (ι → ℂ) → A} {m : ℕ} (P : Fin m → Set (Submodule ℂ (ι → ℂ))) (v : Fin m → A)
    (hP : ∀ k, IsConstructible (subspaceCoord '' P k))
    (hd : Pairwise fun k k' => Disjoint (P k) (P k'))
    (hS : S = ⋃ k, P k) (hv : ∀ k, ∀ W ∈ P k, φ W = v k) :
    subspaceSum S φ = ∑ k, subspaceChi (P k) • v k := by
  classical
  have hfib : ∀ a, subspaceChi (S ∩ φ ⁻¹' {a}) =
      ∑ k ∈ Finset.univ.filter fun k => v k = a, subspaceChi (P k) := fun a => by
    have heq : subspaceCoord '' (S ∩ φ ⁻¹' {a}) =
        ⋃ k ∈ Finset.univ.filter fun k => v k = a, subspaceCoord '' P k := by
      ext x
      simp only [mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, hS]
      constructor
      · rintro ⟨W, ⟨⟨k, hk⟩, hW⟩, rfl⟩
        exact ⟨k, (hv k W hk).symm.trans hW, W, hk, rfl⟩
      · rintro ⟨k, rfl, W, hk, rfl⟩
        exact ⟨W, ⟨⟨k, hk⟩, hv k W hk⟩, rfl⟩
    rw [subspaceChi, heq]
    exact chi_iUnion_finset _ (fun k _ => hP k) fun k _ k' _ hkk' =>
      (disjoint_image_iff subspaceCoord_injective).2 (hd hkk')
  rw [subspaceSum, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image v) ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := Finset.univ.image v)
      fun k _ => Finset.mem_image_of_mem v (Finset.mem_univ k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hfib, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  · intro a ha
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    by_contra hna
    refine ha ?_
    simp only [hfib]
    rw [Finset.filter_eq_empty_iff.2 fun k _ hk => hna ⟨k, hk⟩, Finset.sum_empty, zero_smul]

/-- A matrix of rational functions is a regular map in real coordinates. -/
theorem isRegularOn_matrixCoord {σ κ μ : Type} [Finite κ] [Finite μ] {X : Set (σ → ℝ)}
    {A : (σ → ℝ) → Matrix κ μ ℂ} (hA : ∀ i k, IsRationalOn (fun x => A x i k) X) :
    IsRegularOn (fun x => matrixCoord (A x)) X :=
  isRegularOn_of_isRationalOn hA

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The coordinates of the image of a subspace are regular in those of the subspace. -/
theorem exists_isRegularOn_map (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) :
    ∃ f, IsRegularOn f (range (subspaceCoord : Submodule ℂ (ι → ℂ) → ι × ι × Bool → ℝ)) ∧
      ∀ W, f (subspaceCoord W) = subspaceCoord (W.map e.toLinearMap) := by
  set A := LinearMap.toMatrix' e.toLinearMap
  have hA : ∀ v, A *ᵥ v = 0 → v = 0 := fun v h => by
    rwa [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, e.map_eq_zero_iff] at h
  refine ⟨fun x => matrixCoord (imageProjector A (toMatrix x)), isRegularOn_matrixCoord
    (isRationalOn_imageProjector (fun i k => IsRationalOn.const _ _)
      (isRationalOn_toMatrix id _) ?_), fun W => ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact det_imageProjector_ne_zero (toMatrix_subspaceCoord_mul_self W)
      (conjTranspose_toMatrix_subspaceCoord W) fun v h => hA _ (by rwa [Matrix.mulVec_mulVec])
  · show matrixCoord (imageProjector A (toMatrix (subspaceCoord W))) = _
    rw [← subspaceCoord_map W A fun v _ => hA v, Matrix.toLin'_toMatrix']

/-- A linear equivalence preserves constructibility. -/
theorem isConstructible_image_linearEquiv (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ)
    {S : Set (Submodule ℂ (ι → ℂ))} (hS : IsConstructible (subspaceCoord '' S)) :
    IsConstructible (subspaceCoord '' ((fun W => W.map e.toLinearMap) '' S)) := by
  obtain ⟨g, hg, hgW⟩ := exists_isRegularOn_map e.symm
  convert hg.isConstructible_preimage isAlgebraic_range_subspaceCoord.isConstructible hS using 1
  ext x
  simp only [image_image, mem_image, mem_inter_iff, mem_range, mem_preimage]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨⟨_, rfl⟩, W, hW, ?_⟩
    rw [hgW, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
  · rintro ⟨⟨U, rfl⟩, W, hW, h⟩
    refine ⟨W, hW, ?_⟩
    rw [hgW] at h
    rw [subspaceCoord_injective h, ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

/-- A linear equivalence preserves the Euler characteristic of a set of subspaces. -/
theorem subspaceChi_image_linearEquiv (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) {S : Set (Submodule ℂ (ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S)) :
    subspaceChi ((fun W => W.map e.toLinearMap) '' S) = subspaceChi S := by
  obtain ⟨f, hf, hfW⟩ := exists_isRegularOn_map e
  obtain ⟨g, hg, hgW⟩ := exists_isRegularOn_map e.symm
  refine (chi_subspaceCoord_eq_of_bijOn (fun W => subspaceCoord (W.map e.toLinearMap)) hS
    (isConstructible_image_linearEquiv e hS) ⟨fun W hW => ⟨_, ⟨W, hW, rfl⟩, rfl⟩, ?_, ?_⟩
    ⟨f, hf.mono (image_subset_range _ _), fun W _ => hfW W⟩
    ⟨g, hg.mono (image_subset_range _ _), fun W _ => ?_⟩).symm
  · intro W _ W' _ h
    exact Submodule.map_injective_of_injective e.injective (subspaceCoord_injective h)
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, rfl⟩
  · rw [hgW, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

end SkeinStructure.PlaneCurve

end
