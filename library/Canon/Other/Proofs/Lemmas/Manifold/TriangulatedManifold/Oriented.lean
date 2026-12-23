import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Coefficients
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.StraightPush
import Canon.Other.Proofs.Lemmas.Manifold.SignedTetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# Oriented triangulations of closed oriented three-manifolds

A closed oriented smooth three-manifold has a triangulation by an oriented singular manifold.
Take the triangulation by a smooth complex and coherent signs: their sum is a cycle, and at an
inner point of one smooth tetrahedron it has the class of one of the two orientations. The signs
are turned round on the components where it is the opposite one.

## Main results

* `Canon.exists_isOrientedTriangulation`
-/

noncomputable section

open Set Filter Module Geometry
open scoped Manifold ContDiff Topology

namespace Canon

namespace OrderedSimplicialComplex.Simplex

variable {V : Type} [DecidableEq V] [Fintype V] {K : OrderedSimplicialComplex V} {n : ℕ}

/-- The coordinate at a vertex of a point of a simplex is its weight there. -/
theorem toRealization_apply (t : K.Simplex n) (s : stdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    (t.toRealization s).1 (t.1 k) = s k := by
  show stdSimplex.map t.1 s (t.1 k) = s k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single k (fun j hj hjk ↦ absurd (t.injective (Finset.mem_filter.1 hj).2) hjk)
      (by simp)]

/-- A point of a simplex has no weight off its vertices. -/
theorem toRealization_apply_eq_zero (t : K.Simplex n) (s : stdSimplex ℝ (Fin (n + 1))) {v : V}
    (hv : v ∉ t.vertices) : (t.toRealization s).1 v = 0 := by
  show stdSimplex.map t.1 s v = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi ↦ absurd
    (Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩) hv

/-- An affine combination over the coordinates of a point of a simplex is one over the weights. -/
theorem sum_toRealization_smul {W : Type*} [AddCommMonoid W] [Module ℝ W] (t : K.Simplex n)
    (s : stdSimplex ℝ (Fin (n + 1))) (P : V → W) :
    ∑ v, (t.toRealization s).1 v • P v = ∑ k, s k • P (t.1 k) := by
  rw [← Finset.sum_subset (Finset.subset_univ t.vertices) fun v _ hv ↦ by
    rw [toRealization_apply_eq_zero t s hv, zero_smul]]
  refine (Finset.sum_image fun a _ b _ h ↦ t.injective h).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ by rw [toRealization_apply]

/-- A point with all weights positive is on no other simplex of the same dimension. -/
theorem toRealization_ne {t t' : K.Simplex n} (hne : t' ≠ t) {s : stdSimplex ℝ (Fin (n + 1))}
    (hs : ∀ k, 0 < s k) (s' : stdSimplex ℝ (Fin (n + 1))) :
    t'.toRealization s' ≠ t.toRealization s := by
  intro h
  refine hne (eq_of_vertices_eq (Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [card_vertices, card_vertices])).symm)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  by_contra hk
  have := toRealization_apply_eq_zero t' s' hk
  rw [h, toRealization_apply] at this
  exact (hs k).ne' this

end OrderedSimplicialComplex.Simplex

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- At its barycentre a singular tetrahedron read from a face of a smooth complex has the class of
one of two opposite orientations. -/
theorem IsSmoothComplex.hasLocalOrientationClass_or {K : SimplicialComplex ℝ E} {h : E → M}
    (hh : IsSmoothComplex K h) (o : ManifoldOrientation (𝓡 3) M) {u : Fin 4 → E}
    (hu : Function.Injective u) {t : Finset E} (ht : t ∈ K.faces) (htu : (t : Set E) = range u)
    {τ : SingularSimplex M 3} (hτ : ∀ s, τ s = h (∑ k, s k • u k))
    {s₀ : stdSimplex ℝ (Fin 4)} (hs₀ : ∀ k, 0 < s₀ k) :
    HasLocalOrientationClass o (τ s₀) τ.toChain ∨
      HasLocalOrientationClass (-o) (τ s₀) τ.toChain := by
  classical
  have hind : AffineIndependent ℝ u := by
    have := K.indep ht
    let e : Fin 4 ↪ t := ⟨fun k ↦ ⟨u k, htu.symm.subset (mem_range_self k)⟩,
      fun a b hab ↦ hu (congrArg Subtype.val hab)⟩
    exact this.comp_embedding e
  -- the linear part of the affine map onto the face
  let lin : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    ∑ k : Fin 3, (EuclideanSpace.proj k).smulRight (u k.succ - u 0)
  have hlin : ∀ x, lin x = ∑ k : Fin 3, x k • (u k.succ - u 0) := fun x ↦ by simp [lin]
  have hlin' : ∀ x, lin x = 0 → x = 0 := fun x hx ↦ by
    have hli := ((affineIndependent_iff_linearIndependent_vsub ℝ u 0).1 hind).comp
      (fun k : Fin 3 ↦ (⟨k.succ, k.succ_ne_zero⟩ : {i : Fin 4 // i ≠ 0}))
      fun a b hab ↦ Fin.succ_injective 3 (congrArg Subtype.val hab)
    ext k
    exact Fintype.linearIndependent_iff.1 hli (fun k ↦ x k) (by
      rw [hlin] at hx
      exact hx) k
  let A : EuclideanSpace ℝ (Fin 3) → E := fun x ↦ u 0 + lin x
  -- the standard tetrahedron and a retraction onto it
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 fun k ↦ EuclideanSpace.single k 1
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ 1}
  let den : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ max 1 (∑ k, max (x k) 0)
  let r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    (den x)⁻¹ • WithLp.toLp 2 fun k ↦ max (x k) 0
  have hden : ∀ x, 0 < den x := fun x ↦ zero_lt_one.trans_le (le_max_left _ _)
  have hr : ∀ x, r x ∈ D := fun x ↦ by
    refine ⟨fun k ↦ ?_, ?_⟩
    · simp only [r, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (hden x).le) (le_max_right _ _)
    · simp only [r, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (hden x), mul_one]
      exact le_max_right _ _
  have hrid : ∀ x ∈ D, r x = x := fun x hx ↦ by
    have h1 : ∀ k, max (x k) 0 = x k := fun k ↦ max_eq_left (hx.1 k)
    have h2 : den x = 1 := by simp only [den, h1, max_eq_left hx.2]
    ext k
    simp [r, h1, h2]
  have hAD : ∀ x ∈ D, A x ∈ convexHull ℝ (t : Set E) := fun x hx ↦ by
    let w : Fin 4 → ℝ := Fin.cons (1 - ∑ k, x k) fun k ↦ x k
    have hw : A x = ∑ k, w k • u k := by
      show u 0 + lin x = _
      rw [hlin]
      simp only [w, Fin.sum_univ_four, Fin.sum_univ_three, Fin.cons_zero, Fin.cons_succ,
        show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
        show (3 : Fin 4) = Fin.succ 2 from rfl]
      module
    rw [hw, htu]
    exact (convex_convexHull ℝ _).sum_mem
      (fun k _ ↦ Fin.cases (sub_nonneg.2 hx.2) (fun k ↦ hx.1 k) k)
      (by simp only [w, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, sub_add_cancel])
      fun k _ ↦ subset_convexHull ℝ _ (mem_range_self k)
  have hhull : convexHull ℝ (range v) ⊆ D := by
    refine convexHull_min (range_subset_iff.2 fun k ↦ ?_) fun x hx y hy a b ha hb hab ↦ ⟨?_, ?_⟩
    · refine Fin.cases ⟨fun k ↦ by simp [v], by simp [v]⟩ (fun j ↦ ⟨fun k ↦ ?_, ?_⟩) k
      · simp only [v, Fin.cons_succ, PiLp.single_apply]
        split_ifs <;> simp
      · simp [v, Fin.cons_succ]
    · exact fun k ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  have hcoord : ∀ (s : stdSimplex ℝ (Fin 4)) (k : Fin 3), straightSimplex v s k = s k.succ := by
    intro s k
    rw [straightSimplex_apply, Fin.sum_univ_succ (n := 3)]
    simp [v, Pi.single_apply]
  have hAs : ∀ s : stdSimplex ℝ (Fin 4), A (straightSimplex v s) = ∑ k, s k • u k := fun s ↦ by
    show u 0 + lin (straightSimplex v s) = _
    rw [hlin]
    simp only [hcoord]
    have h1 : s 0 + ∑ k : Fin 3, s k.succ = 1 := by
      rw [← Fin.sum_univ_succ (fun k : Fin 4 ↦ s k)]
      exact stdSimplex.sum_eq_one s
    rw [Fin.sum_univ_succ (n := 3), eq_sub_of_add_eq h1]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
    abel
  have hAc : Continuous A := continuous_const.add lin.continuous
  let F : C(EuclideanSpace ℝ (Fin 3), M) := ⟨fun x ↦ h (A (r x)),
    hh.continuousOn.comp_continuous (hAc.comp (by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun x ↦ (hden x).ne') ?_
      fun_prop)) fun x ↦ K.convexHull_subset_space ht (hAD _ (hr x))⟩
  have hF : F.comp (straightSimplex v) = τ := ContinuousMap.ext fun s ↦ by
    show h (A (r (straightSimplex v s))) = τ s
    rw [hrid _ (hhull (straightSimplex_mem (convex_convexHull ℝ _)
      (fun k ↦ subset_convexHull ℝ _ (mem_range_self k)) s)), hAs, hτ]
  set p := straightSimplex v s₀ with hp
  set y := τ s₀ with hy
  have hFp : F p = y := by rw [hy, ← hF]; rfl
  have hpD : p ∈ D := hhull (straightSimplex_mem (convex_convexHull ℝ _)
    (fun k ↦ subset_convexHull ℝ _ (mem_range_self k)) s₀)
  have huniq : ∀ q ∈ convexHull ℝ (range v), F q = y → q = p := by
    intro q hq hqy
    have e : A q = A p := by
      have := hqy.trans hFp.symm
      simp only [F, ContinuousMap.coe_mk, hrid q (hhull hq), hrid p hpD] at this
      exact hh.injOn (K.convexHull_subset_space ht (hAD _ (hhull hq)))
        (K.convexHull_subset_space ht (hAD _ hpD)) this
    exact sub_eq_zero.1 (hlin' _ (by rw [map_sub, sub_eq_zero]; exact add_left_cancel e))
  -- the map in the chart near the point
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) y
  obtain ⟨G, O, hO, hsub, hG, hGeq, hGinj⟩ :=
    hh.exists_contDiffOn_chart (φ := φ) contMDiffOn_chart contMDiffOn_chart_symm ht
  have hAp : A p ∈ convexHull ℝ (t : Set E) ∩ h ⁻¹' φ.source := by
    refine ⟨hAD _ hpD, ?_⟩
    rw [mem_preimage, show h (A p) = y by rw [← hFp]; exact congrArg (h ∘ A) (hrid p hpD).symm]
    exact mem_chart_source _ y
  have hlinspan : ∀ x, lin x ∈ vectorSpan ℝ (t : Set E) := fun x ↦ by
    rw [hlin, htu]
    exact sum_mem fun k _ ↦ Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (mem_range_self _) (mem_range_self _))
  let Lc := (fderiv ℝ G (A p)).comp lin
  have hLinj : Function.Injective Lc.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot'.2 fun x hx ↦
      hlin' x (hGinj (A p) hAp (lin x) (hlinspan x) hx)
  let L := (LinearEquiv.ofInjectiveEndo Lc.toLinearMap hLinj).toContinuousLinearEquiv
  have hd : HasFDerivAt (extChartAt (𝓡 3) y ∘ F)
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
    have hLc : (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = Lc :=
      ContinuousLinearMap.ext fun x ↦ rfl
    rw [hLc]
    have h1 : HasFDerivAt (G ∘ A) Lc p :=
      ((hG.contDiffAt (hO.mem_nhds (hsub hAp))).differentiableAt (by simp)).hasFDerivAt.comp p
        (lin.hasFDerivAt.const_add (u 0))
    refine h1.congr_of_eventuallyEq ?_
    have hint : {x : EuclideanSpace ℝ (Fin 3) | (∀ k, 0 < x k) ∧ ∑ k, x k < 1} ∈ 𝓝 p := by
      refine IsOpen.mem_nhds ?_ ⟨fun k ↦ hcoord s₀ k ▸ hs₀ _, ?_⟩
      · rw [ofPred_and, ofPred_forall]
        exact (isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const
          (PiLp.continuous_apply 2 _ k)).inter (isOpen_lt (by fun_prop) continuous_const)
      · simp only [hp, hcoord]
        have := stdSimplex.sum_eq_one s₀
        rw [Fin.sum_univ_succ] at this
        linarith [hs₀ 0]
    filter_upwards [hint] with x hx
    have hxD : x ∈ D := ⟨fun k ↦ (hx.1 k).le, hx.2.le⟩
    show extChartAt (𝓡 3) y (h (A (r x))) = G (A x)
    rw [hrid x hxD, ← hGeq (hAD x hxD)]
    simp [φ]
  obtain ⟨b, ε, hε, hb⟩ := exists_basis_isPositiveFrame (o.orient y)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  set w := fun k : Fin 3 ↦ L (simplexEdges v k)
  have hdet : b.det w ≠ 0 := by
    have hli : LinearIndependent ℝ w := by
      refine LinearIndependent.map' ?_ L.toLinearEquiv.toLinearMap L.toLinearEquiv.ker
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) hg
      simpa [simplexEdges, v, Pi.single_apply] using this
    exact ((b.is_basis_iff_det (v := w)).1
      ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero
  rcases lt_or_gt_of_ne (mul_ne_zero hε hdet) with hneg | hpos
  · right
    rw [← hF]
    exact hasLocalOrientationClass_comp_straightSimplex (o := -o) hs₀ rfl hFp huniq hd
      ((hb w).2.2 hneg)
  · left
    rw [← hF]
    exact hasLocalOrientationClass_comp_straightSimplex hs₀ rfl hFp huniq hd ((hb w).1.2 hpos)

end Local

/-- A closed oriented smooth three-manifold, connected or not, has an oriented triangulation. -/
theorem exists_isOrientedTriangulation (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) :
    ∃ (n : ℕ) (S : OrientedSingularManifold (Fin n))
      (h : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M),
      S.IsOrientedTriangulation h o := by
  classical
  rcases isEmpty_or_nonempty M with hE | hne
  · let K : OrderedSimplicialComplex (Fin 0) :=
      { toAbstractSimplicialComplex := ⊥
        rel := fun _ _ ↦ False
        mem_of_rel := fun h ↦ h.elim
        rel_irrefl := fun _ h ↦ h
        rel_trans := fun _ u ↦ u.elim0
        rel_or_rel := fun _ u ↦ u.elim0 }
    let S : OrientedSingularManifold (Fin 0) :=
      { K with
        isSingularManifold :=
          { card_le := fun s _ ↦ le_trans (Finset.card_le_univ s) (by simp)
            edge_link_connected := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h
            edge_link_degree := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h
            triangle_link := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h }
        sign := fun _ ↦ 1
        sign_coherent := fun a ↦ (a.1 0).elim0 }
    have : IsEmpty (geometricRealization S.toAbstractSimplicialComplex) :=
      ⟨fun x ↦ by obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2; simpa using hx.1.2⟩
    refine ⟨0, S, Homeomorph.empty, ?_, fun x ↦ isEmptyElim x⟩
    have : IsEmpty (S.Simplex 3) := ⟨fun t ↦ (t.1 0).elim0⟩
    simp
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨m, K, g, T, ι, hh, hT, hTg⟩ := exists_smooth_triangulation (M := M)
  obtain ⟨S, hS⟩ := T.exists_orientedSingularManifold
    (isOrientableManifold_of_manifoldOrientation o)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  let h : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M :=
    (Homeomorph.setCongr (by rw [hS])).trans T.homeo
  have hM := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 3) (M := M)
    manifoldInterior_eq_univ_of_chartedSpace
  let τ : S.Simplex 3 → SingularSimplex M 3 := fun r ↦
    ContinuousMap.comp ⟨h, h.continuous⟩ r.toRealization
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : stdSimplex ℝ (Fin 4), ∀ k, 0 < s₀ k :=
    ⟨⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_four]⟩,
      fun _ ↦ show (0 : ℝ) < 1 / 4 by norm_num⟩
  have hclass : ∀ t, HasLocalOrientationClass o (τ t s₀) (τ t).toChain ∨
      HasLocalOrientationClass (-o) (τ t s₀) (τ t).toChain := fun t ↦
    hh.hasLocalOrientationClass_or o (u := fun k ↦ ι (t.1 k))
      (ι.injective.comp t.injective) ((hT _).1 (hS ▸ t.2.2 : t.vertices ∈ T.complex.faces))
      (by simp [OrderedSimplicialComplex.Simplex.vertices, Set.range_comp'])
      (fun s ↦ by
        rw [← t.sum_toRealization_smul s fun i ↦ ι i]
        exact hTg _)
      hs₀
  have hcyc : ∀ R : OrientedSingularManifold (Fin T.numVertices),
      ∀ k : geometricRealization R.toAbstractSimplicialComplex ≃ₜ M,
        singularBoundary M 2 (∑ r : R.Simplex 3, (R.sign r : ℤ) • SingularSimplex.toChain
          (ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)) = 0 := fun R k ↦
    R.singularBoundary_signedSum _ (fun r ↦ ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)
      fun r i ↦ ContinuousMap.ext fun s ↦ congrArg k (Subtype.ext
        (congrArg (fun p : stdSimplex ℝ _ ↦ ⇑p)
          (stdSimplex.map_comp_apply (S := ℝ) i.succAbove r.1 s)))
  have halone : ∀ t r, r ≠ t → τ t s₀ ∉ range (τ r) := fun t r hr ⟨s', he⟩ ↦
    OrderedSimplicialComplex.Simplex.toRealization_ne hr hs₀ s' (h.injective he)
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle (m := 2) o
  have hdiff : ∀ (R : OrientedSingularManifold (Fin T.numVertices))
      (k : geometricRealization R.toAbstractSimplicialComplex ≃ₜ M),
      IsSingularCycle ((∑ r : R.Simplex 3, (R.sign r : ℤ) • SingularSimplex.toChain
        (ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)) - z) := fun R k ↦ by
    refine isSingularCycle_succ.2 ?_
    rw [map_sub, hcyc R k, isSingularCycle_succ.1 hz.isSingularCycle, sub_zero]
  -- where the coherent signs give the class of the orientation, they are kept
  let U : Set M := {x | IsNullAway {x} ((∑ r, (S.sign r : ℤ) • (τ r).toChain) - z)}
  have hU : IsClopen U := isClopen_setOf_isNullAway (hdiff S h)
  have hside : ∀ {W : Set M}, IsClopen W → ∀ (t : S.Simplex 3) {x}, x.1 ∈ closedSimplex t.vertices →
      (h x ∈ W ↔ τ t s₀ ∈ W) := fun {W} hW t {x} hx ↦
    OrderedSimplicialComplex.mem_iff_of_mem_closedSimplex (⟨h, h.continuous⟩ : C(_, M)) hW t.2.2
      hx ⟨(stdSimplex.map t.1 s₀).2,
        fun _ hv ↦ t.toRealization_apply_eq_zero s₀ hv⟩
  let R : OrientedSingularManifold (Fin T.numVertices) :=
    { S with
      sign := fun r ↦ if τ r s₀ ∈ U then S.sign r else -S.sign r
      sign_coherent := fun a b i j hne he ↦ by
        have hv : ∀ (t : S.Simplex 3) (l : Fin 4), (t.face l).1 0 ∈ t.vertices := fun t l ↦
          Finset.mem_image_of_mem t.1 (Finset.mem_univ (l.succAbove 0))
        have hb : (a.face i).1 0 ∈ b.vertices := by rw [he]; exact hv b j
        have hab : τ a s₀ ∈ U ↔ τ b s₀ ∈ U :=
          (hside hU a (x := S.vertexPoint _) (S.vertexPoint_mem_closedSimplex (hv a i))).symm.trans
            (hside hU b (S.vertexPoint_mem_closedSimplex hb))
        by_cases ha : τ a s₀ ∈ U
        · rw [if_pos ha, if_pos (hab.1 ha)]
          exact S.sign_coherent a b i j hne he
        · rw [if_neg ha, if_neg (mt hab.2 ha), neg_mul, neg_mul,
            S.sign_coherent a b i j hne he] }
  refine ⟨_, R, h, ?_, fun x _ ↦ ?_⟩
  · rw [show (singularChainComplex M).d 3 (3 - 1) _ = 0 from isSingularCycle_succ.2 (hcyc R h)]
    exact zero_mem _
  let W : Set M := {x | IsNullAway {x} ((∑ r, (R.sign r : ℤ) • (τ r).toChain) - z)}
  have hW : IsClopen W := isClopen_setOf_isNullAway (hdiff R h)
  have hbary : ∀ t, τ t s₀ ∈ W := fun t ↦ by
    have hzt := hz.hasLocalOrientationClass (τ t s₀)
    have hone : ∀ f : S.Simplex 3 → ℤ, IsNullAway {τ t s₀}
        (∑ r, f r • (τ r).toChain - f t • (τ t).toChain) := fun f ↦
      isNullAway_sum_sub_single (halone t)
    suffices hc : HasLocalOrientationClass o (τ t s₀) ((R.sign t : ℤ) • (τ t).toChain) from
      (hc.congr (hone fun r ↦ (R.sign r : ℤ))).isNullAway_sub
        BoundarylessManifold.isInteriorPoint hzt
    show HasLocalOrientationClass o (τ t s₀)
      (((if τ t s₀ ∈ U then S.sign t else -S.sign t : ℤˣ) : ℤ) • (τ t).toChain)
    by_cases ht : τ t s₀ ∈ U
    · rw [if_pos ht]
      exact (hzt.congr ht).congr (by simpa using (hone fun r ↦ (S.sign r : ℤ)).neg)
    · have hnot : ¬ HasLocalOrientationClass o (τ t s₀) ((S.sign t : ℤ) • (τ t).toChain) :=
        fun hc ↦ ht ((hc.congr (hone fun r ↦ (S.sign r : ℤ))).isNullAway_sub
          BoundarylessManifold.isInteriorPoint hzt)
      rw [if_neg ht]
      rcases Int.units_eq_one_or (S.sign t) with e | e <;> rcases hclass t with hc | hc
      · exact absurd (by simpa [e] using hc) hnot
      · simpa [e, neg_neg] using hc.neg
      · simpa [e] using hc
      · exact absurd (by simpa [e, neg_neg] using hc.neg) hnot
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (h.symm x).2
  obtain ⟨q, hq, hsq⟩ := Triangulation.exists_tet_superset
    (T.isPLManifoldSet_geometricComplex hM) (hS ▸ hs : s ∈ T.complex.faces)
  obtain ⟨t, rfl⟩ := OrderedSimplicialComplex.exists_simplex (K := S.toOrderedSimplicialComplex)
    (n := 3) (hS.symm ▸ (T.mem_tets.1 hq).1) (T.mem_tets.1 hq).2
  have hxW : x ∈ W := by
    have := (hside hW t (x := h.symm x) (closedSimplex_mono hsq hxs)).2 (hbary t)
    rwa [h.apply_symm_apply] at this
  obtain ⟨σ, e, hσ, b, hb⟩ := (hz.hasLocalOrientationClass x).congr hxW
  exact ⟨σ, e, b, hσ, hb⟩

end Canon

end
