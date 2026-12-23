import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative.Algebra
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative.SurfaceClasses

/-!
# Maps to the circle of the space cut along the handle

A combination of the rows of the matrix of homology equal to the angle of the handle splits between
the handlebodies. The two factors give the angle on the surface up to a lift, which extends to
the space, so off the handle the first times the exponential of the lift agrees with the inverse
of the second: a map of the space cut along the handle. Its degrees on the circles pushed to the
two sides are the entries of the block of the projection and of that less one.

## Main definitions

* `Canon.CassonHeegaard.handlePatch`

## Main results

* `Canon.CassonHeegaard.exists_cutMap`
-/

noncomputable section

open Set Topology Real Matrix
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M} {g : ℕ} {U V : Set M}

/-- The closed handle at height `0`. -/
def handlePatch (e : (Circle × Circle) × ℝ → M) : Set M := e '' (closedHandle ×ˢ {0})

/-- The handle at a height other than `0` avoids the closed handle at height `0`. -/
theorem notMem_handlePatch (hT : IsThickSurface o K e) (z : openHandle) {s : ℝ} (hs : s ≠ 0) :
    e ((z : Circle × Circle), s) ∉ handlePatch e := by
  rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, he⟩
  have := hT.injOn (prod_closedHandle_subset_thickDomain ⟨hw, mem_univ _⟩)
    (mk_mem_thickDomain z s) he
  exact hs ((Prod.ext_iff.1 this).2.symm.trans (mem_singleton_iff.1 ht))

/-- The projection is the part of the second handlebody. -/
theorem rightProjection_apply (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))
    (r c : Fin g × Fin 2) : rightProjection wU wV r c = ∑ k : Fin g,
      (homologyMatrix wU wV)⁻¹ r (sideEquiv g (.inr k)) *
        homologyMatrix wU wV (sideEquiv g (.inr k)) c := by
  have hrow : ∀ s : Fin g ⊕ Fin g,
      rightRows g (sideEquiv g s) = s.elim (fun _ => 0) (fun _ => 1) := by
    rintro (k | k) <;> simp [rightRows, index_sideEquiv, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right]
  rw [rightProjection, Matrix.mul_apply]
  simp only [mul_diagonal]
  rw [← (sideEquiv g).sum_comp (fun r' => (homologyMatrix wU wV)⁻¹ r r' * rightRows g r' *
    homologyMatrix wU wV r' c), Fintype.sum_sum_type]
  simp [hrow]

variable [T2Space M] [CompactSpace M]

/-- For each angle of the handle there is a map to the circle of the space without the closed
handle whose degrees on the circles above and below are minus the entries of the block, and the
entries of `1` less the block. -/
theorem exists_cutMap (hT : IsThickSurface o K e) (hS : SplitsAlong U V e)
    {m : HeegaardMarking o g U V} (h : IsSplittingPair m.leftWord m.rightWord)
    (hA : IsAdapted m e) (hg : 0 < g) (k : Fin 2) :
    ∃ F : C(↥(handlePatch e)ᶜ, Circle), ∀ (s : ℝ) (j : C(openHandle, ↥(handlePatch e)ᶜ)),
      s ≠ 0 → (∀ z : openHandle, (j z : M) = e ((z : Circle × Circle), s)) → ∀ i,
        windingHom (F.comp j) handleBase (FundamentalGroup.fromPath (mk (handleLoop i))) =
          Multiplicative.ofAdd (if 0 < s then -handleBlock hg m.leftWord m.rightWord k i
            else (1 - handleBlock hg m.leftWord m.rightWord) k i) := by
  classical
  set H := homologyMatrix m.leftWord m.rightWord with hH
  set r : Fin g × Fin 2 := (⟨0, hg⟩, k)
  obtain ⟨fU, hU⟩ := m.splitting.isHandlebody_left.exists_circleMap m.freeLeft
    fun k' => H⁻¹ r (sideEquiv g (.inl k'))
  obtain ⟨fV, hV⟩ := m.splitting.isHandlebody_right.exists_circleMap m.freeRight
    fun k' => H⁻¹ r (sideEquiv g (.inr k'))
  let ιU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let ιV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  have hgenU : ∀ c : Fin g × Fin 2, windingHom (fU.comp ιU) m.base (![m.a c.1, m.b c.1] c.2) =
      Multiplicative.ofAdd (∑ k', H⁻¹ r (sideEquiv g (.inl k')) *
        H (sideEquiv g (.inl k')) c) := fun c => by
    simp only [hH, homologyMatrix_inl]
    rw [← windingHom_free fU m.freeLeft _ hU, windingHom_map]
    simp only [HeegaardMarking.leftWord, MulEquiv.apply_symm_apply]
    rfl
  have hgenV : ∀ c : Fin g × Fin 2, windingHom (fV.comp ιV) m.base (![m.a c.1, m.b c.1] c.2) =
      Multiplicative.ofAdd (rightProjection m.leftWord m.rightWord r c) := fun c => by
    simp only [rightProjection_apply, homologyMatrix_inr]
    rw [← windingHom_free fV m.freeRight _ hV, windingHom_map]
    simp only [HeegaardMarking.rightWord, MulEquiv.apply_symm_apply]
    rfl
  have hsum : ∀ c : Fin g × Fin 2, (∑ k', H⁻¹ r (sideEquiv g (.inl k')) *
      H (sideEquiv g (.inl k')) c) + rightProjection m.leftWord m.rightWord r c =
        if c = r then 1 else 0 := fun c => by
    rw [rightProjection_apply, ← Fintype.sum_sum_type
        (fun s => H⁻¹ r (sideEquiv g s) * H (sideEquiv g s) c),
      (sideEquiv g).sum_comp (fun r' => H⁻¹ r r' * H r' c), ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ h.isUnit_det, Matrix.one_apply]
    simp [eq_comm]
  -- the quotient by the angle has a lift, which extends to the space
  set ζ := fU.comp ιU * fV.comp ιV * (surfaceAngle hT hS k)⁻¹
  have hζ : windingHom ζ m.base = 1 := by
    refine MonoidHom.ext fun γ => ?_
    obtain ⟨w, rfl⟩ := m.generators.surjective γ
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one, MonoidHom.one_apply]
    | of c =>
      rw [FreeGroup.lift_apply_of, windingHom_mul, windingHom_mul, windingHom_inv,
        MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, hgenU, hgenV,
        windingHom_surfaceAngle hT hS h hA hg, ← ofAdd_add, hsum, mul_inv_cancel,
        MonoidHom.one_apply]
    | inv_of c hc => rw [map_inv, map_inv, hc, MonoidHom.one_apply, MonoidHom.one_apply, inv_one]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]; simp
  have := isPathConnected_iff_pathConnectedSpace.1 m.splitting.isPathConnected_inter
  have := locallyPathConnectedSpace_inter m.splitting
  obtain ⟨l, hl⟩ := exists_circleLift_of_windingHom_eq_one ζ m.base hζ
  have hclosed := m.splitting.isClosed_left.inter m.splitting.isClosed_right
  obtain ⟨L, hL⟩ := l.exists_extension hclosed.isClosedEmbedding_subtypeVal
  have hLl : ∀ y : ↥(U ∩ V), L y = l y := fun y => DFunLike.congr_fun hL y
  -- off the handle the two factors agree
  let F : ↥(handlePatch e)ᶜ → Circle := fun y => if hy : (y : M) ∈ U then
    fU ⟨y, hy⟩ * Circle.exp (-L y) else
      (fV ⟨y, (m.splitting.union_eq_univ.ge (mem_univ _)).resolve_left hy⟩)⁻¹
  have hFU : ∀ y : ↥(handlePatch e)ᶜ, ∀ hy : (y : M) ∈ U,
      F y = fU ⟨y, hy⟩ * Circle.exp (-L y) := fun y hy => dif_pos hy
  have hFV : ∀ y : ↥(handlePatch e)ᶜ, ∀ hy : (y : M) ∈ V, F y = (fV ⟨y, hy⟩)⁻¹ := fun y hy => by
    by_cases hu : (y : M) ∈ U
    · rw [hFU y hu]
      let p : ↥(U ∩ V) := ⟨y, hu, hy⟩
      have hq : surfaceAngle hT hS k p = 1 := surfaceAngle_eq_one hT hS fun ⟨z, _, hz⟩ =>
        y.2 ⟨((z : Circle × Circle), 0), ⟨openHandle_subset_closedHandle z.2, rfl⟩,
          congrArg Subtype.val hz⟩
      have hexp := hl p
      simp only [ζ, ContinuousMap.mul_apply, ContinuousMap.inv_apply, hq, inv_one, mul_one,
        ← hLl] at hexp
      rw [Circle.exp_neg, hexp, _root_.mul_inv_rev, mul_comm, mul_assoc]
      show (fV (ιV p))⁻¹ * ((fU (ιU p))⁻¹ * fU (ιU p)) = _
      rw [inv_mul_cancel, mul_one]
      rfl
    · exact dif_neg hu
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set ↥(handlePatch e)ᶜ) =
      Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V by rw [← preimage_union, m.splitting.union_eq_univ,
        preimage_univ]]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (m.splitting.isClosed_left.preimage continuous_subtype_val)
      (m.splitting.isClosed_right.preimage continuous_subtype_val) <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · refine Continuous.congr (f := fun y : (Subtype.val ⁻¹' U : Set ↥(handlePatch e)ᶜ) =>
        fU ⟨(y : ↥(handlePatch e)ᶜ), y.2⟩ * Circle.exp (-L (y : ↥(handlePatch e)ᶜ))) ?_
        fun y => (hFU y.1 y.2).symm
      fun_prop
    · refine Continuous.congr (f := fun y : (Subtype.val ⁻¹' V : Set ↥(handlePatch e)ᶜ) =>
        (fV ⟨(y : ↥(handlePatch e)ᶜ), y.2⟩)⁻¹) ?_ fun y => (hFV y.1 y.2).symm
      fun_prop
  refine ⟨⟨F, hFc⟩, fun s j hs hj i => ?_⟩
  have hce : ∀ {A : Type} [TopologicalSpace A] (φ : A → openHandle × ℝ), Continuous φ →
      Continuous fun a => e (((φ a).1 : Circle × Circle), (φ a).2) := fun φ hφ =>
    hT.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun a => mk_mem_thickDomain _ _
  obtain ⟨lp, hlp, hlp'⟩ := exists_path_handleLoop hT hS hA hg i
  rcases lt_or_gt_of_ne hs with hs | hs
  · rw [if_neg hs.not_gt]
    let G : C(I × openHandle, U) :=
      ⟨fun q => ⟨e ((q.2 : Circle × Circle), q.1 * s), (hS.mem_left _ (mk_mem_thickDomain _ _)).2
        (mul_nonpos_of_nonneg_of_nonpos q.1.2.1 hs.le)⟩,
        (hce (fun q : I × openHandle => (q.2, q.1 * s)) (by fun_prop)).subtype_mk _⟩
    have hv : (1 - handleBlock hg m.leftWord m.rightWord) k i = ∑ k',
        H⁻¹ r (sideEquiv g (.inl k')) * H (sideEquiv g (.inl k')) (⟨0, hg⟩, i) := by
      have := hsum (⟨0, hg⟩, i)
      simp only [handleBlock, Matrix.sub_apply, Matrix.one_apply, submatrix_apply, r,
        Prod.mk.injEq, true_and, @eq_comm _ i k] at this ⊢
      linarith
    rw [hv, ← hgenU (⟨0, hg⟩, i), ← hlp, ← windingHom_eq_of_comp_eq
      (fU.comp (G.comp ⟨fun z => ((0 : I), z), by fun_prop⟩)) (fU.comp ιU) (handleLoop i) lp
      (fun t => congrArg fU (Subtype.ext (by
        show e (((handleLoop i t : openHandle) : Circle × Circle), ((0 : I) : ℝ) * s) = (lp t : M)
        rw [hlp']; simp [handleSlice]))),
      ← ContinuousMap.comp_assoc, windingHom_eq_of_homotopy (fU.comp G) (handleLoop i),
      show (⟨F, hFc⟩ : C(↥(handlePatch e)ᶜ, Circle)).comp j =
        (fU.comp G).comp ⟨fun z => ((1 : I), z), by fun_prop⟩ *
          ⟨fun z => Circle.exp (-L (j z : M)), by fun_prop⟩ from ContinuousMap.ext fun z => ?_,
      windingHom_mul, windingHom_eq_one_of_lift ⟨fun z => Circle.exp (-L (j z : M)), by fun_prop⟩
        ⟨fun z => -L (j z : M), by fun_prop⟩ (fun z => rfl), mul_one]
    have hmem : (j z : M) ∈ U := hj z ▸ (hS.mem_left _ (mk_mem_thickDomain _ _)).2 hs.le
    show F (j z) = fU (G (1, z)) * Circle.exp (-L (j z : M))
    rw [hFU _ hmem]
    congr 2
    exact Subtype.ext ((hj z).trans (by simp [G]))
  · rw [if_pos hs]
    let G : C(I × openHandle, V) :=
      ⟨fun q => ⟨e ((q.2 : Circle × Circle), q.1 * s), (hS.mem_right _ (mk_mem_thickDomain _ _)).2
        (mul_nonneg q.1.2.1 hs.le)⟩,
        (hce (fun q : I × openHandle => (q.2, q.1 * s)) (by fun_prop)).subtype_mk _⟩
    rw [show handleBlock hg m.leftWord m.rightWord k i =
        rightProjection m.leftWord m.rightWord r (⟨0, hg⟩, i) from rfl,
      ofAdd_neg, ← hgenV (⟨0, hg⟩, i), ← hlp, ← windingHom_eq_of_comp_eq
      (fV.comp (G.comp ⟨fun z => ((0 : I), z), by fun_prop⟩)) (fV.comp ιV) (handleLoop i) lp
      (fun t => congrArg fV (Subtype.ext (by
        show e (((handleLoop i t : openHandle) : Circle × Circle), ((0 : I) : ℝ) * s) = (lp t : M)
        rw [hlp']; simp [handleSlice]))),
      ← ContinuousMap.comp_assoc, windingHom_eq_of_homotopy (fV.comp G) (handleLoop i),
      show (⟨F, hFc⟩ : C(↥(handlePatch e)ᶜ, Circle)).comp j =
        ((fV.comp G).comp ⟨fun z => ((1 : I), z), by fun_prop⟩)⁻¹ from
          ContinuousMap.ext fun z => ?_,
      windingHom_inv, MonoidHom.inv_apply]
    have hmem : (j z : M) ∈ V := hj z ▸ (hS.mem_right _ (mk_mem_thickDomain _ _)).2 hs.le
    show F (j z) = (fV (G (1, z)))⁻¹
    rw [hFV _ hmem]
    congr 2
    exact Subtype.ext ((hj z).trans (by simp [G]))

end Canon.CassonHeegaard

end
