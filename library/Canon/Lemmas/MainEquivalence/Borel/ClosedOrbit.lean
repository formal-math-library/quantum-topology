import Canon.ClassicalLanglands.Representation.StableSubspace
import Canon.Lemmas.ClassicalLanglands.Representation.ClosedSubgroup
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.Lemmas.MainEquivalence.Borel.ConeSpecialization
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# Closed orbits of lines and lines fixed by solvable groups

The homogeneous equations of the coefficients `g ↦ g w` of a vector `w` of a representation cut out
the closure of the cone over the orbit of the line of `w`.

## Main results

* `FDComod.exists_closedOrbit`: every representation has a vector whose cone is closed.
* `FDComod.exists_isStableLine`: Borel's fixed point theorem, a connected group with solvable points
  fixes a line in the closure of each cone.
-/

open Coalgebra TensorProduct WithConv MvPolynomial Module

universe u v

namespace FDComod

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] (V : FDComod k H)
  {n : ℕ} (b : Basis (Fin n) k V)

/-- The action of a product of points. -/
theorem act_mul_point (g h : WithConv (H →ₐ[k] k)) (v : V) :
    act (g * h).ofConv.toLinearMap V v =
      act g.ofConv.toLinearMap V (act h.ofConv.toLinearMap V v) := by
  change V.toRightComodule.convAction (toConv (g * h).ofConv.toLinearMap) v = _
  rw [AlgHom.toLinearMap_convMul, map_mul]
  rfl

/-- The coefficients of a linear form in terms of those of the coordinates. -/
theorem coeffMap_eq_sum (η : V →ₗ[k] k) (w : V) :
    coeffMap V η w = ∑ l, η (b l) • coeffMap V (b.coord l) w := by
  have h (η : V →ₗ[k] k) : coeffMap V η w = ∑ l, η (b l) • coordTensor b H l (V.coact w) := by
    conv_lhs => rw [coeffMap_apply, ← sum_basis_tmul_coordTensor b (V.coact w)]
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h (b.coord l)]
  simp [Finsupp.single_apply]

/-- Left translation of the coefficients by a point. -/
theorem leftShift_coeffMap (η : V →ₗ[k] k) (g : H →ₐ[k] k) (w : V) :
    HopfAlgebra.leftShift g (coeffMap V η w) = coeffMap V (η ∘ₗ act g.toLinearMap V) w := by
  let b := finBasis k V
  have hb (η : V →ₗ[k] k) (j) : coeffMap V η (b j) = ∑ i, η (b i) • coeff V b i j := by
    rw [coeffMap_apply, coact_basis V b, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  have hl (i j) : HopfAlgebra.leftShift g (coeff V b i j) =
      ∑ l, g (coeff V b i l) • coeff V b l j := by
    simp [HopfAlgebra.leftShift, (isComatrix_coeff V b).1]
  suffices (HopfAlgebra.leftShift g).toLinearMap ∘ₗ coeffMap V η =
    coeffMap V (η ∘ₗ act g.toLinearMap V) from LinearMap.congr_fun this w
  refine b.ext fun j ↦ ?_
  rw [LinearMap.comp_apply, hb, hb]
  simp only [LinearMap.comp_apply, apply_act, hb, map_sum, map_smul, AlgHom.toLinearMap_apply, hl,
    Finset.smul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsDomain H]

/-- The equations of the orbit of a vector hold on the orbit of each vector where they hold. -/
theorem isConeSpecialization_coeffMap {w v : V}
    (h : IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr v)) :
    IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w)
      fun i ↦ coeffMap V (b.coord i) v := by
  intro d F hF hw
  refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g ↦ ?_
  let F' : MvPolynomial (Fin n) k :=
    aeval (fun i ↦ ∑ l, C (b.coord i (act g.toLinearMap V (b l))) * X l) F
  have hF' : F'.IsHomogeneous d := by
    have := hF.aeval (fun i ↦ ∑ l, C (b.coord i (act g.toLinearMap V (b l))) * X l) (n := 1)
      fun i ↦ IsHomogeneous.sum _ _ _ fun l _ ↦ by
        simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ l)
    rwa [one_mul] at this
  have hF'w : aeval (fun i ↦ coeffMap V (b.coord i) w) F' = 0 := by
    have : aeval (fun i ↦ coeffMap V (b.coord i) w) F' =
        HopfAlgebra.leftShift g (aeval (fun i ↦ coeffMap V (b.coord i) w) F) := by
      rw [comp_aeval_apply, comp_aeval_apply]
      congr 2
      funext i
      rw [leftShift_coeffMap, coeffMap_eq_sum V b]
      simp [Algebra.smul_def]
    rw [this, hw, map_zero]
  rw [← h d F' hF' hF'w, comp_aeval_apply, comp_aeval_apply]
  congr 2
  funext i
  refine (apply_act V (b.coord i) g.toLinearMap v).symm.trans ?_
  refine (congrArg (b.coord i ∘ₗ act g.toLinearMap V) (b.sum_repr v)).symm.trans ?_
  simp only [map_sum, map_smul, LinearMap.comp_apply, map_mul, aeval_C, aeval_X, smul_eq_mul,
    Algebra.algebraMap_self_apply, mul_comm]

/-- **Closed orbits.**  Every representation has a vector with a closed cone: the homogeneous
equations of its orbit hold only for the multiples of the vectors of the orbit. -/
theorem exists_closedOrbit [Nontrivial V] : ∃ w : V, w ≠ 0 ∧ ∀ v : V, v ≠ 0 →
    IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr v) →
      ∃ (t : k) (g : H →ₐ[k] k), v = t • act g.toLinearMap V w := by
  let φ (w : V) : MvPolynomial (Fin n) k →ₐ[k] Polynomial H :=
    aeval fun i ↦ Polynomial.C (coeffMap V (b.coord i) w) * Polynomial.X
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : V)
  obtain ⟨_, ⟨w, hw, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (MvPolynomial (Fin n) k))
    ((fun w ↦ RingHom.ker (φ w)) '' {w | w ≠ 0}) ⟨_, w₀, hw₀, rfl⟩
  refine ⟨w, hw, fun v hv hwv ↦ ?_⟩
  have hle : RingHom.ker (φ w) ≤ RingHom.ker (φ v) := fun F hF ↦
    (aeval_C_mul_X_eq_zero_iff _ F).mpr fun d ↦ isConeSpecialization_coeffMap V b hwv d _
      (homogeneousComponent_isHomogeneous d F) ((aeval_C_mul_X_eq_zero_iff _ F).mp hF d)
  have heq : RingHom.ker (φ v) = RingHom.ker (φ w) :=
    (eq_of_le_of_not_lt hle (hmax _ ⟨v, hv, rfl⟩)).symm
  -- two orbits with the same closure meet
  obtain ⟨f, hf, hfr⟩ := OpenOrbit.exists_basicOpen_subset_range_comap (φ v)
  obtain ⟨l, hl⟩ : ∃ l, b.repr w l ≠ 0 := by
    by_contra! h
    exact hw (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  have hφ (y : Polynomial H →ₐ[k] k) (w : V) (j : Fin n) : y (φ w (X j)) =
      b.coord j (y Polynomial.X • act (y.comp Polynomial.CAlgHom).toLinearMap V w) := by
    rw [map_smul, apply_act]
    exact apply_aeval_C_mul_X _ y j
  have hl' : φ w (X l) ≠ 0 := fun h ↦ hl (by
    have h0 : coeffMap V (b.coord l) w = 0 := by
      simpa only [φ, aeval_X, mul_eq_zero, Polynomial.X_ne_zero, or_false,
        Polynomial.C_eq_zero] using h
    rw [← b.coord_apply, ← counit_coeffMap, h0, map_zero])
  obtain ⟨y, hy⟩ : ∃ y : Polynomial H →ₐ[k] k, y (φ w (f * X l)) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (fun h ↦ hf (heq.ge h)) hl' ((map_mul _ _ _).symm.trans
      (OpenOrbit.eq_zero_of_forall_point (k := k) _ h))
  obtain ⟨z, hz⟩ := OpenOrbit.exists_eq_comp_of_mem_range_comap (φ v) (y.comp (φ w))
    (hfr _ (fun F hF ↦ by
      rw [RingHom.mem_ker, AlgHom.comp_apply, show φ w F = 0 from heq.le hF, map_zero])
      fun h ↦ hy (by rw [map_mul, map_mul, show y (φ w f) = 0 from h, zero_mul]))
  let g₀ : WithConv (H →ₐ[k] k) := toConv (y.comp Polynomial.CAlgHom)
  let g₁ : WithConv (H →ₐ[k] k) := toConv (z.comp Polynomial.CAlgHom)
  have key : y Polynomial.X • act g₀.ofConv.toLinearMap V w =
      z Polynomial.X • act g₁.ofConv.toLinearMap V v := b.ext_elem fun j ↦
    (hφ y w j).symm.trans ((DFunLike.congr_fun hz (X j)).trans (hφ z v j))
  have hz0 : z Polynomial.X ≠ 0 := fun h ↦ hy (by
    rw [map_mul, map_mul, show y (φ w (X l)) = z (φ v (X l)) from DFunLike.congr_fun hz _, hφ, h,
      zero_smul, map_zero, mul_zero])
  refine ⟨(z Polynomial.X)⁻¹ * y Polynomial.X, (g₁⁻¹ * g₀).ofConv, ?_⟩
  rw [act_mul_point, mul_smul, ← map_smul, key, map_smul, inv_smul_smul₀ hz0, ← act_mul_point,
    inv_mul_cancel]
  exact (LinearMap.congr_fun (act_counit V) v).symm

end FDComod

namespace FDComod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsDomain H] (V : FDComod k H) {n : ℕ} (b : Basis (Fin n) k V)
  {J : Ideal H}

/-- **Borel's fixed point theorem** for the closure of the cone of an orbit: a connected group with
solvable points fixes a line in it. -/
theorem exists_isStableLine (hJ : HopfAlgebra.IsOppositeBorelPair.IsSmoothConnected k J)
    (hsolv : Group.IsSolvable (HopfAlgebra.pointsOn k J)) {w : V} (hw : w ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr v) ∧
      IsStableLine J (Submodule.span k {v}) := by
  have := hJ.1
  have := hJ.2.2
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  have := HopfAlgebra.isDomain_of_connectedSpace k (H ⧸ J)
  -- a maximal stable subspace that meets the cone in zero
  let S : Set (Submodule k V) := {U | (∀ g ∈ HopfAlgebra.pointsOn k J, ∀ u ∈ U,
    act g.val.ofConv.toLinearMap V u ∈ U) ∧ ∀ u ∈ U,
      IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr u) → u = 0}
  obtain ⟨U, ⟨hU, hU0⟩, hmax⟩ := wellFounded_gt.has_min S ⟨⊥, fun _ _ u hu ↦ by
    rw [(Submodule.mem_bot k).mp hu, map_zero]; exact zero_mem _, fun u hu _ ↦ by simpa using hu⟩
  have hUtop : U ≠ ⊤ := fun h ↦ hw (hU0 w (h ▸ Submodule.mem_top) fun d F _ h0 ↦ by
    have := congrArg (Bialgebra.counitAlgHom k H) h0
    rw [comp_aeval_apply, map_zero] at this
    rw [← this]
    congr 2
    funext i
    exact (counit_coeffMap V (b.coord i) w).symm)
  obtain ⟨v₁, hv₁, hU'⟩ := HopfAlgebra.exists_point_eigenvector_mod hJ hsolv V hUtop hU
  set U' := U ⊔ Submodule.span k {v₁}
  obtain ⟨y, hyU, hy, hy0⟩ : ∃ y ∈ U',
      IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr y) ∧ y ≠ 0 := by
    by_contra! h
    refine hmax U' ⟨hU', h⟩ (lt_of_le_of_ne le_sup_left fun e ↦ hv₁ ?_)
    exact e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁)
  refine ⟨y, hy0, hy, finrank_span_singleton hy0, ?_⟩
  obtain ⟨l, hl₁, hlU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv₁ inferInstance
  have hlU' : ∀ u ∈ U', l u = 0 → u ∈ U := fun u hu hlu ↦ by
    obtain ⟨u₀, hu₀, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h0 : l u₀ = 0 := (Submodule.mem_bot k).mp (hlU ▸ Submodule.mem_map_of_mem hu₀)
    rw [map_add, h0, zero_add, map_smul, smul_eq_mul] at hlu
    rwa [(mul_eq_zero.mp hlu).resolve_right hl₁, zero_smul, add_zero]
  have hly : l y ≠ 0 := fun h ↦ hy0 (hU0 y (hlU' y hyU h) hy)
  -- the orbit of the line does not meet the hyperplane
  let E : Set (MvPolynomial (Fin n) k) :=
    {F | (∃ d, F.IsHomogeneous d) ∧ aeval (fun i ↦ coeffMap V (b.coord i) w) F = 0} ∪
      (fun η : V →ₗ[k] k ↦ ∑ i, C (η (b i)) * X i) '' {η | ∀ u ∈ U', η u = 0}
  have hlin (η : V →ₗ[k] k) : (∑ i, C (η (b i)) * X i : MvPolynomial (Fin n) k).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ i)
  let ψ : H →ₐ[k] FractionRing (H ⧸ J) :=
    (IsScalarTower.toAlgHom k (H ⧸ J) (FractionRing (H ⧸ J))).comp (Ideal.Quotient.mkₐ k J)
  have hψ (η : V →ₗ[k] k) : aeval (fun i ↦ ψ (coeffMap V (b.coord i) y))
      (∑ i, C (η (b i)) * X i) = ψ (coeffMap V η y) := by
    rw [coeffMap_eq_sum V b η]
    simp [Algebra.smul_def]
  have hψ0 {a : H} : ψ a = 0 ↔ a ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (FaithfulSMul.algebraMap_eq_zero_iff (H ⧸ J) (FractionRing (H ⧸ J)))
  have key (i : Fin n) := exists_eq_algebraMap_mul (S := E) (l := ∑ i, C (l (b i)) * X i)
    (u := fun i ↦ ψ (coeffMap V (b.coord i) y))
    (by
      rintro F (⟨h, -⟩ | ⟨η, -, rfl⟩)
      exacts [h, ⟨1, hlin η⟩]) (hlin l)
    (fun x hx hxl ↦ by
      have hx' (η : V →ₗ[k] k) : aeval x (∑ i, C (η (b i)) * X i) = η (b.equivFun.symm x) := by
        simp [b.equivFun_symm_apply, mul_comm]
      have hxU : b.equivFun.symm x ∈ U' := by
        by_contra h
        obtain ⟨η, hη, hηU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
        refine hη ((hx' η).symm.trans (hx _ (Or.inr ⟨η, fun u hu ↦ ?_, rfl⟩)))
        exact (Submodule.mem_bot k).mp (hηU ▸ Submodule.mem_map_of_mem hu)
      have h0 := hU0 _ (hlU' _ hxU ((hx' l).symm.trans hxl)) fun d F hF h0 ↦ by
        have : ⇑(b.repr (b.equivFun.symm x)) = x := b.equivFun.apply_symm_apply x
        rw [this]
        exact hx F (Or.inl ⟨⟨d, hF⟩, h0⟩)
      exact b.equivFun.symm.map_eq_zero_iff.mp h0)
    (by
      rintro F (⟨⟨d, hd⟩, h⟩ | ⟨η, hη, rfl⟩)
      · rw [← comp_aeval_apply, isConeSpecialization_coeffMap V b hy d F hd h, map_zero]
      · rw [hψ, hψ0]
        exact HopfAlgebra.mem_of_forall_pointsOn hJ fun g hg ↦
          (apply_act V η g.val.ofConv.toLinearMap y).symm.trans (hη _ (hU' g hg y hyU))) i
  simp only [hψ] at key
  choose c hc using key
  have hJε : ∀ a ∈ J, counit (R := k) a = 0 := fun a ha ↦
    (inferInstance : J.IsHopfIdeal k).counit_eq_zero ha
  refine fun v hv ↦ coact_mem_range_mkQ_iff.2 (forall_act_mem_iff_coeffMap_mem.2 fun η hη ↦ ?_)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h1 : coeffMap V η y - (∑ i, η (b i) * c i) • coeffMap V l y ∈ J := by
    rw [← hψ0, map_sub, map_smul, coeffMap_eq_sum V b η, map_sum, Finset.sum_smul, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hc, mul_smul, ← Algebra.smul_def]
  have h2 := hJε _ h1
  rw [map_sub, map_smul, counit_coeffMap, counit_coeffMap,
    hη y (Submodule.mem_span_singleton_self y), zero_sub, neg_eq_zero, smul_eq_mul,
    mul_eq_zero, or_iff_left hly] at h2
  rw [h2, zero_smul, sub_zero] at h1
  rw [map_smul, Algebra.smul_def]
  exact J.mul_mem_left _ h1

end FDComod
