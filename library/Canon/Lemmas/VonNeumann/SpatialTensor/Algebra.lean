import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.NormalMap
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Canon.Lemmas.VonNeumann.UnitaryTransfer

/-!
# The spatial tensor product of von Neumann algebras

## Main results

* `VonNeumannAlgebra.mem_commutant_spatialTensor_iff`: the commutant of `M ⊗̄ N`.
* `VonNeumannAlgebra.spatialTensor_commutant_le`: `M' ⊗̄ N'` commutes with `M ⊗̄ N`.
* `VonNeumannAlgebra.isNormalMap_leftAmp`, `isNormalMap_rightAmp`: the amplifications are normal.
* `VonNeumannAlgebra.mem_spatialTensor_swap_iff`: symmetry.
* `VonNeumannAlgebra.spatialTensor_allOperators`: all operators tensor all operators.
-/

universe u v

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Membership in the commutant of a generated algebra. -/
theorem mem_commutant_generated_iff {S : Set (H →L[ℂ] H)} {z : H →L[ℂ] H} :
    z ∈ (generated S).commutant ↔ ∀ g ∈ S, g * z = z * g ∧ star g * z = z * star g := by
  refine ⟨fun h g hg => ⟨mem_commutant_iff.1 h g (subset_generated S hg),
    mem_commutant_iff.1 h _ (star_mem (subset_generated S hg))⟩, fun h => ?_⟩
  rw [mem_commutant_iff]
  intro g hg
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hg z
    ((StarSubalgebra.mem_centralizer_iff ℂ).2 h)).1).symm

/-- The commutant of `M ⊗̄ N` is the commutant of the two amplifications. -/
theorem mem_commutant_spatialTensor_iff {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {T : HilbertTensor H K →L[ℂ] HilbertTensor H K} :
    T ∈ (spatialTensor M N).commutant ↔
      (∀ x ∈ M, leftAmp x * T = T * leftAmp x) ∧ ∀ y ∈ N, rightAmp y * T = T * rightAmp y := by
  refine mem_commutant_generated_iff.trans
    ⟨fun h => ⟨fun x hx => (h _ (Or.inl ⟨x, hx, rfl⟩)).1,
      fun y hy => (h _ (Or.inr ⟨y, hy, rfl⟩)).1⟩, ?_⟩
  rintro ⟨hl, hr⟩ _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · refine ⟨hl x hx, ?_⟩
    rw [leftAmp_eq_map, star_map, star_one, ← leftAmp_eq_map]
    exact hl _ (star_mem hx)
  · refine ⟨hr y hy, ?_⟩
    rw [rightAmp_eq_map, star_map, star_one, ← rightAmp_eq_map]
    exact hr _ (star_mem hy)

/-- Tensor products of elements lie in the spatial tensor product. -/
theorem map_mem_spatialTensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {x : H →L[ℂ] H} {y : K →L[ℂ] K} (hx : x ∈ M) (hy : y ∈ N) :
    map x y ∈ spatialTensor M N := by
  rw [map_eq_mul]
  exact mul_mem (leftAmp_mem_spatialTensor hx) (rightAmp_mem_spatialTensor hy)

/-- A von Neumann algebra with all the `x ⊗ y` contains the spatial tensor product. -/
theorem spatialTensor_le {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {R : VonNeumannAlgebra (HilbertTensor H K)} (h : ∀ x ∈ M, ∀ y ∈ N, map x y ∈ R) :
    spatialTensor M N ≤ R := by
  refine generated_le ?_
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [leftAmp_eq_map]; exact h x hx 1 (one_mem N)
  · rw [rightAmp_eq_map]; exact h 1 (one_mem M) y hy

/-- The spatial tensor product is monotone. -/
theorem spatialTensor_mono {M M' : VonNeumannAlgebra H} {N N' : VonNeumannAlgebra K}
    (hM : M ≤ M') (hN : N ≤ N') : spatialTensor M N ≤ spatialTensor M' N' :=
  spatialTensor_le fun _ hx _ hy => map_mem_spatialTensor (hM hx) (hN hy)

/-- The tensor product of elements of the commutants commutes with the spatial tensor product. -/
theorem map_mem_commutant_spatialTensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {a : H →L[ℂ] H} {b : K →L[ℂ] K} (ha : a ∈ M.commutant) (hb : b ∈ N.commutant) :
    map a b ∈ (spatialTensor M N).commutant := by
  refine mem_commutant_spatialTensor_iff.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [leftAmp_eq_map, ← HilbertTensor.map_mul, ← HilbertTensor.map_mul,
      mem_commutant_iff.1 ha x hx, one_mul, mul_one]
  · rw [rightAmp_eq_map, ← HilbertTensor.map_mul, ← HilbertTensor.map_mul,
      mem_commutant_iff.1 hb y hy, one_mul, mul_one]

/-- The easy inclusion of the commutation theorem. -/
theorem spatialTensor_commutant_le (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    spatialTensor M.commutant N.commutant ≤ (spatialTensor M N).commutant :=
  spatialTensor_le fun _ ha _ hb => map_mem_commutant_spatialTensor ha hb

omit [CompleteSpace H] [CompleteSpace K] in
/-- Conjugation by the unitary exchanging the factors exchanges tensor products of operators. -/
theorem conj_comm_map (x : H →L[ℂ] H) (y : K →L[ℂ] K) :
    (comm H K).conjStarAlgEquiv (map x y) = map y x := by
  ext v u
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, map_tensorVector,
    show (comm H K).symm (tensorVector v u) = tensorVector u v from
      (comm H K).injective (by simp), map_tensorVector, comm_tensorVector]

/-- The exchange of the factors carries `M ⊗̄ N` to `N ⊗̄ M`. -/
theorem mem_spatialTensor_swap_iff {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {T : HilbertTensor H K →L[ℂ] HilbertTensor H K} :
    (comm H K).conjStarAlgEquiv T ∈ spatialTensor N M ↔ T ∈ spatialTensor M N := by
  set e := comm H K
  obtain ⟨R, hR⟩ := exists_map_conj e (spatialTensor M N)
  have hR' := conj_mem_iff_of_coe_eq hR
  obtain ⟨R₂, hR₂⟩ := exists_map_conj e.symm (spatialTensor N M)
  have hR₂' := conj_mem_iff_of_coe_eq hR₂
  have h1 : spatialTensor N M ≤ R := spatialTensor_le fun y hy x hx => by
    rw [← conj_comm_map x y, hR']; exact map_mem_spatialTensor hx hy
  have h2 : spatialTensor M N ≤ R₂ := spatialTensor_le fun x hx y hy => by
    rw [← e.conjStarAlgEquiv.symm_apply_apply (map x y), conj_comm_map x y,
      e.symm_conjStarAlgEquiv, hR₂']
    exact map_mem_spatialTensor hy hx
  refine ⟨fun h => (hR' T).1 (h1 h), fun h => ?_⟩
  have := h2 h
  rwa [← e.conjStarAlgEquiv.symm_apply_apply T, e.symm_conjStarAlgEquiv, hR₂'] at this

/-- All operators tensor all operators are all operators. -/
theorem spatialTensor_allOperators :
    spatialTensor (allOperators H) (allOperators K) = allOperators (HilbertTensor H K) := by
  refine le_antisymm (le_allOperators _) ?_
  rw [← commutant_commutant (spatialTensor (allOperators H) (allOperators K))]
  intro T _
  refine mem_commutant_iff.2 fun g hg => ?_
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, g = c • (1 : HilbertTensor H K →L[ℂ] HilbertTensor H K) := by
    refine exists_eq_smul_one_of_commute_rankOne g ?_
    have hr : ∀ (u u' : H) (v v' : K),
        InnerProductSpace.rankOne ℂ (tensorVector u v) (tensorVector u' v') * g =
          g * InnerProductSpace.rankOne ℂ (tensorVector u v) (tensorVector u' v') := by
      intro u u' v v'
      have h := mem_commutant_iff.1 hg _ (map_mem_spatialTensor
        (mem_allOperators (InnerProductSpace.rankOne ℂ u u'))
        (mem_allOperators (InnerProductSpace.rankOne ℂ v v')))
      have he : map (InnerProductSpace.rankOne ℂ u u') (InnerProductSpace.rankOne ℂ v v') =
          InnerProductSpace.rankOne ℂ (tensorVector u v) (tensorVector u' v') := by
        ext a b
        simp [smul_tensorVector, tensorVector_smul, smul_smul, mul_comm]
      rwa [he] at h
    intro x y
    have h1 : ∀ (u : H) (v : K), InnerProductSpace.rankOne ℂ x (tensorVector u v) * g =
        g * InnerProductSpace.rankOne ℂ x (tensorVector u v) := fun u v => by
      refine congrFun (Continuous.ext_on (HilbertTensor.dense_span)
        (f := fun x => InnerProductSpace.rankOne ℂ x (tensorVector u v) * g)
        (g := fun x => g * InnerProductSpace.rankOne ℂ x (tensorVector u v))
        (by fun_prop) (by fun_prop) fun z hz => ?_) x
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨p, rfl⟩ := hz; exact hr p.1 u p.2 v
      | zero => simp
      | add a b _ _ ha hb => simp [add_mul, mul_add, ha, hb]
      | smul c a _ ha => simp [ha]
    refine congrFun (Continuous.ext_on (HilbertTensor.dense_span)
      (f := fun y => InnerProductSpace.rankOne ℂ x y * g)
      (g := fun y => g * InnerProductSpace.rankOne ℂ x y)
      (by fun_prop) (by fun_prop) fun z hz => ?_) y
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨p, rfl⟩ := hz; exact h1 p.1 p.2
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, mul_add, ha, hb]
    | smul c a _ ha => simp [ha]
  simp

end VonNeumannAlgebra

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The amplification `x ↦ x ⊗ 1` is normal. -/
theorem isNormalMap_leftAmp (M : VonNeumannAlgebra H) :
    IsNormalMap fun x : M.toStarSubalgebra =>
      (leftAmp (x : H →L[ℂ] H) : HilbertTensor H K →L[ℂ] HilbertTensor H K) := by
  refine isNormalMap_of_dense _ (fun x => ?_) HilbertTensor.dense_span ?_
  · rw [leftAmp_eq_map]
    exact (norm_map_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le)
  · rintro x _ _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simp only [leftAmp_tensorVector, inner_tensorVector]
    exact (((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (tendsto_comap.mono_left inf_le_left)) p.1 q.1).mul_const _)

omit [CompleteSpace H] in
/-- The amplification `y ↦ 1 ⊗ y` is normal. -/
theorem isNormalMap_rightAmp (N : VonNeumannAlgebra K) :
    IsNormalMap fun y : N.toStarSubalgebra =>
      (rightAmp (y : K →L[ℂ] K) : HilbertTensor H K →L[ℂ] HilbertTensor H K) := by
  refine isNormalMap_of_dense _ (fun x => ?_) HilbertTensor.dense_span ?_
  · rw [rightAmp_eq_map]
    exact (norm_map_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ContinuousLinearMap.norm_id_le)
  · rintro x _ _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simp only [rightAmp_tensorVector, inner_tensorVector]
    exact (((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (tendsto_comap.mono_left inf_le_left)) p.2 q.2).const_mul _)

end VonNeumannAlgebra
