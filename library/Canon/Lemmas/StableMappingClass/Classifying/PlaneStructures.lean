/-
Structures of complex lines on fields of planes from partial data.
-/
import Canon.Lemmas.StableMappingClass.Classifying.PlaneFields
import Mathlib.Topology.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Structures of complex lines from partial data

A field of complex linear maps of a plane field into `ℝ^∞` which is nonzero where a function
`ρ` vanishes is made injective elsewhere by fresh coordinates, locally chosen beyond its supports.
So it gives a structure of complex lines agreeing with it where `ρ` vanishes.

## Main results

* `StableMappingClass.Classifying.PlaneField.IsContinuousHom.complexify`
* `StableMappingClass.Classifying.PlaneField.exists_isStructure`
-/

open Set Filter Topology Function

noncomputable section

namespace StableMappingClass.Classifying

namespace PlaneField

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : PlaneField Y W}

/-- The complex linear part, twice, of a field of linear maps. -/
theorem IsContinuousHom.complexify {r : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hr : P.IsContinuousHom r) {J : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hJ : P.IsContinuousEnd J)
    (hJ2 : ∀ y v, J y (J y v) = -v) :
    P.IsContinuousHom (fun y => r y - complexJ ∘ₗ r y ∘ₗ J y) ∧
      ∀ y v, (r y - complexJ ∘ₗ r y ∘ₗ J y) (J y v) =
        complexJ ((r y - complexJ ∘ₗ r y ∘ₗ J y) v) := by
  refine ⟨IsFinitary.sub hr (IsFinitary.complexJ (IsContinuousHom.comp hr hJ)), fun y v => ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hJ2, map_neg, map_sub, complexJ_complexJ,
    sub_neg_eq_add]
  rw [add_comm]

/-- Near a point a continuous field of linear maps has uniformly bounded supports. -/
theorem IsContinuousHom.exists_uniform_bound
    {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : P.IsContinuousHom L) (y : Y) :
    ∃ N, ∃ U ∈ 𝓝 y, ∀ x ∈ U, ∀ v n, N ≤ n → L x v n = 0 := by
  obtain ⟨U, w₁, w₂, hU, hy, h1, h2, h⟩ := P.exists_frame y
  obtain ⟨N₁, hN₁⟩ := hL.exists_bound ⟨(y, w₁ y), (h y hy).1⟩
  obtain ⟨N₂, hN₂⟩ := hL.exists_bound ⟨(y, w₂ y), (h y hy).2.1⟩
  have key : ∀ (w : Y → W) (hw : ContinuousOn w U) (hm : ∀ x ∈ U, w x ∈ P.plane x) (N : ℕ),
      (∀ᶠ z : P.Point in 𝓝 ⟨(y, w y), hm y hy⟩, ∀ n, N ≤ n → L z.1.1 (P.vector z) n = 0) →
      ∀ᶠ x in 𝓝 y, ∃ hx : x ∈ U, ∀ n, N ≤ n → L x ⟨w x, hm x hx⟩ n = 0 := by
    intro w hw hm N hN
    let e : U → P.Point := fun x => ⟨(x.1, w x.1), hm x.1 x.2⟩
    have he : Continuous e := (continuous_subtype_val.prodMk hw.domRestrict).subtype_mk _
    have h' := (he.continuousAt (x := ⟨y, hy⟩)).eventually hN
    rw [nhds_subtype_eq_comap, eventually_comap] at h'
    filter_upwards [h', hU.mem_nhds hy] with x hx hxU
    exact ⟨hxU, hx ⟨x, hxU⟩ rfl⟩
  refine ⟨max N₁ N₂, _, (key w₁ h1 (fun x hx => (h x hx).1) N₁ hN₁).and
    (key w₂ h2 (fun x hx => (h x hx).2.1) N₂ hN₂), fun x ⟨⟨hxU, hx1⟩, ⟨_, hx2⟩⟩ v n hn => ?_⟩
  obtain ⟨a, b, hab⟩ := (h x hxU).2.2.2 v.1 v.2
  have e : v = a • (⟨w₁ x, (h x hxU).1⟩ : P.plane x) + b • ⟨w₂ x, (h x hxU).2.1⟩ := Subtype.ext hab
  rw [e, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    hx1 n (le_of_max_le_left hn), hx2 n (le_of_max_le_right hn), smul_zero, smul_zero, add_zero]

/-- The coordinates of `W` placed at the even slots of a block. -/
def blockEmbedding [FiniteDimensional ℝ W] (N : ℕ) : W →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ
      (fun j : Fin (Module.finrank ℝ W) => 2 * (N * Module.finrank ℝ W + (j : ℕ))) ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ _).symm.toLinearMap ∘ₗ
      (Module.finBasis ℝ W).equivFun.toLinearMap

/-- The slots of a block are even. -/
theorem blockEmbedding_odd [FiniteDimensional ℝ W] (N : ℕ) (v : W) {n : ℕ} (hn : ¬Even n) :
    blockEmbedding N v n = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, hj⟩ => hn (hj ▸ even_two_mul _)

/-- The coordinates at the slots of a block. -/
theorem blockEmbedding_slot [FiniteDimensional ℝ W] (N M : ℕ) (v : W)
    (j : Fin (Module.finrank ℝ W)) :
    blockEmbedding M v (2 * (N * Module.finrank ℝ W + j)) =
      if M = N then (Module.finBasis ℝ W).equivFun v j else 0 := by
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b e => Fin.ext (by simpa using e)) _ j
  · refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => h ?_
    simp only at hi
    have hd : 0 < Module.finrank ℝ W := j.pos
    have e : (M * Module.finrank ℝ W + i) / Module.finrank ℝ W =
        (N * Module.finrank ℝ W + j) / Module.finrank ℝ W := by
      rw [Nat.mul_left_cancel two_pos hi]
    rwa [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt i.isLt, zero_add, add_comm,
      Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, zero_add] at e

variable [T2Space Y] [ParacompactSpace Y] [FiniteDimensional ℝ W]

/-- **A field of complex linear maps nonzero where `ρ` vanishes gives a structure agreeing with it
there.** -/
theorem exists_isStructure {J : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hJ : P.IsContinuousEnd J)
    (hJ2 : ∀ y v, J y (J y v) = -v) {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : P.IsContinuousHom L) (hLJ : ∀ y v, L y (J y v) = complexJ (L y v)) {ρ : Y → ℝ}
    (hρ : Continuous ρ) (hne : ∀ y, ρ y = 0 → ∃ v, L y v ≠ 0) :
    ∃ L', P.IsStructure L' ∧ (∀ y v, L' y (J y v) = complexJ (L' y v)) ∧
      ∀ y, ρ y = 0 → L' y = L y := by
  classical
  choose N U hU hUN using fun y => hL.exists_uniform_bound y
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set Y)) isClosed_univ
    (fun y => interior (U y)) (fun y => isOpen_interior) fun y _ =>
      mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hU y)⟩
  let G : ∀ (i : Y) y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ) := fun i y =>
    blockEmbedding (N i) ∘ₗ (P.plane y).subtype
  let Fr : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ) := fun y =>
    ρ y • ∑ i ∈ ψ.finsupport y, ψ i y • G i y
  have hG : ∀ i, P.IsContinuousHom (G i) := fun i => by
    have hv : Continuous fun z : P.Point => z.1.2 := continuous_snd.comp continuous_subtype_val
    refine ⟨fun n => ?_, fun z => ?_⟩
    · exact ((Finsupp.lapply n ∘ₗ blockEmbedding (W := W)
        (N i)).continuous_of_finiteDimensional).comp
        hv
    · refine ⟨2 * (N i * Module.finrank ℝ W + Module.finrank ℝ W), Eventually.of_forall
        fun x n hn => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => ?_⟩
      have := j.isLt
      simp only at hj
      omega
  have hFr : P.IsContinuousHom Fr := IsFinitary.congr_local fun z => by
    obtain ⟨t, ht, hfin⟩ := ψ.locallyFinite z.1.1
    refine ⟨fun x => ρ x.1.1 • ∑ i ∈ hfin.toFinset, ψ i x.1.1 • G i x.1.1 (P.vector x), ?_, ?_⟩
    · exact IsFinitary.smul (hρ.comp (continuous_fst.comp continuous_subtype_val))
        (IsFinitary.sum _ fun i _ => IsFinitary.smul
          ((ψ i).continuous.comp (continuous_fst.comp continuous_subtype_val)) (hG i))
    · filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually_mem ht]
        with x hx
      simp only [Fr, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
      refine congrArg (ρ x.1.1 • ·) (Finset.sum_subset (fun i hi => hfin.mem_toFinset.2
        ⟨x.1.1, ?_, hx⟩) fun i _ hi => ?_)
      · simpa using (ψ.mem_finsupport _).1 hi
      · have : ψ i x.1.1 = 0 := by simpa using fun h => hi ((ψ.mem_finsupport _).2 h)
        simp [this]
  obtain ⟨hC, hCJ⟩ := hFr.complexify hJ hJ2
  refine ⟨fun y => L y + (Fr y - complexJ ∘ₗ Fr y ∘ₗ J y), ?_, fun y v => ?_, fun y hy => ?_⟩
  swap
  · simp only [LinearMap.add_apply, hLJ, hCJ, map_add]
  swap
  · refine LinearMap.ext fun v => ?_
    simp [Fr, hy]
  have hLJ' : ∀ y v, (L y + (Fr y - complexJ ∘ₗ Fr y ∘ₗ J y)) (J y v) =
      complexJ ((L y + (Fr y - complexJ ∘ₗ Fr y ∘ₗ J y)) v) := fun y v => by
    simp only [LinearMap.add_apply, hLJ, hCJ, map_add]
  refine ⟨IsFinitary.add hL hC, fun y => ?_, fun y v => ⟨J y v, hLJ' y v⟩⟩
  set T := L y + (Fr y - complexJ ∘ₗ Fr y ∘ₗ J y) with hT
  suffices h : ∃ v, T v ≠ 0 by
    refine (injective_iff_map_eq_zero T).2 fun u hu => by_contra fun hu0 => ?_
    obtain ⟨v, hv⟩ := h
    obtain ⟨a, b, rfl⟩ := exists_eq_add_smul (hJ2 y) hu0 v
    apply hv
    rw [map_add, map_smul, map_smul, hu, hT, hLJ', ← hT, hu, map_zero, smul_zero, smul_zero,
      add_zero]
  by_cases hy : ρ y = 0
  · obtain ⟨v, hv⟩ := hne y hy
    exact ⟨v, by simpa [hT, Fr, hy] using hv⟩
  obtain ⟨v, hv⟩ := exists_ne_zero (P := P) y
  obtain ⟨j, hj⟩ : ∃ j, (Module.finBasis ℝ W).equivFun (v : W) j ≠ 0 := by
    by_contra! hcon
    exact hv (Subtype.ext ((Module.finBasis ℝ W).equivFun.map_eq_zero_iff.1 (funext hcon)))
  obtain ⟨i₀, hi₀⟩ : (ψ.finsupport y).Nonempty := Finset.nonempty_of_sum_ne_zero
    (f := fun i => ψ i y) (by rw [ψ.sum_finsupport (mem_univ y)]; exact one_ne_zero)
  set K := 2 * (N i₀ * Module.finrank ℝ W + j) with hK
  have hyU : y ∈ U i₀ := interior_subset (hψ i₀ (subset_tsupport _ ((ψ.mem_finsupport _).1 hi₀)))
  have hLK : L y v K = 0 := by
    refine hUN i₀ y hyU v K ?_
    have hd := j.pos
    rw [hK]
    nlinarith
  have hJK : complexJ (Fr y (J y v)) K = 0 := by
    rw [complexJ_apply]
    have hodd : ¬Even (pairIndex K) := by
      rw [hK, pairIndex, if_pos (even_two_mul _)]
      simp
    simp [Fr, G, blockEmbedding_odd _ _ hodd]
  have hFK : Fr y v K =
      ρ y * ((∑ i ∈ (ψ.finsupport y).filter (fun i => N i = N i₀), ψ i y) *
        (Module.finBasis ℝ W).equivFun (v : W) j) := by
    simp only [Fr, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, smul_eq_mul, G, LinearMap.comp_apply, Submodule.subtype_apply, hK,
      blockEmbedding_slot, mul_ite, mul_zero]
    rw [Finset.sum_filter, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by split_ifs <;> simp)
  refine ⟨v, fun h0 => ?_⟩
  have := congrArg (fun u : ℕ →₀ ℝ => u K) h0
  simp only [hT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.add_apply,
    Finsupp.sub_apply, hLK, hJK, hFK, sub_zero, zero_add, Finsupp.zero_apply, mul_eq_zero, hy, hj,
    false_or, or_false] at this
  have hpos : 0 < ψ i₀ y := lt_of_le_of_ne (ψ.nonneg i₀ y) (Ne.symm ((ψ.mem_finsupport _).1 hi₀))
  have := Finset.single_le_sum (fun i _ => ψ.nonneg i y)
    (Finset.mem_filter.2 ⟨hi₀, rfl⟩ : i₀ ∈ (ψ.finsupport y).filter fun i => N i = N i₀)
  linarith

end PlaneField

end StableMappingClass.Classifying
