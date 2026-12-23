import Canon.Topology.ClassifyingSpace
import Mathlib.Algebra.BigOperators.Fin

/-!
# Points of the universal space of a group

Lemmas on the universal space `UniversalSpace G = (⊔ₙ G^{n+1} × Δⁿ) / ∼` of a group `G`.

* The gluing rule `UniversalSpace.mk_comp`, the action on simplices, the maps `Ef`.
* Two invariants of a point `x` of a simplex `[g₀, …, gₙ]` that do not depend on the simplex
  chosen: the weight `UniversalSpace.weight`, which gives to a group element `h` the sum of the
  coordinates `xᵢ` with `gᵢ = h`, and the leading entry `UniversalSpace.leading`, the entry `gᵢ`
  of the first index `i` with `xᵢ > 0`.
* The action is free (`UniversalSpace.smul_eq_self_iff`).
-/

universe u

open TopologicalSpace Topology

namespace stdSimplex

variable {m n : ℕ}

/-- A point of a standard simplex has a positive coordinate. -/
theorem exists_pos (x : stdSimplex ℝ (Fin (n + 1))) : ∃ i, 0 < x i := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have h0 : ∑ i, x i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (stdSimplex.zero_le x i)
  rw [stdSimplex.sum_eq_one] at h0
  exact one_ne_zero h0

/-- The coordinates of the image of a point under the map of simplices of a map `θ` of the index
sets: the sums of the coordinates over the fibres of `θ`. -/
theorem map_apply (θ : Fin (m + 1) → Fin (n + 1)) (x : stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (n + 1)) : stdSimplex.map θ x j = ∑ i with θ i = j, x i := by
  change (FunOnFinite.linearMap ℝ ℝ θ x) j = _
  rw [FunOnFinite.linearMap_apply_apply]

/-- A point of a standard simplex has a positive coordinate. -/
theorem filter_pos_nonempty (x : stdSimplex ℝ (Fin (n + 1))) :
    (Finset.univ.filter fun i ↦ 0 < x i).Nonempty := by
  obtain ⟨i, hi⟩ := exists_pos x
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-- The first index at which a point of a standard simplex has a positive coordinate. -/
noncomputable def firstPos (x : stdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) :=
  (Finset.univ.filter fun i ↦ 0 < x i).min' (filter_pos_nonempty x)

/-- The coordinate of a point of a standard simplex at its first positive index is positive. -/
theorem firstPos_pos (x : stdSimplex ℝ (Fin (n + 1))) : 0 < x (firstPos x) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (filter_pos_nonempty x))).2

/-- The first positive index `firstPos x` is at most every index at which `x` is positive. -/
theorem firstPos_le {x : stdSimplex ℝ (Fin (n + 1))} {i : Fin (n + 1)} (hi : 0 < x i) :
    firstPos x ≤ i :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- A monotone map of the index sets carries the first positive index of a point to the first
positive index of its image. -/
theorem firstPos_map (θ : Fin (m + 1) →o Fin (n + 1)) (x : stdSimplex ℝ (Fin (m + 1))) :
    firstPos (stdSimplex.map θ x) = θ (firstPos x) := by
  apply le_antisymm
  · apply firstPos_le
    rw [map_apply]
    exact lt_of_lt_of_le (firstPos_pos x) (Finset.single_le_sum
      (f := fun i ↦ x i) (fun i _ ↦ stdSimplex.zero_le x i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
  · have h := firstPos_pos (stdSimplex.map θ x)
    rw [map_apply] at h
    obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have hi' : θ i = firstPos (stdSimplex.map θ x) := (Finset.mem_filter.1 hi).2
    rw [← hi']
    exact θ.monotone (firstPos_le (lt_of_le_of_ne (stdSimplex.zero_le x i) (Ne.symm hpos)))

end stdSimplex

namespace Fin

variable {M N : Type*} [Monoid M] [Monoid N]

/-- A monoid homomorphism commutes with partial products. -/
theorem comp_partialProd {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) {n : ℕ}
    (g : Fin n → M) : f ∘ partialProd g = partialProd (f ∘ g) := by
  funext i
  induction i using Fin.induction with
  | zero => simp [partialProd_zero]
  | succ i ih =>
    rw [Function.comp_apply] at ih ⊢
    rw [partialProd_succ, partialProd_succ, map_mul, ih, Function.comp_apply]

/-- The partial products of a sequence in a topological monoid depend continuously on it. -/
theorem continuous_partialProd [TopologicalSpace M] [ContinuousMul M] {n : ℕ} :
    Continuous (partialProd : (Fin n → M) → Fin (n + 1) → M) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.induction with
  | zero => simpa only [partialProd_zero] using continuous_const
  | succ i ih =>
    simp only [partialProd_succ]
    exact ih.mul (continuous_apply i)

end Fin

namespace UniversalSpace

variable {G : Type u}

/-- The gluing rule of the universal space: for a monotone map `θ`, the point `x` of the simplex
`[g_{θ 0}, …, g_{θ m}]` is the point `θ_* x` of the simplex `[g₀, …, gₙ]`. -/
theorem mk_comp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (g : Fin (n + 1) → G)
    (x : stdSimplex ℝ (Fin (m + 1))) :
    mk ⟨m, g ∘ θ, x⟩ = mk ⟨n, g, stdSimplex.map θ x⟩ :=
  Quot.sound ⟨m, n, θ, g, x, rfl, rfl⟩

/-- A simplex with a constant sequence of entries is collapsed to a vertex. -/
theorem mk_const {n : ℕ} (a : G) (x : stdSimplex ℝ (Fin (n + 1))) (y : stdSimplex ℝ (Fin 1)) :
    mk ⟨n, fun _ ↦ a, x⟩ = mk ⟨0, fun _ ↦ a, y⟩ := by
  rw [Subsingleton.elim y (stdSimplex.map (fun _ : Fin (n + 1) ↦ (0 : Fin 1)) x)]
  exact mk_comp (⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ : Fin (n + 1) →o Fin 1) (fun _ ↦ a) x

/-- Every point of the universal space is a point of a simplex. -/
theorem exists_mk_eq (p : UniversalSpace G) :
    ∃ (n : ℕ) (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))), mk ⟨n, g, x⟩ = p := by
  induction p using Quot.ind with | _ a => exact ⟨a.1, a.2.1, a.2.2, rfl⟩

/-- An element `a` of a monoid sends the point `x` of the simplex `[g₀, …, gₙ]` of the universal
space to the point `x` of the simplex `[a g₀, …, a gₙ]`. -/
theorem smul_mk [Monoid G] (a : G) {n : ℕ} (g : Fin (n + 1) → G)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    a • (mk ⟨n, g, x⟩ : UniversalSpace G) = mk ⟨n, fun i ↦ a * g i, x⟩ :=
  rfl

/-- The map of universal spaces of a continuous homomorphism `f` sends the point `x` of the simplex
`[g₀, …, gₙ]` to the point `x` of the simplex `[f g₀, …, f gₙ]`. -/
theorem map_mk {H : Type u} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]
    (f : G →ₜ* H) {n : ℕ} (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    map f (mk ⟨n, g, x⟩) = mk ⟨n, f ∘ g, x⟩ :=
  rfl

open Classical in
/-- The weight of a group element `h` at a point `x` of a simplex `[g₀, …, gₙ]` of the
universal space: the sum of the coordinates `xᵢ` over the indices `i` with `gᵢ = h`. -/
noncomputable def weight (p : UniversalSpace G) (h : G) : ℝ :=
  Quot.liftOn p (fun a ↦ ∑ i with a.2.1 i = h, a.2.2 i) (by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    change ∑ i with g (θ i) = h, x i = ∑ j with g j = h, stdSimplex.map θ x j
    simp only [stdSimplex.map_apply]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun i _ ↦ ⟨θ i, i⟩) (fun q _ ↦ q.2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, trivial⟩
    · rintro ⟨j, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [hq.2]
      exact hq.1
    · intro i _
      rfl
    · rintro ⟨j, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [hq.2]
    · intro i _
      rfl)

open Classical in
/-- The weight of `h` at the point `x` of the simplex `[g₀, …, gₙ]` is the sum of the coordinates
`xᵢ` over the indices `i` with `gᵢ = h`. -/
theorem weight_mk {n : ℕ} (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) (h : G) :
    weight (mk ⟨n, g, x⟩) h = ∑ i with g i = h, x i :=
  rfl

/-- The weights of a translated point are the translated weights. -/
theorem weight_smul [Group G] (a : G) (p : UniversalSpace G) (h : G) :
    weight (a • p) h = weight p (a⁻¹ * h) := by
  classical
  obtain ⟨n, g, x, rfl⟩ := exists_mk_eq p
  rw [smul_mk, weight_mk, weight_mk]
  refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun h' ↦ by rw [← h', inv_mul_cancel_left], fun h' ↦ by rw [h', mul_inv_cancel_left]⟩

/-- The leading entry of a point `x` of a simplex `[g₀, …, gₙ]` of the universal space: the
entry `gᵢ` of the first index `i` with `xᵢ > 0`. -/
noncomputable def leading (p : UniversalSpace G) : G :=
  Quot.liftOn p (fun a ↦ a.2.1 (stdSimplex.firstPos a.2.2)) (by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    change g (θ (stdSimplex.firstPos x)) = g (stdSimplex.firstPos (stdSimplex.map θ x))
    rw [stdSimplex.firstPos_map])

/-- The leading entry of the point `x` of the simplex `[g₀, …, gₙ]` is the entry at the first
positive index of `x`. -/
theorem leading_mk {n : ℕ} (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    leading (mk ⟨n, g, x⟩) = g (stdSimplex.firstPos x) :=
  rfl

/-- The leading entry of a translated point is the translated leading entry. -/
theorem leading_smul [Monoid G] (a : G) (p : UniversalSpace G) :
    leading (a • p) = a * leading p := by
  obtain ⟨n, g, x, rfl⟩ := exists_mk_eq p
  rfl

/-- The action of a group on its universal space is free. -/
theorem smul_eq_self_iff [Group G] (a : G) (p : UniversalSpace G) : a • p = p ↔ a = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  have h1 := congrArg leading h
  rw [leading_smul] at h1
  exact mul_eq_right.1 h1

/-- The map from the disjoint union of the simplices onto the universal space is surjective. -/
theorem mk_surjective : Function.Surjective (mk : Cells G → UniversalSpace G) :=
  Quot.mk_surjective

section Topology

variable [TopologicalSpace G]

/-- A map out of the universal space is continuous as soon as it is continuous on the disjoint
union of the simplices. -/
theorem continuous_of_comp_mk {Y : Type*} [TopologicalSpace Y] {f : UniversalSpace G → Y}
    (h : Continuous (f ∘ mk)) : Continuous f := by
  refine continuous_coinduced_dom.2 ?_
  have hc := @Continuous.comp _ _ _ (compactlyGenerated.{u} (Cells G)) _ _ _ _ h
    (continuous_id_iff_le.2 compactlyGenerated_le_self)
  exact hc

/-- Left translation by an element of a topological monoid is continuous on the universal
space. -/
instance [Monoid G] [ContinuousMul G] : ContinuousConstSMul G (UniversalSpace G) where
  continuous_const_smul a := by
    have h : Continuous fun c : Cells G ↦ (⟨c.1, fun i ↦ a * c.2.1 i, c.2.2⟩ : Cells G) :=
      continuous_sigma fun n ↦
        (continuous_sigmaMk (σ := fun n : ℕ ↦ (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)))
          (i := n)).comp (((continuous_pi fun i ↦ (continuous_const.mul
            (continuous_apply i))).comp continuous_fst).prodMk continuous_snd)
    have hc := @Continuous.comp _ _ _ (compactlyGenerated.{u} (Cells G))
      (compactlyGenerated.{u} (Cells G)) _ _ _ continuous_mk
      (continuous_compactlyGenerated_map.{u} h)
    exact continuous_coinduced_dom.2 hc

/-- A disjoint union of first countable spaces is first countable. -/
theorem firstCountableTopology_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, FirstCountableTopology (X i)] : FirstCountableTopology (Σ i, X i) :=
  ⟨fun ⟨i, x⟩ ↦ by
    rw [Sigma.nhds_mk]
    infer_instance⟩

/-- Over a first countable group the disjoint union of the simplices is compactly generated. -/
theorem compactlyGeneratedSpace_cells [FirstCountableTopology G] :
    UCompactlyGeneratedSpace.{u} (Cells G) :=
  haveI : FirstCountableTopology (Cells G) := firstCountableTopology_sigma
  inferInstance

/-- Over a first countable group, in particular over a discrete or a metrizable one, the
universal space carries the quotient topology of the disjoint union `⊔ₙ G^{n+1} × Δⁿ`. -/
theorem isQuotientMap_mk [FirstCountableTopology G] :
    IsQuotientMap (mk : Cells G → UniversalSpace G) := by
  have := compactlyGeneratedSpace_cells (G := G)
  refine ⟨⟨?_⟩, mk_surjective⟩
  change coinduced mk (compactlyGenerated.{u} (Cells G)) = _
  rw [← eq_compactlyGenerated]

end Topology

end UniversalSpace
