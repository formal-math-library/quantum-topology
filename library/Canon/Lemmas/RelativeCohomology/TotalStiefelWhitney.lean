/-
The Stiefel–Whitney classes of a vector bundle as relations: uniqueness, the terms of degree `0`,
of the rank and above the rank, and the bundles over a base without higher cohomology.
-/
import Canon.AlgebraicTopology.StiefelWhitneyClass
import Canon.Lemmas.RelativeCohomology.EulerClassModTwo
import Canon.Lemmas.RelativeCohomology.StiefelWhitney
import Canon.Lemmas.RelativeCohomology.ThomMap
import Canon.Lemmas.RelativeCohomology.TrivialLineCup

/-!
# The relation of a Stiefel–Whitney class

The Stiefel–Whitney class `w_i` of a bundle is the class `x` with `π^* x ∪ u = Sq^i u`, for the
fundamental cohomology class `u`, when `u` is the only fundamental cohomology class and `x` the
only such class.

* `Bundle.IsStiefelWhitneyClass.unique`, `Bundle.IsTotalStiefelWhitneyClass.unique`: at most one
  class, or series, is in the relation with a bundle.
* `Bundle.IsStiefelWhitneyClass.eq_one`: `w_0 = 1`.
* `Bundle.IsStiefelWhitneyClass.eq_zero_of_steenrodSq`,
  `Bundle.IsStiefelWhitneyClass.eq_zero_of_lt`: `w_i = 0` if `Sq^i u = 0`, for instance if
  `i > n`.
* `Bundle.isTotalStiefelWhitneyClass_iff_apply`: a series is the total class exactly when the
  model fibre has dimension `n` and its term of degree `i` is the class `w_i`, for every `i`.
* `Bundle.IsStiefelWhitneyClass.exists_eq_forget_map_zeroSectionMap`: `w_n = s^* j^* u`.
* `Bundle.isStiefelWhitneyClass_zero`: the unit is the class `w_0` of a bundle with exactly one
  fundamental cohomology class.
* `Bundle.isStiefelWhitneyClass_zero_of_injective`: zero is the class `w_i` when `Sq^i u = 0`
  and the map `x ↦ π^* x ∪ u` is injective in degree `i`.
* `Bundle.injective_modTwoCupMap_unitClass_of_subsingleton`: for a bundle of rank `0` the map
  `x ↦ π^* x ∪ 1` is injective in every degree.
* `Bundle.isTotalStiefelWhitneyClass_one_trivialLine`,
  `Bundle.isTotalStiefelWhitneyClass_one_trivial_fin_zero`: the series `1` is the total class of
  the trivial line bundle, and of the trivial bundle of rank `0`, over every path-connected
  base.
* `Bundle.isTotalStiefelWhitneyClass_one_twoLines`: the series `1` is the total class of the
  trivial line bundle over a base of two points.
* `Bundle.isTotalStiefelWhitneyClass_congr_topology`: the relation depends on the bundle through
  the topology of its total space only.
-/

universe u v

open AlgebraicTopology AlgebraicTopology.relativeCohomology

namespace Bundle

section General

variable {B : Type u} [TopologicalSpace B] {n : ℕ} {F : Type v} {E : B → Type u}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- At most one class is the Stiefel–Whitney class `w_i` of a bundle. -/
theorem IsStiefelWhitneyClass.unique {i : ℕ} {x x' : singularCohomologyB (ZMod 2) B (ZMod 2) i}
    (h : IsStiefelWhitneyClass n F E i x) (h' : IsStiefelWhitneyClass n F E i x') : x = x' := by
  obtain ⟨u, y, -, huniq, -, hyuniq, rfl⟩ := h
  obtain ⟨u', y', hu', -, hy', -, rfl⟩ := h'
  obtain rfl := huniq u' hu'
  rw [hyuniq y' hy']

/-- **The class `w_0` is the unit**: the map `x ↦ π^* x ∪ u` sends the unit class to `Sq⁰ u`. -/
theorem IsStiefelWhitneyClass.eq_one {x : singularCohomologyB (ZMod 2) B (ZMod 2) 0}
    (h : IsStiefelWhitneyClass n F E 0 x) : x = (1 : CohomologySeries B) 0 := by
  obtain ⟨u, y, -, -, -, hyuniq, rfl⟩ := h
  rw [← hyuniq (unitClass (ZMod 2) rfl) (modTwoCupMap_zero_unitClass n F E u)]
  rfl

/-- If `Sq^i u = 0` for a fundamental cohomology class `u`, the class `w_i` is zero. -/
theorem IsStiefelWhitneyClass.eq_zero_of_steenrodSq {i : ℕ}
    {x : singularCohomologyB (ZMod 2) B (ZMod 2) i} (h : IsStiefelWhitneyClass n F E i x)
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u)
    (h0 : steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u = 0) : x = 0 := by
  obtain ⟨u', y, -, huniq, -, hyuniq, rfl⟩ := h
  obtain rfl := huniq u hu
  rw [← hyuniq 0 (by rw [map_zero, h0]), map_zero]

/-- **The classes of degree above `n` are zero**: `w_i = 0` for `i > n`, since `Sq^i` vanishes on
the classes of degree `n < i`. -/
theorem IsStiefelWhitneyClass.eq_zero_of_lt {i : ℕ} (hi : n < i)
    {x : singularCohomologyB (ZMod 2) B (ZMod 2) i} (h : IsStiefelWhitneyClass n F E i x) :
    x = 0 := by
  obtain ⟨u, y, hu, huniq, hy, hyuniq, rfl⟩ := h
  exact IsStiefelWhitneyClass.eq_zero_of_steenrodSq ⟨u, y, hu, huniq, hy, hyuniq, rfl⟩ hu
    (by rw [steenrodSq_eq_zero_of_lt _ _ hi, LinearMap.zero_apply])

/-- The term of degree `i` of the series `1 + c_1 + ⋯ + c_n` is the sum of the term of degree
`i` of the unit series and of the class `c i`, if `1 ≤ i ≤ n`. -/
theorem one_add_sum_single_apply (n : ℕ)
    (c : ∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i) (i : ℕ) :
    (1 + ∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j) : CohomologySeries B) i =
      (1 : CohomologySeries B) i + if i ∈ Finset.Icc 1 n then c i else 0 := by
  have hsum : (∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j)) i =
      ∑ j ∈ Finset.Icc 1 n,
        (Pi.single j (c j) : ∀ k : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) k) i :=
    Finset.sum_apply (M := fun k : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) k) i _ _
  have hsum' := hsum.trans (Finset.sum_pi_single
    (M := fun k : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) k) i (fun j => c j)
    (Finset.Icc 1 n))
  have hadd : (1 + ∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j) :
      CohomologySeries B) i =
      (1 : CohomologySeries B) i + (∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j)) i :=
    rfl
  rw [hadd, hsum']

/-- The term of degree `0` of the series `1 + c_1 + ⋯ + c_n` is that of the unit series. -/
theorem one_add_sum_single_apply_zero (n : ℕ)
    (c : ∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    (1 + ∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j) : CohomologySeries B) 0 =
      (1 : CohomologySeries B) 0 := by
  rw [one_add_sum_single_apply, if_neg (by simp), add_zero]

/-- The term of degree `i ≥ 1` of the series `1 + c_1 + ⋯ + c_n` is the class `c i` if `i ≤ n`,
and zero above. -/
theorem one_add_sum_single_apply_of_ne_zero (n : ℕ)
    (c : ∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i) {i : ℕ} (h0 : i ≠ 0) :
    (1 + ∑ j ∈ Finset.Icc 1 n, CohomologySeries.single j (c j) : CohomologySeries B) i =
      if i ≤ n then c i else 0 := by
  have h1 : (1 : CohomologySeries B) i = 0 :=
    Pi.single_eq_of_ne (M := fun k : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) k) h0 _
  rw [one_add_sum_single_apply, h1, zero_add]
  by_cases hi : i ≤ n
  · rw [if_pos hi, if_pos (Finset.mem_Icc.2 ⟨by omega, hi⟩)]
  · rw [if_neg hi, if_neg fun h => hi (Finset.mem_Icc.1 h).2]

/-- **The term of degree `i` of the total class is the class `w_i`**, for every `i ≥ 0`: a
series is the total Stiefel–Whitney class of a bundle exactly when the model fibre has finite
dimension `n` and, for every `i`, its term of degree `i` is the Stiefel–Whitney class `w_i`. -/
theorem isTotalStiefelWhitneyClass_iff_apply (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass n F E w ↔ FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n ∧
      ∀ i : ℕ, IsStiefelWhitneyClass n F E i (w i) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    by_cases h0 : i = 0
    · subst h0
      rw [one_add_sum_single_apply_zero, ← (hc 0).eq_one]
      exact hc 0
    · rw [one_add_sum_single_apply_of_ne_zero n c h0]
      split_ifs with hi
      · exact hc i
      · rw [← (hc i).eq_zero_of_lt (by omega)]
        exact hc i
  · intro h
    refine ⟨w, h, funext fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0
      exact (h 0).eq_one.trans (one_add_sum_single_apply_zero n w).symm
    · refine Eq.symm ((one_add_sum_single_apply_of_ne_zero n w h0).trans ?_)
      split_ifs with hi
      · rfl
      · exact ((h i).eq_zero_of_lt (by omega)).symm

/-- The term of degree `i` of the total Stiefel–Whitney class of a bundle is the class `w_i`. -/
theorem IsTotalStiefelWhitneyClass.apply {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) (i : ℕ) : IsStiefelWhitneyClass n F E i (w i) :=
  ((isTotalStiefelWhitneyClass_iff_apply w).1 h).2.2 i

/-- At most one series is the total Stiefel–Whitney class of a bundle. -/
theorem IsTotalStiefelWhitneyClass.unique {w w' : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) (h' : IsTotalStiefelWhitneyClass n F E w') :
    w = w' :=
  funext fun i => (h.apply i).unique (h'.apply i)

/-- **The class of degree `n` is the Euler class modulo 2**: `w_n = s^* j^* u`, the fundamental
cohomology class `u` read in `H^n(E)` and restricted to the base along the zero section `s`. -/
theorem IsStiefelWhitneyClass.exists_eq_forget_map_zeroSectionMap
    {x : singularCohomologyB (ZMod 2) B (ZMod 2) n} (h : IsStiefelWhitneyClass n F E n x) :
    ∃ u, IsModTwoFundamentalClass n F E u ∧
      x = forget (ZMod 2) B (ZMod 2) ∅ n
        (map (ZMod 2) (ZMod 2) n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
          (map (ZMod 2) (ZMod 2) n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u)) := by
  obtain ⟨u, y, hu, -, -, hyuniq, rfl⟩ := h
  exact ⟨u, hu, by rw [hyuniq _ (modTwoCupMap_map_zeroSectionMap_map_id n F E u)]⟩

/-- The unit is the class `w_0` of a bundle with exactly one fundamental cohomology class: the
map `x ↦ π^* x ∪ u` is injective in degree `0`. -/
theorem isStiefelWhitneyClass_zero
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u)
    (huniq : ∀ v, IsModTwoFundamentalClass n F E v → v = u) :
    IsStiefelWhitneyClass n F E 0 ((1 : CohomologySeries B) 0) :=
  ⟨u, unitClass (ZMod 2) rfl, hu, huniq, modTwoCupMap_zero_unitClass n F E u,
    fun _ hz => injective_modTwoCupMap_zero n F E hu
      (hz.trans (modTwoCupMap_zero_unitClass n F E u).symm), rfl⟩

/-- Zero is the class `w_i` of a bundle with exactly one fundamental cohomology class `u`, when
`Sq^i u = 0` and the map `x ↦ π^* x ∪ u` is injective in degree `i`. -/
theorem isStiefelWhitneyClass_zero_of_injective {i : ℕ}
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u)
    (huniq : ∀ v, IsModTwoFundamentalClass n F E v → v = u)
    (h0 : steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u = 0)
    (hinj : Function.Injective (modTwoCupMap F E u i)) :
    IsStiefelWhitneyClass n F E i 0 :=
  ⟨u, 0, hu, huniq, by rw [map_zero, h0],
    fun _ hz => hinj (hz.trans (h0.trans (map_zero _).symm)), map_zero _⟩

/-- A bundle without a fundamental cohomology class in degree `n` has no Stiefel–Whitney class
for the number `n`. -/
theorem not_isStiefelWhitneyClass_of_not_exists (h : ¬ ∃ u, IsModTwoFundamentalClass n F E u)
    (i : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    ¬ IsStiefelWhitneyClass n F E i x :=
  fun ⟨u, _, hu, _⟩ => h ⟨u, hu⟩

end General

section Topology

/-- **The relation depends on the bundle through the topology of its total space only**: for two
structures of a vector bundle on the same family of fibres, with topologies of the total space
that are equal, the same series are the total Stiefel–Whitney class. -/
theorem isTotalStiefelWhitneyClass_congr_topology {B : Type u} [TopologicalSpace B] (n : ℕ)
    (F : Type v) (E : B → Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    (t₁ t₂ : TopologicalSpace (TotalSpace F E))
    (fb₁ : @FiberBundle B F _ _ E t₁ _) (fb₂ : @FiberBundle B F _ _ E t₂ _)
    (vb₁ : @VectorBundle ℝ B F E _ _ _ _ _ _ t₁ _ fb₁)
    (vb₂ : @VectorBundle ℝ B F E _ _ _ _ _ _ t₂ _ fb₂) (h : t₁ = t₂) (w : CohomologySeries B) :
    @IsTotalStiefelWhitneyClass B _ n F E _ _ _ _ t₁ _ fb₁ vb₁ w ↔
      @IsTotalStiefelWhitneyClass B _ n F E _ _ _ _ t₂ _ fb₂ vb₂ w := by
  subst h
  rfl

end Topology

section RankZero

variable {B : Type u} [TopologicalSpace B] (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [∀ b, Subsingleton (E b)]

/-- **Rank zero: the map `x ↦ π^* x ∪ 1` is injective**, in every degree and over every base:
the product with the unit class is the class itself, and `s^* π^* x = x` for the zero section
`s`. -/
theorem injective_modTwoCupMap_unitClass_of_subsingleton (k : ℕ) :
    Function.Injective (modTwoCupMap F E
      (unitClass (ZMod 2) (deletedSpace_eq_empty_of_subsingleton F E)) k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  change map (ZMod 2) (ZMod 2) (k + 0) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace F E))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) k (projection F E) (Set.mapsTo_empty _ _) x)
      (unitClass (ZMod 2) (deletedSpace_eq_empty_of_subsingleton F E))) = 0 at hx
  rw [triadCupProduct_unitClass_right (deletedSpace_eq_empty_of_subsingleton F E)] at hx
  have h := congrArg (map (ZMod 2) (ZMod 2) k (ContinuousMap.id (TotalSpace F E))
    (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set (TotalSpace F E)) (deletedSpace F E))) hx
  rw [map_zero] at h
  have h2 := (map_map (ZMod 2) (ZMod 2) k (ContinuousMap.id (TotalSpace F E))
    (ContinuousMap.id (TotalSpace F E)) (mapsTo_id_union_right ∅ (deletedSpace F E))
    (Set.mapsTo_empty _ _) _ (Set.mapsTo_empty _ _)).symm.trans h
  have h3 := (map_map (ZMod 2) (ZMod 2) k (ContinuousMap.id (TotalSpace F E))
    ((ContinuousMap.id (TotalSpace F E)).comp (ContinuousMap.id (TotalSpace F E)))
    (mapsTo_id_union_of_eq_empty_right ∅ (deletedSpace_eq_empty_of_subsingleton F E))
    (Set.mapsTo_empty _ _) _ (Set.mapsTo_empty _ _)).symm.trans h2
  have h4 : map (ZMod 2) (ZMod 2) k (projection F E)
      (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set (TotalSpace F E)) (∅ : Set B)) x = 0 := by
    rw [← h3]
    exact (LinearMap.congr_fun (relativeCohomology.map_id (ZMod 2) (ZMod 2)
      (∅ : Set (TotalSpace F E)) k (Set.mapsTo_empty _ _)) _).symm
  rw [← map_zeroSectionMap_map_projection F E (ZMod 2) k x, h4, map_zero]

end RankZero

section TrivialLine

variable (B : Type) [TopologicalSpace B]

/-- **The trivial line bundle with one fundamental cohomology class.**  If the step class `u` of
the fibre coordinate is the only fundamental cohomology class of the trivial line bundle over
`B`, the series `1` is the total Stiefel–Whitney class of the bundle: `w_0 = 1`, `w_1 = 0`
because `Sq¹ u` is zero, and the classes of higher degree vanish; in every degree the map
`x ↦ π^* x ∪ u` is injective. -/
theorem isTotalStiefelWhitneyClass_one_trivialLine_of_forall
    (huniq : ∀ v, IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) v →
      v = trivialLineClass B (ZMod 2)) :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 1 := by
  have hu := isModTwoFundamentalClass_trivialLineClass B
  refine (isTotalStiefelWhitneyClass_iff_apply _).2
    ⟨inferInstance, Module.finrank_fin_fun ℝ, fun i => ?_⟩
  match i with
  | 0 => exact isStiefelWhitneyClass_zero hu huniq
  | 1 =>
    exact isStiefelWhitneyClass_zero_of_injective hu huniq (steenrodSq_one_stepClass _ _ _)
      (injective_modTwoCupMap_trivialLineClass B 1)
  | k + 2 =>
    exact isStiefelWhitneyClass_zero_of_injective hu huniq (by
      rw [steenrodSq_eq_zero_of_lt _ _ (by omega), LinearMap.zero_apply])
      (injective_modTwoCupMap_trivialLineClass B (k + 2))

/-- **Two lines.**  Over a base of two points, which is not connected, the series `1` is the
total Stiefel–Whitney class of the trivial line bundle. -/
theorem isTotalStiefelWhitneyClass_one_twoLines :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) 1 :=
  isTotalStiefelWhitneyClass_one_trivialLine_of_forall Bool fun v hv =>
    (isModTwoFundamentalClass_twoLines_iff v).1 hv

end TrivialLine

section Examples

variable (B : Type) [TopologicalSpace B] [PathConnectedSpace B]

/-- **The trivial line bundle.**  Over every path-connected base, the series `1` is the total
Stiefel–Whitney class of the trivial line bundle. -/
theorem isTotalStiefelWhitneyClass_one_trivialLine :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 1 :=
  isTotalStiefelWhitneyClass_one_trivialLine_of_forall B fun v hv =>
    (isModTwoFundamentalClass_trivialLine_iff B v).1 hv

/-- **The trivial bundle of rank `0`.**  Over every path-connected base, the series `1` is its
total Stiefel–Whitney class: the fundamental cohomology class is the unit class, `w_0 = 1`, and
the classes of positive degree vanish; in every degree the map `x ↦ π^* x ∪ 1` is injective. -/
theorem isTotalStiefelWhitneyClass_one_trivial_fin_zero :
    IsTotalStiefelWhitneyClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) 1 := by
  have := pathConnectedSpace_totalSpace_trivial_fin_zero B
  have hu := (isModTwoFundamentalClass_iff_of_subsingleton (Fin 0 → ℝ)
    (Trivial B (Fin 0 → ℝ)) _).2 rfl
  have huniq : ∀ v, IsModTwoFundamentalClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) v →
      v = unitClass (ZMod 2) (deletedSpace_eq_empty_of_subsingleton _ _) := fun v hv =>
    (isModTwoFundamentalClass_iff_of_subsingleton (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) v).1 hv
  refine (isTotalStiefelWhitneyClass_iff_apply _).2
    ⟨inferInstance, Module.finrank_fin_fun ℝ, fun i => ?_⟩
  match i with
  | 0 => exact isStiefelWhitneyClass_zero hu huniq
  | k + 1 =>
    exact isStiefelWhitneyClass_zero_of_injective hu huniq (by
      rw [steenrodSq_eq_zero_of_lt _ _ (by omega), LinearMap.zero_apply])
      (injective_modTwoCupMap_unitClass_of_subsingleton _ _ (k + 1))

end Examples

end Bundle
