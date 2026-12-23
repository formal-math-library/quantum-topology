/-
Generators determined by orientations in ranks `0` and `1`, and the trivial bundles.
-/
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.OrientationLine

/-!
# Generators determined by orientations in ranks `0` and `1`

The pull-backs of the generators `e_0` and `e_1` along the linear isomorphisms of `ℝ^0`
and `ℝ^1`, by the orientations that the isomorphisms carry to each other, and the classes of the
trivial bundles of rank `0` and `1` over a path-connected base with a given restriction to the
fibres.

* `AlgebraicTopology.relativeCohomology.exists_map_orientation_eq_iff`,
  `AlgebraicTopology.relativeCohomology.exists_map_orientation_eq_neg_iff`,
  `AlgebraicTopology.relativeCohomology.exists_map_neg_orientation_eq_iff`: rank `1`.
* `AlgebraicTopology.relativeCohomology.exists_map_orientation_eq_iff_zero`,
  `AlgebraicTopology.relativeCohomology.not_exists_map_orientation_eq_neg_zero`: rank `0`.
* `Bundle.forall_map_fiberInclusion_eq_iff`, `Bundle.forall_map_fiberInclusion_eq_neg_iff`: the
  classes of the trivial line bundle that restrict to `e_1`, or to `-e_1`, on every fibre.
* `Bundle.forall_map_fiberInclusion_eq_iff_zero`: the classes of the trivial bundle of rank `0`
  that restrict to `e_0` on every fibre.
-/

open AlgebraicTopology

namespace AlgebraicTopology.relativeCohomology

/-! ### Rank one -/

/-- The pull-backs of `e_1` along the linear isomorphisms of `ℝ^1` that preserve an orientation:
the class `e_1` only. -/
theorem exists_map_orientation_eq_iff (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1))
    (c : relativeCohomology ℤ (Fin 1 → ℝ) ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    (∃ φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ), Orientation.map (Fin 1) φ.toLinearEquiv o = o ∧
      c = map ℤ ℤ 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator ℤ 1)) ↔ c = euclideanGenerator ℤ 1 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact map_euclideanGenerator_one_of_map_orientation_eq ℤ φ o hφ
  · rintro rfl
    have h : Orientation.map (Fin 1) (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ)).toLinearEquiv o =
        o := congrFun (congrArg DFunLike.coe (Orientation.map_refl (Fin 1))) o
    exact ⟨ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ), h,
      (map_euclideanGenerator_one_of_map_orientation_eq ℤ _ o h).symm⟩

/-- The negation of `ℝ^1` reverses every orientation. -/
theorem map_neg_orientation (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1)) :
    Orientation.map (Fin 1) (ContinuousLinearEquiv.neg ℝ (M := Fin 1 → ℝ)).toLinearEquiv o =
      -o := by
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), det_eq_apply_one]
  change -(1 : ℝ) < 0
  norm_num

/-- The pull-backs of `e_1` along the linear isomorphisms of `ℝ^1` that reverse an orientation:
the class `-e_1` only. -/
theorem exists_map_orientation_eq_neg_iff (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1))
    (c : relativeCohomology ℤ (Fin 1 → ℝ) ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    (∃ φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ), Orientation.map (Fin 1) φ.toLinearEquiv o = -o ∧
      c = map ℤ ℤ 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator ℤ 1)) ↔ c = -euclideanGenerator ℤ 1 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact map_euclideanGenerator_one_of_map_orientation_eq_neg ℤ φ o hφ
  · rintro rfl
    exact ⟨ContinuousLinearEquiv.neg ℝ, map_neg_orientation o,
      (map_euclideanGenerator_one_of_map_orientation_eq_neg ℤ _ o (map_neg_orientation o)).symm⟩

/-- The pull-backs of `e_1` along the linear isomorphisms of `ℝ^1` that carry the opposite of an
orientation to the orientation: the class `-e_1` only. -/
theorem exists_map_neg_orientation_eq_iff (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1))
    (c : relativeCohomology ℤ (Fin 1 → ℝ) ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    (∃ φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ), Orientation.map (Fin 1) φ.toLinearEquiv (-o) = o ∧
      c = map ℤ ℤ 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator ℤ 1)) ↔ c = -euclideanGenerator ℤ 1 := by
  have h := exists_map_orientation_eq_neg_iff (-o) c
  rw [show - -o = o from neg_neg o] at h
  exact h

/-- The generator `e_1` is not zero. -/
theorem euclideanGenerator_one_ne_zero_int : euclideanGenerator ℤ 1 ≠ 0 := by
  rw [euclideanGenerator_one_eq_neg_stepClass]
  exact neg_ne_zero.2 (stepClass_apply_zero_ne_zero ℤ)

/-- A multiple of `e_1` is `e_1` only for the multiplier `1`. -/
theorem smul_euclideanGenerator_one_eq_iff (r s : ℤ) :
    r • euclideanGenerator ℤ 1 = s • euclideanGenerator ℤ 1 ↔ r = s := by
  constructor
  · intro h
    obtain ⟨t, -, ht⟩ := existsUnique_eq_smul_euclideanGenerator_one ℤ
      (r • euclideanGenerator ℤ 1)
    rw [ht r rfl, ht s h]
  · rintro rfl
    rfl

/-! ### Rank zero -/

/-- Every linear isomorphism of `ℝ^0` preserves every orientation. -/
theorem map_orientation_fin_zero (φ : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ))
    (o : Orientation ℝ (Fin 0 → ℝ) (Fin 0)) :
    Orientation.map (Fin 0) φ.toLinearEquiv o = o := by
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp),
    LinearMap.det_eq_one_of_finrank_eq_zero (by simp)]
  exact one_pos

/-- The pull-back of `e_0` along a linear isomorphism of `ℝ^0` is `e_0`. -/
theorem map_euclideanGenerator_zero (φ : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ)) :
    map ℤ ℤ 0 (⟨φ, φ.continuous⟩ : C(Fin 0 → ℝ, Fin 0 → ℝ)) φ.mapsTo_compl_zero
      (euclideanGenerator ℤ 0) = euclideanGenerator ℤ 0 :=
  map_unitClass ℤ _ _ compl_zero_eq_empty_of_fin_zero compl_zero_eq_empty_of_fin_zero

/-- The pull-backs of `e_0` along the linear isomorphisms of `ℝ^0` that preserve an orientation:
the class `e_0` only. -/
theorem exists_map_orientation_eq_iff_zero (o : Orientation ℝ (Fin 0 → ℝ) (Fin 0))
    (c : relativeCohomology ℤ (Fin 0 → ℝ) ℤ ({0}ᶜ : Set (Fin 0 → ℝ)) 0) :
    (∃ φ : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ), Orientation.map (Fin 0) φ.toLinearEquiv o = o ∧
      c = map ℤ ℤ 0 (⟨φ, φ.continuous⟩ : C(Fin 0 → ℝ, Fin 0 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator ℤ 0)) ↔ c = euclideanGenerator ℤ 0 := by
  constructor
  · rintro ⟨φ, -, rfl⟩
    exact map_euclideanGenerator_zero φ
  · rintro rfl
    exact ⟨ContinuousLinearEquiv.refl ℝ (Fin 0 → ℝ), map_orientation_fin_zero _ o,
      (map_euclideanGenerator_zero _).symm⟩

/-- No linear isomorphism of `ℝ^0` reverses an orientation. -/
theorem not_exists_map_orientation_eq_neg_zero (o : Orientation ℝ (Fin 0 → ℝ) (Fin 0)) :
    ¬ ∃ φ : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ), Orientation.map (Fin 0) φ.toLinearEquiv o = -o := by
  rintro ⟨φ, hφ⟩
  rw [map_orientation_fin_zero φ o] at hφ
  exact Module.Ray.ne_neg_self o hφ

end AlgebraicTopology.relativeCohomology

namespace Bundle

open AlgebraicTopology.relativeCohomology

variable (B : Type) [TopologicalSpace B]

/-! ### The trivial line bundle -/

/-- The classes of the trivial line bundle over a path-connected base that restrict to `-e_1` on
every fibre pair: the step class of the fibre coordinate only. -/
theorem forall_map_fiberInclusion_eq_neg_iff [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    (∀ b : B, map ℤ ℤ 1 (fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b) u =
      -euclideanGenerator ℤ 1) ↔ u = trivialLineClass B ℤ := by
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_trivialLineClass B ℤ u
  have hB : Nonempty B := PathConnectedSpace.nonempty
  constructor
  · intro h
    have hb := h (Classical.arbitrary B)
    rw [map_smul, map_fiberInclusion_trivialLineClass,
      stepClass_apply_zero_eq_neg_euclideanGenerator_one, smul_neg, neg_inj,
      ← one_smul ℤ (euclideanGenerator ℤ 1), smul_smul, mul_one,
      smul_euclideanGenerator_one_eq_iff] at hb
    rw [hb, one_smul]
  · intro h b
    rw [h, map_fiberInclusion_trivialLineClass,
      stepClass_apply_zero_eq_neg_euclideanGenerator_one]

/-- The classes of the trivial line bundle over a path-connected base that restrict to `e_1` on
every fibre pair: the opposite of the step class of the fibre coordinate only. -/
theorem forall_map_fiberInclusion_eq_iff [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    (∀ b : B, map ℤ ℤ 1 (fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b) u =
      euclideanGenerator ℤ 1) ↔ u = -trivialLineClass B ℤ := by
  have h := forall_map_fiberInclusion_eq_neg_iff B (-u)
  rw [neg_eq_iff_eq_neg] at h
  rw [← h]
  refine forall_congr' fun b => ?_
  rw [map_neg, neg_inj]

/-- The step class of the fibre coordinate of the trivial line bundle over a nonempty base is not
twice zero: no multiple of it by an integer other than zero vanishes, for a path-connected
base. -/
theorem smul_trivialLineClass_eq_zero_iff [PathConnectedSpace B] (r : ℤ) :
    r • trivialLineClass B ℤ = 0 ↔ r = 0 := by
  constructor
  · intro h
    obtain ⟨t, -, ht⟩ := existsUnique_eq_smul_trivialLineClass B ℤ (r • trivialLineClass B ℤ)
    have h0 : r • trivialLineClass B ℤ = (0 : ℤ) • trivialLineClass B ℤ := by
      rw [h, zero_smul]
    rw [ht r rfl, ht 0 h0]
  · rintro rfl
    exact zero_smul _ _

/-! ### The trivial bundle of rank zero -/

omit [TopologicalSpace B] in
/-- The deleted space of the trivial bundle of rank `0` is empty. -/
theorem deletedSpace_trivial_fin_zero :
    deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp => hp (Subsingleton.elim _ _)

/-- The total space of the trivial bundle of rank `0` over a path-connected base is
path-connected. -/
theorem pathConnectedSpace_totalSpace_trivial_fin_zero [PathConnectedSpace B] :
    PathConnectedSpace (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) :=
  (Trivial.homeomorphProd B (Fin 0 → ℝ)).symm.surjective.pathConnectedSpace
    (Trivial.homeomorphProd B (Fin 0 → ℝ)).symm.continuous

/-- The classes of the trivial bundle of rank `0` over a path-connected base that restrict to
`e_0` on every fibre pair: the unit class only. -/
theorem forall_map_fiberInclusion_eq_iff_zero [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) ℤ
      (deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) 0) :
    (∀ b : B, map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b) u =
      euclideanGenerator ℤ 0) ↔ u = unitClass ℤ (deletedSpace_trivial_fin_zero B) := by
  have := pathConnectedSpace_totalSpace_trivial_fin_zero B
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_unitClass ℤ (deletedSpace_trivial_fin_zero B) u
  have hB : Nonempty B := PathConnectedSpace.nonempty
  have hmap : ∀ b : B, map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
      (mapsTo_fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
      (unitClass ℤ (deletedSpace_trivial_fin_zero B)) = euclideanGenerator ℤ 0 := fun b =>
    map_unitClass ℤ _ _ compl_zero_eq_empty_of_fin_zero (deletedSpace_trivial_fin_zero B)
  constructor
  · intro h
    have hb := h (Classical.arbitrary B)
    rw [map_smul, hmap] at hb
    have h0 : (r - 1) • unitClass ℤ (compl_zero_eq_empty_of_fin_zero) = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.2 hb
    rw [sub_eq_zero.1 ((smul_unitClass_eq_zero_iff ℤ _ _).1 h0), one_smul]
  · intro h b
    rw [h, hmap]

end Bundle
