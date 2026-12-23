/-
Limits of the screens of colliding points.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Clusters

/-!
# Limits of the screens of colliding points

Let configurations of `m` points of three-space run along an ultrafilter, in which some of the
points collide.  The screens of the clusters, normalised to norm one, have limits, and these are a
point of the stratum of the family of clusters.

## Main definitions

* `Manifold.clusters 𝓕 x y`: the family of the clusters.
* `Manifold.screenSize 𝒮 S v`: the norm of the screen of a set.

## Main results

* `Manifold.exists_isStratumPoint_of_tendsto`: the limits of the normalised screens.
-/

open Set Filter Asymptotics Jacobi.PointClusters FurtherNotions.StratumCoordinates
open scoped Topology

noncomputable section

namespace Manifold

variable {α X : Type*} {m : ℕ}

/-! ### Means and sizes of screens -/

/-- The mean over a set is at most the sum of the distances away from a point of the set. -/
theorem norm_blockMean_sub_le {A : Finset (Fin m)} {i : Fin m} (hi : i ∈ A) (v : Fin m → E3) :
    ‖blockMean A v - v i‖ ≤ ∑ l ∈ A, dist (v l) (v i) := by
  have h0 : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  have h1 : blockMean A v - v i = (A.card : ℝ)⁻¹ • ∑ l ∈ A, (v l - v i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (zero_lt_one.trans_le h0).ne', one_smul, blockMean]
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans h0)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h0)).trans ?_
  simpa only [dist_eq_norm] using norm_sum_le A fun l => v l - v i

variable {𝒮 : Finset (Finset (Fin m))} {S : Finset (Fin m)}

/-- The norm of the screen of `v` at `S`. -/
def screenSize (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m)) (v : Fin m → E3) : ℝ :=
  √(∑ j ∈ S, ‖screenProjection 𝒮 S v j‖ ^ 2)

theorem screenSize_nonneg (v : Fin m → E3) : 0 ≤ screenSize 𝒮 S v := Real.sqrt_nonneg _

theorem norm_screenProjection_le (v : Fin m → E3) (l : Fin m) :
    ‖screenProjection 𝒮 S v l‖ ≤ screenSize 𝒮 S v := by
  by_cases hl : l ∈ S
  · exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => ‖screenProjection 𝒮 S v j‖ ^ 2) (fun j _ => sq_nonneg _) hl)
  · rw [screenProjection, if_neg hl, norm_zero]
    exact screenSize_nonneg v

theorem screenSize_le (v : Fin m → E3) :
    screenSize 𝒮 S v ≤ ∑ j ∈ S, ‖screenProjection 𝒮 S v j‖ :=
  Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem screenSize_smul_normalisedScreen {v : Fin m → E3} (h : screenSize 𝒮 S v ≠ 0) :
    screenSize 𝒮 S v • normalisedScreen 𝒮 S v = screenProjection 𝒮 S v :=
  funext fun _ => smul_inv_smul₀ h _

theorem norm_normalisedScreen_le (v : Fin m → E3) : ‖normalisedScreen 𝒮 S v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  rw [normalisedScreen, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_mul_le_one_of_le₀ (norm_screenProjection_le v l) (Real.sqrt_nonneg _)

/-! ### The family of clusters -/

variable {𝓕 : Ultrafilter α} {x : Fin m → X} {y : α → Fin m → E3}

open Classical in
/-- The family of the clusters of the points `y`. -/
def clusters (𝓕 : Ultrafilter α) (x : Fin m → X) (y : α → Fin m → E3) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (IsCluster 𝓕 x y)

theorem mem_clusters : S ∈ clusters 𝓕 x y ↔ IsCluster 𝓕 x y S := by simp [clusters]

section Pair

variable (hS : IsCluster 𝓕 x y S) {i k : Fin m} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
  (h : ∀ T ∈ clusters 𝓕 x y, i ∈ T → k ∈ T → S ⊆ T)

include hS hi hk hik h

/-- The size of the screen of a cluster is at most of the order of the distance of two points that
lie in no smaller cluster. -/
theorem screenSize_isBigO :
    (fun w => screenSize (clusters 𝓕 x y) S (y w)) =O[𝓕] fun w => dist (y w i) (y w k) := by
  have h1 : ∀ a ∈ S, ∀ b ∈ S,
      (fun w => dist (y w a) (y w b)) =O[𝓕] fun w => dist (y w i) (y w k) := fun a ha b hb =>
    hS.isBigO hi hk hik (fun T hT => h T (mem_clusters.2 hT)) ha hb
  have h2 : ∀ A ⊆ S, ∀ l ∈ A,
      (fun w => blockMean A (y w) - y w l) =O[𝓕] fun w => dist (y w i) (y w k) := fun A hA l hl =>
    IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun w => by
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
      exact norm_blockMean_sub_le hl (y w))) (IsBigO.fun_sum fun a ha => h1 a (hA ha) l (hA hl))
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_))
    (IsBigO.fun_sum (s := S) (A := fun l w => ‖screenProjection (clusters 𝓕 x y) S (y w) l‖)
      fun l hl => ?_)
  · rw [one_mul, Real.norm_of_nonneg (screenSize_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact screenSize_le _
  · refine IsBigO.norm_left (((h2 (nestedChild (clusters 𝓕 x y) S l) (nestedChild_subset hl) l
      (Finset.mem_insert_self l _)).sub (h2 S subset_rfl l hl)).congr_left fun w => ?_)
    rw [screenProjection, if_pos hl, sub_sub_sub_cancel_right]

/-- The distance of two points of a cluster that lie in no smaller cluster is of the order of the
difference of their screens. -/
theorem dist_isBigO_screenProjection :
    (fun w => dist (y w i) (y w k)) =O[𝓕] fun w => screenProjection (clusters 𝓕 x y) S (y w) i -
      screenProjection (clusters 𝓕 x y) S (y w) k := by
  have h1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∀ T ∈ clusters 𝓕 x y, a ∈ T → b ∈ T → S ⊆ T) →
      (fun w => blockMean (nestedChild (clusters 𝓕 x y) S a) (y w) - y w a) =o[𝓕]
        fun w => dist (y w a) (y w b) := fun a ha b hb hab hT => by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_))
      (IsLittleO.fun_sum (s := nestedChild (clusters 𝓕 x y) S a)
        (A := fun l w => dist (y w l) (y w a)) fun l hl => ?_)
    · rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
      exact norm_blockMean_sub_le (Finset.mem_insert_self a _) (y w)
    · simp only [nestedChild, nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
        id_eq] at hl
      rcases hl with rfl | ⟨T, ⟨⟨hT', hTS⟩, haT⟩, hlT⟩
      · simp only [dist_self]
        exact isLittleO_zero _ _
      · exact (mem_clusters.1 hT').isLittleO l hlT a haT a haT b
          (fun hbT => hTS.not_subset (hT T hT' haT hbT)) (hS.eq b hb a ha)
  have h2 := (h1 i hi k hk hik h).sub
    ((h1 k hk i hi hik.symm fun T hT a b => h T hT b a).congr_right fun w => dist_comm _ _)
  have h3 : (fun w => blockMean (nestedChild (clusters 𝓕 x y) S i) (y w) - y w i -
      (blockMean (nestedChild (clusters 𝓕 x y) S k) (y w) - y w k)) =o[𝓕]
        fun w => y w i - y w k := isLittleO_norm_right.1 (by simpa only [dist_eq_norm] using h2)
  refine (IsBigO.norm_left h3.right_isBigO_add).congr (fun w => (dist_eq_norm _ _).symm) fun w => ?_
  simp only [screenProjection, hi, hk, if_true]
  abel

theorem dist_isBigO_screenSize :
    (fun w => dist (y w i) (y w k)) =O[𝓕] fun w => screenSize (clusters 𝓕 x y) S (y w) := by
  refine (dist_isBigO_screenProjection hS hi hk hik h).trans
    (IsBigO.of_bound 2 (Eventually.of_forall fun w => ?_))
  rw [Real.norm_of_nonneg (screenSize_nonneg _), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_screenProjection_le _ _)
    (norm_screenProjection_le _ _))

end Pair

variable (hne : ∀ i k, i ≠ k → x i = x k → ∀ᶠ w in 𝓕, y w i ≠ y w k)

include hne

theorem nested_clusters :
    ∀ S ∈ clusters 𝓕 x y, ∀ T ∈ clusters 𝓕 x y, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := fun _ hS _ hT =>
  (mem_clusters.1 hS).nested hne (mem_clusters.1 hT)

/-- Every cluster has two points that lie in no smaller cluster. -/
theorem exists_pair_of_mem_clusters (hS : S ∈ clusters 𝓕 x y) :
    ∃ i ∈ S, ∃ k ∈ S, i ≠ k ∧ ∀ T ∈ clusters 𝓕 x y, i ∈ T → k ∈ T → S ⊆ T := by
  have h2 := (mem_clusters.1 hS).two_le_card
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (two_pos.trans_le h2)
  obtain ⟨i, hi, hik, h⟩ := exists_forall_pair_subset (nested_clusters hne) h2 hk
  exact ⟨i, hi, k, hk, hik, fun T hT hiT hkT => h T hT
    (Finset.insert_subset_iff.2 ⟨hiT, Finset.singleton_subset_iff.2 hkT⟩)⟩

/-- The screens of the clusters do not vanish. -/
theorem eventually_screenSize_pos (hS : S ∈ clusters 𝓕 x y) :
    ∀ᶠ w in 𝓕, 0 < screenSize (clusters 𝓕 x y) S (y w) := by
  obtain ⟨i, hi, k, hk, hik, h⟩ := exists_pair_of_mem_clusters hne hS
  have hS' := mem_clusters.1 hS
  filter_upwards [(dist_isBigO_screenSize hS' hi hk hik h).eq_zero_imp,
    hne i k hik (hS'.eq i hi k hk)] with w h1 h2
  exact (screenSize_nonneg _).lt_of_ne fun e => h2 (dist_eq_zero.1 (h1 e.symm))

/-- **The limits of the normalised screens** of the clusters are a point of their stratum. -/
theorem exists_isStratumPoint_of_tendsto :
    ∃ u : ↥(clusters 𝓕 x y) → Fin m → E3, IsStratumPoint (clusters 𝓕 x y) x u ∧
      ∀ S, Tendsto (fun w => normalisedScreen (clusters 𝓕 x y) S.1 (y w)) 𝓕 (𝓝 (u S)) := by
  classical
  have hn := nested_clusters hne
  have hlim : ∀ S : ↥(clusters 𝓕 x y), ∃ u : Fin m → E3,
      Tendsto (fun w => normalisedScreen (clusters 𝓕 x y) S.1 (y w)) 𝓕 (𝓝 u) := fun S => by
    obtain ⟨u, -, hu⟩ := isCompact_iff_ultrafilter_le_nhds.1
      (isCompact_closedBall (0 : Fin m → E3) 1)
      (𝓕.map fun w => normalisedScreen (clusters 𝓕 x y) S.1 (y w)) (tendsto_principal.2
        (Eventually.of_forall fun w => mem_closedBall_zero_iff.2 (norm_normalisedScreen_le _)))
    exact ⟨u, hu⟩
  choose u hu using hlim
  have hu' : ∀ S i, Tendsto (fun w => normalisedScreen (clusters 𝓕 x y) S.1 (y w) i) 𝓕
      (𝓝 (u S i)) := fun S i => ((continuous_apply i).tendsto _).comp (hu S)
  refine ⟨u, ⟨fun S hS => (mem_clusters.1 hS).two_le_card, hn, fun i j => ⟨fun e => ?_, ?_⟩,
    fun S i hi => ?_, fun S => ?_, fun S => ?_, fun S T hT hTS i hi j hj => ?_,
    fun S i hi j hj e => ?_⟩, hu⟩
  · rcases eq_or_ne i j with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, mem_clusters.2 (isCluster_fibre h e), by simpa using e, by simp⟩
  · rintro (rfl | ⟨S, hS, hi, hj⟩)
    · rfl
    · exact (mem_clusters.1 hS).eq i hi j hj
  · refine tendsto_nhds_unique (hu' S i) (tendsto_const_nhds.congr fun w => ?_)
    rw [normalisedScreen, screenProjection, if_neg hi, smul_zero]
  · refine tendsto_nhds_unique (tendsto_finsetSum S.1 fun i _ => hu' S i)
      (tendsto_const_nhds.congr fun w => ?_)
    simp only [normalisedScreen]
    rw [← Finset.smul_sum, sum_screenProjection hn, smul_zero]
  · refine tendsto_nhds_unique (tendsto_finsetSum S.1 fun i _ => (hu' S i).norm.pow 2)
      (tendsto_const_nhds.congr' ((eventually_screenSize_pos hne S.2).mono fun w hw => ?_))
    have h1 : 0 < ∑ j ∈ S.1, ‖screenProjection (clusters 𝓕 x y) S.1 (y w) j‖ ^ 2 :=
      Real.sqrt_pos.1 hw
    simp only [normalisedScreen, norm_smul, norm_inv, mul_pow, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h1.le,
      inv_mul_cancel₀ h1.ne']
  · refine tendsto_nhds_unique (hu' S i) ((hu' S j).congr fun w => ?_)
    rw [normalisedScreen, normalisedScreen,
      (isScreen_screenProjection hn S.1 (y w)).constant T hT hTS i hi j hj]
  · by_contra! h
    obtain ⟨hij, h⟩ := h
    have hS := mem_clusters.1 S.2
    have hT : ∀ T ∈ clusters 𝓕 x y, i ∈ T → j ∈ T → S.1 ⊆ T := fun T hT hiT hjT => by
      rcases hn S.1 S.2 T hT with h1 | h1 | h1
      · exact h1
      · rcases h1.eq_or_ssubset with h1 | h1
        · exact h1.ge
        · exact absurd hjT (h T hT h1 hiT)
      · exact absurd hiT (Finset.disjoint_left.1 h1 hi)
    have h1 : (fun w => normalisedScreen (clusters 𝓕 x y) S.1 (y w) i -
        normalisedScreen (clusters 𝓕 x y) S.1 (y w) j) =o[𝓕] fun _ => (1 : ℝ) := by
      refine (isLittleO_one_iff ℝ).2 ?_
      simpa [e] using (hu' S i).sub (hu' S j)
    have h2 := (isBigO_refl (fun w => screenSize (clusters 𝓕 x y) S.1 (y w)) 𝓕).smul_isLittleO h1
    have h3 : (fun w => dist (y w i) (y w j)) =o[𝓕] fun w => dist (y w i) (y w j) := by
      refine (dist_isBigO_screenProjection hS hi hj hij hT).trans_isLittleO
        (IsLittleO.trans_isBigO (h2.congr' ?_ (Eventually.of_forall fun w => mul_one _))
          (screenSize_isBigO hS hi hj hij hT))
      filter_upwards [eventually_screenSize_pos hne S.2] with w hw
      rw [← screenSize_smul_normalisedScreen hw.ne', smul_sub]
      rfl
    exact isLittleO_irrefl (((hne i j hij (hS.eq i hi j hj)).mono
      fun w hw => dist_ne_zero.2 hw).frequently) h3

end Manifold

end
