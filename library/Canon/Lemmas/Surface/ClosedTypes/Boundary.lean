/-
The boundary of a typed surface, and discs removed from it.
-/
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Boundary points of a surface of type `(g, n, 0)`

* `Surface.IsOfType.exists_eq_of_not_isPlanarAt`: `n` disjoint boundary circles are the whole
  boundary of a surface of type `(g, n, 0)`.
* `Surface.IsOfType.exists_isPlanarAt_mem`: the boundary is nowhere dense.
* `Surface.IsOfType.compl_image_ball`: removing an open disc of interior points adds one boundary
  circle.
-/

open Set Function Metric Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g n : ℕ}

/-- The boundary circles of a surface of type `(g, n, 0)`, all `n` of them marked, contain every
point that is not planar. -/
theorem IsOfType.exists_eq_of_not_isPlanarAt (hS : IsOfType S g n 0) {γ : Fin n → Circle → S}
    (hγc : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {x : S}
    (hx : ¬ IsPlanarAt x) : ∃ i z, x = γ i z := by
  obtain ⟨D, P, hD, hDd, -, -, -⟩ := id hS
  obtain ⟨H, ε, hH⟩ :=
    (show IsOfType S g (n + 0) 0 from hS).exists_homeomorph_compl_discs_of_circles
    (k := n) (m := 0) hγc hγi hγb hγd ⟨Homeomorph.refl _⟩ (E := D) hD hDd
  have h1 : (H x : standard g) ∈ ⋃ j, D j '' sphere 0 1 :=
    (not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart g)
      (fun j => (hD j).continuous) (H x)).1 ((not_congr (isPlanarAt_homeomorph_iff H)).2 hx)
  obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 h1
  rw [← range_circlePlane] at hv
  obtain ⟨w, rfl⟩ := hv
  refine ⟨j, w ^ (ε j : ℤ), H.injective (Subtype.ext ?_)⟩
  have h2 := hH j (w ^ (ε j : ℤ))
  rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at h2
  rw [← hvx, h2]
  rfl

/-- A non-empty open set of a surface of type `(g, n, 0)` contains a planar point. -/
theorem IsOfType.exists_isPlanarAt_mem (hS : IsOfType S g n 0) {U : Set S} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, IsPlanarAt x := by
  obtain ⟨x, hx⟩ := hne
  by_cases hxp : IsPlanarAt x
  · exact ⟨x, hx, hxp⟩
  obtain ⟨D, P, hD, hDd, -, hcard, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hcard
  let e' := e.trans (Homeomorph.setCongr
    (show ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      (⋃ j, D j '' ball 0 1)ᶜ by simp))
  have hiff := fun y => not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart g)
    (fun j => (hD j).continuous) (e' y)
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (e'.isOpenMap U hU)
  have hxV : (e' x : standard g) ∈ V := by
    have h : e' x ∈ e' '' U := mem_image_of_mem e' hx
    rwa [← hVU] at h
  obtain ⟨j, v, hv, hvx⟩ :=
    mem_iUnion.1 ((hiff x).1 ((not_congr (isPlanarAt_homeomorph_iff e')).2 hxp))
  -- leave the circle radially
  set W : Set (standard g) := V ∩ ⋂ i, {y | i ≠ j → y ∉ D i '' closedBall 0 1} with hW
  have hWo : IsOpen W := hV.inter (isOpen_iInter_of_finite fun i => by
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, forall_const]
      exact ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed.isOpen_compl)
  have hW0 : D j ((1 : ℝ) • v) ∈ W := by
    rw [one_smul, hvx]
    refine ⟨hxV, mem_iInter.2 fun i hij h => ?_⟩
    exact disjoint_left.1 (hDd hij) h ⟨v, sphere_subset_closedBall hv, hvx⟩
  have hc : Continuous fun t : ℝ => D j (t • v) := (hD j).continuous.comp (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hWo.preimage hc) 1 hW0
  have ht : (1 + δ / 2 : ℝ) ∈ ball (1 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hV1, hoff⟩ := hball ht
  have hnorm : 1 < ‖(1 + δ / 2 : ℝ) • v‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hoff' : ∀ i, D j ((1 + δ / 2 : ℝ) • v) ∉ D i '' closedBall 0 1 := by
    intro i h
    by_cases hij : i = j
    · subst hij
      obtain ⟨w, hw, hwv⟩ := h
      rw [mem_closedBall_zero_iff, (hD i).injective hwv] at hw
      linarith
    · exact mem_iInter.1 hoff i hij h
  have hy : D j ((1 + δ / 2 : ℝ) • v) ∈ (⋃ i, D i '' ball 0 1)ᶜ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hoff' i (image_mono ball_subset_closedBall hi)
  have hmem : (⟨_, hy⟩ : ↥(⋃ i, D i '' ball 0 1)ᶜ) ∈ e' '' U := by
    rw [← hVU]
    exact hV1
  obtain ⟨y, hyU, hye⟩ := hmem
  refine ⟨y, hyU, by_contra fun hp => ?_⟩
  have h := (hiff y).1 ((not_congr (isPlanarAt_homeomorph_iff e')).2 hp)
  rw [hye] at h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact hoff' i (image_mono sphere_subset_closedBall hi)

/-- **An open disc removed.**  The complement of an open disc of planar points in a surface of
type `(g, n, 0)` has type `(g, n + 1, 0)`. -/
theorem IsOfType.compl_image_ball (hS : IsOfType S g n 0) {d : EuclideanSpace ℝ (Fin 2) → S}
    (hd : IsOpenEmbedding d) (hdp : ∀ v, IsPlanarAt (d v)) :
    IsOfType ↥(d '' ball 0 1)ᶜ g (n + 1) 0 := by
  obtain ⟨D, P, hD, hDd, -, hcard, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hcard
  let e' := e.trans (Homeomorph.setCongr
    (show ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      (⋃ j, D j '' ball 0 1)ᶜ by simp))
  set O : Set (standard g) := (⋃ j, D j '' closedBall 0 1)ᶜ with hOdef
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall 0 1).image (hD j).continuous).isClosed).isOpen_compl
  have hOsub : O ⊆ (⋃ j, D j '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall)
  set f : EuclideanSpace ℝ (Fin 2) → standard g := fun v => e' (d v) with hfdef
  have hfO : ∀ v, f v ∈ O := by
    intro v h
    obtain ⟨j, w, hw, hwv⟩ := mem_iUnion.1 h
    rw [mem_closedBall_zero_iff] at hw
    rcases hw.lt_or_eq with hlt | heq
    · exact (e' (d v)).2 (mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2 hlt, hwv⟩)
    · exact (not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart g)
        (fun j => (hD j).continuous) (e' (d v))).2
          (mem_iUnion.2 ⟨j, w, mem_sphere_zero_iff_norm.2 heq, hwv⟩)
          ((isPlanarAt_homeomorph_iff e').2 (hdp v))
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (continuous_subtype_val.comp (e'.continuous.comp hd.continuous))
      (fun v w h => hd.injective (e'.injective (Subtype.ext h))) fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 ((e'.isOpenEmbedding.comp hd).isOpenMap U hU)
    have himg : f '' U = V ∩ O := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        have h : (e' ∘ d) v ∈ (e' ∘ d) '' U := mem_image_of_mem _ hv
        rw [← hVU] at h
        exact ⟨h, hfO v⟩
      · rintro ⟨hyV, hyO⟩
        have h : (⟨y, hOsub hyO⟩ : ↥(⋃ j, D j '' ball 0 1)ᶜ) ∈ (e' ∘ d) '' U := by
          rw [← hVU]
          exact hyV
        obtain ⟨v, hv, hvy⟩ := h
        exact ⟨v, hv, congrArg Subtype.val hvy⟩
    rw [himg]
    exact hV.inter hO
  have hfd : ∀ j, Disjoint (f '' closedBall 0 1) (D j '' closedBall 0 1) := fun j =>
    disjoint_left.2 fun y h1 h2 => by
      obtain ⟨v, -, rfl⟩ := h1
      exact hfO v (mem_iUnion.2 ⟨j, h2⟩)
  let F : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) → standard g := Fin.cons f D
  have hF : ∀ x, x ∈ ((⋃ j, F j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g))) ↔
      x ∈ f '' ball 0 1 ∨ x ∈ ⋃ j, D j '' ball 0 1 := by
    intro x
    simp only [Finset.coe_empty, union_empty, mem_iUnion, Fin.exists_fin_succ, F, Fin.cons_zero,
      Fin.cons_succ]
  refine ⟨F, ∅, Fin.cases hf hD, ?_, fun j => by simp, rfl, ⟨?_⟩⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [F] using hfd j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [F] using (hfd i).symm
      | succ j => simpa [F] using hDd (fun h : i = j => hij (congrArg Fin.succ h))
  · exact
      { toFun := fun x => ⟨(e' x.1 : standard g), fun h => ((hF _).1 h).elim
          (fun ⟨v, hv, hvx⟩ => x.2 ⟨v, hv, e'.injective (Subtype.ext hvx)⟩) (e' x.1).2⟩
        invFun := fun y => ⟨e'.symm ⟨y.1, fun h => y.2 ((hF _).2 (Or.inr h))⟩, by
          rintro ⟨v, hv, hvy⟩
          refine y.2 ((hF _).2 (Or.inl ⟨v, hv, ?_⟩))
          rw [hfdef]
          simp only [hvy, Homeomorph.apply_symm_apply]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp)
        continuous_toFun := (continuous_subtype_val.comp
          (e'.continuous.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := by fun_prop }

end Surface
