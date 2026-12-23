/-
Discs off a compact set of planar points of a compact surface with boundary.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.StandardModel

/-!
# Discs off a compact set of planar points

Let `X` be a Hausdorff space of type `(g, n + 1, 0)`, a compact surface with at least one
boundary circle, and `K` a compact set of planar points of `X`.  Then `K` stays away from the
boundary circles, so a collar of one boundary circle misses `K`, and any number of disjoint
discs can be placed in that collar (`Surface.IsOfType.exists_discs_disjoint_of_isCompact`).

The discs are round discs with centres on a ray, inside an annulus `1 < ‖v‖ < 1 + δ` of the
chart of one removed disc (`Surface.exists_isOpenEmbedding_annulus`).
-/

open Metric Set Topology

namespace Surface

/-- In a nontrivial real normed space, for every `δ > 0` and every `m` there are `m` open
embeddings of the space into itself with pairwise disjoint ranges inside the open annulus
`1 < ‖v‖ < 1 + δ`. -/
theorem exists_isOpenEmbedding_annulus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ φ : Fin m → V → V, (∀ j, IsOpenEmbedding (φ j)) ∧
      (∀ j v, 1 < ‖φ j v‖ ∧ ‖φ j v‖ < 1 + δ) ∧ ∀ i j, i ≠ j → ∀ v w, φ i v ≠ φ j w := by
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set ρ : ℝ := δ / (8 * ((m : ℝ) + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρδ : 8 * ρ * ((m : ℝ) + 1) = δ := by
    rw [hρdef]
    field_simp
  set t : Fin m → ℝ := fun j => (2 * (j : ℝ) + 1) / (2 * ((m : ℝ) + 1)) with ht
  have htm : ∀ j : Fin m, t j * (2 * ((m : ℝ) + 1)) = 2 * (j : ℝ) + 1 := by
    intro j
    rw [ht]
    field_simp
  set c : Fin m → V := fun j => (1 + δ * t j) • u with hc
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hjm : ∀ j : Fin m, (j : ℝ) + 1 ≤ m := fun j => by exact_mod_cast j.2
  -- the radii: `2 ρ < δ t j` and `δ t j + 2 ρ < δ`
  have hlow : ∀ j : Fin m, 2 * ρ < δ * t j := by
    intro j
    have h1 : δ * t j = 4 * ρ * (2 * (j : ℝ) + 1) := by
      rw [← htm j, ← hρδ]
      ring
    rw [h1]
    nlinarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  have hhigh : ∀ j : Fin m, δ * t j + 2 * ρ < δ := by
    intro j
    have h1 : δ * t j = 4 * ρ * (2 * (j : ℝ) + 1) := by
      rw [← htm j, ← hρδ]
      ring
    rw [h1]
    nlinarith [hjm j]
  have hnormc : ∀ j : Fin m, ‖c j‖ = 1 + δ * t j := by
    intro j
    have hpos : 0 < 1 + δ * t j := by linarith [hlow j]
    rw [hc]
    simp only
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hsmall : ∀ v : V, ‖ρ • radialShrinkTo 2 v‖ < 2 * ρ := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_radialShrinkTo_lt h2 v]
  refine ⟨fun j v => c j + ρ • radialShrinkTo 2 v, fun j => ?_, fun j v => ⟨?_, ?_⟩,
    fun i j hij v w heq => ?_⟩
  · have h1 : IsOpenEmbedding (fun w : V => c j + ρ • w) :=
      ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (c j))).isOpenEmbedding
    exact h1.comp (isOpenEmbedding_radialShrinkTo h2)
  · have h1 : ‖c j‖ ≤ ‖c j + ρ • radialShrinkTo 2 v‖ + ‖ρ • radialShrinkTo 2 v‖ := by
      have := norm_sub_le (c j + ρ • radialShrinkTo 2 v) (ρ • radialShrinkTo 2 v)
      rwa [add_sub_cancel_right] at this
    show 1 < ‖c j + ρ • radialShrinkTo 2 v‖
    linarith [hsmall v, hnormc j, hlow j]
  · show ‖c j + ρ • radialShrinkTo 2 v‖ < 1 + δ
    linarith [norm_add_le (c j) (ρ • radialShrinkTo 2 v), hsmall v, hnormc j, hhigh j]
  · -- the centres are too far apart
    have heq' : c i + ρ • radialShrinkTo 2 v = c j + ρ • radialShrinkTo 2 w := heq
    have h1 : c i - c j = ρ • radialShrinkTo 2 w - ρ • radialShrinkTo 2 v := by
      rw [sub_eq_sub_iff_add_eq_add, heq']
      abel
    have h2' : ‖c i - c j‖ < 4 * ρ := by
      rw [h1]
      linarith [norm_sub_le (ρ • radialShrinkTo 2 w) (ρ • radialShrinkTo 2 v), hsmall v,
        hsmall w]
    have h3 : c i - c j = (δ * (t i - t j)) • u := by
      rw [hc]
      simp only
      rw [← sub_smul]
      congr 1
      ring
    have h4 : t i - t j = ((i : ℝ) - (j : ℝ)) / ((m : ℝ) + 1) := by
      rw [ht]
      simp only
      field_simp
      ring
    have h5 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm]
        exact (le_abs_self _).trans' (by linarith)
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        exact (le_abs_self _).trans' (by linarith)
    have h6 : 8 * ρ ≤ ‖c i - c j‖ := by
      rw [h3, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, h4, abs_div,
        abs_of_pos hm, ← hρδ]
      have h7 : 8 * ρ * ((m : ℝ) + 1) * (|(i : ℝ) - (j : ℝ)| / ((m : ℝ) + 1)) =
          8 * ρ * |(i : ℝ) - (j : ℝ)| := by
        field_simp
      rw [h7]
      nlinarith
    linarith

/-- In a Hausdorff space of type `(g, n + 1, 0)`, a compact surface with at least one
boundary circle, every compact set of planar points misses `m` open embeddings of the plane with
pairwise disjoint closed unit discs. -/
theorem IsOfType.exists_discs_disjoint_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {g n : ℕ} (h : IsOfType X g (n + 1) 0) {K : Set X} (hK : IsCompact K)
    (hKpl : ∀ x ∈ K, IsPlanarAt x) (m : ℕ) :
    ∃ E : Fin m → EuclideanSpace ℝ (Fin 2) → X, (∀ j, Topology.IsOpenEmbedding (E j)) ∧
      Pairwise (fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      ∀ j, Disjoint (E j '' closedBall 0 1) K := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  -- the compact set, read in the standard surface, misses the closed discs
  set K' : Set (standard g) := (fun x => (e x : standard g)) '' K with hK'
  have hK'c : IsCompact K' := hK.image (continuous_subtype_val.comp e.continuous)
  have hM : ∀ y : standard g, IsPlanarAt y := fun y => StandardModel.exists_chart g y
  have hK'D : ∀ y ∈ K', ∀ j, y ∉ D j '' closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩ j ⟨u, hu, hux⟩
    have hpl : IsPlanarAt (e x) := (isPlanarAt_homeomorph_iff e).2 (hKpl x hx)
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hlt | heq
    · exact (e x).2 (Or.inl (mem_iUnion.2 ⟨j, u, mem_ball_zero_iff.2 hlt, hux⟩))
    · exact (not_isPlanarAt_compl_discs_iff D (P : Set (standard g)) hM
        (fun j => (hD j).continuous) P.finite_toSet (e x)).2
        (mem_iUnion.2 ⟨j, u, mem_sphere_zero_iff_norm.2 heq, hux⟩) hpl
  -- an open set around the closed disc `D 0` off the compact set, the other discs and `P`
  set O : Set (standard g) :=
    (K' ∪ (⋃ j : {j : Fin (n + 1) // j ≠ 0}, D j '' closedBall 0 1) ∪ (P : Set (standard g)))ᶜ
    with hOdef
  have hcl : IsClosed (⋃ j : {j : Fin (n + 1) // j ≠ 0}, D j '' closedBall 0 1) :=
    isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image (hD j).continuous).isClosed
  have hO : IsOpen O := ((hK'c.isClosed.union hcl).union P.finite_toSet.isClosed).isOpen_compl
  have hDO : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ D 0 ⁻¹' O := by
    intro u hu hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact hK'D _ hmem 0 ⟨u, hu, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      exact (hdisj j.2).le_bot ⟨hj, mem_image_of_mem _ hu⟩
    · exact (hDP 0).le_bot ⟨mem_image_of_mem _ hu, hmem⟩
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_thickening_subset_open (hO.preimage (hD 0).continuous) hDO
  have hball : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + δ) ⊆ D 0 ⁻¹' O := by
    rw [thickening_closedBall hδ zero_le_one (0 : EuclideanSpace ℝ (Fin 2)), add_comm] at hδO
    exact hδO
  -- the discs in the annulus `1 < ‖v‖ < 1 + δ` of the chart `D 0`
  obtain ⟨φ, hφ, hφn, hφd⟩ := exists_isOpenEmbedding_annulus
    (V := EuclideanSpace ℝ (Fin 2)) hδ m
  have hφO : ∀ j v, D 0 (φ j v) ∈ O := fun j v => hball (mem_ball_zero_iff.2 (hφn j v).2)
  have hY : ∀ j v, D 0 (φ j v) ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
    intro j v hmem
    rcases hmem with hmem | hmem
    · obtain ⟨i, w, hw, hwv⟩ := mem_iUnion.1 hmem
      by_cases hi : i = 0
      · subst hi
        have hwφ : w = φ j v := (hD 0).injective hwv
        rw [hwφ, mem_ball_zero_iff] at hw
        exact absurd (hφn j v).1 (not_lt.2 hw.le)
      · exact hφO j v (Or.inl (Or.inr (mem_iUnion.2
          ⟨⟨i, hi⟩, w, ball_subset_closedBall hw, hwv⟩)))
    · exact hφO j v (Or.inr hmem)
  refine ⟨fun j v => e.symm ⟨D 0 (φ j v), hY j v⟩, fun j => ?_,
    fun i j hij => Set.disjoint_left.2 ?_, fun j => Set.disjoint_left.2 ?_⟩
  · have hcomp : IsOpenEmbedding (fun v => D 0 (φ j v)) := (hD 0).comp (hφ j)
    have h1 : IsOpenEmbedding (fun v =>
        (⟨D 0 (φ j v), hY j v⟩ : ↥((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ)) := by
      refine ⟨hcomp.isEmbedding.codRestrict _ (hY j), ?_⟩
      have hrange : range (fun v =>
          (⟨D 0 (φ j v), hY j v⟩ : ↥((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ)) =
          Subtype.val ⁻¹' range (fun v => D 0 (φ j v)) := by
        ext q
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨w, rfl⟩
        · rintro ⟨w, hw⟩
          exact ⟨w, Subtype.ext hw⟩
      rw [hrange]
      exact hcomp.isOpen_range.preimage continuous_subtype_val
    exact e.symm.isOpenEmbedding.comp h1
  · rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    have h1 : D 0 (φ j w) = D 0 (φ i v) := congrArg Subtype.val (e.symm.injective hw)
    exact hφd i j hij v w ((hD 0).injective h1).symm
  · rintro _ ⟨v, -, rfl⟩ hvK
    refine hφO j v (Or.inl (Or.inl ⟨_, hvK, ?_⟩))
    simp

end Surface
