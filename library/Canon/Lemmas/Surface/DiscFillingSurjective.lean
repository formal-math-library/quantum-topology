/-
Filling a disc: the fundamental group of the complement of an open disc maps onto the
fundamental group of the whole space.
-/
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.Surface.ChordsArcsBoundary
import Canon.Lemmas.Surface.DiscFillingGeneration

/-!
# Filling a disc is surjective on fundamental groups

Let `S` be embedded in a Hausdorff space `Y` as the complement of the open unit disc of an open
embedding `D` of the plane.  Every loop of `Y` based on the boundary circle is homotopic to a
loop of `S`: by the generation half of the Seifert-van Kampen theorem, applied to the complement
of the closed disc of radius `1 / 2` and to the image of `D`, which is simply connected, it is
homotopic to a loop off the closed disc of radius `1 / 2`, and the push along the rays of the
disc carries this loop into `S` without moving the base point.  So the map of fundamental groups
induced by the embedding is surjective at every base point
(`Surface.map_surjective_of_compl_disc`).
-/

open Metric Set Topology unitInterval

namespace Surface

/-- **Filling a disc.**  Let `D` be an open embedding of the plane into a Hausdorff space `Y`
and `ι` an embedding of a path-connected space `S` onto the complement of the open unit disc of
`D`.  Then every loop of `Y` at the image of a point `x₁` of `S` on the boundary circle is
homotopic to the image of a loop of `S`. -/
theorem exists_homotopic_map_of_compl_disc {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace S] [PathConnectedSpace S] (D : EuclideanSpace ℝ (Fin 2) → Y)
    (hD : IsOpenEmbedding D) (ι : C(S, Y)) (hι : IsEmbedding ι)
    (hrange : range ι = (D '' ball 0 1)ᶜ) {x₁ : S} (hx₁ : ι x₁ = D (circlePlane 1))
    (γ : Path (ι x₁) (ι x₁)) : ∃ p : Path x₁ x₁, γ.Homotopic (p.map ι.continuous) := by
  have hone : ‖circlePlane 1‖ = 1 := norm_circlePlane 1
  -- the cover by the complement of the small closed disc and the embedded plane
  have hUo : IsOpen (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ :=
    ((isCompact_closedBall 0 (1 / 2)).image hD.continuous).isClosed.isOpen_compl
  have hUV : (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∪ range D = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ D '' closedBall 0 (1 / 2)
    · exact Or.inr (image_subset_range _ _ hy)
    · exact Or.inl hy
  have hmemU : D (circlePlane 1) ∈ (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
    rintro ⟨w, hw, hwv⟩
    rw [hD.injective hwv, mem_closedBall_zero_iff, hone] at hw
    norm_num at hw
  have hann : IsPathConnected (D '' {v | ‖v‖ ∈ Ioi (1 / 2 : ℝ)}) :=
    (isPathConnected_setOf_norm_mem ((convex_Ioi (1 / 2 : ℝ)).isPathConnected nonempty_Ioi)
      fun t ht => lt_trans (by norm_num) ht).image hD.continuous
  have hUc : IsPathConnected (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
    rw [compl_image_closedBall_eq hD, ← hrange]
    refine (isPathConnected_range ι.continuous).union hann ⟨D (circlePlane 1), ?_, ?_⟩
    · exact hx₁ ▸ mem_range_self x₁
    · refine ⟨circlePlane 1, ?_, rfl⟩
      show ‖circlePlane 1‖ ∈ Ioi (1 / 2 : ℝ)
      rw [hone]
      exact mem_Ioi.2 (by norm_num)
  have hV1 : IsSimplyConnected (range D) :=
    hD.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hUVc : IsPathConnected
      ((D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∩ range D) := by
    have h : (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∩ range D =
        D '' {v | ‖v‖ ∈ Ioi (1 / 2 : ℝ)} := by
      ext y
      constructor
      · rintro ⟨hy, v, rfl⟩
        refine ⟨v, ?_, rfl⟩
        by_contra hv'
        exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hv'), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, mem_range_self v⟩
        rintro ⟨w, hw, hwv⟩
        rw [hD.injective hwv] at hw
        exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 hv)
    rw [h]
    exact hann
  obtain ⟨q, hqU, hγq⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union hUo hD.isOpen_range
    hUV hUc hV1 hUVc (w := ι x₁) ⟨hx₁ ▸ hmemU, hx₁ ▸ mem_range_self _⟩ γ
  -- the push along the rays of the disc
  have hD' : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v) :=
    hD.comp (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenEmbedding
  have hinj := hD'.injective
  have hhalf : ∀ v : EuclideanSpace ℝ (Fin 2), ‖(1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring
  have h1 : (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' closedBall 0 1 ⊆
      D '' closedBall 0 (1 / 2) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [hhalf]
    linarith
  have h2 : D '' ball 0 1 ⊆
      (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' ball 0 2 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(2 : ℝ) • v, ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith
    · show D ((1 / 2 : ℝ) • (2 : ℝ) • v) = D v
      rw [smul_smul]
      norm_num
  have h3 : (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' ball 0 2 ⊆
      D '' ball 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [hhalf]
    linarith
  have hq' : ∀ t, q t ∉
      (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' closedBall 0 1 :=
    fun t h => hqU t (h1 h)
  have hbase : ι x₁ ∉ (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' ball 0 2 := by
    intro h
    have : ι x₁ ∈ (D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := hrange ▸ mem_range_self x₁
    exact this (h3 h)
  have hcont : Continuous fun st : I × I =>
      discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) (st.1 : ℝ) (q st.2) :=
    (continuousOn_discPush hD').comp_continuous (f := fun st : I × I => ((st.1 : ℝ), q st.2))
      (by fun_prop) fun st => hq' st.2
  -- the pushed loop lies in the image of `S`
  let q₁ : Path (ι x₁) (ι x₁) :=
    { toFun := fun t =>
        discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) 1 (q t)
      continuous_toFun := hcont.comp (by fun_prop : Continuous fun t : I => ((1 : I), t))
      source' := by
        rw [q.source]
        exact discPush_of_notMem_image_ball hinj hbase 1
      target' := by
        rw [q.target]
        exact discPush_of_notMem_image_ball hinj hbase 1 }
  have hq₁ : ∀ t, q₁ t ∈ range ι := by
    intro t
    rw [hrange]
    exact fun h => discPush_one_notMem_image_ball hinj (hq' t) (h2 h)
  obtain ⟨p, hp⟩ := exists_path_of_isEmbedding hι q₁ hq₁
  have hpq : p.map ι.continuous = q₁ := by
    ext t
    exact hp t
  have hqq₁ : q.Homotopic q₁ :=
    ⟨{ toFun := fun st =>
        discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) (st.1 : ℝ) (q st.2)
       continuous_toFun := hcont
       map_zero_left := fun t => discPush_zero hinj (q t)
       map_one_left := fun t => rfl
       prop' := by
        rintro s t (rfl | rfl)
        · show discPush _ (s : ℝ) (q 0) = q 0
          rw [q.source]
          exact discPush_of_notMem_image_ball hinj hbase s
        · show discPush _ (s : ℝ) (q 1) = q 1
          rw [q.target]
          exact discPush_of_notMem_image_ball hinj hbase s }⟩
  exact ⟨p, hpq ▸ hγq.trans hqq₁⟩

/-- **Filling a disc is surjective on fundamental groups.**  Let `D` be an open embedding of the
plane into a Hausdorff space `Y` and `ι` an embedding of a path-connected space `S` onto the
complement of the open unit disc of `D`.  Then `ι` induces a surjection of fundamental groups at
every base point. -/
theorem map_surjective_of_compl_disc {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace S] [PathConnectedSpace S] (D : EuclideanSpace ℝ (Fin 2) → Y)
    (hD : IsOpenEmbedding D) (ι : C(S, Y)) (hι : IsEmbedding ι)
    (hrange : range ι = (D '' ball 0 1)ᶜ) (x₀ : S) :
    Function.Surjective (FundamentalGroup.map ι x₀) := by
  -- a base point on the boundary circle
  obtain ⟨x₁, hx₁⟩ : D (circlePlane 1) ∈ range ι := by
    rw [hrange]
    rintro ⟨w, hw, hwv⟩
    rw [hD.injective hwv, mem_ball_zero_iff, norm_circlePlane] at hw
    exact lt_irrefl _ hw
  have h1 : Function.Surjective (FundamentalGroup.map ι x₁) := by
    intro b
    induction b using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨p, hp⟩ := exists_homotopic_map_of_compl_disc D hD ι hι hrange hx₁ γ
      exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), (Quotient.sound hp).symm⟩
  -- the change of base point
  intro b
  let c : Path x₀ x₁ := PathConnectedSpace.somePath x₀ x₁
  obtain ⟨a, ha⟩ := h1 (FundamentalGroup.fundamentalGroupMulEquivOfPath (c.map ι.continuous) b)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm a, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ha]
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply (c.map ι.continuous) b

end Surface
