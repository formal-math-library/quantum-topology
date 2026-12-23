import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies

/-!
# Filling a collared sphere by a ball

By Brown's theorem a collar of a sphere in space, read radially, extends over the origin to an
open embedding of space.

## Main results

* `Canon.Smoothing.exists_ball_filling`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open Canon.Manifold.RadialCollar (direction coe_direction contMDiffOn_direction)

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A collar of a sphere in space on which a continuous function, positive far out and without
other zeros, has the sign of the height extends radially to an open embedding of space that
carries the closed ball to where the function is not positive. -/
theorem exists_ball_filling {c : UnitSphere 2 × ℝ → E3} (hc : IsOpenEmbedding c) {G : E3 → ℝ}
    (hG : Continuous G) (hpos : ∀ u t, 0 < G (c (u, t)) ↔ 0 < t)
    (hzero : {x | G x = 0} = range fun u => c (u, 0)) {ρ : ℝ}
    (hfar : ∀ x, ρ ≤ ‖x‖ → 0 < G x) :
    ∃ ψ : E3 → E3, IsOpenEmbedding ψ ∧
      (∀ x, 1 ≤ ‖x‖ → ψ x = c (direction x, Real.log ‖x‖)) ∧
      ψ '' closedBall 0 1 = {x | G x ≤ 0} := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let cB : UnitSphere 2 × Ioo (-1 : ℝ) 1 → E3 := fun q => c (q.1, q.2)
  have hcB : IsOpenEmbedding cB :=
    hc.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  obtain ⟨B, hB, hfr, hin, hout, hcl, φ, hφ⟩ := exists_ball_of_collar hrank hcB
  have hfr' : frontier B = {x | G x = 0} := hfr.trans hzero.symm
  -- the function has a constant sign on either side of the ball
  have hne : ∀ P : Set E3, IsPreconnected P → Disjoint P (frontier B) → ∀ x ∈ P, ∀ y ∈ P,
      0 < G x → 0 < G y := by
    intro P hP hd x hx y hy hpx
    by_contra hn
    obtain ⟨z, hz, hz0⟩ := hP.intermediate_value hy hx hG.continuousOn ⟨not_lt.1 hn, hpx.le⟩
    exact hd.ne_of_mem hz (hfr' ▸ hz0 : z ∈ frontier B) rfl
  have hout' : ∀ x ∉ B, 0 < G x := by
    obtain ⟨r, hr⟩ := hB.isBounded.subset_closedBall 0
    let x₀ : E3 := EuclideanSpace.single 0 (max ρ r + 1 + |r|)
    have hx₀ : ‖x₀‖ = |(max ρ r + 1 + |r| : ℝ)| := by simp [x₀]
    have h1 : max ρ r + 1 ≤ ‖x₀‖ := hx₀ ▸ le_trans (by linarith [abs_nonneg r]) (le_abs_self _)
    have hx₀B : x₀ ∉ B := fun h => by
      have := mem_closedBall_zero_iff.1 (hr h)
      linarith [le_max_right ρ r]
    intro x hx
    exact hne _ hout (disjoint_compl_left.mono_right hB.isClosed.frontier_subset) x₀ hx₀B x hx
      (hfar _ (by linarith [le_max_left ρ r]))
  have hin' : ∀ x ∈ interior B, G x < 0 := by
    intro x hx
    have hx0 : G x ≠ 0 := fun h => disjoint_interior_frontier.ne_of_mem hx (hfr' ▸ h) rfl
    refine lt_of_le_of_ne (le_of_not_gt fun hpx => ?_) hx0
    obtain ⟨u⟩ : Nonempty (UnitSphere 2) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have hn : G (c (u, -1)) < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt fun h => by linarith [(hpos u (-1)).1 h]) fun h => ?_
      obtain ⟨v, hv⟩ := hzero.subset h
      have := congrArg Prod.snd (hc.injective hv)
      norm_num at this
    have hm : c (u, -1) ∈ interior B := by
      by_contra hm
      have hnB : c (u, -1) ∈ B := by_contra fun h => (hout' _ h).not_gt hn
      exact hn.ne (hfr'.subset ⟨subset_closure hnB, hm⟩)
    exact (hne _ hin disjoint_interior_frontier x hx _ hm hpx).not_gt hn
  have hBG : B = {x | G x ≤ 0} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => by_contra fun h => not_lt.2 hx (hout' x h)⟩
    by_cases hi : x ∈ interior B
    · exact (hin' x hi).le
    · exact (hfr'.subset ⟨subset_closure hx, hi⟩).le
  -- the boundary parametrisation, coned
  have hmid : ∀ u, c (u, 0) ∈ frontier B := fun u => hfr'.symm ▸ hzero.symm.subset ⟨u, rfl⟩
  let a : UnitSphere 2 → UnitSphere 2 := fun u =>
    ⟨φ ⟨c (u, 0), hB.isClosed.frontier_subset (hmid u)⟩,
      mem_sphere_zero_iff_norm.2 ((hφ _).2 (hmid u))⟩
  have hac : Continuous a := Continuous.subtype_mk (continuous_subtype_val.comp (φ.continuous.comp
    ((hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _))) _
  have hai : Injective a := fun u v h => by
    have h1 : φ ⟨c (u, 0), hB.isClosed.frontier_subset (hmid u)⟩ =
        φ ⟨c (v, 0), hB.isClosed.frontier_subset (hmid v)⟩ :=
      Subtype.ext (congrArg (fun z : UnitSphere 2 => (z : E3)) h)
    have h' := congrArg Subtype.val (φ.injective h1)
    exact congrArg Prod.fst (hc.injective h')
  have has : Surjective a := fun v => by
    set z := φ.symm ⟨(v : E3), sphere_subset_closedBall v.2⟩
    have hz : (z : E3) ∈ frontier B := (hφ z).1 (by simp [z, norm_eq_of_mem_sphere v])
    obtain ⟨u, hu⟩ := hzero.subset (hfr'.subset hz)
    refine ⟨u, Subtype.ext ?_⟩
    have hu' : (⟨c (u, 0), hB.isClosed.frontier_subset (hmid u)⟩ : B) = z := Subtype.ext hu
    change (φ _ : E3) = v
    rw [hu']
    simp [z]
  let k : E3 → E3 := fun x => ‖x‖ • (a (direction x) : E3)
  have hkn : ∀ x, ‖k x‖ = ‖x‖ := fun x => by
    simp [k, norm_smul, norm_eq_of_mem_sphere (a (direction x))]
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have hk0 : k 0 = 0 := norm_eq_zero.1 (by rw [hkn, norm_zero])
      show Tendsto k (𝓝 0) (𝓝 (k 0))
      rw [hk0]
      exact squeeze_zero_norm (fun y => (hkn y).le)
        (by simpa using continuous_norm.tendsto (0 : E3))
    · exact continuous_norm.continuousAt.smul (continuous_subtype_val.continuousAt.comp
        (hac.continuousAt.comp (contMDiffOn_direction.continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds hx))))
  have hki : Injective k := fun x y h => by
    have hn : ‖x‖ = ‖y‖ := by rw [← hkn x, h, hkn]
    rcases eq_or_ne x 0 with rfl | hx
    · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    have hy : y ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by rw [hn, h0, norm_zero]))
    have hd : direction x = direction y := hai (Subtype.ext (smul_right_injective E3
      (norm_ne_zero_iff.2 hx) (show ‖x‖ • (a (direction x) : E3) = ‖x‖ • (a (direction y) : E3) by
        rw [show ‖x‖ • (a (direction x) : E3) = ‖y‖ • (a (direction y) : E3) from h, hn])))
    have hd' := congrArg Subtype.val hd
    rw [coe_direction hx, coe_direction hy, hn] at hd'
    exact smul_right_injective E3 (inv_ne_zero (norm_ne_zero_iff.2 hy)) hd'
  have hks : ∀ y, ∃ x, k x = y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, norm_eq_zero.1 (by rw [hkn, norm_zero])⟩
    obtain ⟨u, hu⟩ := has (direction y)
    have hnu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    refine ⟨‖y‖ • (u : E3), ?_⟩
    have hne0 : ‖y‖ • (u : E3) ≠ 0 := smul_ne_zero (norm_ne_zero_iff.2 hy)
      (ne_zero_of_mem_unit_sphere u)
    have hdir : direction (‖y‖ • (u : E3)) = u := Subtype.ext (by
      rw [coe_direction hne0, norm_smul, hnu, mul_one, norm_norm,
        inv_smul_smul₀ (norm_ne_zero_iff.2 hy)])
    simp only [k, hdir, hu, norm_smul, hnu, mul_one, norm_norm, coe_direction hy,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  classical
  let ψ : E3 → E3 := fun x => if h : ‖x‖ ≤ 1 then
      φ.symm ⟨k x, mem_closedBall_zero_iff.2 ((hkn x).trans_le h)⟩
    else c (direction x, Real.log ‖x‖)
  have hout1 : ∀ x, 1 ≤ ‖x‖ → ψ x = c (direction x, Real.log ‖x‖) := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · have hx1 : x ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 h.symm
      simp only [ψ, dif_pos h.ge]
      have : (⟨k x, mem_closedBall_zero_iff.2 ((hkn x).trans_le h.ge)⟩ : closedBall (0 : E3) 1) =
          φ ⟨c (direction x, 0), hB.isClosed.frontier_subset (hmid _)⟩ :=
        Subtype.ext (by simp [k, a, ← h])
      rw [this, φ.symm_apply_apply, ← h, Real.log_one]
    · exact dif_neg h.not_ge
  have hψc : Continuous ψ := by
    rw [← continuousOn_univ, show (univ : Set E3) = {x | ‖x‖ ≤ 1} ∪ {x | 1 ≤ ‖x‖} from
      (eq_univ_of_forall fun x => le_total ‖x‖ 1).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (φ.symm.continuous.comp
        ((hkc.comp continuous_subtype_val).subtype_mk fun x => mem_closedBall_zero_iff.2
          ((hkn x.1).trans_le x.2)))).congr fun x => ?_
      simp only [domRestrict_apply, ψ, dif_pos x.2.out]
      rfl
    · refine ContinuousOn.congr ?_ hout1
      have h0 : {x : E3 | 1 ≤ ‖x‖} ⊆ {0}ᶜ := fun x (hx : 1 ≤ ‖x‖) (h : x = 0) => by
        norm_num [h] at hx
      exact hc.continuous.comp_continuousOn ((contMDiffOn_direction.continuousOn.mono h0).prodMk
        (continuous_norm.continuousOn.log fun x hx => norm_ne_zero_iff.2 (h0 hx)))
  have hle : ∀ x, G (ψ x) ≤ 0 ↔ ‖x‖ ≤ 1 := fun x => by
    by_cases h : ‖x‖ ≤ 1
    · simp only [ψ, dif_pos h, iff_true, h]
      exact hBG.subset (φ.symm _).2
    · rw [hout1 x (not_le.1 h).le]
      simp [h, (hpos _ _).2 (Real.log_pos (not_le.1 h))]
  have hψi : Injective ψ := fun x y hxy => by
    by_cases h : ‖x‖ ≤ 1
    · have h' := (hle y).1 (hxy ▸ (hle x).2 h)
      simp only [ψ, dif_pos h, dif_pos h'] at hxy
      exact hki (congrArg Subtype.val (φ.symm.injective (Subtype.ext hxy)))
    · have h' : ¬ ‖y‖ ≤ 1 := fun h' => h ((hle x).1 (hxy ▸ (hle y).2 h'))
      rw [hout1 x (not_le.1 h).le, hout1 y (not_le.1 h').le] at hxy
      obtain ⟨hd, hl⟩ := Prod.ext_iff.1 (hc.injective hxy)
      have hx0 : x ≠ 0 := fun h0 => h (by simp [h0])
      have hy0 : y ≠ 0 := fun h0 => h' (by simp [h0])
      have hn : ‖x‖ = ‖y‖ := Real.log_injOn_pos (norm_pos_iff.2 hx0) (norm_pos_iff.2 hy0) hl
      have hd' := congrArg Subtype.val hd
      rw [coe_direction hx0, coe_direction hy0, hn] at hd'
      exact smul_right_injective E3 (inv_ne_zero (norm_ne_zero_iff.2 hy0)) hd'
  refine ⟨ψ, .of_continuous_injective_isOpenMap hψc hψi fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hψc.continuousOn hψi.injOn, hout1,
    Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hle x).2 (mem_closedBall_zero_iff.1 hx)
  · obtain ⟨x, hx⟩ := hks (φ ⟨y, hBG.symm.subset hy⟩)
    have hn : ‖x‖ ≤ 1 := by
      rw [← hkn, hx]
      exact mem_closedBall_zero_iff.1 (φ _).2
    refine ⟨x, mem_closedBall_zero_iff.2 hn, ?_⟩
    simp [ψ, dif_pos hn, hx]

end Canon.Smoothing

end
