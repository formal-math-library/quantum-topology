/-
The rim of a disc model in place of the circle at its origin.
-/
import Canon.Lemmas.Sutured.Slides.DiscModelKilled
import Canon.Lemmas.Manifold.MovePoints

/-!
# Exchanges in a disc model

The rim in place of the circle at the origin gives a complete system again: the punctured disc
leads over that circle to the part outside, and a component outside differs from one of the old
system by a piece with compact closure. The nested circles of the model lead by handleslides, or
without further punctures the radial isotopy does, from the old system to the new one.

## Main results

* `Sutured.Slides.DiscModel.isCompleteSystem_update`: the new system is complete.
* `Sutured.Slides.DiscModel.systemsJoined_update`: it is joined to the old one.
-/

open Set Function Filter Topology Metric FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.DiscModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {n : ℕ}
  {γ : Fin n → Circle → X} {i : Fin n} (M : DiscModel γ i)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- The chart is open on open sets of the plane. -/
theorem isOpen_image {V : Set ℂ} (hV : IsOpen V) : IsOpen (M.f '' (V \ M.P)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hat := M.contMDiffOn.contMDiffAt (M.isClosed_P.isOpen_compl.mem_nhds hz.2)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.f z
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv (hat.of_le (by simp))
    ⟨M.injective_mfderiv z hz.2,
      LinearMap.surjective_of_injective (f := L.toLinearMap) (M.injective_mfderiv z hz.2)⟩]
  exact image_mem_map ((hV.sdiff M.isClosed_P).mem_nhds hz)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- Two round regions of the model without punctures are connected. -/
theorem isPreconnected_image_disc :
    IsPreconnected (M.f '' (ball 0 (nestedRadius M.m) \ M.P)) := by
  have he : ball (0 : ℂ) (nestedRadius M.m) \ M.P =
      ball (0 : ℂ) (nestedRadius M.m) \ axisPoint '' Iic M.m := by
    ext z
    refine and_congr_right fun hz => not_congr ⟨fun hP => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := M.eq_axisPoint z hP (mem_ball_zero_iff.1 hz).le
      exact mem_image_of_mem _ hk
    · rintro ⟨k, hk, rfl⟩
      exact M.axisPoint_mem k hk
  rw [he]
  exact (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
      Complex.finrank_real_complex.symm)) isOpen_ball (convex_ball _ _).isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) ((finite_Iic M.m).image axisPoint)).image _
    (M.contMDiffOn.continuousOn.mono (he ▸ fun z hz => hz.2))

variable [T2Space X]

/-- **The rim in place of the circle at the origin gives a complete system.** -/
theorem isCompleteSystem_update (hγ : IsCompleteSystem γ) :
    IsCompleteSystem (update γ i M.circle) := by
  set R := nestedRadius M.m with hRdef
  have hR : 0 < R := nestedRadius_pos M.m
  refine ⟨fun l => ?_, fun l l' hne => ?_, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [update_self]; exact M.isSmoothEmbedding_circle
    · rw [update_of_ne h]; exact hγ.isSmoothEmbedding l
  · show Disjoint (range (update γ i M.circle l)) (range (update γ i M.circle l'))
    rcases eq_or_ne l i with rfl | h
    · rw [update_self, update_of_ne hne.symm]
      exact M.disjoint_range_circle l'
    · rw [update_of_ne h]
      rcases eq_or_ne l' i with rfl | h'
      · rw [update_self]
        exact (M.disjoint_range_circle l).symm
      · rw [update_of_ne h']
        exact hγ.disjoint hne
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set U := (⋃ l, range (γ l))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hγ.isSmoothEmbedding l).contMDiff.continuous).isClosed).isOpen_compl
  set V := (⋃ l, range (update γ i M.circle l))ᶜ with hV
  have hVo : IsOpen V := (isClosed_iUnion_of_finite fun l => IsCompact.isClosed (by
    rcases eq_or_ne l i with rfl | h
    · rw [update_self]; exact isCompact_range M.isSmoothEmbedding_circle.contMDiff.continuous
    · rw [update_of_ne h]
      exact isCompact_range (hγ.isSmoothEmbedding l).contMDiff.continuous)).isOpen_compl
  set D := M.f '' (closedBall 0 R \ M.P)
  set O := U \ D
  obtain ⟨K, hKc, hDK, hKD⟩ := M.exists_compact
  have hclosD : closure D ⊆ D ∪ Uᶜ := fun x hx => by
    rw [hU, compl_compl]
    exact hKD (closure_minimal hDK hKc.isClosed hx)
  have hOo : IsOpen O := by
    have he : O = U \ closure D := by
      refine Subset.antisymm (fun x hx => ⟨hx.1, fun h => ?_⟩)
        (sdiff_subset_sdiff_right subset_closure)
      exact (hclosD h).elim hx.2 fun h' => h' hx.1
    rw [he]
    exact hUo.sdiff isClosed_closure
  have hOV : O ⊆ V := fun x hx => by
    simp only [hV, mem_compl_iff, mem_iUnion, not_exists]
    intro l hl
    rcases eq_or_ne l i with rfl | h
    · rw [update_self, range_circle] at hl
      exact hx.2 (image_mono (subset_inter sphere_subset_closedBall M.sphere_subset) hl)
    · rw [update_of_ne h] at hl
      exact hx.1 (mem_iUnion.2 ⟨l, hl⟩)
  -- the ring outside the rim
  obtain ⟨η, hη, hmar⟩ := M.exists_margin
  set N := M.f '' (ball 0 (R + η) \ M.P) with hN
  set Ring := M.f '' ((fun q : ℝ × ℝ => (q.1 : ℂ) * Circle.exp q.2) '' (Ioo R (R + η) ×ˢ univ))
  have hring : ∀ z : ℂ, R < ‖z‖ → ‖z‖ < R + η → M.f z ∈ Ring := fun z h h' =>
    ⟨z, ⟨(‖z‖, Complex.arg z), ⟨⟨h, h'⟩, trivial⟩, by
      simp only [Circle.coe_exp]; exact Complex.norm_mul_exp_arg_mul_I z⟩, rfl⟩
  have hringP : ∀ z ∈ (fun q : ℝ × ℝ => (q.1 : ℂ) * Circle.exp q.2) '' (Ioo R (R + η) ×ˢ univ),
      z ∉ M.P ∧ R < ‖z‖ := by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    have hn : ‖(q.1 : ℂ) * Circle.exp q.2‖ = q.1 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hR.trans hq.1).le]
    refine ⟨fun hP => ?_, hn.symm ▸ hq.1⟩
    obtain ⟨k, hk, he⟩ := hmar _ hP (hn.trans_lt hq.2)
    have := norm_axisPoint_le hk
    rw [← he, hn, ← hRdef] at this
    linarith [hq.1]
  have hringO : Ring ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hP, hn⟩ := hringP z hz
    refine ⟨M.image_subset (mem_image_of_mem _ hP), ?_⟩
    rintro ⟨w, hw, he⟩
    rw [M.injOn hw.2 hP he] at hw
    exact hn.not_ge (mem_closedBall_zero_iff.1 hw.1)
  have hringc : IsPreconnected Ring :=
    ((isPreconnected_Ioo.prod isPreconnected_univ).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))).continuousOn
      ).image _ (M.contMDiffOn.continuousOn.mono fun z hz => (hringP z hz).1)
  -- components outside
  have hout : ∀ q ∈ O, ¬IsCompact (closure (connectedComponentIn V q)) := by
    intro q hq hcomp
    set W := connectedComponentIn O q
    have hWV : W ⊆ connectedComponentIn V q := connectedComponentIn_mono q hOV
    have hWclosed : ∀ x ∈ closure W, x ∈ U → x ∉ D → x ∈ W := fun x hx hxU hxD =>
      ((isPreconnected_connectedComponentIn (x := q) (F := O)).subset_closure (subset_insert x W)
        (insert_subset hx subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hq))
          (insert_subset (show x ∈ O from ⟨hxU, hxD⟩) (connectedComponentIn_subset O q))
          (mem_insert x W)
    have hconn : IsPreconnected (connectedComponentIn U q) := isPreconnected_connectedComponentIn
    have hqW : q ∈ W := mem_connectedComponentIn hq
    have hsub : connectedComponentIn U q ⊆ W ∪ D := by
      by_cases hmeet : ∃ y ∈ U, y ∈ closure W ∧ y ∈ D
      · obtain ⟨y, -, hy, z₀, hz₀, rfl⟩ := hmeet
        have hNz : ∀ a ∈ closedBall (0 : ℂ) R \ M.P, N ∈ 𝓝 (M.f a) := fun a ha =>
          (M.isOpen_image isOpen_ball).mem_nhds ⟨a, ⟨mem_ball_zero_iff.2
            (by linarith [mem_closedBall_zero_iff.1 ha.1]), ha.2⟩, rfl⟩
        obtain ⟨_, ⟨w, hw, rfl⟩, hwW⟩ := mem_closure_iff_nhds.1 hy N (hNz z₀ hz₀)
        have hwn : R < ‖w‖ := not_le.1 fun h => (connectedComponentIn_subset O q hwW).2
          ⟨w, ⟨mem_closedBall_zero_iff.2 h, hw.2⟩, rfl⟩
        have hRW : Ring ⊆ W := by
          rw [show W = connectedComponentIn O q from rfl, connectedComponentIn_eq hwW]
          exact hringc.subset_connectedComponentIn
            (hring w hwn (mem_ball_zero_iff.1 hw.1)) hringO
        have hnhd : ∀ x ∈ W ∪ D, W ∪ D ∈ 𝓝 x := by
          rintro x (h | ⟨z, hz, rfl⟩)
          · exact mem_of_superset (hOo.connectedComponentIn.mem_nhds h) subset_union_left
          refine mem_of_superset (hNz z hz) ?_
          rintro _ ⟨a, ha, rfl⟩
          rcases le_or_gt ‖a‖ R with h | h
          · exact Or.inr ⟨a, ⟨mem_closedBall_zero_iff.2 h, ha.2⟩, rfl⟩
          · exact Or.inl (hRW (hring a h (mem_ball_zero_iff.1 ha.1)))
        refine hconn.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 hnhd)
          ⟨q, mem_connectedComponentIn hq.1, Or.inl hqW⟩ ?_
        rintro x ⟨hx, hxC⟩
        have hxU := connectedComponentIn_subset U q hxC
        by_cases hxD : x ∈ D
        · exact Or.inr hxD
        rw [closure_union] at hx
        rcases hx with h | h
        · exact Or.inl (hWclosed x h hxU hxD)
        · exact Or.inr ((hclosD h).resolve_right fun h' => h' hxU)
      · refine (hconn.subset_of_closure_inter_subset hOo.connectedComponentIn
          ⟨q, mem_connectedComponentIn hq.1, hqW⟩ ?_).trans subset_union_left
        rintro x ⟨hx, hxC⟩
        have hxU := connectedComponentIn_subset U q hxC
        exact hWclosed x hx hxU fun h => hmeet ⟨x, hxU, hx, h⟩
    have hold : q ∉ ⋃ l, range (γ l) := hq.1
    refine hγ.reaches q hold ((hcomp.union hKc).of_isClosed_subset isClosed_closure ?_)
    refine closure_minimal (hsub.trans (union_subset ?_ (hDK.trans subset_union_right)))
      (isClosed_closure.union hKc.isClosed)
    exact (hWV.trans subset_closure).trans subset_union_left
  -- the circle at the origin and the disc lead outside
  intro p hp
  have hpV : p ∈ V := hp
  suffices h : ∃ q ∈ O, q ∈ connectedComponentIn V p by
    obtain ⟨q, hqO, hqp⟩ := h
    rw [connectedComponentIn_eq hqp]
    exact hout q hqO
  set I₀ := M.f '' (ball 0 R \ M.P)
  have hI₀V : I₀ ∪ range (γ i) ⊆ V := by
    rintro x (⟨z, hz, rfl⟩ | hx) <;> simp only [hV, mem_compl_iff, mem_iUnion, not_exists] <;>
      intro l hl <;> rcases eq_or_ne l i with rfl | h
    · rw [update_self, range_circle] at hl
      obtain ⟨w, hw, he⟩ := hl
      rw [M.injOn (M.sphere_subset hw) hz.2 he] at hw
      exact (mem_ball_zero_iff.1 hz.1).ne (mem_sphere_zero_iff_norm.1 hw)
    · rw [update_of_ne h] at hl
      exact disjoint_left.1 (M.disjoint_image l) hl ⟨z, hz.2, rfl⟩
    · rw [update_self] at hl
      exact disjoint_left.1 (M.disjoint_range_circle l) hl hx
    · rw [update_of_ne h] at hl
      exact disjoint_left.1 (hγ.disjoint h) hl hx
  have hcirc : ∀ x ∈ range (γ i), x ∈ connectedComponentIn V p →
      ∃ q ∈ O, q ∈ connectedComponentIn V p := by
    intro x hx hxp
    obtain ⟨q, hqn, hqD, hqU⟩ := mem_closure_iff.1 (M.subset_closure_outside hx) _
      hVo.connectedComponentIn hxp
    exact ⟨q, ⟨hqU, hqD⟩, hqn⟩
  by_cases hpγ : p ∈ range (γ i)
  · exact hcirc p hpγ (mem_connectedComponentIn hpV)
  have hpU : p ∈ U := by
    simp only [hU, mem_compl_iff, mem_iUnion, not_exists]
    intro l hl
    rcases eq_or_ne l i with rfl | h
    · exact hpγ hl
    · exact hp (mem_iUnion.2 ⟨l, by rw [update_of_ne h]; exact hl⟩)
  by_cases hpD : p ∈ D
  swap
  · exact ⟨p, ⟨hpU, hpD⟩, mem_connectedComponentIn hpV⟩
  obtain ⟨z, hz, rfl⟩ := hpD
  have hzR : ‖z‖ < R := (mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h => hp (mem_iUnion.2 ⟨i, by
    rw [update_self, range_circle]; exact ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩⟩)
  obtain ⟨x, hx⟩ : (range (γ i)).Nonempty := range_nonempty _
  exact hcirc x hx ((M.isPreconnected_image_disc.subset_closure subset_union_left
    (union_subset subset_closure M.range_subset_closure)).subset_connectedComponentIn
      (Or.inl ⟨z, ⟨mem_ball_zero_iff.2 hzR, hz.2⟩, rfl⟩) hI₀V (Or.inr hx))

/-- **The rim in place of the circle at the origin is joined to the old system.** -/
theorem systemsJoined_update (hγ : IsCompleteSystem γ) :
    SystemsJoined γ (update γ i M.circle) := by
  have hnew := M.isCompleteSystem_update hγ
  rcases Nat.eq_zero_or_pos M.m with hm | hm
  · refine IsSystemStep.systemsJoined ⟨hγ, hnew, Or.inl (isSmoothCircleIsotopy_radial
      (fun l => ⟨hγ.isSmoothEmbedding l, disjoint_empty _⟩) hγ.disjoint M.isClosed_P M.contMDiffOn
      M.injective_mfderiv M.injOn M.disjoint_image
      (A := M.A 0) (e := M.ε 0) (by simpa [axisPoint] using M.isSmoothEnd 0 (Nat.zero_le _))
      (by rw [M.image_end 0 (Nat.zero_le _), M.idx_zero]) (nestedRadius_pos M.m)
      (fun z hz hle => ?_) (fun _ _ _ => notMem_empty _) (fun l hl => by rw [update_of_ne hl])
      (by rw [update_self, range_circle]))⟩
    obtain ⟨k, hk, rfl⟩ := M.eq_axisPoint z hz hle
    obtain rfl : k = 0 := by omega
    exact if_pos rfl
  have hsys : ∀ k ≤ M.m, IsCompleteSystem (nestedFamily M.f γ i k) := by
    rintro (_ | k) hk
    · rwa [nestedFamily_zero]
    · rw [← M.update_circle_restrict hk]
      exact (M.restrict (k + 1) hk).isCompleteSystem_update hγ
  have hchain : ∀ k ≤ M.m, SystemsJoined γ (nestedFamily M.f γ i k) := by
    intro k
    induction k with
    | zero => intro; rw [nestedFamily_zero]; exact .refl γ
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).trans (IsSystemStep.systemsJoined
        ⟨hsys k (Nat.le_of_succ_le hk), hsys _ hk, Or.inr ?_⟩)
      exact isSmoothHandleslide_nestedFamily M.isClosed_P M.contMDiffOn M.injective_mfderiv
        M.injOn M.isSmoothEnd (by rw [M.image_end 0 (Nat.zero_le _), M.idx_zero])
        (fun l h hl => ⟨M.idx_ne l h hl, M.image_end l hl⟩) hγ.disjoint M.disjoint_image
        M.eq_axisPoint (fun _ => (disjoint_empty _).symm) (fun _ _ _ => notMem_empty _)
        (Nat.lt_of_succ_le hk)
  obtain ⟨k, hk⟩ : ∃ k, M.m = k + 1 := ⟨M.m - 1, by omega⟩
  have h := hchain (k + 1) hk.ge
  rwa [show nestedFamily M.f γ i (k + 1) = update γ i M.circle by
    rw [nestedFamily, if_neg k.succ_ne_zero, ← hk]; rfl] at h

end Sutured.Slides.DiscModel
