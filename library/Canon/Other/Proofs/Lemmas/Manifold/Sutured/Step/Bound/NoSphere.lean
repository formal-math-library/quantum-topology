import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.InnermostCircle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Fold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Spheres among the levels come from discs

A sphere component of a slice is folded onto the two sheets. If it has no middle it is a sphere
component of one of them; otherwise an innermost middle bounds on it a disc that the fold carries
one-to-one onto a disc on one sheet, meeting the other just in its rim.

## Main results

* `Canon.Sutured.Piece.IsLiftedPair.exists_disc_of_not_sphereFree`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w r : ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A preconnected set of half-integer levels has all of them equal. -/
private theorem level_eq_of_isPreconnected {U : N → ℝ} (hU : Continuous U) {T : Set N}
    (hT : IsPreconnected T) (hTL : ∀ x ∈ T, ∃ j : ℤ, U x = j + 1 / 2) {x z : N} (hx : x ∈ T)
    (hz : z ∈ T) : U x = U z := by
  suffices key : ∀ x ∈ T, ∀ z ∈ T, ¬ U x < U z from
    le_antisymm (not_lt.1 (key z hz x hx)) (not_lt.1 (key x hx z hz))
  intro x hx z hz hlt
  obtain ⟨j, hj⟩ := hTL x hx
  obtain ⟨i, hi⟩ := hTL z hz
  have hji : j < i := by
    have : (j : ℝ) < i := by linarith
    exact_mod_cast this
  have hlt' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
  obtain ⟨y, hy, hy'⟩ := (hT.image U hU.continuousOn).ordConnected.out ⟨x, hx, hj⟩ ⟨z, hz, hi⟩
    (show (j : ℝ) + 1 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨l, hl⟩ := hTL y hy
  rw [hy'] at hl
  have : ((2 * l + 1 : ℤ) : ℝ) = ((2 * (j + 1) : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_inj.1 this
  omega

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A point of the smoothed crossing in the square is joined there to one with sum zero. -/
private theorem exists_arc_middle (hw : 0 < w) (hwr : w < r) {q : ℝ × ℝ}
    (hqb : q ∈ ball (0 : ℝ × ℝ) r)
    (hq : |riseWindow w q.1 - riseWindow w q.2| = 1 / 2) :
    ∃ D : Set (ℝ × ℝ), IsPreconnected D ∧ q ∈ D ∧
      (∀ p ∈ D, p ∈ ball (0 : ℝ × ℝ) r ∧ |riseWindow w p.1 - riseWindow w p.2| = 1 / 2) ∧
      ∃ m ∈ D, m.1 + m.2 = 0 := by
  obtain ⟨g⟩ := nonempty_homeomorph_stairCross hw hwr
  have hc : IsPreconnected (stairCross w r) := by
    have : PreconnectedSpace (Ioo (-r) r) := Subtype.preconnectedSpace isPreconnected_Ioo
    have : PreconnectedSpace (stairCross w r) :=
      g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hswap : ∀ {p : ℝ × ℝ}, p ∈ ball (0 : ℝ × ℝ) r → p.swap ∈ ball (0 : ℝ × ℝ) r :=
      fun {p} hp => by
    simp only [mem_ball_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    rwa [max_comm]
  obtain ⟨m, hm, hm0⟩ : (0 : ℝ) ∈ (fun p : ℝ × ℝ => p.1 + p.2) '' stairCross w r := by
    set t := (w + r) / 2 with ht
    have htr : |t| < r := by rw [abs_of_pos (by linarith)]; linarith
    have h1 : (t, (0 : ℝ)) ∈ stairCross w r :=
      ⟨by simp [Prod.norm_def, Real.norm_eq_abs, htr], by
        rw [riseWindow_of_ge hw (show w ≤ t by linarith), riseWindow_zero]; norm_num⟩
    have h2 : ((0 : ℝ), -t) ∈ stairCross w r :=
      ⟨by simp [Prod.norm_def, Real.norm_eq_abs, htr], by
        rw [riseWindow_of_le hw (show -t ≤ -w by linarith), riseWindow_zero]; norm_num⟩
    exact (hc.image _ (by fun_prop)).ordConnected.out ⟨_, h2, rfl⟩ ⟨_, h1, rfl⟩
      ⟨by show (0 : ℝ) + -t ≤ 0; linarith, by show 0 ≤ t + (0 : ℝ); linarith⟩
  rcases smoothedCrossing_cases hw hq with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · exact ⟨stairCross w r, hc, ⟨hqb, h⟩, fun p hp => ⟨hp.1, by rw [hp.2]; norm_num⟩, m, hm, hm0⟩
  · refine ⟨Prod.swap '' stairCross w r, hc.image _ continuous_swap.continuousOn,
      ⟨q.swap, ⟨hswap hqb, h⟩, Prod.swap_swap _⟩, ?_, m.swap, mem_image_of_mem _ hm,
      (add_comm _ _).trans hm0⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hswap hp.1, by rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm, hp.2]; norm_num⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The smoothed crossing has at most two middles. -/
private theorem finite_middle_points (hw : 0 < w) :
    {q : ℝ × ℝ | q.1 + q.2 = 0 ∧ |riseWindow w q.1 - riseWindow w q.2| = 1 / 2}.Finite := by
  classical
  refine (Set.finite_le_nat 1).of_injOn (f := fun q : ℝ × ℝ => if q.2 < q.1 then (0 : ℕ) else 1)
    (fun q _ => by dsimp only; split_ifs <;> simp) fun a ha b hb hab => ?_
  rcases smoothedCrossing_cases hw ha.2 with ⟨h1, -, -, h1'⟩ | ⟨h1, -, -, h1'⟩ <;>
    rcases smoothedCrossing_cases hw hb.2 with ⟨h2, -, -, h2'⟩ | ⟨h2, -, -, h2'⟩ <;>
    dsimp only at hab
  · exact eq_of_add_eq_of_riseWindow_sub_eq hw h1' h2' (ha.1.trans hb.1.symm)
  · simp [h1, h2.le.not_gt] at hab
  · simp [h1.le.not_gt, h2] at hab
  · exact Prod.swap_injective (eq_of_add_eq_of_riseWindow_sub_eq hw (p := a.swap) (q := b.swap)
      h1' h2' (by simp only [Prod.fst_swap, Prod.snd_swap]; linarith [ha.1, hb.1]))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A component of a slice off the square of the windows that lies on one sheet and not on the
other is a component of the sheet. -/
private theorem connectedComponentIn_sheet_eq (hN : IsOrientableManifold 3 N)
    (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hwr : w < r) (hr4 : r ≤ 1 / 4)
    (ht : P.AreLevelsTransversal (levelFun w v φ ψ)) {i : ℤ} {x₀ : N}
    (hx₀ : x₀ ∈ P.levelSlice (levelFun w v φ ψ) i) {χ χ' : N → ℂ}
    (hχ : P.IsSheet χ') (hsheet : P.sheet χ ∪ P.sheet χ' = P.sheet φ ∪ P.sheet ψ)
    (hK : connectedComponentIn (P.levelSlice (levelFun w v φ ψ) i) x₀ ⊆ P.sheet χ \ P.sheet χ')
    (hnb : ∀ x ∈ connectedComponentIn (P.levelSlice (levelFun w v φ ψ) i) x₀,
      x ∉ P.crossBox φ ψ r) :
    connectedComponentIn (P.sheet χ) x₀ =
      connectedComponentIn (P.levelSlice (levelFun w v φ ψ) i) x₀ := by
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set U := levelFun w v φ ψ
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hd.contMDiff_levelFun hw hw4
  set Li := P.levelSlice U i
  set K := connectedComponentIn Li x₀
  have hKLi : K ⊆ Li := connectedComponentIn_subset _ _
  obtain ⟨U₁, U₂, -, hU₂, hU'⟩ := exists_isOpen_turns hd.isSheet_left hd.isSheet_right hw.le hwr
    (hr4.trans (by norm_num))
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelSlice hN hU ht i
  have : CompactSpace ↥Li := isCompact_iff_compactSpace.1 (isCompact_levelSlice hU.continuous i)
  have hclosed : ∀ {y}, y ∈ Li → IsClosed (connectedComponentIn Li y) := fun {y} hy => by
    rw [connectedComponentIn_eq_image hy]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  set R : Set N := ⋃ C ∈ {C ∈ connectedComponentIn Li '' Li | C ≠ K}, C
  have hRc : IsClosed R := by
    refine (Finite.subset ?_ fun C hC => hC.1).isClosed_biUnion fun C ⟨⟨y, hy, hyC⟩, _⟩ =>
      hyC ▸ hclosed hy
    refine (hfin.image (image Subtype.val)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, mem_range_self ⟨y, hy⟩, (connectedComponentIn_eq_image hy).symm⟩
  set Q : Set N := {x | |U x - (i + 1 / 2)| < 1 / 2}
  have hQ : IsOpen Q := isOpen_lt (hU.continuous.sub continuous_const).abs continuous_const
  have hcl' : IsClosed (P.sheet χ') := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hχ.contMDiff.continuous continuous_const)
  set O : Set N := ((Q ∩ U₂) ∩ Rᶜ) ∩ (P.sheet χ')ᶜ
  have hO : IsOpen O := ((hQ.inter hU₂).inter hRc.isOpen_compl).inter hcl'.isOpen_compl
  have hKO : K ⊆ O := fun x hx => by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (hK hx).2⟩
    · show |U x - (i + 1 / 2)| < 1 / 2
      rw [(hKLi hx).2, sub_self, abs_zero]
      norm_num
    · exact (hU' x (hKLi hx).1).2.2 fun h =>
        hnb x hx ⟨(hKLi hx).1, h.1.trans_lt hwr, h.2.trans_lt hwr⟩
    · simp only [R, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      rintro C ⟨⟨y, hy, rfl⟩, hne⟩ hxC
      exact hne ((connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hx).symm)
  have hOK : O ∩ P.sheet χ ⊆ K := by
    rintro x ⟨⟨⟨⟨hxQ, hx₂⟩, hxR⟩, hxn⟩, hxs⟩
    have hxu : x ∈ P.sheet φ ∪ P.sheet ψ := hsheet.subset (Or.inl hxs)
    obtain ⟨-, j, hj⟩ : x ∈ P.doubleSum w v φ ψ := (hd.mem_doubleSum_iff hw hw4 hxs.1).2
      ((abs_riseWindow_sub_eq_half_iff hw ((hU' x hxs.1).2.1 hx₂)).2
        (hxu.imp (fun h => by simp [h.2, turn]) fun h => by simp [h.2, turn]))
    replace hj : U x = j + 1 / 2 := hj
    have hxi : x ∈ Li := by
      refine ⟨hxs.1, ?_⟩
      rw [hj, show j = i from ?_]
      have hxQ' : |U x - (i + 1 / 2)| < 1 / 2 := hxQ
      rw [hj, add_sub_add_right_eq_sub, ← Int.cast_sub, ← Int.cast_abs] at hxQ'
      have : |j - i| < 1 := Int.cast_lt.1 (hxQ'.trans (by norm_num))
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    by_contra hxK
    exact hxR (mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hxi,
      fun h => hxK (h ▸ mem_connectedComponentIn hxi)⟩, mem_connectedComponentIn hxi⟩)
  have hx₀K : x₀ ∈ K := mem_connectedComponentIn hx₀
  have hx₀χ : x₀ ∈ P.sheet χ := (hK hx₀K).1
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hx₀K fun x hx => (hK hx).1)
  by_contra hyK
  obtain ⟨z, hz, hzO, hzK⟩ := (isPreconnected_connectedComponentIn (x := x₀) (F := P.sheet χ))
    O Kᶜ hO (hclosed hx₀).isOpen_compl (fun z hz => (em (z ∈ K)).imp (fun h => hKO h) id)
    ⟨x₀, mem_connectedComponentIn hx₀χ, hKO hx₀K⟩ ⟨y, hy, hyK⟩
  exact hzK (hOK ⟨hzO, connectedComponentIn_subset _ _ hz⟩)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A disc of the double sum away from the edge whose rim, and no other point, is on one middle
folds onto a disc on one sheet that meets the other in its rim. -/
private theorem exists_disc_of_fold (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) {M : N → N}
    (hMc : ContinuousOn M (P.doubleSum w v φ ψ))
    (hM : ∀ x ∈ P.doubleSum w v φ ψ, M x ∈ P.sheet φ ∪ P.sheet ψ ∧
      (P.height (M x) = 0 ↔ P.height x = 0) ∧
      (M x ∈ P.sheet φ ∩ P.sheet ψ ↔ x ∈ P.middles w r v φ ψ))
    (hMinj : ∀ x ∈ P.doubleSum w v φ ψ, ∀ y ∈ P.doubleSum w v φ ψ,
      M x ∉ P.sheet φ ∩ P.sheet ψ → M x = M y → x = y)
    (hMmid : ∀ x ∈ P.middles w r v φ ψ, ∀ y ∈ P.middles w r v φ ψ,
      turn (φ x) = turn (φ y) → M x = M y → x = y)
    {f : planeDisc → N} (hf : IsEmbedding f) (hfL : ∀ p, f p ∈ P.doubleSum w v φ ψ)
    (hoff : ∀ p, P.height (f p) ≠ 0)
    (hrim : ∀ p, f p ∈ P.middles w r v φ ψ ↔ ‖p.1‖ = 1) {t : ℝ}
    (hconst : ∀ p, ‖p.1‖ = 1 → turn (φ (f p)) = t) :
    ∃ g : ℂ → N, IsDiscMap g ∧ MapsTo g (closedBall 0 1) {x | 0 < P.height x} ∧
      MapsTo g (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ∉ P.sheet φ ∩ P.sheet ψ) ∧
      (MapsTo g (closedBall 0 1) (P.sheet φ) ∨ MapsTo g (closedBall 0 1) (P.sheet ψ)) := by
  classical
  have hcl : ∀ {χ : N → ℂ}, P.IsSheet χ → IsClosed (P.sheet χ) := fun hχ =>
    (isClosed_le continuous_const P.continuous_height).inter
      (isClosed_eq hχ.contMDiff.continuous continuous_const)
  let ι := Complex.orthonormalBasisOneI.repr
  have hι : ∀ z ∈ closedBall (0 : ℂ) 1, ι z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => mem_closedBall_zero_iff.2 (by rw [ι.norm_map]; exact mem_closedBall_zero_iff.1 hz)
  let g : ℂ → N := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then M (f ⟨ι z, hι z h⟩) else M (f ⟨0, by simp⟩)
  have hg : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), g z = M (f ⟨ι z, hι z h⟩) := fun z h => dif_pos h
  have hgc : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hMc.comp_continuous (hf.continuous.comp
      (f := fun z : closedBall (0 : ℂ) 1 => (⟨ι z.1, hι z.1 z.2⟩ : planeDisc))
      (Continuous.subtype_mk (ι.continuous.comp continuous_subtype_val) _))
      fun z => hfL _).congr fun z => (hg z.1 z.2).symm
  have hball : ∀ z ∈ ball (0 : ℂ) 1, g z ∉ P.sheet φ ∩ P.sheet ψ := fun z hz h => by
    rw [hg z (ball_subset_closedBall hz)] at h
    have h1 : ‖ι z‖ = 1 := (hrim ⟨ι z, hι z (ball_subset_closedBall hz)⟩).1 ((hM _ (hfL _)).2.2.1 h)
    rw [ι.norm_map] at h1
    exact (mem_ball_zero_iff.1 hz).ne h1
  have hsph : MapsTo g (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) := fun z hz => by
    rw [hg z (sphere_subset_closedBall hz)]
    exact (hM _ (hfL _)).2.2.2 ((hrim ⟨ι z, hι z (sphere_subset_closedBall hz)⟩).2
      ((ι.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)))
  refine ⟨g, ⟨hgc, fun a ha b hb h => ?_⟩, fun z hz => ?_, hsph, hball, ?_⟩
  · rw [hg a ha, hg b hb] at h
    suffices heq : f ⟨ι a, hι a ha⟩ = f ⟨ι b, hι b hb⟩ from
      ι.injective (congrArg Subtype.val (hf.injective heq))
    by_cases hm : M (f ⟨ι a, hι a ha⟩) ∈ P.sheet φ ∩ P.sheet ψ
    · have hma := (hM _ (hfL _)).2.2.1 hm
      have hmb := (hM _ (hfL _)).2.2.1 (h ▸ hm)
      refine hMmid _ hma _ hmb ?_ h
      rw [hconst ⟨ι a, hι a ha⟩ ((hrim _).1 hma), hconst ⟨ι b, hι b hb⟩ ((hrim _).1 hmb)]
    · exact hMinj _ (hfL _) _ (hfL _) hm h
  · rw [hg z hz]
    have hMs : 0 ≤ P.height (M (f ⟨ι z, hι z hz⟩)) := (hM _ (hfL _)).1.elim (·.1) (·.1)
    exact hMs.lt_of_ne fun h => hoff _ ((hM _ (hfL _)).2.1.1 h.symm)
  · refine (isPreconnected_iff_subset_of_disjoint_closed.1
      ((isPreconnected_ball (x := (0 : ℂ))).image g (hgc.mono ball_subset_closedBall)) _ _
      (hcl hφ) (hcl hψ) ?_ ?_).imp (fun h z hz => ?_) fun h z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hg z (ball_subset_closedBall hz)]
      exact (hM _ (hfL _)).1
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      exact hball z hz h
    all_goals
      rw [← ball_union_sphere] at hz
      first
        | exact hz.elim (fun hb => h (mem_image_of_mem g hb)) fun hs => (hsph hs).1
        | exact hz.elim (fun hb => h (mem_image_of_mem g hb)) fun hs => (hsph hs).2


/-- A sphere component of a slice for a narrow window gives a disc on one of two sphere free
sheets, inside the piece, that meets the other just in its rim. -/
theorem IsLiftedPair.exists_disc_of_not_sphereFree (hN : IsOrientableManifold 3 N)
    (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i : ℤ,
      SphereFree (P.sheet φ) → SphereFree (P.sheet ψ) →
      ¬ SphereFree (P.levelSlice (levelFun w v φ ψ) i) →
      ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) {x | 0 < P.height x} ∧
        MapsTo f (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z ∉ P.sheet φ ∩ P.sheet ψ) ∧
        (MapsTo f (closedBall 0 1) (P.sheet φ) ∨ MapsTo f (closedBall 0 1) (P.sheet ψ)) := by
  classical
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
  obtain ⟨w₁, hw₁, -, hwidth⟩ := hd.exists_width hp
  refine ⟨min w₁ r, lt_min hw₁ hr, fun w ⟨hw, hwlt⟩ i hsφ hsψ hbad => ?_⟩
  obtain ⟨hww₁, hwr⟩ := lt_min_iff.1 hwlt
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set U := levelFun w v φ ψ
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hd.contMDiff_levelFun hw hw4
  have ht : P.AreLevelsTransversal U := hwidth w ⟨hw, hww₁⟩
  obtain ⟨M, hMc, hM, hMinj, hMmid⟩ := hd.exists_fold hw hwr hr4 e he
  set L := P.doubleSum w v φ ψ
  set Li := P.levelSlice U i
  have hLi : Li ⊆ L := fun x hx => ⟨hx.1, i, hx.2⟩
  obtain ⟨x₀, hx₀, hE⟩ : ∃ x ∈ Li,
      Nonempty (connectedComponentIn Li x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simp only [SphereFree, not_forall, not_isEmpty_iff, exists_prop] at hbad
    exact hbad
  obtain ⟨E⟩ := hE
  set K := connectedComponentIn Li x₀
  have hK : IsPreconnected K := isPreconnected_connectedComponentIn
  have hKLi : K ⊆ Li := connectedComponentIn_subset _ _
  have hKc : IsCompact K := by
    have : CompactSpace ↥K := E.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  -- the component is away from the edge
  have hoff : ∀ x ∈ K, P.height x ≠ 0 := by
    intro x hx h0
    obtain ⟨χ, hχ, -, h1, -⟩ := exists_hasEulerChar_component_levelSlice hN hU ht i ⟨x₀, hx₀⟩
    have hKeq : K = Subtype.val '' connectedComponent (⟨x₀, hx₀⟩ : Li) :=
      connectedComponentIn_eq_image hx₀
    have h2 : HasEulerChar (connectedComponent (⟨x₀, hx₀⟩ : Li)) 2 :=
      hasEulerChar_spaceSphere.of_homeomorph ((E.symm.trans (Homeomorph.setCongr hKeq)).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm)
    obtain ⟨y, hy, hyx⟩ := hKeq ▸ hx
    have := h1 ⟨y, hy, hyx ▸ h0⟩
    rw [hχ.unique h2] at this
    norm_num at this
  -- a preconnected part of the double sum that meets the component lies in it
  have habsorb : ∀ T : Set N, IsPreconnected T → T ⊆ L → (T ∩ K).Nonempty → T ⊆ K := by
    intro T hT hTL ⟨z, hzT, hzK⟩ y hy
    have hTi : T ⊆ Li := fun x hx => ⟨(hTL hx).1, (level_eq_of_isPreconnected hU.continuous hT
      (fun x hx => (hTL hx).2) hx hzT).trans (hKLi hzK).2⟩
    rw [show K = connectedComponentIn Li z from connectedComponentIn_eq hzK]
    exact hT.subset_connectedComponentIn hzT hTi hy
  set τ : N → ℝ × ℝ := fun x => (turn (φ x), turn (ψ x))
  -- copies of parts of the crossing curve
  let copy : Set ↥(P.sheet φ ∩ P.sheet ψ) → ball (0 : ℝ × ℝ) r → Set N := fun C q =>
    (fun c => (e.symm (c, q)).1) '' C
  have hτcopy : ∀ c q, τ (e.symm (c, q)).1 = (q : ℝ × ℝ) := fun c q => by
    rw [show τ (e.symm (c, q)).1 = ((e (e.symm (c, q))).2 : ℝ × ℝ) from (he _).1.symm,
      e.apply_symm_apply]
  have hcopyL : ∀ c (q : ball (0 : ℝ × ℝ) r),
      |riseWindow w (q : ℝ × ℝ).1 - riseWindow w (q : ℝ × ℝ).2| = 1 / 2 →
      (e.symm (c, q)).1 ∈ L := fun c q hq => (hd.mem_doubleSum_iff hw hw4 (e.symm (c, q)).2.1).2
        (by rw [show turn (φ (e.symm (c, q)).1) = (q : ℝ × ℝ).1 from congrArg Prod.fst (hτcopy c q),
          show turn (ψ (e.symm (c, q)).1) = (q : ℝ × ℝ).2 from congrArg Prod.snd (hτcopy c q)]
            exact hq)
  set Z := P.middles w r v φ ψ ∩ K
  -- the component meets the box just if it has middles
  have hmid : ∀ x ∈ K, x ∈ P.crossBox φ ψ r → Z.Nonempty := by
    intro x hxK hxb
    obtain ⟨c, q, hcq⟩ : ∃ c q, e ⟨x, hxb⟩ = (c, q) := ⟨_, _, rfl⟩
    have hxq : (e.symm (c, q)).1 = x := by rw [← hcq, e.symm_apply_apply]
    have hq : |riseWindow w (q : ℝ × ℝ).1 - riseWindow w (q : ℝ × ℝ).2| = 1 / 2 := by
      rw [← hτcopy c q, hxq]
      exact (hd.mem_doubleSum_iff hw hw4 (hKLi hxK).1).1 (hLi (hKLi hxK))
    obtain ⟨D, hDc, hqD, hD, m, hm, hm0⟩ := exists_arc_middle hw hwr q.2 hq
    set B : Set (ball (0 : ℝ × ℝ) r) := Subtype.val ⁻¹' D
    have hB : IsPreconnected B := IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [image_preimage_eq_of_subset fun y hy => ⟨⟨y, (hD y hy).1⟩, rfl⟩])
    have hsub : (fun s => (e.symm (c, s)).1) '' B ⊆ K := habsorb _
      (hB.image _ (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn)
      (by rintro _ ⟨s, hs, rfl⟩; exact hcopyL c s (hD _ hs).2)
      ⟨x, ⟨q, hqD, hxq⟩, hxK⟩
    refine ⟨_, ⟨hcopyL c ⟨m, (hD m hm).1⟩ (hD m hm).2, (e.symm (c, ⟨m, (hD m hm).1⟩)).2, ?_⟩,
      hsub ⟨⟨m, (hD m hm).1⟩, hm, rfl⟩⟩
    rw [show turn (φ (e.symm (c, ⟨m, (hD m hm).1⟩)).1) = m.1 from congrArg Prod.fst (hτcopy c _),
      show turn (ψ (e.symm (c, ⟨m, (hD m hm).1⟩)).1) = m.2 from congrArg Prod.snd (hτcopy c _)]
    exact hm0
  have hcl : ∀ {χ : N → ℂ}, P.IsSheet χ → IsClosed (P.sheet χ) := fun hχ =>
    (isClosed_le continuous_const P.continuous_height).inter
      (isClosed_eq hχ.contMDiff.continuous continuous_const)
  -- a connected set folded off the crossing curve goes to one sheet
  have hone : ∀ T : Set N, IsPreconnected T → T ⊆ L →
      (∀ x ∈ T, M x ∉ P.sheet φ ∩ P.sheet ψ) →
      MapsTo M T (P.sheet φ) ∨ MapsTo M T (P.sheet ψ) := by
    intro T hT hTL hno
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hT.image M (hMc.mono hTL)) _ _
      (hcl hd.isSheet_left) (hcl hd.isSheet_right) ?_ ?_).imp
        (fun h x hx => h (mem_image_of_mem M hx)) fun h x hx => h (mem_image_of_mem M hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact (hM x (hTL hx)).1
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨x, hx, rfl⟩, h⟩
      exact hno x hx h
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · -- without middles it is a sphere of one sheet
    exfalso
    have hnb : ∀ x ∈ K, x ∉ P.crossBox φ ψ r := fun x hx hb =>
      nonempty_iff_ne_empty.1 (hmid x hx hb) hZ
    have hMid : ∀ x ∈ K, M x = x := fun x hx => (hM x (hLi (hKLi hx))).2.2.2 (hnb x hx)
    have hboth : ∀ x ∈ K, x ∉ P.sheet φ ∩ P.sheet ψ := fun x hx h => by
      refine nonempty_iff_ne_empty.1 (show Z.Nonempty from ⟨x, ?_, hx⟩) hZ
      exact (hM x (hLi (hKLi hx))).2.2.1.1 (by rwa [hMid x hx])
    obtain ⟨χ, χ', hχ', hsfree, hsheet, hKχ⟩ : ∃ χ χ' : N → ℂ, P.IsSheet χ' ∧
        SphereFree (P.sheet χ) ∧ P.sheet χ ∪ P.sheet χ' = P.sheet φ ∪ P.sheet ψ ∧
        K ⊆ P.sheet χ \ P.sheet χ' := by
      rcases hone K hK (hKLi.trans hLi) (fun x hx => by rw [hMid x hx]; exact hboth x hx) with h | h
      · have h' : ∀ x ∈ K, x ∈ P.sheet φ := fun x hx => by rw [← hMid x hx]; exact h hx
        exact ⟨φ, ψ, hd.isSheet_right, hsφ, rfl,
          fun x hx => ⟨h' x hx, fun h'' => hboth x hx ⟨h' x hx, h''⟩⟩⟩
      · have h' : ∀ x ∈ K, x ∈ P.sheet ψ := fun x hx => by rw [← hMid x hx]; exact h hx
        exact ⟨ψ, φ, hd.isSheet_left, hsψ, union_comm _ _,
          fun x hx => ⟨h' x hx, fun h'' => hboth x hx ⟨h'', h' x hx⟩⟩⟩
    exact (hsfree x₀ (hKχ (mem_connectedComponentIn hx₀)).1).false ((Homeomorph.setCongr
      (connectedComponentIn_sheet_eq hN hd hw hwr hr4 ht hx₀ hχ' hsheet hKχ hnb)).trans E)
  -- with middles: an innermost one
  have hΓ := hp.oneManifoldBoundary
  let S : Set (Set ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r) :=
    {T | T.1 ∈ range connectedComponent ∧ (T.2 : ℝ × ℝ).1 + (T.2 : ℝ × ℝ).2 = 0 ∧
      |riseWindow w (T.2 : ℝ × ℝ).1 - riseWindow w (T.2 : ℝ × ℝ).2| = 1 / 2 ∧
      copy T.1 T.2 ⊆ K}
  have hSfin : S.Finite := by
    have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
    refine (hΓ.finite_components.prod ((finite_middle_points hw).preimage
      Subtype.val_injective.injOn)).subset fun T hT => ⟨hT.1, hT.2.1, hT.2.2.1⟩
  have hZS : ∀ z ∈ Z, ∃ T ∈ S, z ∈ copy T.1 T.2 := by
    intro z hz
    obtain ⟨⟨hzL, hzb, hzs⟩, hzK⟩ := hz
    set c := (e ⟨z, hzb⟩).1
    set q := (e ⟨z, hzb⟩).2
    have hzq : (e.symm (c, q)).1 = z := by rw [Prod.mk.eta, e.symm_apply_apply]
    have hq : |riseWindow w (q : ℝ × ℝ).1 - riseWindow w (q : ℝ × ℝ).2| = 1 / 2 := by
      rw [← hτcopy c q, hzq]
      exact (hd.mem_doubleSum_iff hw hw4 hzL.1).1 hzL
    refine ⟨(connectedComponent c, q), ⟨mem_range_self c, ?_, hq, habsorb _
      (isPreconnected_connectedComponent.image _ (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
      (by rintro _ ⟨c', -, rfl⟩; exact hcopyL c' q hq)
      ⟨z, ⟨c, mem_connectedComponent, hzq⟩, hzK⟩⟩, c, mem_connectedComponent, hzq⟩
    rw [← hτcopy c q, hzq]
    exact hzs
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨T₀, hT₀, -⟩ := hZS z₀ hz₀
  have hcopyZ : ∀ T ∈ S, copy T.1 T.2 ⊆ Z := by
    rintro T ⟨-, hsum, hrise, hsub⟩ _ ⟨c, hc, rfl⟩
    refine ⟨⟨hcopyL c T.2 hrise, (e.symm (c, T.2)).2, ?_⟩, hsub ⟨c, hc, rfl⟩⟩
    rw [show turn (φ (e.symm (c, T.2)).1) = (T.2 : ℝ × ℝ).1 from congrArg Prod.fst (hτcopy c _),
      show turn (ψ (e.symm (c, T.2)).1) = (T.2 : ℝ × ℝ).2 from congrArg Prod.snd (hτcopy c _)]
    exact hsum
  obtain ⟨f, hf, hfK, hfrim, hfin'⟩ := exists_disc_avoiding_circles E
    (F := (fun T => copy T.1 T.2) '' S) (hSfin.image _) ⟨_, mem_image_of_mem _ hT₀⟩ (by
    rintro _ ⟨⟨C, q⟩, hT, rfl⟩
    obtain ⟨⟨c, rfl⟩, -, -, hsub⟩ := hT
    have hoffc : ∀ c' ∈ connectedComponent c, P.height c'.1 ≠ 0 := fun c' hc' h0 => by
      refine hoff _ (hsub ⟨c', hc', rfl⟩) ((he (e.symm (c', q))).2.2 ?_)
      rwa [e.apply_symm_apply]
    have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
    rcases hΓ.arc_or_circle c with ⟨ea, hea⟩ | ⟨⟨ec⟩, -⟩
    · exact absurd ((hea ⟨0, by simp⟩).2 (Or.inl rfl)) (hoffc _ (ea ⟨0, by simp⟩).2)
    · refine ⟨fun u => (e.symm ((ec.symm u).1, q)).1, continuous_subtype_val.comp
        (e.symm.continuous.comp ((continuous_subtype_val.comp ec.symm.continuous).prodMk
          continuous_const)), fun a b h => ec.symm.injective (Subtype.ext
          (congrArg Prod.fst (e.symm.injective (Subtype.ext h)))), ?_⟩
      ext y
      exact ⟨fun ⟨u, hu⟩ => ⟨_, (ec.symm u).2, hu⟩,
        fun ⟨c', hc', hy⟩ => ⟨ec ⟨c', hc'⟩, by simpa using hy⟩⟩)
    (by rintro _ ⟨T, hT, rfl⟩; exact hT.2.2.2) (by
    rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    obtain ⟨hcc, hqq⟩ := Prod.ext_iff.1 (e.symm.injective (Subtype.ext h))
    obtain ⟨d, hd'⟩ := hT.1
    obtain ⟨d', hd''⟩ := hT'.1
    refine hne (congrArg₂ copy ?_ hqq.symm)
    rw [← hd', ← hd'', connectedComponent_eq (hd' ▸ hc : c ∈ connectedComponent d),
      connectedComponent_eq (hd'' ▸ hc' : c' ∈ connectedComponent d')]
    exact congrArg connectedComponent hcc.symm)
  have hfL : ∀ p, f p ∈ L := fun p => hLi (hKLi (hfK (mem_range_self p)))
  obtain ⟨T, hT, hTrim⟩ := hfrim
  have hrim : ∀ p : planeDisc, f p ∈ P.middles w r v φ ψ → ‖p.1‖ = 1 := fun p hp => by
    refine ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_right fun hlt => ?_
    obtain ⟨T', hT', hmem⟩ := hZS (f p) ⟨hp, hfK (mem_range_self p)⟩
    exact disjoint_left.1 (hfin' _ (mem_image_of_mem _ hT')) hmem (mem_image_of_mem f hlt)
  have hrimZ : ∀ p : planeDisc, ‖p.1‖ = 1 → f p ∈ copy T.1 T.2 := fun p hp =>
    hTrim.symm.subset (mem_image_of_mem f hp)
  refine exists_disc_of_fold hd.isSheet_left hd.isSheet_right hMc (fun x hx => ⟨(hM x hx).1,
      (hM x hx).2.1, (hM x hx).2.2.1⟩) hMinj hMmid hf hfL (fun p => hoff _ (hfK (mem_range_self p)))
    (fun p => ⟨hrim p, fun hp => (hcopyZ T hT (hrimZ p hp)).1⟩) (t := (T.2 : ℝ × ℝ).1)
    fun p hp => ?_
  obtain ⟨c, -, hc⟩ := hrimZ p hp
  rw [← hc]
  exact congrArg Prod.fst (hτcopy c T.2)

end Canon.Sutured.Piece

end
