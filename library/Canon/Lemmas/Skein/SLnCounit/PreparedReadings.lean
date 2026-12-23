/-
Readings of webs which agree outside a set, framed smoothly and timed at the ends.
-/
import Canon.Lemmas.Skein.SLnCounit.StraightenedPoints

/-!
# Prepared readings

Finitely many webs of the half-plane that agree outside a closed set get fields of vectors which
are equal outside the set, and their readings are moved through readings of webs to readings
framed by the fields and timed by the tangents at the ends.

## Main results

* `Skein.SLnCounit.exists_framingFields`: the fields.
* `Skein.SLnCounit.Reading.IsWeb.exists_family_prepared`: the moved readings.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- A vector parallel to a direction is its projection. -/
theorem eq_endCoord_smul {d q : ℝ × ℝ × ℝ} (hd : d ≠ 0) (h : cross q d = 0) :
    q = endCoord d q • d := by
  have hp := (dot3_self_pos hd).ne'
  simp only [cross, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [endCoord]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [div_mul_eq_mul_div, eq_div_iff hp]
      <;> simp only [dot3]
  · linear_combination d.2.1 * h3 - d.2.2 * h2
  · linear_combination d.2.2 * h1 - d.1 * h3
  · linear_combination d.1 * h2 - d.2.1 * h1

/-! ### Agreement of webs -/

variable {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {B : Set (ℝ × ℝ × ℝ)}

/-- Webs that agree outside a set have there the same framed points in cube coordinates. -/
theorem cubeFrames_subset_of_agreeOutside (h : W.AgreeOutside (cubeCoord ⁻¹' B) W') {z}
    (hz : z ∈ cubeFrames W) (hn : z.1 ∉ B) : z ∈ cubeFrames W' := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨a, (h.1.subset ⟨ha, hn⟩).1, rfl⟩

/-- Webs that agree outside a set have there the same special points. -/
theorem specialPoints_subset_of_agreeOutside (h : W.AgreeOutside (cubeCoord ⁻¹' B) W') {p}
    (hp : p ∈ specialPoints W) (hn : p ∉ B) : p ∈ specialPoints W' := by
  obtain ⟨a, ha, rfl⟩ := hp
  rcases ha with ha | ha
  · exact ⟨a, Or.inl (h.2.1.subset ⟨ha, hn⟩).1, rfl⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    exact ⟨a, Or.inr (mem_iUnion.2 ⟨k, ((h.2.2 k).subset ⟨hk, hn⟩).1⟩), rfl⟩

/-! ### The fields -/

/-- The points of a reading of a web form a compact set. -/
theorem Reading.IsWeb.isCompact_fst_image {γ : Reading N} (hγ : γ.IsWeb) :
    IsCompact (Prod.fst '' γ.framedPoints) := by
  have e : Prod.fst '' γ.framedPoints =
      (⋃ i, γ.loop i '' Icc 0 1) ∪ ⋃ j, γ.edge j '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with hz | hz <;> obtain ⟨i, t, ht, hp, -⟩ := mem_iUnion.1 hz
      exacts [Or.inl (mem_iUnion.2 ⟨i, t, ht, hp.symm⟩), Or.inr (mem_iUnion.2 ⟨i, t, ht, hp.symm⟩)]
    · rintro (hp | hp) <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exacts [⟨_, γ.loop_mem_framedPoints i ht (SameFrame.refl _ _), rfl⟩,
        ⟨_, γ.edge_mem_framedPoints i ht (SameFrame.refl _ _), rfl⟩]
  rw [e]
  exact (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    (hγ.loop_continuousOn i _)).union
      (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hγ.edge_continuousOn j))

/-- **Fields of framings for webs which agree outside a set.** -/
theorem exists_framingFields {ι : Type*} [Finite ι]
    {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hB : IsClosed B)
    (hW : ∀ i j, (W i).AgreeOutside (cubeCoord ⁻¹' B) (W j))
    {G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ∀ i, IsInsideFraming B (W i) (G i))
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hfr : ∀ i, ∀ z ∈ cubeFrames (W i), z.1 ∈ frontier B → z.1 ∈ O)
    (hGO : ∀ i j, EqOn (G i) (G j) O) {N : ι → Net n} {γ : ∀ i, Reading (N i)}
    {σ : ∀ i, Fin (N i).ends → Fin n} (hγ : ∀ i, (γ i).Presents (σ i) (W i)) :
    ∃ H : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ i j q, q ∉ B → H i q = H j q) ∧ (∀ i q, q ∈ B → H i q = G i q) ∧
      ∀ i, (∀ z ∈ (γ i).framedPoints, ContDiffAt ℝ ∞ (H i) z.1 ∧
          0 < dot3 (H i z.1) (normalPart z.2.1 z.2.2)) ∧
        ∀ x, (∀ᶠ q in 𝓝 ((γ i).pos x), H i q = H i ((γ i).pos x)) ∧
          (∃ b c : ℝ, 0 < b ∧ H i ((γ i).pos x) = b • (γ i).frame x + c • (γ i).vel x) ∧
          ∀ k, (N i).attach x = .inl k → ∃ r : ℝ, 0 < r ∧ H i ((γ i).pos x) = (r, 0, 0) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => hι.elim i, fun i => hι.elim i, fun i => hι.elim i, fun i => hι.elim i⟩
  have hw : ∀ i, (γ i).IsWeb := fun i => (hγ i).isWeb
  have hfp : ∀ i j, ∀ z ∈ (γ i).framedPoints, z.1 ∉ B → z ∈ (γ j).framedPoints :=
    fun i j z hz hn => by
      rw [(hγ j).framedPoints_eq]
      exact cubeFrames_subset_of_agreeOutside (hW i j) ((hγ i).framedPoints_eq ▸ hz) hn
  have hpos : ∀ i j x, (γ i).pos x ∉ B → ∃ y, (γ j).pos y = (γ i).pos x := fun i j x hn => by
    have h1 : (γ i).pos x ∈ specialPoints (W i) := by
      rw [(hγ i).specialPoints_eq]
      exact mem_range_self x
    have := specialPoints_subset_of_agreeOutside (hW i j) h1 hn
    rwa [(hγ j).specialPoints_eq] at this
  have hin : ∀ i, ∀ z ∈ (γ i).framedPoints, z.1 ∈ B → SameFrame z.2.1 z.2.2 z.2.1 (G i z.1) :=
    fun i z hz hz' => (hG i).mem_frames z ((hγ i).framedPoints_eq ▸ hz) hz'
  set Φ : Set (ℝ × ℝ × ℝ) := frontier B ∩ ⋃ i, Prod.fst '' (γ i).framedPoints with hΦ
  have hΦO : Φ ⊆ O := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp'
    exact hfr i z ((hγ i).framedPoints_eq ▸ hz) hp
  obtain ⟨F, hF, hFside, hFend, hFΦ⟩ := (hw i₀).exists_framingField (B := B) hO (hG i₀).contDiff
    ((isCompact_iUnion fun i => (hw i).isCompact_fst_image).inter_left isClosed_frontier) hΦO
    (fun x hx h => hx (hB.frontier_subset h.1))
    (fun z hz h => dot3_normalPart_of_sameFrame ((hw i₀).framedPoints_independent hz)
      (hin i₀ z hz (hB.frontier_subset h.1)))
    fun z hz h => ⟨h, mem_iUnion.2 ⟨i₀, z, hz, rfl⟩⟩
  refine ⟨fun i => B.piecewise (G i) F, fun i j q hq => by simp [piecewise_eq_of_notMem _ _ _ hq],
    fun i q hq => piecewise_eq_of_mem _ _ _ hq, fun i => ⟨fun z hz => ⟨?_, ?_⟩, fun x => ?_⟩⟩
  all_goals dsimp only
  · by_cases hint : z.1 ∈ interior B
    · refine (hG i).contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.eventually_mem hint] with q hq
      exact piecewise_eq_of_mem _ _ _ (interior_subset hq)
    by_cases hB' : z.1 ∈ B
    · have hp : z.1 ∈ Φ := ⟨⟨subset_closure hB', hint⟩, mem_iUnion.2 ⟨i, z, hz, rfl⟩⟩
      refine (hG i).contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hFΦ _ hp (hΦO hp), hO.eventually_mem (hΦO hp)] with q hq hqO
      by_cases hqB : q ∈ B
      · exact piecewise_eq_of_mem _ _ _ hqB
      · rw [piecewise_eq_of_notMem _ _ _ hqB, hq, hGO i₀ i hqO]
    · refine hF.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hB.isOpen_compl.eventually_mem hB'] with q hq
      exact piecewise_eq_of_notMem _ _ _ hq
  · by_cases hB' : z.1 ∈ B
    · rw [piecewise_eq_of_mem _ _ _ hB']
      exact dot3_normalPart_of_sameFrame ((hw i).framedPoints_independent hz) (hin i z hz hB')
    · rw [piecewise_eq_of_notMem _ _ _ hB']
      exact hFside z (hfp i i₀ z hz hB') hB'
  · have hz := (γ i).edge_mem_framedPoints x.1 (endTime_mem_unit x.2)
      (SameFrame.refl ((γ i).vel x) ((γ i).frame x))
    by_cases hB' : (γ i).pos x ∈ B
    · have hspec : (γ i).pos x ∈ specialPoints (W i) := by
        rw [(hγ i).specialPoints_eq]
        exact mem_range_self x
      have hint : (γ i).pos x ∈ interior B :=
        by_contra fun h => (hG i).notMem_frontier _ hspec ⟨subset_closure hB', h⟩
      rw [piecewise_eq_of_mem _ _ _ hB']
      refine ⟨?_, ?_, fun k hk => (hG i).end_framing _ ?_ hB'⟩
      · filter_upwards [(hG i).eventually_const _ hspec hB', isOpen_interior.eventually_mem hint]
          with q hq hqi
        rw [piecewise_eq_of_mem _ _ _ (interior_subset hqi), hq]
      · obtain ⟨a, b, c, -, hb, -, he⟩ := hin i _ hz hB'
        exact ⟨b, c, hb, he⟩
      · exact (hγ i).mem_image_states_iff.2 ⟨k, by rw [((N i).attach_eq_inl x k).1 hk]⟩
    · obtain ⟨y₀, hy₀⟩ := hpos i i₀ x hB'
      rw [piecewise_eq_of_notMem _ _ _ hB']
      obtain ⟨hconst, r, hr, hval, hfree⟩ := hFend y₀ (hy₀ ▸ hB')
      rw [hy₀] at hconst hval hfree
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · filter_upwards [hconst, hB.isOpen_compl.eventually_mem hB'] with q hq hq'
        rw [piecewise_eq_of_notMem _ _ _ hq', hq]
      · obtain ⟨y, hy, hs⟩ := (hw i₀).exists_leg_of_pos (hfp i i₀ _ hz hB') hy₀.symm
        obtain ⟨a, b, c, -, hb, -, he⟩ := hs.symm
        refine ⟨r * b, r * c, mul_pos hr hb, ?_⟩
        rw [hval, (hw i₀).frame_eq_of_pos_eq hy.symm, he]
        dsimp only
        module
      · obtain ⟨k', hk'⟩ := ((hw i₀).pos_level_iff y₀).1 (by
          rw [hy₀]
          exact ((hw i).pos_level_iff x).2 ⟨k, hk⟩)
        exact ⟨1, one_pos, hfree k' hk'⟩

/-! ### Moving a reading -/

/-- Two continuous families, the second starting where the first ends, follow each other. -/
theorem Reading.IsContinuousFamily.trans {Γ Δ : ℝ → Reading N}
    (hΓ : Reading.IsContinuousFamily Γ (Icc 0 1)) (hΔ : Reading.IsContinuousFamily Δ (Icc 0 1))
    (he : Γ 1 = Δ 0) :
    Reading.IsContinuousFamily (fun u => if u ≤ 1 / 2 then Γ (2 * u) else Δ (2 * u - 1))
      (Icc 0 1) := by
  have key : ∀ f : Reading N → ℝ → ℝ × ℝ × ℝ,
      ContinuousOn (fun p : ℝ × ℝ => f (Γ p.1) p.2) (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn (fun p : ℝ × ℝ => f (Δ p.1) p.2) (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn (fun p : ℝ × ℝ =>
        f (if p.1 ≤ 1 / 2 then Γ (2 * p.1) else Δ (2 * p.1 - 1)) p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro f h1 h2
    have hsplit : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
        Icc 0 (1 / 2) ×ˢ Icc 0 1 ∪ Icc (1 / 2) 1 ×ˢ Icc 0 1 := by
      rw [← union_prod, Icc_union_Icc_eq_Icc] <;> norm_num
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (h1.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop) fun p hp =>
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
      show f (if p.1 ≤ 1 / 2 then _ else _) _ = _
      rw [if_pos hp.1.2]
      rfl
    · refine (h2.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop) fun p hp =>
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
      rcases hp.1.1.eq_or_lt with h | h
      · show f (if p.1 ≤ 1 / 2 then _ else _) _ = _
        rw [if_pos h.ge, ← h]
        norm_num [he, ← h]
      · show f (if p.1 ≤ 1 / 2 then _ else _) _ = _
        rw [if_neg h.not_ge]
        rfl
  exact
    { loop := fun i => key (fun γ => γ.loop i) (hΓ.loop i) (hΔ.loop i)
      loopVel := fun i => key (fun γ => γ.loopVel i) (hΓ.loopVel i) (hΔ.loopVel i)
      loopFraming := fun i => key (fun γ => γ.loopFraming i) (hΓ.loopFraming i) (hΔ.loopFraming i)
      edge := fun j => key (fun γ => γ.edge j) (hΓ.edge j) (hΔ.edge j)
      edgeVel := fun j => key (fun γ => γ.edgeVel j) (hΓ.edgeVel j) (hΔ.edgeVel j)
      edgeFraming := fun j => key (fun γ => γ.edgeFraming j) (hΓ.edgeFraming j) (hΔ.edgeFraming j) }

/-- **A reading is moved to one framed by a field and timed at the ends.** -/
theorem Reading.IsWeb.exists_family_prepared {γ : Reading N} (hγ : γ.IsWeb)
    (hedge : ∀ j, ContDiffOn ℝ ∞ (γ.edge j) (Icc 0 1)) {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ∀ z ∈ γ.framedPoints, ContDiffAt ℝ ∞ H z.1 ∧
      0 < dot3 (H z.1) (normalPart z.2.1 z.2.2))
    (hend : ∀ x, (∃ b c : ℝ, 0 < b ∧ H (γ.pos x) = b • γ.frame x + c • γ.vel x) ∧
      ∀ k, N.attach x = .inl k → ∃ r : ℝ, 0 < r ∧ H (γ.pos x) = (r, 0, 0)) :
    ∃ (Γ : ℝ → Reading N) (δ : Reading N), Reading.IsContinuousFamily Γ (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (Γ u).IsWeb) ∧ Γ 0 = γ ∧ Γ 1 = δ ∧ δ.IsEndTimed ∧
      (∀ j, ContDiffOn ℝ ∞ (δ.edge j) (Icc 0 1)) ∧ δ.loop = γ.loop ∧
      (∀ i t, δ.loopFraming i t = H (δ.loop i t)) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, δ.edgeFraming j t = H (δ.edge j t)) ∧
      (∀ x, δ.pos x = γ.pos x) ∧
      (∀ z, z ∈ δ.framedPoints ↔
        ∃ w ∈ γ.framedPoints, w.1 = z.1 ∧ SameFrame w.2.1 (H w.1) z.2.1 z.2.2) ∧
      ∀ x, (∀ᶠ u in 𝓝[Icc 0 1] 0,
          cross (γ.edge x.1 (intoTime x.2 u) - γ.pos x) (γ.away x) = 0) →
        ∀ᶠ u in 𝓝[Icc 0 1] 0, δ.edge x.1 (intoTime x.2 u) = δ.pos x + u • δ.endDir x := by
  obtain ⟨Γ₁, hΓ₁, hΓ₁w, h10, h11⟩ := hγ.exists_family_reframe
    (fun z hz => (hH z hz).1.continuousAt) (fun z hz => (hH z hz).2) (fun x => (hend x).1)
    fun i => (hend _).2 i ((N.attach_eq_inl _ _).2 rfl)
  set γ₁ := γ.reframe (fun i t => H (γ.loop i t)) fun j t => H (γ.edge j t) with hγ₁
  have hw₁ : γ₁.IsWeb := h11 ▸ hΓ₁w 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨θ, hθs, hθ, htimed⟩ := hw₁.exists_endTimed (show ∀ j, ContDiffOn ℝ ∞ (γ₁.edge j) (Icc 0 1)
    from hedge)
  set δ := γ₁.retime (fun _ => id) (fun _ _ => 1) θ fun j => deriv (θ j) with hδ
  have hid : ∀ i : Fin N.loops, IsLoopTime (id : ℝ → ℝ) (fun _ => 1) := fun _ =>
    ⟨fun _ => rfl, hasDerivAt_id, continuous_const, fun _ => one_pos⟩
  have hw : δ.IsWeb := hw₁.retime hid hθ
  obtain ⟨Γ₂, hΓ₂, hΓ₂w, h20, h21⟩ := Reading.SameCurves.exists_family
    (γ := δ) (δ := γ₁) (θ := fun _ => id) (θ' := fun _ _ => 1) (η := θ)
    (η' := fun j => deriv (θ j))
    { loopTime := hid
      edgeTime := hθ
      loop := fun i t => rfl
      edge := fun j t _ => rfl
      loopFraming := fun i t => ⟨1, 0, one_pos, by simp [hδ, Reading.retime]⟩
      edgeFraming := fun j t _ => ⟨1, 0, one_pos, by simp [hδ, Reading.retime]⟩ } hw hw₁
  have hrev : Reading.IsContinuousFamily (fun u => Γ₂ (1 - u)) (Icc 0 1) := by
    have hm : MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) (Icc 0 1 ×ˢ Icc (0 : ℝ) 1)
        (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    have hc : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1, p.2)) (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := by
      fun_prop
    exact
      { loop := fun i => (hΓ₂.loop i).comp hc hm
        loopVel := fun i => (hΓ₂.loopVel i).comp hc hm
        loopFraming := fun i => (hΓ₂.loopFraming i).comp hc hm
        edge := fun j => (hΓ₂.edge j).comp hc hm
        edgeVel := fun j => (hΓ₂.edgeVel j).comp hc hm
        edgeFraming := fun j => (hΓ₂.edgeFraming j).comp hc hm }
  refine ⟨fun u => if u ≤ 1 / 2 then Γ₁ (2 * u) else Γ₂ (1 - (2 * u - 1)), δ,
    hΓ₁.trans hrev (by simp [h11, h21]), fun u hu => ?_, ?_, ?_, htimed,
    fun j => (hedge j).comp (hθs j).contDiffOn (hθ j).mapsTo, rfl, fun i t => rfl,
    fun j t _ => rfl, fun x => ?_, fun z => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hΓ₁w _ ⟨by linarith [hu.1], by linarith⟩
    · exact hΓ₂w _ ⟨by linarith [hu.2], by linarith⟩
  · simp [h10]
  · norm_num [h20]
  · show γ.edge x.1 (θ x.1 (endTime x.2)) = _
    rw [(hθ x.1).map_endTime]
    rfl
  · rw [hδ, Reading.framedPoints_retime γ₁ hθ]
    constructor
    · rintro (hz | hz) <;> obtain ⟨i, t, ht, hp, hf⟩ := mem_iUnion.1 hz
      exacts [⟨_, γ.loop_mem_framedPoints i ht (SameFrame.refl _ _), hp.symm, hf⟩,
        ⟨_, γ.edge_mem_framedPoints i ht (SameFrame.refl _ _), hp.symm, hf⟩]
    · rintro ⟨w, hwm, he, hf⟩
      rcases hwm with hwm | hwm <;> obtain ⟨i, t, ht, hp, a, b, c, ha, -, hv, -⟩ := mem_iUnion.1 hwm
      · refine Or.inl (mem_iUnion.2 ⟨i, t, ht, he.symm.trans hp, ?_⟩)
        exact SameFrame.trans ⟨a, 1, 0, ha, one_pos, hv, by simp [hγ₁, Reading.reframe, ← hp]⟩ hf
      · refine Or.inr (mem_iUnion.2 ⟨i, t, ht, he.symm.trans hp, ?_⟩)
        exact SameFrame.trans ⟨a, 1, 0, ha, one_pos, hv, by simp [hγ₁, Reading.reframe, ← hp]⟩ hf
  · obtain ⟨ε, hε, hcoord⟩ := htimed.coord_eq x
    have hv : Tendsto (fun u => inward x.2 (θ x.1 (intoTime x.2 u))) (𝓝[Icc 0 1] 0)
        (𝓝[Icc 0 1] 0) := by
      have hc : ContinuousWithinAt (fun u => inward x.2 (θ x.1 (intoTime x.2 u))) (Icc 0 1) 0 :=
        ((show Continuous (inward x.2) by unfold inward; fun_prop).comp ((hθs x.1).continuous.comp
          (show Continuous (intoTime x.2) by unfold intoTime; fun_prop))).continuousWithinAt
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc' := hc.tendsto
        rwa [intoTime_zero, (hθ x.1).map_endTime, show inward x.2 (endTime x.2) = 0 by
          simp [inward]] at hc'
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have := (hθ x.1).mapsTo (intoTime_mem_Icc x.2 hu)
        cases hb : x.2 <;> simp [hb] at this ⊢ <;> constructor <;> linarith
    filter_upwards [hv.eventually hx, self_mem_nhdsWithin,
      (eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds] with u hcr hu hue
    rw [intoTime_inward] at hcr
    have hpos : δ.pos x = γ.pos x := by
      show γ.edge x.1 (θ x.1 (endTime x.2)) = _
      rw [(hθ x.1).map_endTime]
      rfl
    have haway : δ.away x = deriv (θ x.1) (endTime x.2) • γ.away x := by
      show (-outward x.2) • (deriv (θ x.1) (endTime x.2) •
        γ.edgeVel x.1 (θ x.1 (endTime x.2))) = _
      rw [(hθ x.1).map_endTime, smul_comm]
      rfl
    have hd : cross (δ.edge x.1 (intoTime x.2 u) - δ.pos x) (δ.endDir x) = 0 := by
      rw [hpos, Reading.endDir, haway, smul_smul]
      have e : ∀ (k : ℝ) (q d : ℝ × ℝ × ℝ), cross q (k • d) = k • cross q d := fun k q d => by
        simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
      rw [e]
      show _ • cross (γ.edge x.1 (θ x.1 (intoTime x.2 u)) - _) _ = 0
      rw [hcr, smul_zero]
    have := eq_endCoord_smul (hw.endDir_ne_zero x) hd
    rw [hcoord u ⟨hu.1, hue⟩] at this
    rw [← this, add_sub_cancel]

end Skein.SLnCounit

end
