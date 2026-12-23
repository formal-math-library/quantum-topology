import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Joining

/-!
# String links made straight away from a compact set

Over a compact set of interior heights a string link can be made straight near its ends without
being changed: at every time a point is either where it was or outside the set on both occasions.

## Main results

* `Canon.SurfaceStringLink.exists_straight_avoiding`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- A compact set of heights above zero is avoided by the arcs near their first parameters, and
straightening there changes nothing in the set. -/
theorem exists_straightBottom_avoiding (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) {γ : Fin n → ℝ → S × unitInterval}
    {Ψ₀ : Fin n → ℝ × ℝ → S × unitInterval} (hΨ₀ : IsLinkFamily I x Ψ₀)
    (hγ : ∀ i q, Ψ₀ i q = γ i q.2) {K : Set (S × unitInterval)} (hK : IsCompact K)
    (hK0 : ∀ q ∈ K, 0 < (q.2 : ℝ)) :
    ∃ Φ : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x Φ ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ i (0, t) = γ i t) ∧
      (∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, Φ i (u, t) = γ i t ∨ γ i t ∉ K ∧ Φ i (u, t) ∉ K) ∧
      (∀ i u, ∀ t ∈ Icc (1 / 2 : ℝ) 1, Φ i (u, t) = γ i t) ∧
      ∃ δ > (0 : ℝ), StraightBottom x (fun i t => Φ i (1, t)) δ := by
  obtain ⟨θ, hθ, hKθ⟩ : ∃ θ > (0 : ℝ), ∀ q ∈ K, θ ≤ (q.2 : ℝ) := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by simp [h] at hq⟩
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn h
        (continuous_subtype_val.comp continuous_snd).continuousOn
      exact ⟨_, hK0 q hq, fun p hp => hmin hp⟩
  have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ∀ i, ((γ i t).2 : ℝ) < θ := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousWithinAt (fun t => ((γ i t).2 : ℝ)) (Icc (0 : ℝ) 1) 0 := by
      have := (contMDiffOn_cylinder_iff.1 (hΨ₀.smooth i)).2.continuousOn.comp
        (f := fun t : ℝ => ((0 : ℝ), t)) (s := Icc 0 1)
        (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨mem_univ _, ht⟩
      simpa [Function.comp_def, hγ] using this 0 (by simp)
    have h0 : ((γ i 0).2 : ℝ) = 0 := by simpa [hγ] using congrArg (·.2.1) (hΨ₀.start i 0)
    exact hc.eventually_lt_const (h0.trans_lt hθ)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ := min (a / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos ha) one_pos
  have hlow : ∀ i, ∀ t ∈ Icc (0 : ℝ) ρ, ((γ i t).2 : ℝ) < θ := fun i t ht =>
    ha' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            linarith [ht.2, min_le_left (a / 2) 1])
      ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ i
  obtain ⟨Φ, hΦs, hΦl, hΦe, hΦ0, hΦh, hΦc, hΦd⟩ := exists_straightBottom hΨ₀
    (fun _ => ⟨0, by simp, fun i t => by simp [hγ]⟩) hx hxi hρ
  choose d hd _ hd' _ using hΦd
  refine ⟨fun i q => Φ i ((q.1, 0), q.2), ⟨fun i => ?_, fun u => hΦl (u, 0),
    fun i u => (hΦe i _).1, fun i u => (hΦe i _).2⟩, fun i t ht => (hΦ0 i 0 t ht).trans (hγ _ _),
    fun i u t ht => ?_, fun i u t ht => (hΦh i u 0 t ht).trans (hγ _ _), ?_⟩
  · exact (hΦs i).comp ((contDiff_fst.prodMk contDiff_const).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · rcases hΦc i u 0 t ht with h | ⟨hts, s, hs, hle⟩
    · exact .inl (h.trans (hγ _ _))
    · refine .inr ⟨fun hm => ?_, fun hm => ?_⟩
      · exact (hlow i t ⟨ht.1, hts⟩).not_ge (hKθ _ hm)
      · rw [hγ] at hle
        exact (hlow i s hs).not_ge ((hKθ _ hm).trans hle)
  · rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min d
      exact ⟨d i, hd i, fun j s hs => hd' j 0 s ⟨hs.1, hs.2.trans (hi j)⟩⟩

/-- A string link can be made straight near its ends without being changed in a compact set of
interior heights. -/
theorem exists_straight_avoiding (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) (γ : SurfaceStringLink I x) {K : Set (S × unitInterval)}
    (hK : IsCompact K) (hK01 : ∀ q ∈ K, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1) :
    ∃ g : SurfaceStringLink I x, g.IsStraightNearEnds ∧
      ∃ Ψ : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x Ψ ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = γ.arcs i t ∧ Ψ i (1, t) = g.arcs i t) ∧
        ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1,
          Ψ i (u, t) = γ.arcs i t ∨ γ.arcs i t ∉ K ∧ Ψ i (u, t) ∉ K := by
  obtain ⟨Φ, hΦ, hΦ0, hΦc, -, δ, hδ, hΦb⟩ := exists_straightBottom_avoiding hx hxi
    (isLinkFamily_const γ) (fun _ _ => rfl) hK fun q hq => (hK01 q hq).1
  -- the first result upside down
  have hflip : Continuous (flipPoint : S × unitInterval → S × unitInterval) :=
    continuous_fst.prodMk (continuous_projIcc.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨Φ', hΦ', hΦ'0, hΦ'c, hΦ'h, δ', hδ', hΦ'b⟩ := exists_straightBottom_avoiding hx hxi
    (γ := fun i t => flipPoint (Φ i (1, 1 - t)))
    ((hΦ.reparam (w := fun _ => 1) contDiff_const).flip hx) (fun _ _ => rfl)
    (K := flipPoint '' K) (hK.image hflip) (by
      rintro _ ⟨q, hq, rfl⟩
      rw [flipPoint, cylinderPoint_height _
        ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩]
      linarith [(hK01 q hq).2])
  have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ i (1, t) = flipPoint (Φ' i (0, 1 - t)) := fun i t ht => by
    rw [hΦ'0 i _ (hmem ht), flipPoint_flipPoint, sub_sub_cancel]
  set Ψ := thenFamily Φ fun i q => flipPoint (Φ' i (q.1, 1 - q.2))
  have hΨ : IsLinkFamily I x Ψ := hΦ.thenFamily (hΦ'.flip hx) hm
  let g : SurfaceStringLink I x := ⟨⟨fun i => i.elim0, fun i t => Ψ i (1, t), hΨ.link 1⟩,
    fun i => hΨ.start i 1, fun i => hΨ.finish i 1⟩
  have hg : ∀ i t, g.arcs i t = flipPoint (Φ' i (1, 1 - t)) := fun i t =>
    thenFamily_one Φ (fun i q => flipPoint (Φ' i (q.1, 1 - q.2))) i t
  refine ⟨g, fun i => ⟨?_, ?_⟩, Ψ, hΨ,
    fun i t ht => ⟨(thenFamily_zero ..).trans (hΦ0 i t ht), rfl⟩, fun i u t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min hδ one_half_pos))] with t ht ht'
    have h1 := ht'.le.trans (min_le_left _ _)
    have h2 := ht'.le.trans (min_le_right _ _)
    refine (hg i t).trans ?_
    rw [hΦ'h i 1 _ ⟨by linarith, by linarith [ht.1]⟩, flipPoint_flipPoint, sub_sub_cancel]
    exact hΦb i t ⟨ht.1, h1⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds (show 1 - δ' < (1 : ℝ) by linarith))] with t ht ht'
    refine (hg i t).trans ?_
    rw [show Φ' i (1, 1 - t) = cylinderPoint (x i) (1 - t) from
        hΦ'b i _ ⟨by linarith [ht.2], by linarith⟩,
      flipPoint_cylinderPoint _ (hmem ht), sub_sub_cancel]
    rfl
  · simp only [Ψ, thenFamily]
    split_ifs
    · exact hΦc i _ t ht
    · have hinj : ∀ {p : S × unitInterval}, p ∈ K → flipPoint p ∈ flipPoint '' K :=
        fun hp => mem_image_of_mem _ hp
      rcases hΦ'c i (secondTime u) (1 - t) (hmem ht) with h | ⟨h, h'⟩
      · rw [h, flipPoint_flipPoint, sub_sub_cancel]
        exact hΦc i _ t ht
      · simp only [sub_sub_cancel] at h
        refine .inr ⟨?_, fun hp => h' ⟨_, hp, flipPoint_flipPoint _⟩⟩
        rcases hΦc i 1 t ht with e | ⟨e, -⟩
        · exact fun hp => h (hinj (e.symm ▸ hp))
        · exact e

end Canon.SurfaceStringLink
