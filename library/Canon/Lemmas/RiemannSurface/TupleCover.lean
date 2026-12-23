/-
The branched cover of the disc of a continuous family of unordered tuples.
-/
import Canon.Lemmas.RiemannSurface.TupleBranches

/-!
# The branched cover of a family of tuples

A continuous family of unordered tuples on the closed disc whose points are distinct off finitely
many points has a branched cover: a compact space over the disc with branched local parameters and
a continuous map to the space of the points, the fibres giving back the tuples.  Branches through
a common value are told apart by one further real coordinate, the label of the branch weighted
by a bump about the point.

## Main results

* `SymmetricProductSpace.exists_tupleCover`: the cover.
-/

open Complex Set Metric Filter Topology DiscBranchedCover

noncomputable section

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {d : ℕ}
  {F : ℂ → SymmetricProductSpace S d} {b : ℂ}

/-- The branches over a point of coincidence, each given by its value there and a positive
number which the label takes on it, with their parameters. -/
theorem exists_branch_values {δ : ℝ} (hδ : 0 < δ) (hF : ContinuousOn F (closedBall 0 1))
    (hb : ‖b‖ ≤ 1) (hbδ : ‖b‖ < 1 → δ < 1 - ‖b‖)
    (hn : ∀ w ∈ ball b δ ∩ closedBall 0 1, w ≠ b → (points (F w)).Nodup) :
    ∃ (r : ℝ) (lab : ℂ → S → ℕ) (C : Set (S × ℝ)), 0 < r ∧ r ≤ δ ∧ C.Finite ∧
      ContinuousOn (fun x : ℂ × S => lab x.1 x.2)
        (familyGraph F ((ball b r ∩ closedBall 0 1) \ {b})) ∧
      (∀ a, a ∈ points (F b) ↔ ∃ e, (a, e) ∈ C) ∧ InjOn Prod.snd C ∧
      (∀ c ∈ C, ∃ j : ℕ, c.2 = j + 1) ∧
      (∀ x ∈ familyGraph F ((ball b r ∩ closedBall 0 1) \ {b}),
        ∃ c ∈ C, c.2 = (lab x.1 x.2 : ℝ) + 1) ∧
      (‖b‖ < 1 → ∀ c ∈ C, ∃ (m : ℕ) (φ : ℂ → S), 0 < m ∧
        ContinuousOn φ {z | ‖z‖ ^ m < r} ∧ φ 0 = c.1 ∧
        InjOn (fun z => (b + z ^ m, φ z)) {z | ‖z‖ ^ m < r} ∧
        (∀ z, z ≠ 0 → ‖z‖ ^ m < r →
          φ z ∈ points (F (b + z ^ m)) ∧ (lab (b + z ^ m) (φ z) : ℝ) + 1 = c.2) ∧
        ∀ x ∈ familyGraph F ((ball b r ∩ closedBall 0 1) \ {b}),
          (lab x.1 x.2 : ℝ) + 1 = c.2 → ∃ z, ‖z‖ ^ m < r ∧ (b + z ^ m, φ z) = x) ∧
      (‖b‖ = 1 → (∃ s : Finset (S × ℝ), ↑s = C ∧ points (F b) = s.val.map Prod.fst) ∧
        ∀ c ∈ C, ∃ σ : ℂ → S, ContinuousOn σ (ball b r ∩ closedBall 0 1) ∧ σ b = c.1 ∧
          (∀ w ∈ (ball b r ∩ closedBall 0 1) \ {b},
            σ w ∈ points (F w) ∧ (lab w (σ w) : ℝ) + 1 = c.2) ∧
          ∀ x ∈ familyGraph F ((ball b r ∩ closedBall 0 1) \ {b}),
            (lab x.1 x.2 : ℝ) + 1 = c.2 → σ x.1 = x.2) := by
  classical
  rcases hb.lt_or_eq with hlt | heq
  · have hsub : ball b δ ⊆ closedBall 0 1 := fun w hw => by
      rw [mem_closedBall_zero_iff]
      rw [mem_ball, dist_eq] at hw
      have := norm_add_le b (w - b)
      rw [add_sub_cancel] at this
      linarith [hbδ hlt]
    obtain ⟨N, lab, m, φ, hlab, hlt', hcen, hφ⟩ := exists_branches hδ (hF.mono hsub)
      fun w hw => hn w ⟨hw, hsub hw⟩
    have hset : (ball b δ ∩ closedBall 0 1) \ {b} = ball b δ \ {b} := by
      rw [inter_eq_left.2 hsub]
    refine ⟨δ, lab, range fun j : Fin N => (φ j 0, (j : ℝ) + 1), hδ, le_rfl, finite_range _,
      by rwa [hset], fun a => ?_, ?_, ?_, fun x hx => ?_, fun _ => ?_, fun h => absurd h hlt.ne⟩
    · rw [hcen]
      exact ⟨fun ⟨j, hj⟩ => ⟨_, j, by rw [← hj]⟩,
        fun ⟨_, j, hj⟩ => ⟨j, congrArg Prod.fst hj⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ (h : ((i : ℕ) : ℝ) + 1 = (j : ℕ) + 1)
      rw [add_left_inj, Nat.cast_inj] at h
      rw [Fin.ext h]
    · rintro _ ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · rw [hset] at hx
      exact ⟨_, ⟨⟨lab x.1 x.2, hlt' x hx⟩, rfl⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨hm, hc, hi, h1, h2⟩ := hφ j
      refine ⟨m j, φ j, hm, hc, rfl, hi, fun z hz hzr => ?_, fun x hx he => ?_⟩
      · exact ⟨(h1 z hz hzr).1, by rw [(h1 z hz hzr).2]⟩
      · rw [hset] at hx
        rw [add_left_inj, Nat.cast_inj] at he
        exact h2 x hx he
  · obtain ⟨r, hr, hrδ, lab, σ, hlab, hσc, hσ, hσlab⟩ := exists_branches_circle heq hδ
      (hF.mono inter_subset_right) hn
    have hbm : b ∈ ball b r ∩ closedBall (0 : ℂ) 1 :=
      ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 heq.le⟩
    have hmem : ∀ x ∈ familyGraph F ((ball b r ∩ closedBall 0 1) \ {b}),
        ∃ i : Fin d, σ i x.1 = x.2 ∧ lab x.1 x.2 = i := fun x hx => by
      have h := hx.2
      rw [← hσ x.1 hx.1.1, mem_points_mk] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, hi, by rw [← hi, hσlab x.1 hx.1]⟩
    have hinj : Function.Injective fun j : Fin d => (σ j b, ((j : ℕ) : ℝ) + 1) := fun i j h => by
      simpa [Fin.ext_iff] using congrArg Prod.snd h
    refine ⟨r, lab, range fun j : Fin d => (σ j b, (j : ℝ) + 1), hr, hrδ, finite_range _, hlab,
      fun a => ?_, ?_, ?_, fun x hx => ?_, fun h => absurd heq h.ne, fun _ => ⟨?_, ?_⟩⟩
    · rw [← hσ b hbm, mem_points_mk]
      exact ⟨fun ⟨j, hj⟩ => ⟨_, j, by rw [← hj]⟩,
        fun ⟨_, j, hj⟩ => ⟨j, congrArg Prod.fst hj⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ (h : ((i : ℕ) : ℝ) + 1 = (j : ℕ) + 1)
      rw [add_left_inj, Nat.cast_inj] at h
      rw [Fin.ext h]
    · rintro _ ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · obtain ⟨i, -, hi⟩ := hmem x hx
      exact ⟨_, ⟨i, rfl⟩, by rw [hi]⟩
    · refine ⟨Finset.univ.map ⟨_, hinj⟩, by simp, ?_⟩
      rw [← hσ b hbm, points_mk, Finset.map_val, Multiset.map_map, ← Fin.univ_val_map]
      rfl
    · rintro _ ⟨j, rfl⟩
      refine ⟨σ j, hσc j, rfl, fun w hw => ⟨?_, by rw [hσlab w hw]⟩, fun x hx he => ?_⟩
      · rw [← hσ w hw.1, mem_points_mk]
        exact ⟨j, rfl⟩
      · obtain ⟨i, hi, hi'⟩ := hmem x hx
        rw [add_left_inj, Nat.cast_inj, hi'] at he
        rw [← hi, Fin.ext he]

/-- **The branched cover of a family of tuples.** -/
theorem exists_tupleCover {B : Set ℂ} (hB : B.Finite) (hF : ContinuousOn F (closedBall 0 1))
    (hn : ∀ w ∈ closedBall (0 : ℂ) 1, w ∉ B → (points (F w)).Nodup) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (f : X → ℂ) (u : X → S),
      T2Space X ∧ CompactSpace X ∧ HasBranchedParameters f ∧ Continuous u ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, ∀ a, a ∈ points (F w) ↔ ∃ q, f q = w ∧ u q = a) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, (w ∉ B ∨ ‖w‖ = 1) →
        ∃ s : Finset X, (∀ q, q ∈ s ↔ f q = w) ∧ points (F w) = s.val.map u := by
  classical
  set D : Set ℂ := closedBall 0 1
  set B' := B ∩ D
  have hB' : B'.Finite := hB.inter_of_left D
  obtain ⟨δ, hδ, hsep, hδin⟩ : ∃ δ > (0 : ℝ), (∀ b ∈ B', ∀ b' ∈ B', b ≠ b' → 3 * δ ≤ dist b b') ∧
      ∀ b ∈ B', ‖b‖ < 1 → δ < 1 - ‖b‖ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ B' ×ˢ B', q.1 ≠ q.2 → 3 * δ ≤ dist q.1 q.2 := by
      refine (eventually_all_finite (hB'.prod hB')).2 fun q _ => ?_
      by_cases hq : q.1 = q.2
      · exact Eventually.of_forall fun _ h => absurd hq h
      · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds
          (show (0 : ℝ) < dist q.1 q.2 / 3 from div_pos (dist_pos.2 hq) three_pos))] with δ hδ _
        linarith
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ b ∈ B', ‖b‖ < 1 → δ < 1 - ‖b‖ := by
      refine (eventually_all_finite hB').2 fun b _ => ?_
      by_cases hb : ‖b‖ < 1
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds
          (show (0 : ℝ) < 1 - ‖b‖ by linarith))] with δ hδ _ using hδ
      · exact Eventually.of_forall fun _ h => absurd h hb
    obtain ⟨δ, hδ, h1, h2⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
    exact ⟨δ, hδ, fun b hb b' hb' => h1 (b, b') ⟨hb, hb'⟩, h2⟩
  have hnb : ∀ b ∈ B', ∀ w ∈ ball b δ ∩ D, w ≠ b → w ∉ B := fun b hb w hw hne hwB => by
    have h := hsep w ⟨hwB, hw.2⟩ b hb hne
    linarith [mem_ball.1 hw.1]
  choose! r lab C hr hrδ hCf hlab hC hCi hCnat hCex hin hci using fun b (hb : b ∈ B') =>
    exists_branch_values hδ hF (mem_closedBall_zero_iff.1 hb.2) (hδin b hb)
      fun w hw hne => hn w hw.2 (hnb b hb w hw hne)
  -- the separating coordinate
  set G := familyGraph F (D \ B)
  set lam : ℂ → ℂ → ℝ := fun b w => max 0 (1 - 2 * dist w b / r b)
  have hlamc : ∀ b, Continuous (lam b) := fun b => by fun_prop
  have hlam0 : ∀ b ∈ B', ∀ w, r b / 2 ≤ dist w b → lam b w = 0 := fun b hb w hw => by
    refine max_eq_left ?_
    rw [sub_nonpos, le_div_iff₀ (hr b hb)]
    linarith
  set E : ℂ × S → ℝ := fun x => ∑ b ∈ hB'.toFinset, lam b x.1 * ((lab b x.1 x.2 : ℝ) + 1)
  have hE : ∀ b ∈ B', ∀ x : ℂ × S, dist x.1 b < r b →
      E x = lam b x.1 * ((lab b x.1 x.2 : ℝ) + 1) := fun b hb x hx => by
    refine Finset.sum_eq_single_of_mem b (hB'.mem_toFinset.2 hb) fun b' hb' hne => ?_
    have hb'' := hB'.mem_toFinset.1 hb'
    rw [hlam0 b' hb'' _ ?_, zero_mul]
    have h1 := hsep b hb b' hb'' hne.symm
    have h2 := dist_triangle_left b b' x.1
    linarith [hrδ b hb, hrδ b' hb'', hr b' hb'']
  have hEc : ContinuousOn E G := by
    refine continuousOn_finsetSum _ fun b hb x hx => ?_
    have hbB := hB'.mem_toFinset.1 hb
    by_cases hd : dist x.1 b < r b
    · have hg : familyGraph F ((ball b (r b) ∩ D) \ {b}) ∈ 𝓝[G] x := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_ball.preimage continuous_fst).mem_nhds (show x ∈ Prod.fst ⁻¹' ball b (r b) from hd))]
          with y hy hy'
        exact ⟨⟨⟨hy', hy.1.1⟩, fun e => hy.1.2 (e ▸ hbB.1)⟩, hy.2⟩
      refine ContinuousWithinAt.mul ((hlamc b).comp continuous_fst).continuousWithinAt
        (ContinuousWithinAt.add ?_ continuousWithinAt_const)
      exact continuous_of_discreteTopology.continuousAt.comp_continuousWithinAt
        ((hlab b hbB x (mem_of_mem_nhdsWithin hx hg)).mono_of_mem_nhdsWithin hg)
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
          (continuous_fst.dist continuous_const)).mem_nhds
          (show r b / 2 < dist x.1 b by linarith [hr b hbB]))] with y hy
        rw [hlam0 b hbB _ (le_of_lt hy), zero_mul]
      · rw [hlam0 b hbB _ (by linarith [hr b hbB]), zero_mul]
  -- the space
  set XS : Set (ℂ × S × ℝ) := {x | ((x.1, x.2.1) ∈ G ∧ x.2.2 = E (x.1, x.2.1)) ∨
    x.1 ∈ B' ∧ x.2 ∈ C x.1} with hXS
  let π : XS → ℂ := fun x => x.1.1
  have hπc : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπD : ∀ x : XS, π x ∈ D := fun x => by
    rcases x.2 with h | h
    · exact h.1.1.1
    · exact h.1.2
  -- sheets near a regular value
  have hreg : ∀ w ∈ D \ B, ∃ ρ > (0 : ℝ), ∃ P : Fin d → ℂ → ℂ × S × ℝ,
      ball w ρ ∩ D ⊆ D \ B ∧
      (∀ i, ∀ v ∈ ball w ρ ∩ D, P i v ∈ XS ∧ (P i v).1 = v) ∧
      (∀ i, ContinuousOn (P i) (ball w ρ ∩ D)) ∧
      ∀ x ∈ XS, x.1 ∈ ball w ρ ∩ D → ∃ i, P i x.1 = x ∧ ∀ j, (P j x.1).2.1 = x.2.1 → j = i := by
    intro w hw
    obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl w hw.2
    have hsub : ball w ρ ∩ D ⊆ D \ B := fun v hv => ⟨hv.2, hρB hv.1⟩
    obtain ⟨p₀, hp₀⟩ := mk_surjective (F w)
    obtain ⟨T, hTc, -, hT⟩ := exists_continuousOn_ordering
      ((convex_ball w ρ).inter (convex_closedBall 0 1)) (hF.mono inter_subset_right)
      (fun v hv => hn v hv.2 (hsub hv).2) ⟨mem_ball_self hρ, hw.1⟩ hp₀
    have hG : ∀ i, ∀ v ∈ ball w ρ ∩ D, (v, T v i) ∈ G := fun i v hv =>
      ⟨hsub hv, by rw [← hT v hv, mem_points_mk]; exact ⟨i, rfl⟩⟩
    refine ⟨ρ, hρ, fun i v => (v, T v i, E (v, T v i)), hsub,
      fun i v hv => ⟨.inl ⟨hG i v hv, rfl⟩, rfl⟩, fun i => ?_, fun x hx hx1 => ?_⟩
    · have hTi : ContinuousOn (fun v => T v i) (ball w ρ ∩ D) :=
        (continuous_apply i).comp_continuousOn hTc
      exact continuousOn_id.prodMk (hTi.prodMk
        (hEc.comp (continuousOn_id.prodMk hTi) (hG i)))
    · rcases hx with ⟨hxG, hxE⟩ | ⟨hxB, -⟩
      · obtain ⟨i, hi⟩ := mem_points_mk.1
          (show x.2.1 ∈ points (mk (T x.1)) by rw [hT _ hx1]; exact hxG.2)
        refine ⟨i, Prod.ext rfl (Prod.ext hi ?_), fun j hj => ?_⟩
        · show E (x.1, T x.1 i) = x.2.2
          rw [hi, hxE]
        · refine nodup_points_mk.1 ?_ (hj.trans hi.symm)
          rw [hT _ hx1]
          exact hn _ hx1.2 (hsub hx1).2
      · exact absurd hxB.1 (hsub hx1).2
  -- over a point of coincidence: the points and their branches
  have hlam1 : ∀ b, lam b b = 1 := fun b => by simp [lam]
  have hlampos : ∀ b ∈ B', ∀ w, dist w b < r b / 2 → 0 < lam b w := fun b hb w hw => by
    refine lt_max_of_lt_right ?_
    rw [sub_pos, div_lt_one (hr b hb)]
    linarith
  have hnear : ∀ b ∈ B', ∀ x ∈ XS, dist x.1 b < r b → x.1 ≠ b →
      (x.1, x.2.1) ∈ familyGraph F ((ball b (r b) ∩ D) \ {b}) ∧
        x.2.2 = lam b x.1 * ((lab b x.1 x.2.1 : ℝ) + 1) := fun b hb x hx hd hne => by
    rcases hx with ⟨hxG, hxE⟩ | ⟨hxB, -⟩
    · exact ⟨⟨⟨⟨hd, hxG.1.1⟩, hne⟩, hxG.2⟩, hxE.trans (hE b hb _ hd)⟩
    · linarith [hsep x.1 hxB b hb hne, hrδ b hb]
  have hopen : ∀ b ∈ B', ∀ c ∈ C b, ∀ t ≤ r b / 2,
      IsOpen {x : XS | dist x.1.1 b < t ∧
        |x.1.2.2 - lam b x.1.1 * c.2| < lam b x.1.1 / 2} ∧
      ∀ x : XS, dist x.1.1 b < t → (|x.1.2.2 - lam b x.1.1 * c.2| < lam b x.1.1 / 2 ↔
        (x.1.1 = b ∧ x.1.2 = c) ∨ (x.1.1 ≠ b ∧ (lab b x.1.1 x.1.2.1 : ℝ) + 1 = c.2)) := by
    intro b hb c hc t ht
    refine ⟨(isOpen_lt (continuous_fst.comp continuous_subtype_val |>.dist continuous_const)
      continuous_const).inter (isOpen_lt (continuous_abs.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).sub
          (((hlamc b).comp (continuous_fst.comp continuous_subtype_val)).mul continuous_const)))
      (((hlamc b).comp (continuous_fst.comp continuous_subtype_val)).div_const 2)), ?_⟩
    rintro ⟨⟨w, a, e⟩, hx⟩ hd
    simp only at hd ⊢
    obtain ⟨i, hi⟩ := hCnat b hb c hc
    by_cases hwb : w = b
    · subst hwb
      simp only [hlam1, one_mul, true_and, not_true_eq_false, ne_eq, false_and, or_false]
      have hmem : (a, e) ∈ C w := by
        rcases hx with ⟨hxG, -⟩ | ⟨-, h⟩
        · exact absurd hb.1 hxG.1.2
        · exact h
      obtain ⟨j, hj⟩ := hCnat w hb _ hmem
      refine ⟨fun h => hCi w hb hmem hc ?_, fun h => by simp [← h]⟩
      dsimp only at hj
      rw [hj, hi, abs_lt] at h
      have h1 : ((j : ℤ) : ℝ) - (i : ℤ) < (1 : ℤ) := by push_cast; linarith
      have h2 : ((i : ℤ) : ℝ) - (j : ℤ) < (1 : ℤ) := by push_cast; linarith
      rw [← Int.cast_sub, Int.cast_lt] at h1 h2
      show e = c.2
      rw [hj, hi, show j = i by omega]
    · obtain ⟨-, he⟩ := hnear b hb (w, a, e) hx (by linarith [hr b hb]) hwb
      dsimp only at he
      have hpos := hlampos b hb w (by linarith)
      simp only [hwb, false_and, ne_eq, not_false_eq_true, true_and, false_or]
      rw [he, ← mul_sub, abs_mul, abs_of_pos hpos]
      refine ⟨fun h => ?_, fun h => by rw [h, sub_self, abs_zero, mul_zero]; linarith⟩
      have h' : |(lab b w a : ℝ) + 1 - c.2| < 1 / 2 := by nlinarith
      rw [hi, abs_lt] at h'
      have h1 : ((lab b w a : ℤ) : ℝ) - (i : ℤ) < (1 : ℤ) := by push_cast; linarith
      have h2 : ((i : ℤ) : ℝ) - (lab b w a : ℤ) < (1 : ℤ) := by push_cast; linarith
      rw [← Int.cast_sub, Int.cast_lt] at h1 h2
      rw [hi]
      exact_mod_cast (show ((lab b w a : ℕ) : ℤ) + 1 = i + 1 by omega)
  -- parameters over an inner point of coincidence
  have hbin : ∀ b ∈ B', ‖b‖ < 1 → ∀ c ∈ C b, ∃ (m : ℕ) (ρ : ℝ) (ψ : ℂ → ℂ × S × ℝ),
      0 < m ∧ 0 < ρ ∧ ρ ^ m ≤ r b / 4 ∧ ContinuousOn ψ (closedBall 0 ρ) ∧
      InjOn ψ (closedBall 0 ρ) ∧ ψ 0 = (b, c) ∧
      (∀ z ∈ closedBall 0 ρ, ψ z ∈ XS ∧ (ψ z).1 = b + z ^ m ∧ ‖b + z ^ m‖ < 1) ∧
      (∀ x ∈ XS, dist x.1 b ≤ ρ ^ m → (x.1 = b ∧ x.2 = c ∨
          x.1 ≠ b ∧ (lab b x.1 x.2.1 : ℝ) + 1 = c.2) →
        ∃ z ∈ closedBall 0 ρ, ψ z = x) ∧
      ∀ z ∈ closedBall 0 ρ, (b + z ^ m = b ∧ (ψ z).2 = c) ∨
        (b + z ^ m ≠ b ∧ (lab b (b + z ^ m) (ψ z).2.1 : ℝ) + 1 = c.2) := by
    intro b hb hlt c hc
    obtain ⟨m, φ, hm, hφc, hφ0, hφi, hφ1, hφ2⟩ := hin b hb hlt c hc
    set ρ := min (1 / 2) (r b / 4)
    have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith [hr b hb])
    have hρm : ρ ^ m ≤ r b / 4 :=
      (pow_le_of_le_one hρ0.le (by linarith [min_le_left (1 / 2 : ℝ) (r b / 4)]) hm.ne').trans
        (min_le_right _ _)
    have hin' : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖z‖ ^ m < r b ∧ dist (b + z ^ m) b < r b := by
      intro z hz
      have h : ‖z‖ ^ m ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) m
      rw [dist_eq, add_sub_cancel_left, norm_pow]
      constructor <;> linarith [hr b hb]
    have hnorm : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖b + z ^ m‖ < 1 := fun z hz => by
      have h1 := (hin' z hz).2
      rw [dist_eq, add_sub_cancel_left] at h1
      linarith [norm_add_le b (z ^ m), hrδ b hb, hδin b hb hlt]
    set ψ : ℂ → ℂ × S × ℝ := fun z => (b + z ^ m, φ z, lam b (b + z ^ m) * c.2)
    have hψ0 : ψ 0 = (b, c) := by simp [ψ, zero_pow hm.ne', hlam1, hφ0]
    have hne : ∀ z : ℂ, z ≠ 0 → b + z ^ m ≠ b := fun z hz h =>
      hz (by simpa [pow_eq_zero_iff hm.ne'] using h)
    refine ⟨m, ρ, ψ, hm, hρ0, hρm, ?_, fun z hz z' hz' h => ?_, hψ0, fun z hz => ?_,
      fun x hx hd hcase => ?_, fun z hz => ?_⟩
    · have h : Continuous fun z : ℂ => b + z ^ m := by fun_prop
      exact h.continuousOn.prodMk ((hφc.mono fun z hz => (hin' z hz).1).prodMk
        (((hlamc b).comp h).continuousOn.mul continuousOn_const))
    · simp only [ψ, Prod.mk.injEq] at h
      exact hφi (hin' z hz).1 (hin' z' hz').1 (Prod.ext h.1 h.2.1)
    · refine ⟨?_, rfl, hnorm z hz⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [hψ0]
        exact .inr ⟨hb, hc⟩
      · obtain ⟨h1, h2⟩ := hφ1 z hz0 (hin' z hz).1
        have hzD : b + z ^ m ∈ D := mem_closedBall_zero_iff.2 (hnorm z hz).le
        refine .inl ⟨⟨⟨hzD, hnb b hb _ ⟨mem_ball.2 ?_, hzD⟩ (hne z hz0)⟩, h1⟩, ?_⟩
        · linarith [(hin' z hz).2, hrδ b hb]
        · rw [hE b hb _ (hin' z hz).2, h2]
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, mem_closedBall_self hρ0.le, hψ0.trans (Prod.ext h1.symm h2.symm)⟩
      · obtain ⟨hg, he⟩ := hnear b hb x hx (by linarith [hr b hb]) h1
        obtain ⟨z, -, hz⟩ := hφ2 _ hg h2
        simp only [Prod.mk.injEq] at hz
        refine ⟨z, mem_closedBall_zero_iff.2 (le_of_pow_le_pow_left₀ hm.ne' hρ0.le ?_), ?_⟩
        · rwa [← hz.1, dist_eq, add_sub_cancel_left, norm_pow] at hd
        · refine Prod.ext hz.1 (Prod.ext hz.2 ?_)
          show lam b (b + z ^ m) * c.2 = x.2.2
          rw [he, h2, hz.1]
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact .inl ⟨by simp [zero_pow hm.ne'], by rw [hψ0]⟩
      · exact .inr ⟨hne z hz0, (hφ1 z hz0 (hin' z hz).1).2⟩
  -- sections over a point of coincidence on the circle
  have hbci : ∀ b ∈ B', ‖b‖ = 1 → ∀ c ∈ C b, ∃ P : ℂ → ℂ × S × ℝ,
      ContinuousOn P (ball b (r b) ∩ D) ∧ P b = (b, c) ∧
      (∀ w ∈ ball b (r b) ∩ D, P w ∈ XS ∧ (P w).1 = w ∧
        (w = b ∧ (P w).2 = c ∨ w ≠ b ∧ (lab b w (P w).2.1 : ℝ) + 1 = c.2)) ∧
      ∀ x ∈ XS, x.1 ∈ ball b (r b) ∩ D → (x.1 = b ∧ x.2 = c ∨
          x.1 ≠ b ∧ (lab b x.1 x.2.1 : ℝ) + 1 = c.2) → P x.1 = x := by
    intro b hb heq c hc
    obtain ⟨σ, hσc, hσ0, hσ1, hσ2⟩ := (hci b hb heq).2 c hc
    set P : ℂ → ℂ × S × ℝ := fun w => (w, σ w, lam b w * c.2)
    have hP0 : P b = (b, c) := by simp [P, hlam1, hσ0]
    refine ⟨P, continuousOn_id.prodMk (hσc.prodMk ((hlamc b).continuousOn.mul continuousOn_const)),
      hP0, fun w hw => ?_, fun x hx hx1 hcase => ?_⟩
    · rcases eq_or_ne w b with rfl | hwb
      · rw [hP0]
        exact ⟨.inr ⟨hb, hc⟩, rfl, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨h1, h2⟩ := hσ1 w ⟨hw, hwb⟩
        refine ⟨.inl ⟨⟨⟨hw.2, hnb b hb w ⟨mem_ball.2 ?_, hw.2⟩ hwb⟩, h1⟩, ?_⟩, rfl,
          .inr ⟨hwb, h2⟩⟩
        · linarith [mem_ball.1 hw.1, hrδ b hb]
        · rw [hE b hb _ (mem_ball.1 hw.1), h2]
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, hP0]
        exact Prod.ext h1.symm h2.symm
      · obtain ⟨hg, he⟩ := hnear b hb x hx (mem_ball.1 hx1.1) h1
        refine Prod.ext rfl (Prod.ext (hσ2 _ hg h2) ?_)
        show lam b x.1 * c.2 = x.2.2
        rw [he, h2]
  -- the parameters of the space
  have hpar : HasBranchedParameters π := by
    refine ⟨hπc, fun x => mem_closedBall_zero_iff.1 (hπD x), ?_, ?_⟩
    · rintro ⟨⟨w, c⟩, hx⟩ (hlt : ‖w‖ < 1)
      by_cases hwB : w ∈ B
      · obtain ⟨hb, hc⟩ := hx.resolve_left fun h => h.1.1.2 hwB
        obtain ⟨m, ρ, ψ, hm, hρ, hρr, hψc, hψi, hψ0, hψX, hψs, hψf⟩ := hbin w hb hlt c hc
        let Ψ : ℂ → XS := fun z => if h : ψ z ∈ XS then ⟨ψ z, h⟩ else ⟨(w, c), hx⟩
        have hΨ : ∀ z ∈ closedBall (0 : ℂ) ρ, (Ψ z).1 = ψ z := fun z hz => by
          simp [Ψ, (hψX z hz).1]
        obtain ⟨ho, hiff⟩ := hopen w hb c hc (ρ ^ m) (by linarith [hr w hb])
        refine ⟨m, ρ, Ψ, hm, hρ, ?_, fun z hz z' hz' h => hψi hz hz'
          (by rw [← hΨ z hz, ← hΨ z' hz', h]), ?_, ?_, fun z hz => ?_⟩
        · rw [IsInducing.subtypeVal.continuousOn_iff]
          exact hψc.congr fun z hz => hΨ z hz
        · exact Subtype.ext ((hΨ 0 (mem_closedBall_self hρ.le)).trans hψ0)
        · convert ho using 1
          ext x
          refine ⟨?_, fun ⟨hd, hab⟩ => ?_⟩
          · rintro ⟨z, hz, rfl⟩
            have hz' := ball_subset_closedBall hz
            have hd : dist (Ψ z).1.1 w < ρ ^ m := by
              rw [hΨ z hz', (hψX z hz').2.1, dist_eq, add_sub_cancel_left, norm_pow]
              exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hz) (norm_nonneg z) hm.ne'
            refine ⟨hd, (hiff _ hd).2 ?_⟩
            rw [hΨ z hz', (hψX z hz').2.1]
            exact hψf z hz'
          · obtain ⟨z, hz, hzx⟩ := hψs x.1 x.2 hd.le ((hiff x hd).1 hab)
            refine ⟨z, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ m hρ.le ?_),
              Subtype.ext ((hΨ z hz).trans hzx)⟩
            rwa [← hzx, (hψX z hz).2.1, dist_eq, add_sub_cancel_left, norm_pow] at hd
        · have hz' := ball_subset_closedBall hz
          refine ⟨?_, (hψX z hz').2.2⟩
          show (Ψ z).1.1 = w + z ^ m
          rw [hΨ z hz', (hψX z hz').2.1]
      · obtain ⟨ρ, hρ, P, hsub, hP, hPc, hPs⟩ := hreg w ⟨mem_closedBall_zero_iff.2 hlt.le, hwB⟩
        have hwm : w ∈ ball w ρ ∩ D := ⟨mem_ball_self hρ, mem_closedBall_zero_iff.2 hlt.le⟩
        obtain ⟨i, hi, -⟩ := hPs (w, c) hx hwm
        set ρ' := min (ρ / 2) ((1 - ‖w‖) / 2)
        have hρ' : 0 < ρ' := lt_min (by positivity) (by linarith)
        have hmem : ∀ z ∈ closedBall (0 : ℂ) ρ', w + z ∈ ball w ρ ∩ D ∧ ‖w + z‖ < 1 := by
          intro z hz
          rw [mem_closedBall_zero_iff] at hz
          have h1 : ‖w + z‖ < 1 := by
            linarith [norm_add_le w z, min_le_right (ρ / 2) ((1 - ‖w‖) / 2)]
          refine ⟨⟨mem_ball.2 ?_, mem_closedBall_zero_iff.2 h1.le⟩, h1⟩
          rw [dist_eq, add_sub_cancel_left]
          linarith [min_le_left (ρ / 2) ((1 - ‖w‖) / 2)]
        let Ψ : ℂ → XS := fun z => if h : P i (w + z) ∈ XS then ⟨P i (w + z), h⟩ else ⟨(w, c), hx⟩
        have hΨ : ∀ z ∈ closedBall (0 : ℂ) ρ', (Ψ z).1 = P i (w + z) := fun z hz => by
          simp [Ψ, (hP i _ (hmem z hz).1).1]
        refine ⟨1, ρ', Ψ, one_pos, hρ', ?_, fun z hz z' hz' h => ?_, ?_, ?_, fun z hz => ?_⟩
        · rw [IsInducing.subtypeVal.continuousOn_iff]
          exact ((hPc i).comp (f := fun z : ℂ => w + z) (by fun_prop)
            fun z hz => (hmem z hz).1).congr hΨ
        · have h' := congrArg (fun x : XS => x.1.1) h
          simp only [hΨ z hz, hΨ z' hz', (hP i _ (hmem z hz).1).2, (hP i _ (hmem z' hz').1).2] at h'
          exact add_left_cancel h'
        · refine Subtype.ext ((hΨ 0 (mem_closedBall_self hρ'.le)).trans ?_)
          rw [add_zero, hi]
        · have himg : Ψ '' ball 0 ρ' = {x : XS | π x ∈ ball w ρ' ∧
              ∀ j, j ≠ i → (P j (π x)).2.1 ≠ x.1.2.1} := by
            ext x
            refine ⟨?_, fun ⟨hxb, hxn⟩ => ?_⟩
            · rintro ⟨z, hz, rfl⟩
              have hz' := ball_subset_closedBall hz
              have hπz : π (Ψ z) = w + z := by
                show (Ψ z).1.1 = _
                rw [hΨ z hz', (hP i _ (hmem z hz').1).2]
              refine ⟨by rw [hπz, mem_ball, dist_eq, add_sub_cancel_left]
                         exact mem_ball_zero_iff.1 hz, fun j hj he => hj ?_⟩
              rw [hπz, hΨ z hz'] at he
              obtain ⟨k, -, hk⟩ := hPs _ (hP i _ (hmem z hz').1).1
                (by rw [(hP i _ (hmem z hz').1).2]; exact (hmem z hz').1)
              rw [(hP i _ (hmem z hz').1).2] at hk
              rw [hk j he, hk i rfl]
            · set z := π x - w
              have hz : z ∈ ball (0 : ℂ) ρ' := mem_ball_zero_iff.2 (by rwa [← dist_eq])
              have hz' := ball_subset_closedBall hz
              have hwz : w + z = π x := add_sub_cancel _ _
              refine ⟨z, hz, Subtype.ext ((hΨ z hz').trans ?_)⟩
              obtain ⟨k, hk, -⟩ := hPs x.1 x.2 (show π x ∈ ball w ρ ∩ D from hwz ▸ (hmem z hz').1)
              have hki : k = i := by_contra fun hne => hxn k hne
                (congrArg (fun y : ℂ × S × ℝ => y.2.1) hk)
              rw [hwz, ← hki]
              exact hk
          have ho : IsOpen (π ⁻¹' ball w ρ') := isOpen_ball.preimage hπc
          rw [himg, isOpen_iff_mem_nhds]
          rintro x ⟨hxb, hxn⟩
          have hxm : π x ∈ ball w ρ ∩ D := by
            refine ⟨mem_ball.2 ?_, hπD x⟩
            linarith [mem_ball.1 hxb, min_le_left (ρ / 2) ((1 - ‖w‖) / 2)]
          refine inter_mem (ho.mem_nhds hxb) (eventually_all.2 fun j => ?_)
          by_cases hj : j = i
          · exact Eventually.of_forall fun _ h => absurd hj h
          have h1 : ContinuousAt (fun y : XS => ((P j (π y)).2.1, y.1.2.1)) x := by
            refine ContinuousAt.prodMk ?_ (by fun_prop)
            have h2 : ContinuousWithinAt (fun v => (P j v).2.1) (ball w ρ ∩ D) (π x) :=
              (continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt
                (hPc j _ hxm)
            refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, ?_⟩)
            filter_upwards [ho.mem_nhds hxb] with y hy
            refine ⟨mem_ball.2 ?_, hπD y⟩
            linarith [mem_ball.1 hy, min_le_left (ρ / 2) ((1 - ‖w‖) / 2)]
          exact (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds (hxn j hj))).mono
            fun y hy _ he => hy he
        · have hz' := ball_subset_closedBall hz
          refine ⟨?_, by rw [pow_one]; exact (hmem z hz').2⟩
          show (Ψ z).1.1 = w + z ^ 1
          rw [hΨ z hz', (hP i _ (hmem z hz').1).2, pow_one]
    · rintro ⟨⟨w, c⟩, hx⟩ (heq : ‖w‖ = 1)
      have hwD : w ∈ D := mem_closedBall_zero_iff.2 heq.le
      by_cases hwB : w ∈ B
      · obtain ⟨hb, hc⟩ := hx.resolve_left fun h => h.1.1.2 hwB
        obtain ⟨P, hPc, hP0, hP, hPs⟩ := hbci w hb heq c hc
        set ρ := r w / 4 with hρdef
        have hρ : 0 < ρ := by linarith [hr w hb, hρdef]
        have hsub : ball w ρ ∩ D ⊆ ball w (r w) ∩ D :=
          inter_subset_inter_left _ (ball_subset_ball (by linarith [hr w hb, hρdef]))
        let Ψ : ℂ → XS := fun v => if h : P v ∈ XS then ⟨P v, h⟩ else ⟨(w, c), hx⟩
        have hΨ : ∀ v ∈ ball w ρ ∩ D, (Ψ v).1 = P v := fun v hv => by
          simp [Ψ, (hP v (hsub hv)).1]
        have hπΨ : ∀ v ∈ ball w ρ ∩ D, π (Ψ v) = v := fun v hv => by
          show (Ψ v).1.1 = v
          rw [hΨ v hv, (hP v (hsub hv)).2.1]
        obtain ⟨ho, hiff⟩ := hopen w hb c hc ρ (by linarith [hr w hb, hρdef])
        refine ⟨ρ, Ψ, hρ, ?_, ?_, ?_, fun v hv => hπΨ v hv⟩
        · rw [IsInducing.subtypeVal.continuousOn_iff]
          exact (hPc.mono hsub).congr hΨ
        · exact Subtype.ext ((hΨ w ⟨mem_ball_self hρ, hwD⟩).trans hP0)
        · convert ho using 1
          ext x
          refine ⟨?_, fun ⟨hd, hab⟩ => ?_⟩
          · rintro ⟨v, hv, rfl⟩
            have hd : dist (Ψ v).1.1 w < ρ := by
              rw [show (Ψ v).1.1 = v from hπΨ v hv]
              exact hv.1
            refine ⟨hd, (hiff _ hd).2 ?_⟩
            rw [hΨ v hv, (hP v (hsub hv)).2.1]
            exact (hP v (hsub hv)).2.2
          · have hxm : x.1.1 ∈ ball w ρ ∩ D := ⟨hd, hπD x⟩
            exact ⟨x.1.1, hxm, Subtype.ext ((hΨ _ hxm).trans
              (hPs x.1 x.2 (hsub hxm) ((hiff x hd).1 hab)))⟩
      · obtain ⟨ρ, hρ, P, hsub, hP, hPc, hPs⟩ := hreg w ⟨hwD, hwB⟩
        have hwm : w ∈ ball w ρ ∩ D := ⟨mem_ball_self hρ, hwD⟩
        obtain ⟨i, hi, -⟩ := hPs (w, c) hx hwm
        let Ψ : ℂ → XS := fun v => if h : P i v ∈ XS then ⟨P i v, h⟩ else ⟨(w, c), hx⟩
        have hΨ : ∀ v ∈ ball w ρ ∩ D, (Ψ v).1 = P i v := fun v hv => by simp [Ψ, (hP i v hv).1]
        have hπΨ : ∀ v ∈ ball w ρ ∩ D, π (Ψ v) = v := fun v hv => by
          show (Ψ v).1.1 = v
          rw [hΨ v hv, (hP i v hv).2]
        refine ⟨ρ, Ψ, hρ, ?_, Subtype.ext ((hΨ w hwm).trans hi), ?_, fun v hv => hπΨ v hv⟩
        · rw [IsInducing.subtypeVal.continuousOn_iff]
          exact (hPc i).congr hΨ
        · have himg : Ψ '' (ball w ρ ∩ D) = {x : XS | π x ∈ ball w ρ ∧
              ∀ j, j ≠ i → (P j (π x)).2.1 ≠ x.1.2.1} := by
            ext x
            refine ⟨?_, fun ⟨hxb, hxn⟩ => ?_⟩
            · rintro ⟨v, hv, rfl⟩
              refine ⟨by rw [hπΨ v hv]; exact hv.1, fun j hj he => hj ?_⟩
              rw [hπΨ v hv, hΨ v hv] at he
              obtain ⟨k, -, hk⟩ := hPs _ (hP i v hv).1 (by rw [(hP i v hv).2]; exact hv)
              rw [(hP i v hv).2] at hk
              rw [hk j he, hk i rfl]
            · refine ⟨π x, ⟨hxb, hπD x⟩, Subtype.ext ((hΨ _ ⟨hxb, hπD x⟩).trans ?_)⟩
              obtain ⟨k, hk, -⟩ := hPs x.1 x.2 ⟨hxb, hπD x⟩
              have hki : k = i := by_contra fun hne => hxn k hne
                (congrArg (fun y : ℂ × S × ℝ => y.2.1) hk)
              rw [← hki]
              exact hk
          have ho : IsOpen (π ⁻¹' ball w ρ) := isOpen_ball.preimage hπc
          rw [himg, isOpen_iff_mem_nhds]
          rintro x ⟨hxb, hxn⟩
          refine inter_mem (ho.mem_nhds hxb) (eventually_all.2 fun j => ?_)
          by_cases hj : j = i
          · exact Eventually.of_forall fun _ h => absurd hj h
          have h1 : ContinuousAt (fun y : XS => ((P j (π y)).2.1, y.1.2.1)) x := by
            refine ContinuousAt.prodMk ?_ (by fun_prop)
            have h2 : ContinuousWithinAt (fun v => (P j v).2.1) (ball w ρ ∩ D) (π x) :=
              (continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt
                (hPc j _ ⟨hxb, hπD x⟩)
            refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, ?_⟩)
            filter_upwards [ho.mem_nhds hxb] with y hy
            exact ⟨hy, hπD y⟩
          exact (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds (hxn j hj))).mono
            fun y hy _ he => hy he
  -- compactness
  have hloc : ∀ w ∈ D, ∃ K ∈ 𝓝[D] w, ∃ M : Set (ℂ × S × ℝ),
      IsCompact M ∧ M ⊆ XS ∧ ∀ x ∈ XS, x.1 ∈ K → x ∈ M := by
    intro w hwD
    by_cases hwB : w ∈ B
    · have hb : w ∈ B' := ⟨hwB, hwD⟩
      have : Finite (C w) := (hCf w hb).to_subtype
      have hcase : ∀ x ∈ XS, dist x.1 w < r w → ∃ c ∈ C w, (x.1 = w ∧ x.2 = c) ∨
          (x.1 ≠ w ∧ (lab w x.1 x.2.1 : ℝ) + 1 = c.2) := fun x hx hd => by
        by_cases hxw : x.1 = w
        · rcases hx with ⟨hxG, -⟩ | ⟨-, h⟩
          · exact absurd (hxw ▸ hwB) hxG.1.2
          · exact ⟨x.2, hxw ▸ h, .inl ⟨hxw, rfl⟩⟩
        · obtain ⟨c, hc, hc'⟩ := hCex w hb _ (hnear w hb x hx hd hxw).1
          exact ⟨c, hc, .inr ⟨hxw, hc'.symm⟩⟩
      rcases (mem_closedBall_zero_iff.1 hwD).lt_or_eq with hlt | heq
      · choose m ρ ψ hm hρ hρr hψc _ _ hψX hψs _ using fun c : C w => hbin w hb hlt c c.2
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r w ∧ ∀ c, t ≤ ρ c ^ m c :=
          nhdsWithin_le_nhds ((eventually_lt_nhds (hr w hb)).and
            (eventually_all.2 fun c => eventually_le_nhds (pow_pos (hρ c) _)))
        obtain ⟨t, ht0, htr, ht⟩ := (eventually_mem_nhdsWithin.and hev).exists
        refine ⟨closedBall w t, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds w ht0),
          ⋃ c, ψ c '' closedBall 0 (ρ c), isCompact_iUnion fun c =>
            (isCompact_closedBall _ _).image_of_continuousOn (hψc c),
          iUnion_subset fun c => image_subset_iff.2 fun z hz => (hψX c z hz).1, fun x hx hxK => ?_⟩
        have hxt : dist x.1 w ≤ t := hxK
        obtain ⟨c, hc, hcase'⟩ := hcase x hx (hxt.trans_lt htr)
        obtain ⟨z, hz, hzx⟩ := hψs ⟨c, hc⟩ x hx (hxt.trans (ht _)) hcase'
        exact mem_iUnion.2 ⟨_, z, hz, hzx⟩
      · choose P hPc _ hP hPs using fun c : C w => hbci w hb heq c c.2
        set t := r w / 2 with htdef
        have hsub : closedBall w t ∩ D ⊆ ball w (r w) ∩ D :=
          inter_subset_inter_left _ (closedBall_subset_ball (by linarith [hr w hb, htdef]))
        refine ⟨closedBall w t ∩ D, inter_mem (mem_nhdsWithin_of_mem_nhds
          (closedBall_mem_nhds w (by linarith [hr w hb, htdef]))) self_mem_nhdsWithin,
          ⋃ c, P c '' (closedBall w t ∩ D), isCompact_iUnion fun c =>
            ((isCompact_closedBall _ _).inter_right isClosed_closedBall).image_of_continuousOn
              ((hPc c).mono hsub),
          iUnion_subset fun c => image_subset_iff.2 fun v hv => (hP c v (hsub hv)).1,
          fun x hx hxK => ?_⟩
        obtain ⟨c, hc, hcase'⟩ := hcase x hx (hsub hxK).1
        exact mem_iUnion.2 ⟨⟨c, hc⟩, x.1, hxK, hPs _ x hx (hsub hxK) hcase'⟩
    · obtain ⟨ρ, hρ, P, -, hP, hPc, hPs⟩ := hreg w ⟨hwD, hwB⟩
      have hsub : closedBall w (ρ / 2) ∩ D ⊆ ball w ρ ∩ D :=
        inter_subset_inter_left _ (closedBall_subset_ball (by linarith))
      refine ⟨closedBall w (ρ / 2) ∩ D, inter_mem (mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds w (by linarith))) self_mem_nhdsWithin,
        ⋃ i, P i '' (closedBall w (ρ / 2) ∩ D), isCompact_iUnion fun i =>
          ((isCompact_closedBall _ _).inter_right isClosed_closedBall).image_of_continuousOn
            ((hPc i).mono hsub),
        iUnion_subset fun i => image_subset_iff.2 fun v hv => (hP i v (hsub hv)).1,
        fun x hx hxK => ?_⟩
      obtain ⟨i, hi, -⟩ := hPs x hx (hsub hxK)
      exact mem_iUnion.2 ⟨i, x.1, hxK, hi⟩
  choose! K hK M hM hMX hKM using hloc
  obtain ⟨t, htD, htK⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_nhdsWithin_subcover K
    fun w hw => hK w hw
  have hXc : IsCompact XS := by
    have h : XS = ⋃ w ∈ t, M w := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun w hw => hMX w (htD w hw))
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (htK (hπD ⟨x, hx⟩))
      exact mem_biUnion hw (hKM w (htD w hw) x hx hxw)
    rw [h]
    exact t.isCompact_biUnion fun w hw => hM w (htD w hw)
  refine ⟨XS, inferInstance, π, fun x => x.1.2.1, inferInstance,
    isCompact_iff_compactSpace.1 hXc, hpar,
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val), fun w hwD a => ?_,
    fun w hwD hw => ?_⟩
  · by_cases hwB : w ∈ B
    · rw [hC w ⟨hwB, hwD⟩]
      refine ⟨fun ⟨e, he⟩ => ⟨⟨(w, a, e), .inr ⟨⟨hwB, hwD⟩, he⟩⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨⟨⟨v, a', e⟩, hx⟩, (rfl : v = w), (rfl : a' = a)⟩
      exact ⟨e, (hx.resolve_left fun h => h.1.1.2 hwB).2⟩
    · refine ⟨fun ha => ⟨⟨(w, a, E (w, a)), .inl ⟨⟨⟨hwD, hwB⟩, ha⟩, rfl⟩⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨⟨⟨v, a', e⟩, hx⟩, (rfl : v = w), (rfl : a' = a)⟩
      exact (hx.resolve_right fun h => hwB h.1.1).1.2
  · by_cases hwB : w ∈ B
    · have hb : w ∈ B' := ⟨hwB, hwD⟩
      obtain ⟨s, hs, hsv⟩ := (hci w hb (hw.resolve_left (not_not_intro hwB))).1
      have hmem : ∀ c : s, (w, c.1) ∈ XS := fun c => .inr ⟨hb, hs ▸ c.2⟩
      refine ⟨s.attach.map ⟨fun c => ⟨(w, c.1), hmem c⟩, fun c c' h =>
        Subtype.ext (congrArg (fun y : XS => y.1.2) h)⟩, fun q => ?_, ?_⟩
      · simp only [Finset.mem_map, Finset.mem_attach, true_and]
        refine ⟨fun ⟨c, hc⟩ => hc ▸ rfl, ?_⟩
        obtain ⟨⟨v, c⟩, hx⟩ := q
        rintro (rfl : v = w)
        have hc : c ∈ s := by
          rw [← Finset.mem_coe, hs]
          exact (hx.resolve_left fun h => h.1.1.2 hwB).2
        exact ⟨⟨c, hc⟩, rfl⟩
      · rw [hsv, Finset.map_val, Multiset.map_map]
        exact (Multiset.attach_map_val' s.val Prod.fst).symm
    · set s₀ := (points (F w)).toFinset
      have hmem : ∀ c : s₀, (w, c.1, E (w, c.1)) ∈ XS := fun c =>
        .inl ⟨⟨⟨hwD, hwB⟩, Multiset.mem_toFinset.1 c.2⟩, rfl⟩
      refine ⟨s₀.attach.map ⟨fun c => ⟨(w, c.1, E (w, c.1)), hmem c⟩, fun c c' h =>
        Subtype.ext (congrArg (fun y : XS => y.1.2.1) h)⟩, fun q => ?_, ?_⟩
      · simp only [Finset.mem_map, Finset.mem_attach, true_and]
        refine ⟨fun ⟨c, hc⟩ => hc ▸ rfl, ?_⟩
        obtain ⟨⟨v, a, e⟩, hx⟩ := q
        rintro (rfl : v = w)
        obtain ⟨hxG, hxE⟩ := hx.resolve_right fun h => hwB h.1.1
        exact ⟨⟨a, Multiset.mem_toFinset.2 hxG.2⟩,
          Subtype.ext (Prod.ext rfl (Prod.ext rfl hxE.symm))⟩
      · rw [Finset.map_val, Multiset.map_map]
        show points (F w) = s₀.attach.val.map fun c => (c.1 : S)
        rw [Finset.attach_val]
        refine ((hn w hwD hwB).dedup.symm.trans ?_)
        rw [← Multiset.toFinset_val]
        exact (Multiset.attach_map_val s₀.val).symm

end SymmetricProductSpace

end
