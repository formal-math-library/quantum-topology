/-
The complement of crossed surfaces retracts by homotopy into a compact set.
-/
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Mathlib.Analysis.Complex.Basic

/-!
# Finite generation for the complement of crossed surfaces

Let `S` be compact and in coordinates `ℂ × ℂ` round each of its points either a plane `z = 0` or
two crossed planes `z w = 0`.  Pushing `z`, and at a crossing `w`, radially away from zero moves
the complement of `S` by a homotopy inside it off a neighbourhood of the point, so finitely many
pushes move it off a neighbourhood of `S`.  A complement with a map into a compact set homotopic to
the identity has finitely generated fundamental group.

## Main results

* `SimplyConnectedFour.exists_homotopic_avoid`: the pushes off a neighbourhood of `S`.
* `SimplyConnectedFour.fg_fundamentalGroup_compl_of_homotopic`: finite generation.
-/

open Set Topology Filter Metric unitInterval

noncomputable section

namespace SimplyConnectedFour

/-- One near zero and zero from radius two on. -/
def spread (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

variable {E : Type*} [NormedAddCommGroup E]

/-- The factor which pushes a vector out to radius `t / 2`. -/
def pushScale (t : ℝ) (z : E) : ℝ := max 1 (t / (2 * ‖z‖))

/-- The push at the origin of a plane (`c = 0`) or of a crossing (`c = 1`) at time `s`. -/
def cornerPush (c s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (pushScale (s * spread ‖p.2‖) p.1 • p.1, pushScale (s * c * spread ‖p.1‖) p.2 • p.2)

theorem spread_mem (r : ℝ) : spread r ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem pushScale_zero (z : E) : pushScale 0 z = 1 := by simp [pushScale]

theorem pushScale_eq_one {t : ℝ} {z : E} (ht : t ≤ 1) (hz : 1 / 2 ≤ ‖z‖) : pushScale t z = 1 :=
  max_eq_left ((div_le_one (by linarith)).2 (by linarith))

theorem pushScale_pos (t : ℝ) (z : E) : 0 < pushScale t z :=
  lt_max_of_lt_left one_pos

theorem norm_pushScale_smul [NormedSpace ℝ E] {t : ℝ} {z : E} (hz : z ≠ 0) :
    ‖pushScale t z • z‖ = max ‖z‖ (t / 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pushScale_pos t z), pushScale,
    max_mul_of_nonneg _ _ hn.le, one_mul]
  congr 1
  field_simp

theorem continuous_spread : Continuous spread :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

variable {M : Type*} [TopologicalSpace M] {S : Set M} {c : ℝ} {e : ℂ × ℂ → M}

/-- A chart centred at a point of `S`, a plane for `c = 0`, two crossed planes for `c = 1`. -/
structure IsCornerChart (S : Set M) (c : ℝ) (e : ℂ × ℂ → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  eq_zero_or_one : c = 0 ∨ c = 1
  mem_iff : ∀ p, e p ∈ S ↔ p.1 = 0 ∨ (c = 1 ∧ p.2 = 0)

/-- A homotopy inside the complement of `S` which creates no new limit point in `S` and has none
in `W`. -/
structure IsPush (S W : Set M) (f : C(↥Sᶜ, ↥Sᶜ)) : Prop where
  homotopic : (ContinuousMap.id ↥Sᶜ).Homotopic f
  exists_nhds : ∀ y ∈ S, ∀ O ∈ 𝓝 y, ∃ O' ∈ 𝓝 y, ∀ x, (f x : M) ∈ O' → (x : M) ∈ O
  exists_avoid : ∀ y ∈ W ∩ S, ∃ O' ∈ 𝓝 y, ∀ x, (f x : M) ∉ O'

theorem isPush_id : IsPush S ∅ (ContinuousMap.id ↥Sᶜ) :=
  ⟨ContinuousMap.Homotopic.refl _, fun _ _ O hO => ⟨O, hO, fun _ h => h⟩, fun _ h => h.1.elim⟩

theorem IsPush.comp {W W' : Set M} {f g : C(↥Sᶜ, ↥Sᶜ)} (hg : IsPush S W' g) (hf : IsPush S W f) :
    IsPush S (W ∪ W') (g.comp f) := by
  refine ⟨?_, fun y hy O hO => ?_, ?_⟩
  · simpa using hg.homotopic.comp hf.homotopic
  · obtain ⟨O₁, hO₁, h₁⟩ := hf.exists_nhds y hy O hO
    obtain ⟨O₂, hO₂, h₂⟩ := hg.exists_nhds y hy O₁ hO₁
    exact ⟨O₂, hO₂, fun x hx => h₁ x (h₂ _ hx)⟩
  · rintro y ⟨hy | hy, hyS⟩
    · obtain ⟨O₁, hO₁, h₁⟩ := hf.exists_avoid y ⟨hy, hyS⟩
      obtain ⟨O₂, hO₂, h₂⟩ := hg.exists_nhds y hyS O₁ hO₁
      exact ⟨O₂, hO₂, fun x hx => h₁ x (h₂ _ hx)⟩
    · obtain ⟨O', hO', h'⟩ := hg.exists_avoid y ⟨hy, hyS⟩
      exact ⟨O', hO', fun x => h' _⟩

/-- Where the push moves points. -/
def pushSupport : Set (ℂ × ℂ) := closedBall 0 2 ×ˢ closedBall 0 2

theorem cornerPush_eq_self (hc : c = 0 ∨ c = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℂ × ℂ}
    (hp : p ∉ pushSupport) : cornerPush c s p = p := by
  have h0 : ∀ {r : ℝ}, 2 < r → spread r = 0 := fun {r} hr =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have h1 : ∀ r, s * spread r ≤ 1 := fun r =>
    mul_le_one₀ hs.2 (spread_mem r).1 (spread_mem r).2
  have hc1 : ∀ r, s * c * spread r ≤ 1 := fun r => by
    rcases hc with rfl | rfl
    · simp
    · simpa using h1 r
  simp only [pushSupport, mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
  rcases hp with h | h
  · simp [cornerPush, h0 h, pushScale_zero, pushScale_eq_one (h1 _) (by linarith : 1 / 2 ≤ ‖p.1‖)]
  · simp [cornerPush, h0 h, pushScale_zero, pushScale_eq_one (hc1 _) (by linarith : 1 / 2 ≤ ‖p.2‖)]

theorem cornerPush_notMem (h : IsCornerChart S c e) (s : ℝ) {p : ℂ × ℂ} (hp : e p ∉ S) :
    e (cornerPush c s p) ∉ S := by
  rw [h.mem_iff] at hp ⊢
  simpa [cornerPush, (pushScale_pos _ _).ne'] using hp

theorem continuousOn_cornerPush (h : IsCornerChart S c e) :
    ContinuousOn (fun q : ℝ × (ℂ × ℂ) => cornerPush c q.1 q.2) {q | e q.2 ∉ S} := by
  have hz : ∀ q ∈ {q : ℝ × (ℂ × ℂ) | e q.2 ∉ S}, 2 * ‖q.2.1‖ ≠ 0 := fun q hq =>
    mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 fun h0 => hq ((h.mem_iff _).2 (Or.inl h0)))
  have hsp : Continuous fun q : ℝ × (ℂ × ℂ) => q.1 * spread ‖q.2.2‖ :=
    continuous_fst.mul (continuous_spread.comp (continuous_snd.comp continuous_snd).norm)
  refine ((continuousOn_const.sup (hsp.continuousOn.div
    (by fun_prop : Continuous fun q : ℝ × (ℂ × ℂ) => 2 * ‖q.2.1‖).continuousOn hz)).smul
      (continuous_fst.comp continuous_snd).continuousOn).prodMk ?_
  rcases h.eq_zero_or_one with rfl | rfl
  · simpa [pushScale_zero, Function.comp_def] using
      (continuous_snd.comp continuous_snd).continuousOn
  · have hw : ∀ q ∈ {q : ℝ × (ℂ × ℂ) | e q.2 ∉ S}, 2 * ‖q.2.2‖ ≠ 0 := fun q hq =>
      mul_ne_zero two_ne_zero
        (norm_ne_zero_iff.2 fun h0 => hq ((h.mem_iff _).2 (Or.inr ⟨rfl, h0⟩)))
    exact (continuousOn_const.sup (((continuous_fst.mul continuous_const).mul
      (continuous_spread.comp (continuous_fst.comp continuous_snd).norm)).continuousOn.div
        (by fun_prop : Continuous fun q : ℝ × (ℂ × ℂ) => 2 * ‖q.2.2‖).continuousOn hw)).smul
          (continuous_snd.comp continuous_snd).continuousOn

/-- Near the planes the push moves only away from them. -/
theorem cornerPush_near (hc : c = 0 ∨ c = 1) {p : ℂ × ℂ} (hz : p.1 ≠ 0)
    (h : ‖(cornerPush c 1 p).1‖ < 1 / 2) :
    (cornerPush c 1 p).2 = p.2 ∧ ‖p.1‖ ≤ ‖(cornerPush c 1 p).1‖ ∧ 1 ≤ ‖p.2‖ := by
  simp only [cornerPush, one_mul] at h ⊢
  rw [norm_pushScale_smul hz, max_lt_iff] at h
  have hw : 1 ≤ ‖p.2‖ := by
    by_contra! hw
    have : spread ‖p.2‖ = 1 := by
      rw [spread, min_eq_left (by linarith), max_eq_right zero_le_one]
    linarith [h.2]
  rw [norm_pushScale_smul hz, pushScale_eq_one ?_ (by linarith), one_smul]
  · exact ⟨rfl, le_max_left _ _, hw⟩
  · rcases hc with rfl | rfl
    · simp
    · simpa using (spread_mem _).2

/-- Swapping the factors of the push at a crossing. -/
theorem cornerPush_swap (s : ℝ) (p : ℂ × ℂ) :
    cornerPush 1 s p.swap = (cornerPush 1 s p).swap := by
  simp [cornerPush]

/-- **The push at one point.** -/
theorem exists_isPush [T2Space M] (h : IsCornerChart S c e) :
    ∃ f, IsPush S (e '' (ball 0 (1 / 2) ×ˢ ball 0 1)) f := by
  classical
  have he := h.isOpenEmbedding
  set T : OpenPartialHomeomorph (ℂ × ℂ) M := he.toOpenPartialHomeomorph e
  have hT : ∀ p, T.symm (e p) = p := fun p => he.toOpenPartialHomeomorph_left_inv e
  have hclosed : IsClosed (e '' pushSupport) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image he.continuous).isClosed
  let F : I × ↥Sᶜ → M := fun q =>
    if (q.2 : M) ∈ range e then e (cornerPush c q.1 (T.symm q.2)) else q.2
  have hF : ∀ (s : I) (p : ℂ × ℂ) (hp : e p ∈ Sᶜ),
      F (s, ⟨e p, hp⟩) = e (cornerPush c s p) := fun s p hp => by
    simp only [F, if_pos (mem_range_self p), hT]
  have hout : ∀ q : I × ↥Sᶜ, (q.2 : M) ∉ e '' pushSupport → F q = q.2 := by
    rintro ⟨s, x, hx⟩ hxs
    by_cases hr : x ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      rw [hF, cornerPush_eq_self h.eq_zero_or_one s.2 fun hp => hxs (mem_image_of_mem e hp)]
    · simp only [F, if_neg hr]
  have hmem : ∀ q, F q ∈ Sᶜ := by
    rintro ⟨s, x, hx⟩
    by_cases hr : x ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      rw [hF]
      exact cornerPush_notMem h _ hx
    · simp only [F, if_neg hr]
      exact hx
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hr : (q.2 : M) ∈ range e
    · have hev : {q' : I × ↥Sᶜ | (q'.2 : M) ∈ range e} ∈ 𝓝 q :=
        (he.isOpen_range.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hr
      refine ContinuousAt.congr ?_ (eventually_of_mem hev fun q' hq' => (if_pos hq').symm)
      refine ContinuousOn.continuousAt ?_ hev
      refine he.continuous.comp_continuousOn ((continuousOn_cornerPush h).comp
        (f := fun q' : I × ↥Sᶜ => ((q'.1 : ℝ), T.symm (q'.2 : M))) ?_ ?_)
      · refine (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (T.continuousOn_symm.comp (continuous_subtype_val.comp continuous_snd).continuousOn ?_)
        intro q' hq'
        simpa [T, image_univ] using hq'
      · intro q' hq'
        obtain ⟨p, hp⟩ := hq'
        show e (T.symm (q'.2 : M)) ∉ S
        rw [← hp, hT, hp]
        exact q'.2.2
    · refine ContinuousAt.congr (continuous_subtype_val.comp continuous_snd).continuousAt
        (eventually_of_mem ((hclosed.isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_snd)).mem_nhds fun hq => hr
            (image_subset_range _ _ hq)) fun q' hq' => (hout q' hq').symm)
  let f : C(↥Sᶜ, ↥Sᶜ) := ⟨fun x => ⟨F (1, x), hmem _⟩,
    (hFc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hhom : (ContinuousMap.id ↥Sᶜ).Homotopic f := ⟨{
    toFun := fun q => ⟨F q, hmem q⟩
    continuous_toFun := hFc.subtype_mk _
    map_zero_left := fun x => Subtype.ext <| by
      show F (0, x) = x
      by_cases hr : (x : M) ∈ range e
      · obtain ⟨p, hp⟩ := hr
        rw [show x = ⟨e p, hp ▸ x.2⟩ from Subtype.ext hp.symm, hF]
        simp [cornerPush, pushScale_zero]
      · simp only [F, if_neg hr]
    map_one_left := fun _ => rfl }⟩
  -- a point of the image in a small product is the image of a point in it
  have key : ∀ (r : ℝ), r ≤ 1 / 2 → ∀ (N : Set ℂ) (x : ↥Sᶜ),
      F (1, x) ∈ e '' (ball 0 r ×ˢ N) → (x : M) ∈ e '' (ball 0 r ×ˢ (N \ ball 0 1)) := by
    rintro r hr N x ⟨p', ⟨hp1, hp2⟩, hp'⟩
    by_cases hxr : (x : M) ∈ range e
    · obtain ⟨x, hx⟩ := x
      obtain ⟨p, rfl⟩ := hxr
      rw [hF] at hp'
      obtain rfl := he.injective hp'
      rw [mem_ball_zero_iff] at hp1
      obtain ⟨h1, h2, h3⟩ := cornerPush_near h.eq_zero_or_one
        (fun h0 => hx ((h.mem_iff _).2 (Or.inl h0))) (hp1.trans_le hr)
      exact ⟨p, ⟨mem_ball_zero_iff.2 (h2.trans_lt hp1), h1 ▸ hp2,
        fun hb => not_lt.2 h3 (mem_ball_zero_iff.1 hb)⟩, rfl⟩
    · exact absurd ⟨p', hp'.trans (if_neg hxr)⟩ hxr
  refine ⟨f, hhom, fun y hy O hO => ?_, ?_⟩
  · by_cases hys : y ∈ e '' pushSupport
    · obtain ⟨⟨z₀, w₀⟩, -, rfl⟩ := hys
      have hpre : e ⁻¹' O ∈ 𝓝 (z₀, w₀) := he.continuous.continuousAt.preimage_mem_nhds hO
      rw [nhds_prod_eq, mem_prod_iff] at hpre
      obtain ⟨P, hP, N, hN, hPN⟩ := hpre
      obtain ⟨r, hr, hrP⟩ := Metric.mem_nhds_iff.1 hP
      obtain ⟨r', hr', hrN⟩ := Metric.mem_nhds_iff.1 hN
      rcases (h.mem_iff _).1 hy with h0 | ⟨rfl, h0⟩
      · obtain rfl : z₀ = 0 := h0
        refine ⟨e '' (ball 0 (min r (1 / 2)) ×ˢ N), he.isOpenMap.image_mem_nhds
          (prod_mem_nhds (ball_mem_nhds _ (lt_min hr one_half_pos)) hN), fun x hx => ?_⟩
        obtain ⟨p, ⟨hp1, hp2, -⟩, hp⟩ := key _ (min_le_right _ _) N x hx
        exact hp ▸ hPN ⟨hrP (ball_subset_ball (min_le_left _ _) hp1), hp2⟩
      · obtain rfl : w₀ = 0 := h0
        refine ⟨e '' (P ×ˢ ball 0 (min r' (1 / 2))), he.isOpenMap.image_mem_nhds
          (prod_mem_nhds hP (ball_mem_nhds _ (lt_min hr' one_half_pos))), fun x hx => ?_⟩
        obtain ⟨p', ⟨hp1, hp2⟩, hp'⟩ := hx
        by_cases hxr : (x : M) ∈ range e
        · obtain ⟨x, hx'⟩ := x
          obtain ⟨p, rfl⟩ := hxr
          obtain rfl := he.injective (hp'.trans (hF 1 p _))
          rw [mem_ball_zero_iff] at hp2
          obtain ⟨h1, h2, -⟩ := cornerPush_near (c := 1) (Or.inr rfl) (p := p.swap)
            (fun h0 => hx' ((h.mem_iff _).2 (Or.inr ⟨rfl, h0⟩)))
            (by rw [cornerPush_swap]; exact hp2.trans_le (min_le_right _ _))
          rw [cornerPush_swap] at h1 h2
          show e p ∈ O
          refine hPN ⟨(show (cornerPush 1 1 p).1 = p.1 from h1) ▸ hp1, hrN ?_⟩
          exact mem_ball_zero_iff.2 ((h2.trans_lt hp2).trans_le (min_le_left _ _))
        · exact absurd ⟨p', hp'.trans (if_neg hxr)⟩ hxr
    · refine ⟨O \ e '' pushSupport, sdiff_mem hO (hclosed.isOpen_compl.mem_nhds hys),
        fun x hx => ?_⟩
      by_cases hxs : (x : M) ∈ e '' pushSupport
      · obtain ⟨x, hx'⟩ := x
        obtain ⟨p, hp, rfl⟩ := hxs
        refine (hx.2 ?_).elim
        show F (1, _) ∈ _
        rw [hF]
        by_contra hn
        have hp' : cornerPush c 1 p ∉ pushSupport := fun hq => hn (mem_image_of_mem e hq)
        apply hp'
        obtain ⟨hp1, hp2⟩ := hp
        rw [mem_closedBall_zero_iff] at hp1 hp2
        have hs2 := (spread_mem ‖p.2‖).2
        have hs1 := (spread_mem ‖p.1‖).2
        refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩ <;>
          simp only [cornerPush, one_mul]
        · by_cases h0 : p.1 = 0
          · simp [h0]
          · rw [norm_pushScale_smul h0]
            exact max_le hp1 (by linarith)
        · by_cases h0 : p.2 = 0
          · simp [h0]
          · rw [norm_pushScale_smul h0]
            refine max_le hp2 ?_
            rcases h.eq_zero_or_one with rfl | rfl
            · simp
            · simp
              linarith
      · exact (hout (1, x) hxs ▸ hx.1 : (x : M) ∈ O)
  · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    refine ⟨e '' (ball 0 (1 / 2) ×ˢ ball 0 1), he.isOpenMap.image_mem_nhds
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp), fun x hx => ?_⟩
    obtain ⟨q, ⟨-, hq, hq'⟩, -⟩ := key _ le_rfl _ x hx
    exact hq' hq

/-- **The pushes at all points of `S`.**  A homotopy of the identity of the complement of a
compact `S` ends at a map whose range has no limit point in `S`. -/
theorem exists_homotopic_avoid [T2Space M] (hS : IsCompact S)
    (hchart : ∀ y ∈ S, ∃ c e, IsCornerChart S c e ∧ e 0 = y) :
    ∃ f : C(↥Sᶜ, ↥Sᶜ), (ContinuousMap.id ↥Sᶜ).Homotopic f ∧
      ∀ y ∈ S, ∃ O ∈ 𝓝 y, ∀ x, (f x : M) ∉ O := by
  classical
  choose! c e he hec using hchart
  let W : M → Set M := fun y => e y '' (ball 0 (1 / 2) ×ˢ ball 0 1)
  have hW : ∀ y ∈ S, W y ∈ 𝓝 y := fun y hy => by
    have h0 : ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ × ℂ) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self one_half_pos, mem_ball_self one_pos⟩
    simpa only [hec y hy] using (he y hy).isOpenEmbedding.isOpenMap.image_mem_nhds h0
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover W hW
  have hall : ∀ u : Finset M, (∀ y ∈ u, y ∈ S) → ∃ f, IsPush S (⋃ y ∈ u, W y) f := by
    intro u
    induction u using Finset.induction with
    | empty => exact fun _ => ⟨_, by simpa using isPush_id⟩
    | insert a u _ ih =>
      intro hu
      obtain ⟨f, hf⟩ := ih fun y hy => hu y (Finset.mem_insert_of_mem hy)
      obtain ⟨g, hg⟩ := exists_isPush (he a (hu a (Finset.mem_insert_self a u)))
      exact ⟨g.comp f, by
        rw [Finset.set_biUnion_insert, union_comm]
        exact hg.comp hf⟩
  obtain ⟨f, hf⟩ := hall t ht
  exact ⟨f, hf.homotopic, fun y hy => hf.exists_avoid y ⟨hcov hy, hy⟩⟩

/-- A map into a compact set homotopic to the identity makes the fundamental group of the
complement of a closed set finitely generated, in a locally compact Hausdorff space with small
simply connected open neighbourhoods. -/
theorem fg_fundamentalGroup_compl_of_homotopic [T2Space M] [LocallyCompactSpace M]
    (hS : IsClosed S) (hsc : ∀ (x : M), ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U)
    {r : C(↥Sᶜ, ↥Sᶜ)} {K : Set ↥Sᶜ} (hK : IsCompact K) (hrK : range r ⊆ K)
    (hr : (ContinuousMap.id ↥Sᶜ).Homotopic r) [PathConnectedSpace ↥Sᶜ] (x₀ : ↥Sᶜ) :
    Group.FG (FundamentalGroup ↥Sᶜ x₀) := by
  have hSo : IsOpen Sᶜ := hS.isOpen_compl
  have : LocallyCompactSpace ↥Sᶜ := hSo.locallyCompactSpace
  refine Port.fundamentalGroup_fg_of_homotopic (fun x O hO => ?_) hK r hrK hr
  have hO' : Subtype.val '' O ∈ 𝓝 (x : M) :=
    hSo.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hO
  obtain ⟨U, hUO, hU, hxU, hUsc⟩ := hsc x _ hO'
  refine ⟨Subtype.val ⁻¹' U, fun y hy => ?_, hU.preimage continuous_subtype_val, hxU, ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hUO hy
    exact Subtype.ext hzy ▸ hz
  · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun y hy => ?_]
    · exact hUsc
    · obtain ⟨z, -, rfl⟩ := hUO hy
      exact z.2

end SimplyConnectedFour
