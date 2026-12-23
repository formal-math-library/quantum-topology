/-
The ends of a strip in the rim of one cap.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandParts
import Canon.NormalSurfaces.BallJoins.Proofs.Crosscut
import Canon.NormalSurfaces.BallJoins.Proofs.Strip

/-!
# The ends of a strip in the rim of one cap

When both ends of a strip lie in the rim of one cap, each long side joins the two ends on its own
side of the rim: otherwise the two long sides would cross.  So two chords cut a middle piece from
the cap, bounded by the ends and the chords, and beside it a piece for each long side.

## Main results

* `NormalSurfaces.IsStrip.exists_corners`: the four corners.
* `NormalSurfaces.BallFilling.exists_band_chords`: the three pieces of the cap.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The part of an arc between two parameters is an arc. -/
theorem isBallPair_subarc {g : closedBall (0 : ℝ) 1 → X} (hg : IsEmbedding g)
    {u v : closedBall (0 : ℝ) 1} (huv : u.1 < v.1) :
    IsBallPair ℝ (g '' {t | u.1 ≤ t.1 ∧ t.1 ≤ v.1}) {g u, g v} := by
  let a : ℝ := (v.1 - u.1) / 2
  let b : ℝ := (v.1 + u.1) / 2
  have hrange : ∀ t : closedBall (0 : ℝ) 1, u.1 ≤ a * t.1 + b ∧ a * t.1 + b ≤ v.1 := fun t => by
    have ht := abs_le.1 (show |t.1| ≤ 1 from mem_closedBall_zero_iff.1 t.2)
    simp only [a, b]
    constructor <;> nlinarith
  have hu := abs_le.1 (show |u.1| ≤ 1 from mem_closedBall_zero_iff.1 u.2)
  have hv := abs_le.1 (show |v.1| ≤ 1 from mem_closedBall_zero_iff.1 v.2)
  let c : closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 1 := fun t => ⟨a * t.1 + b,
    mem_closedBall_zero_iff.2 (abs_le.2
      ⟨hu.1.trans (hrange t).1, (hrange t).2.trans hv.2⟩)⟩
  have ha : 0 < a := half_pos (sub_pos.2 huv)
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : IsEmbedding c := (Continuous.isClosedEmbedding
    ((by fun_prop : Continuous fun t : closedBall (0 : ℝ) 1 => a * t.1 + b).subtype_mk _)
    fun t t' e => Subtype.ext (by
      have := congrArg Subtype.val e
      simpa [c, ha.ne'] using this)).isEmbedding
  refine isBallPair_of_isEmbedding (hg.comp hc) ?_ ?_
  · rw [range_comp]
    refine congrArg _ (subset_antisymm ?_ fun t ht => ?_)
    · rintro _ ⟨t, rfl⟩
      exact hrange t
    · refine ⟨⟨(t.1 - b) / a, mem_closedBall_zero_iff.2 (abs_le.2 ⟨?_, ?_⟩)⟩, Subtype.ext ?_⟩
      · rw [le_div_iff₀ ha]
        simp only [a, b]
        linarith [ht.1]
      · rw [div_le_iff₀ ha]
        simp only [a, b]
        linarith [ht.2]
      · simp [c, mul_div_cancel₀ _ ha.ne']
  · rw [image_comp, ← image_pair]
    refine congrArg _ (subset_antisymm ?_ ?_)
    · rintro _ ⟨⟨t, ht⟩, hn, rfl⟩
      rcases abs_eq (zero_le_one' ℝ) |>.1 (show |t| = 1 from hn) with rfl | rfl
      · exact .inr (Subtype.ext (by simp [c, a, b]; ring))
      · exact .inl (Subtype.ext (by simp [c, a, b]; ring))
    · rintro _ (rfl | rfl)
      · exact ⟨⟨-1, by simp⟩, by simp, Subtype.ext (by simp [c, a, b]; ring)⟩
      · exact ⟨⟨1, by simp⟩, by simp, Subtype.ext (by simp [c, a, b]; ring)⟩

/-- An arc inside another one is the part between two parameters, which are its ends. -/
theorem exists_params_of_subset {f g : closedBall (0 : ℝ) 1 → X} (hf : IsEmbedding f)
    (hg : IsEmbedding g) (hsub : range f ⊆ range g) :
    ∃ u v : closedBall (0 : ℝ) 1, u.1 < v.1 ∧ range f = g '' {t | u.1 ≤ t.1 ∧ t.1 ≤ v.1} ∧
      ({g u, g v} : Set X) = {f ⟨-1, by simp⟩, f ⟨1, by simp⟩} := by
  classical
  let e := hg.toHomeomorph
  let k : closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 1 :=
    fun t => e.symm ⟨f t, hsub (mem_range_self t)⟩
  have hgk : ∀ t, g (k t) = f t := fun t =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨f t, hsub (mem_range_self t)⟩) :)
  have hk : Continuous k := e.symm.continuous.comp (hf.continuous.subtype_mk _)
  have hki : Function.Injective k := fun s t h => hf.injective (by rw [← hgk, h, hgk])
  have hI : closedBall (0 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
    rw [Real.closedBall_eq_Icc]
    norm_num
  let K : ℝ → ℝ := fun x => if h : x ∈ closedBall (0 : ℝ) 1 then (k ⟨x, h⟩).1 else 0
  have hKk : ∀ t : closedBall (0 : ℝ) 1, K t.1 = (k t).1 := fun t => dif_pos t.2
  have hKc : ContinuousOn K (Icc (-1) 1) := by
    rw [← hI, continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hk).congr fun t => (hKk t).symm
  have hKi : InjOn K (Icc (-1) 1) := by
    rw [← hI]
    intro x hx y hy h
    rw [hKk ⟨x, hx⟩, hKk ⟨y, hy⟩] at h
    exact congrArg Subtype.val (hki (Subtype.ext h))
  let t₀ : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
  let t₁ : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
  have himg : ∀ {u v : closedBall (0 : ℝ) 1}, K '' Icc (-1) 1 = Icc u.1 v.1 →
      range f = g '' {t | u.1 ≤ t.1 ∧ t.1 ≤ v.1} := fun {u v} hK => by
    rw [show f = g ∘ k from funext fun t => (hgk t).symm, range_comp]
    refine congrArg _ (Set.ext fun t => ⟨?_, fun ht => ?_⟩)
    · rintro ⟨s, rfl⟩
      exact hK.subset ⟨s.1, hI.subset s.2, hKk s⟩
    · obtain ⟨x, hx, hxt⟩ := hK.superset ht
      exact ⟨⟨x, hI.superset hx⟩, Subtype.ext ((hKk ⟨x, hI.superset hx⟩).symm.trans hxt)⟩
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hKc.strictMonoOn_of_injOn_Icc' (by norm_num) hKi with hm | hm
  · refine ⟨k t₀, k t₁, ?_, himg ?_, by rw [hgk, hgk]⟩
    · rw [← hKk, ← hKk]
      exact hm hl hr (by norm_num)
    · rw [← hKk, ← hKk]
      exact subset_antisymm (image_subset_iff.2 fun x hx =>
        ⟨hm.monotoneOn hl hx hx.1, hm.monotoneOn hx hr hx.2⟩)
        (intermediate_value_Icc (by norm_num) hKc)
  · refine ⟨k t₁, k t₀, ?_, himg ?_, by rw [hgk, hgk, pair_comm]⟩
    · rw [← hKk, ← hKk]
      exact hm hl hr (by norm_num)
    · rw [← hKk, ← hKk]
      exact subset_antisymm (image_subset_iff.2 fun x hx =>
        ⟨hm.antitoneOn hx hr hx.2, hm.antitoneOn hl hx hx.1⟩)
        (intermediate_value_Icc' (by norm_num) hKc)

variable {side side' : Bool → Set X} {δ G G' H H' : Set X}

/-- **The four corners of a strip.** -/
theorem IsStrip.exists_corners [T2Space X] (h : IsStrip side side' δ G G' H H') :
    ∃ p q r s : X, G ∩ (H ∪ H') = {p, q} ∧ G' ∩ (H ∪ H') = {r, s} ∧ H ∩ (G ∪ G') = {p, r} ∧
      H' ∩ (G ∪ G') = {q, s} ∧ p ≠ q ∧ r ≠ s := by
  have hG := h.isBallPair_end G (mem_insert _ _)
  have hG' := h.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))
  have hH := h.isBallPair_side H (mem_insert _ _)
  have hH' := h.isBallPair_side H' (mem_insert_of_mem _ (mem_singleton _))
  have hrim : IsConnected (G ∪ G' ∪ H ∪ H') := by
    have := isConnected_rim (E := EuclideanSpace ℝ (Fin 2))
      (by simp [← Module.finrank_eq_rank]) h.isBallPair
    rwa [inter_eq_right.2 h.rim_subset] at this
  have htwo : ∀ {A T : Set X}, IsBallPair ℝ A T → ∃ a b, a ≠ b ∧ A ∩ T = {a, b} :=
      fun {A T} hA => by
    obtain ⟨f, hf, -, hfT⟩ := exists_param_of_isBallPair hA
    exact ⟨_, _, fun e => by
      have := congrArg Subtype.val (hf.injective e)
      norm_num at this, hfT⟩
  -- a long side whose ends are both on one end of the strip closes the rim too early
  have hmeet : ∀ {A A' B B' : Set X}, IsBallPair ℝ A (B ∪ B') → IsBallPair ℝ B (A ∪ A') →
      IsBallPair ℝ A' (B ∪ B') → IsBallPair ℝ B' (A ∪ A') → Disjoint A A' → Disjoint B B' →
      IsConnected (A ∪ B ∪ (A' ∪ B')) → (B ∩ A').Nonempty := by
    intro A A' B B' hA hB hA' hB' hAA hBB hc
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨a, b, hab, hAe⟩ := htwo hA
    obtain ⟨x, y, hxy, hBe⟩ := htwo hB
    have hmem : ∀ {z}, z ∈ B ∩ (A ∪ A') → z ∈ A ∩ B := fun {z} hz =>
      hz.2.elim (fun h' => ⟨h', hz.1⟩) fun h' => absurd (show z ∈ B ∩ A' from ⟨hz.1, h'⟩) (by
        rw [hne]; exact notMem_empty z)
    have hx : x ∈ A ∩ B := hmem (hBe.superset (mem_insert _ _))
    have hy : y ∈ A ∩ B := hmem (hBe.superset (mem_insert_of_mem _ rfl))
    have hAB' : Disjoint A B' := disjoint_left.2 fun z hz hzB => by
      have h1 : z ∈ ({a, b} : Set X) := hAe.subset ⟨hz, .inr hzB⟩
      have h2 : x ∈ ({a, b} : Set X) := hAe.subset ⟨hx.1, .inl hx.2⟩
      have h3 : y ∈ ({a, b} : Set X) := hAe.subset ⟨hy.1, .inl hy.2⟩
      have hzx : z ≠ x := fun e => disjoint_left.1 hBB hx.2 (e ▸ hzB)
      have hzy : z ≠ y := fun e => disjoint_left.1 hBB hy.2 (e ▸ hzB)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        first | exact hzx rfl | exact hzy rfl | exact hxy rfl
    have hd : Disjoint (A ∪ B) (A' ∪ B') := disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨hAA, hAB'⟩,
        disjoint_union_right.2 ⟨disjoint_iff_inter_eq_empty.2 hne, hBB⟩⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected _ _
      (hA.isClosed.union hB.isClosed) (hA'.isClosed.union hB'.isClosed) subset_rfl
      (by rw [hd.inter_eq, inter_empty]) with hs | hs
    · obtain ⟨z, hz⟩ := hA'.isConnected.nonempty
      exact disjoint_left.1 hd (hs (.inr (.inl hz))) (.inl hz)
    · obtain ⟨z, hz⟩ := hA.isConnected.nonempty
      exact disjoint_left.1 hd (.inl hz) (hs (.inl (.inl hz)))
  have h1 : (H ∩ G').Nonempty := hmeet hG hH hG' hH' h.disjoint_ends h.disjoint_sides
    (by convert hrim using 1; ac_rfl)
  have h2 : (H ∩ G).Nonempty := hmeet hG' (union_comm G G' ▸ hH) hG (union_comm G G' ▸ hH')
    h.disjoint_ends.symm h.disjoint_sides (by convert hrim using 1; ac_rfl)
  have h3 : (H' ∩ G').Nonempty := hmeet (union_comm H H' ▸ hG) hH' (union_comm H H' ▸ hG') hH
    h.disjoint_ends h.disjoint_sides.symm (by convert hrim using 1; ac_rfl)
  have h4 : (H' ∩ G).Nonempty := hmeet (union_comm H H' ▸ hG') (union_comm G G' ▸ hH')
    (union_comm H H' ▸ hG) (union_comm G G' ▸ hH) h.disjoint_ends.symm h.disjoint_sides.symm
    (by convert hrim using 1; ac_rfl)
  -- two points, one on each of two disjoint sets
  have hsplit : ∀ {A T : Set X} {x y : X}, IsBallPair ℝ A T → x ∈ A ∩ T → y ∈ A ∩ T → x ≠ y →
      A ∩ T = {x, y} := fun {A T x y} hA hx hy hne => by
    obtain ⟨a, b, -, he⟩ := htwo hA
    rw [he] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hne | rfl | exact pair_comm _ _
  obtain ⟨r, hrH, hrG⟩ := h1
  obtain ⟨p, hpH, hpG⟩ := h2
  obtain ⟨s, hsH, hsG⟩ := h3
  obtain ⟨q, hqH, hqG⟩ := h4
  have hpq : p ≠ q := fun e => disjoint_left.1 h.disjoint_sides hpH (e ▸ hqH)
  have hrs : r ≠ s := fun e => disjoint_left.1 h.disjoint_sides hrH (e ▸ hsH)
  exact ⟨p, q, r, s, hsplit hG ⟨hpG, .inl hpH⟩ ⟨hqG, .inr hqH⟩ hpq,
    hsplit hG' ⟨hrG, .inl hrH⟩ ⟨hsG, .inr hsH⟩ hrs,
    hsplit hH ⟨hpH, .inl hpG⟩ ⟨hrH, .inr hrG⟩
      fun e => disjoint_left.1 h.disjoint_ends hpG (e ▸ hrG),
    hsplit hH' ⟨hqH, .inl hqG⟩ ⟨hsH, .inr hsG⟩
      fun e => disjoint_left.1 h.disjoint_ends hqG (e ▸ hsG), hpq, hrs⟩

/-- An arc with the ends `p` and `q` can be run from `p` to `q`. -/
private theorem exists_param_from_to {g₀ : closedBall (0 : ℝ) 1 → X} (hg₀ : IsEmbedding g₀)
    {p q : X} (hpq : p ≠ q)
    (he : ({g₀ ⟨-1, by simp⟩, g₀ ⟨1, by simp⟩} : Set X) = {p, q}) :
    ∃ g : closedBall (0 : ℝ) 1 → X, IsEmbedding g ∧ range g = range g₀ ∧ g ⟨-1, by simp⟩ = p ∧
      g ⟨1, by simp⟩ = q := by
  let t₀ : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
  let t₁ : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
  rcases (he.superset (mem_insert _ _) : p = g₀ t₀ ∨ p = g₀ t₁) with e | e
  · refine ⟨g₀, hg₀, rfl, e.symm, ?_⟩
    rcases (he.superset (mem_insert_of_mem _ rfl) : q = g₀ t₀ ∨ q = g₀ t₁) with e' | e'
    exacts [absurd (e.trans e'.symm) hpq, e'.symm]
  · let ν : closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 1 := fun t =>
      ⟨-t.1, mem_closedBall_zero_iff.2 ((norm_neg _).le.trans (mem_closedBall_zero_iff.1 t.2))⟩
    have : CompactSpace (closedBall (0 : ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hν : IsEmbedding ν := (Continuous.isClosedEmbedding
      (continuous_subtype_val.neg.subtype_mk _)
      fun a b e => Subtype.ext (neg_inj.1 (congrArg Subtype.val e :))).isEmbedding
    refine ⟨g₀ ∘ ν, hg₀.comp hν,
      Function.Surjective.range_comp (fun t => ⟨ν t, Subtype.ext (neg_neg t.1)⟩) g₀, ?_, ?_⟩
    · exact (congrArg g₀ (Subtype.ext (by simp [ν, t₁]) : ν ⟨-1, by simp⟩ = t₁)).trans e.symm
    · refine (congrArg g₀ (Subtype.ext (by simp [ν, t₀]) : ν ⟨1, by simp⟩ = t₀)).trans ?_
      rcases (he.superset (mem_insert_of_mem _ rfl) : q = g₀ t₀ ∨ q = g₀ t₁) with e' | e'
      exacts [e'.symm, absurd (e.trans e'.symm) hpq]

/-- **The free arc of the rim of the cap** runs from the first long side over the second end to
the other one, since the long sides do not cross. -/
private theorem BallFilling.exists_free_arc [T2Space X] {R : Set X} (F : BallFilling R side)
    (h : IsStrip side side' δ G G' H H') {a c : F.index} (hac : a ≠ c) (hδa : δ ⊆ F.part a)
    (hGc : G ∪ G' ⊆ F.part c) (hδc : δ ∩ F.block c = G ∪ G') {p q r s : X}
    (hGe : G ∩ (H ∪ H') = {p, q}) (hGe' : G' ∩ (H ∪ H') = {r, s}) (hHe : H ∩ (G ∪ G') = {p, r})
    (hHe' : H' ∩ (G ∪ G') = {q, s}) (hpq : p ≠ q) (hrs : r ≠ s) :
    ∃ (g : closedBall (0 : ℝ) 1 → X) (u v : closedBall (0 : ℝ) 1), IsEmbedding g ∧
      range g ⊆ F.part a ∩ F.part c ∧ G ∪ range g = F.part a ∩ F.part c ∧
      G ∩ range g ⊆ {p, q} ∧ g ⟨-1, by simp⟩ = p ∧ g ⟨1, by simp⟩ = q ∧ -1 < u.1 ∧
      u.1 < v.1 ∧ v.1 < 1 ∧ G' = g '' {t | u.1 ≤ t.1 ∧ t.1 ≤ v.1} ∧ g u = r ∧ g v = s := by
  have hG := h.isBallPair_end G (mem_insert _ _)
  have hG' := h.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))
  have hH := h.isBallPair_side H (mem_insert _ _)
  have hH' := h.isBallPair_side H' (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨hGδ, hG'δ, hHδ, hH'δ⟩ : G ⊆ δ ∧ G' ⊆ δ ∧ H ⊆ δ ∧ H' ⊆ δ :=
    ⟨fun x hx => h.rim_subset (.inl (.inl (.inl hx))),
      fun x hx => h.rim_subset (.inl (.inl (.inr hx))),
      fun x hx => h.rim_subset (.inl (.inr hx)), fun x hx => h.rim_subset (.inr hx)⟩
  set Γ := F.part a ∩ F.part c
  have hGΓ : G ∪ G' ⊆ Γ := fun x hx => ⟨hδa (hx.elim (fun h' => hGδ h') fun h' => hG'δ h'), hGc hx⟩
  have hne : Γ.Nonempty := hG.isConnected.nonempty.mono (subset_union_left.trans hGΓ)
  have hK := F.isBallPair_cap a c hac hne
  set K := F.block a ∩ F.block c
  have hΓK : Γ ⊆ K := inter_subset_inter (F.part_subset_block a) (F.part_subset_block c)
  have hKR : K ∩ R = Γ := F.cap_inter a c
  obtain ⟨f, hf, hfG, hfE⟩ := exists_param_of_isBallPair hG
  obtain ⟨g₀, hg₀, hge, hfg, hun⟩ := exists_complementary_arc
    (isBallPair_congr_model Complex.orthonormalBasisOneI.repr.symm hK) hf
    (hfG ▸ fun x hx => ⟨hΓK (hGΓ (.inl hx)), hGΓ (.inl hx)⟩)
  rw [inter_eq_right.2 hΓK, hfG] at hun
  rw [hfG] at hfg
  let t₀ : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
  let t₁ : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
  have hends : f '' {t | ‖(t : ℝ)‖ = 1} ⊆ {p, q} := by
    rintro _ ⟨⟨t, ht⟩, hn, rfl⟩
    refine hGe.subset (hfE.superset ?_)
    rcases abs_eq (zero_le_one' ℝ) |>.1 (show |t| = 1 from hn) with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  -- the free arc, run from the corner of the first long side
  obtain ⟨g, hg, hgr, hgp, hgq⟩ := exists_param_from_to hg₀ hpq (p := p) (q := q) <| by
    show ({g₀ t₀, g₀ t₁} : Set X) = {p, q}
    rw [hge t₀ (by simp [t₀]), hge t₁ (by simp [t₁])]
    exact hfE.symm.trans hGe
  rw [← hgr] at hfg hun
  have hgΓ : range g ⊆ Γ := hun ▸ subset_union_right
  have hpG : p ∈ G := (hGe.superset (mem_insert _ _)).1
  have hqG : q ∈ G := (hGe.superset (mem_insert_of_mem _ rfl)).1
  have hG'g : G' ⊆ range g := fun x hx => (hun.superset (hGΓ (.inr hx))).resolve_left fun hxG =>
    disjoint_left.1 h.disjoint_ends hxG hx
  obtain ⟨f', hf', hfG', hfE'⟩ := exists_param_of_isBallPair hG'
  obtain ⟨u, v, huv, hG'uv, huv'⟩ := exists_params_of_subset hf' hg (hfG'.symm ▸ hG'g)
  rw [hfG'] at hG'uv
  replace huv' : ({g u, g v} : Set X) = {r, s} := huv'.trans (hfE'.symm.trans hGe')
  have hu : -1 < u.1 := (abs_le.1 (mem_closedBall_zero_iff.1 u.2 : |u.1| ≤ 1)).1.lt_of_ne fun e =>
    disjoint_left.1 h.disjoint_ends hpG
      (hG'uv.superset ⟨u, ⟨le_rfl, huv.le⟩, (congrArg g (Subtype.ext e.symm)).trans hgp⟩)
  have hv : v.1 < 1 := (abs_le.1 (mem_closedBall_zero_iff.1 v.2 : |v.1| ≤ 1)).2.lt_of_ne fun e =>
    disjoint_left.1 h.disjoint_ends hqG
      (hG'uv.superset ⟨v, ⟨huv.le, le_rfl⟩, (congrArg g (Subtype.ext e)).trans hgq⟩)
  have hHK : H ∩ K = {p, r} := by
    rw [← hHe]
    exact subset_antisymm (fun x hx => ⟨hx.1, hδc.subset ⟨hHδ hx.1, hx.2.2⟩⟩)
      fun x hx => ⟨hx.1, hΓK (hGΓ hx.2)⟩
  -- the long sides do not cross
  have hgu : g u = r ∧ g v = s := by
    rcases (huv'.subset (mem_insert _ _) : g u = r ∨ g u = s) with e | e <;>
      rcases (huv'.subset (mem_insert_of_mem _ rfl) : g v = r ∨ g v = s) with e' | e'
    · exact absurd (Subtype.ext_iff.1 (hg.injective (e.trans e'.symm))) huv.ne
    · exact ⟨e, e'⟩
    · exfalso
      have hS := nonempty_rim_homeomorph (F.isBallPair_block a)
      have hmem : ∀ {x}, x ∈ F.part a → x ∈ F.block a ∩
          (F.part a ∪ ⋃ j : {j // j ≠ a}, F.block a ∩ F.block j) := fun hx =>
        ⟨F.part_subset_block a hx, .inl hx⟩
      have hα := isBallPair_subarc hg (u := t₀) (v := v) (hu.trans huv)
      have hαe : ({g t₀, g v} : Set X) ⊆ g '' {t | (t₀ : ℝ) ≤ t.1 ∧ t.1 ≤ v.1} :=
        pair_subset (mem_image_of_mem g ⟨le_rfl, (hu.trans huv).le⟩)
          (mem_image_of_mem g ⟨(hu.trans huv).le, le_rfl⟩)
      refine not_crossing hS.some hK (fun x hx => ⟨hx.1, .inr (mem_iUnion.2 ⟨⟨c, hac.symm⟩, hx⟩)⟩)
        hα ?_ hH (fun x hx => hmem (hδa (hHδ hx))) ?_ ?_
        hH'.isConnected.isPreconnected (fun x hx => hmem (hδa (hH'δ hx)))
        h.disjoint_sides.symm ?_ (s := s) (q := q) (hHe'.superset (mem_insert_of_mem _ rfl)).1 ?_
        (hHe'.superset (mem_insert _ _)).1 (hΓK (hGΓ (.inl hqG))) ?_
      · rintro _ ⟨t, -, rfl⟩
        exact ⟨hΓK (hgΓ (mem_range_self t)), hgΓ (mem_range_self t)⟩
      · rw [hHK, inter_eq_right.2 hαe, hgp, e']
      · rw [hHe, inter_eq_right.2 hαe, hgp, e']
      · exact fun x hx => hGΓ (hδc.subset ⟨hH'δ hx.1, hx.2.2⟩)
      · refine ⟨⟨u, ⟨hu.le, huv.le⟩, e⟩, ?_⟩
        rw [hgp, e']
        rintro (e'' | e'')
        · exact disjoint_left.1 h.disjoint_ends hpG
            (e'' ▸ (hGe'.superset (mem_insert_of_mem _ rfl)).1)
        · exact hrs e''.symm
      · rintro ⟨t, ⟨-, ht⟩, htq⟩
        rw [hg.injective (htq.trans hgq.symm)] at ht
        exact hv.not_ge ht
    · exact absurd (Subtype.ext_iff.1 (hg.injective (e.trans e'.symm))) huv.ne
  exact ⟨g, u, v, hg, hgΓ, hun, fun x hx => hends (hfg hx), hgp, hgq, hu, huv, hv, hG'uv, hgu.1,
    hgu.2⟩

/-- The free arc outside the second end falls into a piece at each corner of the first. -/
private theorem free_arc_pieces {g : closedBall (0 : ℝ) 1 → X} (hg : IsEmbedding g)
    {Γ : Set X} (hun : G ∪ range g = Γ) (hGΓ : G ∪ G' ⊆ Γ) {p q r s : X}
    (hgG : G ∩ range g ⊆ {p, q}) (hgp : g ⟨-1, by simp⟩ = p) (hgq : g ⟨1, by simp⟩ = q)
    {u v : closedBall (0 : ℝ) 1} (hgr : g u = r) (hgs : g v = s) (hu : -1 < u.1)
    (huv : u.1 < v.1) (hv : v.1 < 1) (hG'uv : G' = g '' {t | u.1 ≤ t.1 ∧ t.1 ≤ v.1})
    (hpG : p ∈ G) (hrG : r ∈ G') (hqG : q ∈ G) (hsG : s ∈ G') :
    ∃ α β : Set X, IsBallPair ℝ α {p, r} ∧ IsBallPair ℝ β {q, s} ∧ α ⊆ range g ∧
      β ⊆ range g ∧ {p, r} ⊆ α ∧ {q, s} ⊆ β ∧ Disjoint α β ∧ α ∩ G ⊆ {p, r} ∧ α ∩ G' ⊆ {p, r} ∧
      β ∩ G ⊆ {q, s} ∧ β ∩ G' ⊆ {q, s} ∧ (Γ \ (α \ {p, r})) \ (β \ {q, s}) = G ∪ G' := by
  let t₀ : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
  let t₁ : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
  obtain ⟨α, hαdef⟩ : ∃ α, α = g '' {t | (t₀ : ℝ) ≤ t.1 ∧ t.1 ≤ u.1} := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = g '' {t | v.1 ≤ t.1 ∧ t.1 ≤ (t₁ : ℝ)} := ⟨_, rfl⟩
  have hαp : IsBallPair ℝ α {p, r} := hαdef ▸ hgp ▸ hgr ▸ isBallPair_subarc hg hu
  have hβp : IsBallPair ℝ β {q, s} := by
    rw [hβdef, pair_comm q s, ← hgq, ← hgs]
    exact isBallPair_subarc hg hv
  have hαg : α ⊆ range g := hαdef ▸ image_subset_range _ _
  have hβg : β ⊆ range g := hβdef ▸ image_subset_range _ _
  have hαe : ({p, r} : Set X) ⊆ α := hαdef ▸ pair_subset ⟨t₀, ⟨le_rfl, hu.le⟩, hgp⟩
    ⟨u, ⟨hu.le, le_rfl⟩, hgr⟩
  have hβe : ({q, s} : Set X) ⊆ β := hβdef ▸ pair_subset ⟨t₁, ⟨hv.le, le_rfl⟩, hgq⟩
    ⟨v, ⟨le_rfl, hv.le⟩, hgs⟩
  have hαβ : Disjoint α β := by
    rw [hαdef, hβdef, disjoint_image_iff hg.injective]
    exact disjoint_left.2 fun t ht ht' => (ht.2.trans_lt huv).not_ge ht'.1
  have hαG : α ∩ G ⊆ {p, r} := by
    rw [hαdef]
    rintro x ⟨⟨t, ⟨-, ht⟩, rfl⟩, hxG⟩
    rcases (hgG ⟨hxG, mem_range_self t⟩) with e | e
    · exact .inl e
    · rw [hg.injective ((show g t = q from e).trans hgq.symm)] at ht
      exact absurd (huv.trans hv) ht.not_gt
  have hαG' : α ∩ G' ⊆ {p, r} := by
    rw [hαdef, hG'uv]
    rintro x ⟨⟨t, ⟨-, ht⟩, rfl⟩, t', ⟨ht', -⟩, e⟩
    rw [hg.injective e] at ht'
    exact .inr (show g t = r from (congrArg g (Subtype.ext (le_antisymm ht ht'))).trans hgr)
  have hβG : β ∩ G ⊆ {q, s} := by
    rw [hβdef]
    rintro x ⟨⟨t, ⟨ht, -⟩, rfl⟩, hxG⟩
    rcases (hgG ⟨hxG, mem_range_self t⟩) with e | e
    · rw [hg.injective ((show g t = p from e).trans hgp.symm)] at ht
      exact absurd (hu.trans huv) ht.not_gt
    · exact .inl e
  have hβG' : β ∩ G' ⊆ {q, s} := by
    rw [hβdef, hG'uv]
    rintro x ⟨⟨t, ⟨ht, -⟩, rfl⟩, t', ⟨-, ht'⟩, e⟩
    rw [hg.injective e] at ht'
    exact .inr (show g t = s from (congrArg g (Subtype.ext (le_antisymm ht' ht))).trans hgs)
  have hrest : (Γ \ (α \ {p, r})) \ (β \ {q, s}) = G ∪ G' := by
    refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨⟨hGΓ hx, fun h' => h'.2 ?_⟩,
      fun h' => h'.2 ?_⟩
    · rcases hun.superset hx.1.1 with h' | ⟨t, rfl⟩
      · exact .inl h'
      by_cases h1 : t.1 ≤ u.1
      · have hxα : g t ∈ α := hαdef ▸ ⟨t, ⟨(abs_le.1
          (show |t.1| ≤ 1 from mem_closedBall_zero_iff.1 t.2)).1, h1⟩, rfl⟩
        rcases not_not.1 fun hn => hx.1.2 ⟨hxα, hn⟩ with e | e
        · exact .inl (show g t ∈ G from (show g t = p from e) ▸ hpG)
        · exact .inr (show g t ∈ G' from
            (show g t = r from e) ▸ hrG)
      by_cases h2 : v.1 ≤ t.1
      · have hxβ : g t ∈ β := hβdef ▸ ⟨t, ⟨h2, (abs_le.1
          (show |t.1| ≤ 1 from mem_closedBall_zero_iff.1 t.2)).2⟩, rfl⟩
        rcases not_not.1 fun hn => hx.2 ⟨hxβ, hn⟩ with e | e
        · exact .inl (show g t ∈ G from (show g t = q from e) ▸ hqG)
        · exact .inr (show g t ∈ G' from
            (show g t = s from e) ▸ hsG)
      exact .inr (hG'uv.superset ⟨t, ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩, rfl⟩)
    · exact hx.elim (fun hh => hαG ⟨h'.1, hh⟩) fun hh => hαG' ⟨h'.1, hh⟩
    · exact hx.elim (fun hh => hβG ⟨h'.1, hh⟩) fun hh => hβG' ⟨h'.1, hh⟩
  exact ⟨α, β, hαp, hβp, hαg, hβg, hαe, hβe, hαβ, hαG, hαG', hβG, hβG', hrest⟩

/-- **The pieces of a cap at a strip with both ends in its rim**: one beside each long side and
the middle one, parted by two chords. -/
theorem BallFilling.exists_band_chords [T2Space X] {R : Set X} (F : BallFilling R side)
    (h : IsStrip side side' δ G G' H H') {a c : F.index} (hac : a ≠ c) (hδa : δ ⊆ F.part a)
    (hGc : G ∪ G' ⊆ F.part c) (hδc : δ ∩ F.block c = G ∪ G') :
    ∃ m m' S M S' : Set X, S ∪ M ∪ S' = F.block a ∩ F.block c ∧ S ∩ M = m ∧ S' ∩ M = m' ∧
      Disjoint S S' ∧ IsBallPair ℝ m (H ∩ (G ∪ G')) ∧ IsBallPair ℝ m' (H' ∩ (G ∪ G')) ∧
      m ∩ R = H ∩ (G ∪ G') ∧ m' ∩ R = H' ∩ (G ∪ G') ∧ H ∩ (G ∪ G') ⊆ m ∧
      H' ∩ (G ∪ G') ⊆ m' ∧ S ∩ (G ∪ G') ⊆ m ∧ S' ∩ (G ∪ G') ⊆ m' ∧ M ∩ R = G ∪ G' ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) S (R ∪ m) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) M (G ∪ G' ∪ m ∪ m') ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) S' (R ∪ m') := by
  obtain ⟨p, q, r, s, hGe, hGe', hHe, hHe', hpq, hrs⟩ := h.exists_corners
  obtain ⟨g, u, v, hg, hgΓ, hun, hgG, hgp, hgq, hu, huv, hv, hG'uv, hgu⟩ :=
    F.exists_free_arc h hac hδa hGc hδc hGe hGe' hHe hHe' hpq hrs
  set Γ := F.part a ∩ F.part c
  have hpG : p ∈ G := (hGe.superset (mem_insert _ _)).1
  have hqG : q ∈ G := (hGe.superset (mem_insert_of_mem _ rfl)).1
  have hGΓ : G ∪ G' ⊆ Γ := fun x hx => ⟨hδa (hδc.superset hx).1, hGc hx⟩
  have hK := F.isBallPair_cap a c hac ⟨p, hGΓ (.inl hpG)⟩
  set K := F.block a ∩ F.block c
  have hΓK : Γ ⊆ K := inter_subset_inter (F.part_subset_block a) (F.part_subset_block c)
  have hKR : K ∩ R = Γ := F.cap_inter a c
  obtain ⟨α, β, hαp, hβp, hαg, hβg, hαe, hβe, hαβ, hαG, hαG', hβG, hβG', hrest⟩ :=
    free_arc_pieces hg hun hGΓ hgG hgp hgq hgu.1 hgu.2 hu huv hv hG'uv hpG
      (hGe'.superset (mem_insert _ _)).1 hqG (hGe'.superset (mem_insert_of_mem _ rfl)).1
  obtain ⟨m, S, V, hSV, hSVm, hm, hmΓ, hαm, hSΓ, hVΓ, hS, hV⟩ := exists_chord_of_arc hK hαp
    fun x hx => ⟨hΓK (hgΓ (hαg hx)), hgΓ (hαg hx)⟩
  rw [inter_eq_right.2 hΓK] at hVΓ hV
  rw [inter_eq_right.2 hαe] at hm hmΓ hαm
  have hSK : S ⊆ K := hSV ▸ subset_union_left
  have hVK : V ⊆ K := hSV ▸ subset_union_right
  have hmV : m ⊆ V := hSVm ▸ inter_subset_right
  have hβnα : ∀ {x}, x ∈ β → x ∉ α := fun hx hx' => disjoint_left.1 hαβ hx' hx
  obtain ⟨m', S', M, hSM, hSMm, hm', hmV', hβm, hS'V, hMV, hS', hM⟩ := exists_chord_of_arc hV hβp
    fun x hx => ⟨(hVΓ.superset ⟨hgΓ (hβg hx), fun h' => hβnα hx h'.1⟩).1,
      .inl ⟨hgΓ (hβg hx), fun h' => hβnα hx h'.1⟩⟩
  rw [inter_eq_right.2 hβe] at hm' hmV' hβm
  have hVrim : V ∩ (Γ \ (α \ {p, r}) ∪ m) = Γ \ (α \ {p, r}) ∪ m :=
    inter_eq_right.2 (union_subset (hVΓ ▸ inter_subset_left) hmV)
  rw [hVrim] at hMV hM
  have hS'K : S' ⊆ K := (hSM ▸ subset_union_left : S' ⊆ V).trans hVK
  have hMK : M ⊆ K := (hSM ▸ subset_union_right : M ⊆ V).trans hVK
  have hm'K : m' ⊆ K := (hSMm ▸ inter_subset_left : m' ⊆ S').trans hS'K
  have hmK : m ⊆ K := hmV.trans hVK
  have hmR : m ∩ R = {p, r} := by
    rw [← hmΓ]
    exact subset_antisymm (fun x hx => ⟨hx.1, hKR.subset ⟨hmK hx.1, hx.2⟩⟩)
      fun x hx => ⟨hx.1, F.part_subset a hx.2.1⟩
  have hm'R : m' ∩ R = {q, s} := by
    refine subset_antisymm (fun x hx => ?_) fun x hx =>
      ⟨hβm hx, F.part_subset a (hgΓ (hβg (hβe hx))).1⟩
    have hxV : x ∈ V := (hSMm ▸ inter_subset_left : m' ⊆ S').trans (hSM ▸ subset_union_left) hx.1
    exact hmV'.subset ⟨hx.1, .inl (hVΓ.subset ⟨hxV, hKR.subset ⟨hm'K hx.1, hx.2⟩⟩)⟩
  have hmS' : Disjoint m S' := disjoint_left.2 fun x hx hx' => by
    have hxβ : x ∈ β := hS'V.subset ⟨hx', .inr hx⟩
    have hxpr : x ∈ ({p, r} : Set X) := hmR.subset ⟨hx, F.part_subset a (hgΓ (hβg hxβ)).1⟩
    exact disjoint_left.1 hαβ (hαe hxpr) hxβ
  have hmM : m ⊆ M := fun x hx =>
    ((hSM.superset (hmV hx)).resolve_left (disjoint_left.1 hmS' hx))
  have hSS' : Disjoint S S' := disjoint_left.2 fun x hx hx' => disjoint_left.1 hmS'
    (hSVm.subset ⟨hx, (hSM ▸ subset_union_left : S' ⊆ V) hx'⟩) hx'
  have hMΓ : M ∩ R = G ∪ G' := by
    have hMV' : M ∩ R ⊆ (Γ \ (α \ {p, r}) ∪ m) \ (β \ {q, s}) := fun x hx =>
      hMV.subset ⟨hx.1, .inl (hVΓ.subset ⟨(hSM ▸ subset_union_right : M ⊆ V) hx.1,
        hKR.subset ⟨hMK hx.1, hx.2⟩⟩)⟩
    refine subset_antisymm (fun x hx => hrest.subset ?_) fun x hx => ?_
    · refine ⟨⟨hKR.subset ⟨hMK hx.1, hx.2⟩, fun h' => h'.2 ?_⟩, (hMV' hx).2⟩
      rcases (hMV' hx).1 with h'' | h''
      · exact absurd h' h''.2
      · exact hmR.subset ⟨h'', hx.2⟩
    · have h' := hrest.superset hx
      exact ⟨(hMV.superset ⟨.inl h'.1, h'.2⟩).1, F.part_subset a (hGΓ hx).1⟩
  refine ⟨m, m', S, M, S', ?_, ?_, hSMm, hSS', hHe.symm ▸ hm, hHe'.symm ▸ hm', hHe.symm ▸ hmR,
    hHe'.symm ▸ hm'R, hHe.symm ▸ hαm, hHe'.symm ▸ hβm, ?_, ?_, hMΓ, ?_, ?_, ?_⟩
  · rw [union_assoc, union_comm M S', hSM, hSV]
  · refine subset_antisymm
      (fun x hx => hSVm.subset ⟨hx.1, (hSM ▸ subset_union_right : M ⊆ V) hx.2⟩)
      fun x hx => ⟨(hSVm.superset hx).1, hmM hx⟩
  · rintro x ⟨hx, hxG⟩
    exact hαm (hxG.elim (fun h' => hαG ⟨hSΓ.subset ⟨hx, hGΓ hxG⟩, h'⟩)
      fun h' => hαG' ⟨hSΓ.subset ⟨hx, hGΓ hxG⟩, h'⟩)
  · rintro x ⟨hx, hxG⟩
    have hxV : x ∈ V := (hSM ▸ subset_union_left : S' ⊆ V) hx
    have hxβ : x ∈ β := hS'V.subset ⟨hx, .inl (hVΓ.subset ⟨hxV, hGΓ hxG⟩)⟩
    exact hβm (hxG.elim (fun h' => hβG ⟨hxβ, h'⟩) fun h' => hβG' ⟨hxβ, h'⟩)
  · refine isBallPair_congr_rim hS (subset_antisymm (fun x hx => ⟨hx.1, hx.2.imp_left fun h' =>
      F.part_subset a (hgΓ (hαg h')).1⟩) fun x hx => ⟨hx.1, hx.2.imp_left fun h' =>
      hSΓ.subset ⟨hx.1, hKR.subset ⟨hSK hx.1, h'⟩⟩⟩)
  · rwa [union_sdiff_distrib, hrest,
      (disjoint_left.2 fun x hx hx' => disjoint_left.1 hmS' hx (hS'V.superset hx'.1).1 :
        Disjoint m (β \ {q, s})).sdiff_eq_left] at hM
  · refine isBallPair_congr_rim hS' (subset_antisymm (fun x hx => ⟨hx.1, hx.2.imp_left fun h' =>
      F.part_subset a (hgΓ (hβg h')).1⟩) fun x hx => ⟨hx.1, hx.2.imp_left fun h' => ?_⟩)
    exact hS'V.subset ⟨hx.1, .inl (hVΓ.subset
      ⟨(hSM ▸ subset_union_left : S' ⊆ V) hx.1, hKR.subset ⟨hS'K hx.1, h'⟩⟩)⟩

end NormalSurfaces
