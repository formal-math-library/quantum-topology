/-
Truncation of periodic families to compact sets of coordinates.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fill.Shell

/-!
# Truncation of periodic families

A map of the part of a Euclidean factor is truncatable if, for every radius, a move supported over
a ball agrees with it over the ball of that radius and moves the coordinate by a bound independent
of the radius.  Composites of truncatable maps are truncatable, and so is the periodic sum of the
translates of a move supported over a small ball.

## Main definitions

* `Topology.EuclideanFactor.IsTruncatable P h Z g`.

## Main results

* `Topology.EuclideanFactor.IsTruncatable.comp`.
* `Topology.EuclideanFactor.exists_periodic_sum`: the periodic sum of a small move.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology

/-- Only finitely many points of a separated subgroup lie in a ball. -/
theorem finite_inter_closedBall {V : Type} [NormedAddCommGroup V] [ProperSpace V]
    {Γ : AddSubgroup V} {p : ℝ} (hp : 0 < p) (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (c : V) (r : ℝ) :
    Finite {γ : Γ // dist (γ : V) c ≤ r} := by
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall c r) (half_pos hp)
  have := htf.to_subtype
  choose f hft hf using fun γ : {γ : Γ // dist (γ : V) c ≤ r} =>
    mem_iUnion₂.1 (ht (mem_closedBall.2 γ.2))
  refine Finite.of_injective (fun γ => (⟨f γ, hft γ⟩ : t)) fun γ γ' h => ?_
  by_contra hne
  have h1 := hΓ _ (Γ.sub_mem γ.1.2 γ'.1.2)
    (sub_ne_zero.2 fun h => hne (Subtype.ext (Subtype.ext h)))
  rw [← dist_eq_norm] at h1
  have h2 : f γ = f γ' := congrArg Subtype.val h
  have h3 := mem_ball.1 (hf γ)
  have h4 := mem_ball.1 (hf γ')
  rw [← h2] at h4
  linarith [dist_triangle_right (γ.1 : V) (γ'.1 : V) (f γ)]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable (P : EuclideanFactor V Y)

/-- For some bound, over every ball a move agrees with the map, moves the coordinate by at most the
bound, is the identity outside the block up to height `h` of a ball larger by the bound, and is
the identity on the fibres over `Z`. -/
def IsTruncatable (h : ℝ) (Z : Set E) (g : E × Y.carrier → Y.carrier) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ M : ℝ, ∃ F : PartialFamily E Y, F.IsMove ∧
    (∀ z, z.2 ∉ P.block (closedBall 0 (M + L)) h → F.fn z = z.2) ∧
    (∀ z, z.2 ∈ P.domain → F.fn z ∈ P.domain ∧ dist (P.coord (F.fn z)) (P.coord z.2) ≤ L) ∧
    (∀ z, z.2 ∈ P.domain → ‖P.coord z.2‖ ≤ M → F.fn z = g z) ∧
    ∀ e ∈ Z, ∀ y, F.fn (e, y) = y

variable {P} {h : ℝ} {Z : Set E} {g g₁ g₂ : E × Y.carrier → Y.carrier}

theorem isTruncatable_snd : P.IsTruncatable h Z fun z : E × Y.carrier => z.2 :=
  ⟨0, le_rfl, fun _ => ⟨PartialFamily.refl E Y, PartialFamily.isMove_refl, fun _ _ => rfl,
    fun _ hz => ⟨hz, (dist_self _).le⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem IsTruncatable.congr (hg : P.IsTruncatable h Z g)
    (he : ∀ z, z.2 ∈ P.domain → g₁ z = g z) : P.IsTruncatable h Z g₁ := by
  obtain ⟨L, hL, hF⟩ := hg
  refine ⟨L, hL, fun M => ?_⟩
  obtain ⟨F, hm, hout, hd, heq, hZ⟩ := hF M
  exact ⟨F, hm, hout, hd, fun z hz hM => (heq z hz hM).trans (he z hz).symm, hZ⟩

/-- Truncatable maps compose. -/
theorem IsTruncatable.comp (h₂ : P.IsTruncatable h Z g₂) (h₁ : P.IsTruncatable h Z g₁) :
    P.IsTruncatable h Z fun z => g₂ (z.1, g₁ z) := by
  obtain ⟨L₁, hL₁, hF₁⟩ := h₁
  obtain ⟨L₂, hL₂, hF₂⟩ := h₂
  refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun M => ?_⟩
  obtain ⟨F₁, hm₁, hout₁, hd₁, heq₁, hZ₁⟩ := hF₁ M
  obtain ⟨F₂, hm₂, hout₂, hd₂, heq₂, hZ₂⟩ := hF₂ (M + L₁)
  refine ⟨F₁.trans F₂, hm₁.trans hm₂, fun z hz => ?_, fun z hz => ?_, fun z hz hM => ?_,
    fun e he y => ?_⟩ <;> rw [PartialFamily.fn_trans (hm₁.mem_source _)]
  · rw [hout₁ z fun hz' => hz
      (block_mono (closedBall_subset_closedBall (by linarith)) le_rfl hz'),
      hout₂ (z.1, z.2) fun hz' => hz
      (block_mono (closedBall_subset_closedBall (by linarith)) le_rfl hz')]
  · obtain ⟨h1, h1d⟩ := hd₁ z hz
    obtain ⟨h2, h2d⟩ := hd₂ (z.1, F₁.fn z) h1
    exact ⟨h2, (dist_triangle _ (P.coord (F₁.fn z)) _).trans (by linarith)⟩
  · obtain ⟨h1, h1d⟩ := hd₁ z hz
    rw [dist_eq_norm] at h1d
    rw [heq₂ (z.1, F₁.fn z) h1
      (by linarith [norm_sub_norm_le (P.coord (F₁.fn z)) (P.coord z.2)]), heq₁ z hz hM]
  · rw [hZ₁ e he y]
    exact hZ₂ e he y

/-- Truncatable maps pull back along smooth maps of the parameters. -/
theorem IsTruncatable.pullback (hg : P.IsTruncatable h Z g) {A : E' → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    P.IsTruncatable h (A ⁻¹' Z) fun z => g (A z.1, z.2) := by
  obtain ⟨L, hL, hF⟩ := hg
  refine ⟨L, hL, fun M => ?_⟩
  obtain ⟨F, hm, hout, hd, heq, hZ⟩ := hF M
  exact ⟨F.pullback A hA, hm.pullback _, fun z hz => hout (A z.1, z.2) hz,
    fun z hz => hd (A z.1, z.2) hz, fun z hz hM => heq (A z.1, z.2) hz hM,
    fun e he y => hZ (A e) he y⟩

/-- **The periodic sum of a small move**: a move supported in the block of a ball of radius less
than half the separation of `Γ` gives a periodic family over the domain, equal to its translates
near the translated balls, the identity elsewhere and truncatable. -/
theorem exists_periodic_sum [ProperSpace V] {Γ : AddSubgroup V} {p s : ℝ}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (hs : 0 ≤ s) (hsp : 2 * s < p) {Φ : PartialFamily E Y}
    {a : V} (hΦ : Φ.IsMove) (hout : ∀ z, z.2 ∉ P.block (closedBall a s) h → Φ.fn z = z.2)
    (hZ : ∀ e ∈ Z, ∀ y, Φ.fn (e, y) = y) :
    ∃ G : PartialFamily E Y, G.source = univ ×ˢ P.domain ∧ G.target = univ ×ˢ P.domain ∧
      (∀ γ ∈ Γ, ∀ z, z.2 ∈ P.domain → dist (P.coord z.2) (a + γ) ≤ s →
        G.fn z = P.shift γ (Φ.fn (z.1, P.shift (-γ) z.2))) ∧
      (∀ z, z.2 ∈ P.domain → (∀ γ ∈ Γ, s < dist (P.coord z.2) (a + γ)) → G.fn z = z.2) ∧
      (∀ z, z.2 ∈ P.domain → h < P.height z.2 → G.fn z = z.2) ∧
      (∀ γ ∈ Γ, ∀ z, z.2 ∈ P.domain → G.fn (z.1, P.shift γ z.2) = P.shift γ (G.fn z)) ∧
      P.IsTruncatable h Z G.fn := by
  have hsep : ∀ i j : Γ, i ≠ j → p ≤ dist (i : V) (j : V) := fun i j hij => by
    rw [dist_eq_norm]
    exact hΓ _ (Γ.sub_mem i.2 j.2) (sub_ne_zero.2 fun h => hij (Subtype.ext h))
  obtain ⟨G, hGs, hGt, hGin, hGfar⟩ :=
    exists_translates (P := P) (fun γ : Γ => (γ : V)) hsep hsp hΦ hout
  have hΦd : ∀ z : E × Y.carrier, z.2 ∈ P.domain → Φ.fn z ∈ P.domain := fun z hz =>
    ((hΦ.mk_fn_mem_iff (W := univ ×ˢ P.domain)
      (fun w hw => hout w fun hw' => hw ⟨trivial, hw'.1⟩) z).2 ⟨trivial, hz⟩).2
  have hid : ∀ (γ : V) (z : E × Y.carrier), z.2 ∈ P.domain →
      P.shift (-γ) z.2 ∉ P.block (closedBall a s) h →
      P.shift γ (Φ.fn (z.1, P.shift (-γ) z.2)) = z.2 := fun γ z hz hb => by
    rw [hout _ hb, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
  -- a translated move changes the coordinate by at most the diameter of the ball
  have hdist : ∀ (γ : V) (z : E × Y.carrier), z.2 ∈ P.domain →
      dist (P.coord (P.shift γ (Φ.fn (z.1, P.shift (-γ) z.2)))) (P.coord z.2) ≤ 2 * s := by
    intro γ z hz
    by_cases hb : P.shift (-γ) z.2 ∈ P.block (closedBall a s) h
    · have him := ((hΦ.mk_fn_mem_iff (W := univ ×ˢ P.block (closedBall a s) h)
        (fun w hw => hout w fun hw' => hw ⟨trivial, hw'⟩) (z.1, P.shift (-γ) z.2)).2
          ⟨trivial, hb⟩).2
      have h1 := mem_closedBall.1 him.2.1
      have h2 := mem_closedBall.1 hb.2.1
      rw [P.coord_shift _ hz] at h2
      rw [P.coord_shift _ him.1]
      calc _ = dist (P.coord (Φ.fn (z.1, P.shift (-γ) z.2))) (P.coord z.2 + -γ) := by
            rw [← dist_add_right _ (P.coord z.2 + -γ) γ, neg_add_cancel_right]
        _ ≤ _ := dist_triangle_right _ _ a
        _ ≤ 2 * s := by linarith
    · rw [hid γ z hz hb, dist_self]
      linarith
  refine ⟨G, hGs, hGt, fun γ hγ z hz hd => hGin z hz ⟨γ, hγ⟩ hd,
    fun z hz hfar => hGfar z hz fun i => hfar i i.2, fun z hz hzh => ?_, fun γ hγ z hz => ?_, ?_⟩
  · by_cases hnear : ∃ i : Γ, dist (P.coord z.2) (a + i) ≤ s
    · obtain ⟨i, hi⟩ := hnear
      refine (hGin z hz i hi).trans (hid _ z hz fun hb => ?_)
      have h1 := hb.2.2
      rw [P.height_shift _ hz] at h1
      exact hzh.not_ge h1
    · push Not at hnear
      exact hGfar z hz hnear
  · have hcs : P.coord (P.shift γ z.2) = P.coord z.2 + γ := P.coord_shift _ hz
    by_cases hnear : ∃ i : Γ, dist (P.coord z.2) (a + i) ≤ s
    · obtain ⟨i, hi⟩ := hnear
      rw [hGin z hz i hi, hGin (z.1, P.shift γ z.2) (P.shift_mem _ hz) (i + ⟨γ, hγ⟩)
        (by rw [hcs, AddSubgroup.coe_add, ← add_assoc, dist_add_right]; exact hi)]
      simp only [AddSubgroup.coe_add]
      rw [P.shift_shift _ _ hz, show -((i : V) + γ) + γ = -(i : V) by abel,
        P.shift_shift _ _ (hΦd _ (P.shift_mem _ hz)), add_comm γ]
    · push Not at hnear
      rw [hGfar z hz hnear, hGfar (z.1, P.shift γ z.2) (P.shift_mem _ hz) fun i => ?_]
      have h1 := hnear (i - ⟨γ, hγ⟩)
      rw [AddSubgroup.coe_sub, ← dist_add_right _ _ γ, add_assoc, sub_add_cancel] at h1
      rwa [hcs]
  · -- the sum of the translates near a ball
    refine ⟨2 * s, by linarith, fun M => ?_⟩
    have := finite_inter_closedBall (lt_of_le_of_lt (by linarith) hsp) hΓ (-a) (M + s)
    let ι := {γ : Γ // dist (γ : V) (-a) ≤ M + s}
    obtain ⟨F, hFs, hFt, hFin, hFfar⟩ := exists_translates (P := P) (fun γ : ι => (γ.1 : V))
      (fun i j hij => hsep _ _ fun h => hij (Subtype.ext h)) hsp hΦ hout
    have hsupp : ∀ z ∈ F.source, z.2 ∉ P.block (closedBall 0 (M + 2 * s)) h →
        F.fn z = z.2 := fun z hz hzb => by
      have hz' : z.2 ∈ P.domain := (hFs ▸ hz).2
      by_cases hnear : ∃ i : ι, dist (P.coord z.2) (a + i.1) ≤ s
      · obtain ⟨i, hi⟩ := hnear
        refine (hFin z hz' i hi).trans (hid _ z hz' fun hb => hzb ⟨hz', ?_, ?_⟩)
        · rw [mem_closedBall_zero_iff]
          have h1 := i.2
          rw [dist_eq_norm, sub_neg_eq_add, add_comm] at h1
          rw [dist_eq_norm] at hi
          linarith [norm_sub_norm_le (P.coord z.2) (a + i.1)]
        · exact P.height_shift _ hz' ▸ hb.2.2
      · push Not at hnear
        exact hFfar z hz' hnear
    obtain ⟨Ψ, hΨ, hΨin, hΨout⟩ := F.exists_extendRefl P.isOpen_domain hFs hFt
      (isClosed_block (isCompact_closedBall 0 (M + 2 * s)) h) (block_subset_domain _ _) hsupp
    refine ⟨Ψ, hΨ, hΨout, fun z hz => ?_, fun z hz hM => ?_, fun e he y => ?_⟩
    · rw [hΨin z hz]
      refine ⟨(hFt ▸ F.mk_fn_mem_target (hFs ▸ ⟨trivial, hz⟩ : z ∈ F.source)).2, ?_⟩
      by_cases hnear : ∃ i : ι, dist (P.coord z.2) (a + i.1) ≤ s
      · obtain ⟨i, hi⟩ := hnear
        rw [hFin z hz i hi]
        exact hdist _ z hz
      · push Not at hnear
        rw [hFfar z hz hnear, dist_self]
        linarith
    · rw [hΨin z hz]
      by_cases hnear : ∃ i : Γ, dist (P.coord z.2) (a + i) ≤ s
      · obtain ⟨i, hi⟩ := hnear
        have hmem : dist (i : V) (-a) ≤ M + s := by
          rw [dist_eq_norm, sub_neg_eq_add, add_comm]
          rw [dist_eq_norm] at hi
          linarith [norm_sub_norm_le (a + (i : V)) (P.coord z.2),
            norm_sub_rev (a + (i : V)) (P.coord z.2)]
        rw [hFin z hz ⟨i, hmem⟩ hi, hGin z hz i hi]
      · push Not at hnear
        rw [hGfar z hz hnear, hFfar z hz fun i => hnear i.1]
    · by_cases hy : y ∈ P.domain
      · rw [hΨin (e, y) hy]
        by_cases hnear : ∃ i : ι, dist (P.coord y) (a + i.1) ≤ s
        · obtain ⟨i, hi⟩ := hnear
          rw [hFin (e, y) hy i hi, hZ e he, P.shift_shift _ _ hy, add_neg_cancel,
            P.shift_zero hy]
        · push Not at hnear
          exact hFfar (e, y) hy hnear
      · exact hΨout (e, y) fun hb => hy hb.1

end EuclideanFactor

end Topology
