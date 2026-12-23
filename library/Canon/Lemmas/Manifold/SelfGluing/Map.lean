/-
The gluing map of a manifold with two ends glued.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SelfGluing

/-!
# The map onto a manifold with two ends glued

A manifold with two collared ends maps onto the manifold with these ends glued: the map is smooth,
injective off the ends, and identifies the two ends.

## Main definition

* `Manifold.SelfGluing.shift`: a collar as a half of the band about the seam.

## Main results

* `Manifold.SelfGluing.exists_glue`: the gluing map.
* `Manifold.SelfGluing.contMDiff_glue`: it is smooth.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SelfGluing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N]
  {W : Type} [TopologicalSpace W] {c : Bool → EuclideanHalfSpace 1 × N → W}

/-- The point over the side `b` of the core which is as far from the core as `p` is from the end. -/
def shift (b : Bool) (p : EuclideanHalfSpace 1 × N) : EuclideanHalfSpace 1 × N :=
  (halfLineMk (if b then 1 + halfLineCoord p.1 else 1 - halfLineCoord p.1), p.2)

section Shift

variable {b : Bool} {p : EuclideanHalfSpace 1 × N} (hp : halfLineCoord p.1 < 1)

include hp

omit [TopologicalSpace N] in
theorem halfLineCoord_shift : halfLineCoord (shift b p).1 =
    if b then 1 + halfLineCoord p.1 else 1 - halfLineCoord p.1 := by
  have h := halfLineCoord_nonneg p.1
  refine halfLineCoord_mk_of_nonneg ?_
  split_ifs <;> linarith

theorem shift_mem_band : shift b p ∈ band N := by
  have h := halfLineCoord_nonneg p.1
  refine ⟨?_, ?_⟩ <;> rw [halfLineCoord_shift hp] <;> split_ifs <;> linarith

omit [TopologicalSpace N] [TopologicalSpace W] in
theorem side_shift (h0 : 0 < halfLineCoord p.1) : side c (shift b p) = c b p := by
  have h := halfLineCoord_shift (b := b) hp
  cases b
  · have h1 : halfLineCoord (shift false p).1 = 1 - halfLineCoord p.1 := h
    rw [side, h1, decide_eq_false (by linarith), abs_of_neg (by linarith)]
    exact congrArg (c false) (Prod.ext ((congrArg halfLineMk (by ring)).trans
      (halfLineMk_coord p.1)) rfl)
  · have h1 : halfLineCoord (shift true p).1 = 1 + halfLineCoord p.1 := h
    rw [side, h1, decide_eq_true (by linarith), abs_of_pos (by linarith)]
    exact congrArg (c true) (Prod.ext ((congrArg halfLineMk (by ring)).trans
      (halfLineMk_coord p.1)) rfl)

theorem contMDiffAt_shift [ChartedSpace G N] :
    ContMDiffAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (shift b) p := by
  refine ContMDiffAt.prodMk (contMDiffAt_iff_halfLineCoord_comp.2 ?_) contMDiffAt_snd
  have h : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ fun q : EuclideanHalfSpace 1 × N =>
      if b then 1 + halfLineCoord q.1 else 1 - halfLineCoord q.1 := by
    have h1 : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ fun q : EuclideanHalfSpace 1 × N =>
      halfLineCoord q.1 := contMDiff_halfLineCoord.comp contMDiff_fst
    cases b
    · exact (contDiff_const.sub contDiff_id).contMDiff.comp h1
    · exact (contDiff_const.add contDiff_id).contMDiff.comp h1
  refine h.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
    continuous_const).mem_nhds hp] with q hq
  exact halfLineCoord_shift hq

end Shift

omit [TopologicalSpace W] in
/-- Every point of the band is over one of the sides of the core. -/
theorem exists_shift_eq {p : EuclideanHalfSpace 1 × N} (hp : p ∈ band N) :
    ∃ b q, halfLineCoord q.1 < 1 ∧ shift b q = p := by
  obtain ⟨h0, h2⟩ := hp
  rcases le_total (halfLineCoord p.1) 1 with h | h
  · have h1 : halfLineCoord (halfLineMk (1 - halfLineCoord p.1)) = 1 - halfLineCoord p.1 :=
      halfLineCoord_mk_of_nonneg (by linarith)
    refine ⟨false, (halfLineMk (1 - halfLineCoord p.1), p.2), by rw [h1]; linarith, ?_⟩
    refine Prod.ext ((congrArg halfLineMk ?_).trans (halfLineMk_coord p.1)) rfl
    show 1 - halfLineCoord (halfLineMk (1 - halfLineCoord p.1)) = _
    rw [h1]
    ring
  · have h1 : halfLineCoord (halfLineMk (halfLineCoord p.1 - 1)) = halfLineCoord p.1 - 1 :=
      halfLineCoord_mk_of_nonneg (by linarith)
    refine ⟨true, (halfLineMk (halfLineCoord p.1 - 1), p.2), by rw [h1]; linarith, ?_⟩
    refine Prod.ext ((congrArg halfLineMk ?_).trans (halfLineMk_coord p.1)) rfl
    show 1 + halfLineCoord (halfLineMk (halfLineCoord p.1 - 1)) = _
    rw [h1]
    ring

section Glue

variable [T2Space W] [CompactSpace N] {hc : ∀ b, Continuous (c b)} {M : Type}
  {j : band N → M} {k : offEnds hc → M}

/-- The points which are not at the ends. -/
theorem mem_offEnds_iff (hi : ∀ b, Injective (c b))
    (hdis : Disjoint (range (c false)) (range (c true))) {b : Bool}
    {p : EuclideanHalfSpace 1 × N} : c b p ∈ offEnds hc ↔ 0 < halfLineCoord p.1 := by
  refine ⟨fun h => not_le.1 fun h' => h (mem_iUnion.2 ⟨b, p, h', rfl⟩), fun h h' => ?_⟩
  obtain ⟨b', q, hq, hqp⟩ := mem_iUnion.1 h'
  obtain rfl : b' = b := by
    cases b <;> cases b'
    · rfl
    · exact absurd ⟨q, hqp⟩ (disjoint_left.1 hdis ⟨p, rfl⟩)
    · exact absurd ⟨p, rfl⟩ (disjoint_left.1 hdis ⟨q, hqp⟩)
    · rfl
  obtain rfl := hi _ hqp
  exact h.not_ge hq

/-- A point which is not off the ends is at an end. -/
theorem exists_eq_of_notMem_offEnds {w : W} (hw : w ∉ offEnds hc) :
    ∃ b y, w = c b (halfLineMk 0, y) := by
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hw)
  have h0 : p.1 = halfLineMk 0 := by
    rw [← halfLineMk_coord p.1, le_antisymm hp (halfLineCoord_nonneg _)]
  exact ⟨b, p.2, by rw [← h0]⟩

/-- **The gluing map** is the given map off the ends, and the two collars are the two halves of the
band. -/
theorem exists_glue (hi : ∀ b, Injective (c b))
    (hdis : Disjoint (range (c false)) (range (c true)))
    (hjk : ∀ p w, j p = k w ↔ halfLineCoord p.1.1 ≠ 1 ∧ side c p = w) :
    ∃ g : W → M, (∀ w : offEnds hc, g w = k w) ∧
      ∀ b p (hp : halfLineCoord p.1 < 1), g (c b p) = j ⟨shift b p, shift_mem_band hp⟩ := by
  have key : ∀ w : W, ∃ m : M, (∀ h : w ∈ offEnds hc, m = k ⟨w, h⟩) ∧
      ∀ b p (hp : halfLineCoord p.1 < 1), c b p = w → m = j ⟨shift b p, shift_mem_band hp⟩ := by
    intro w
    by_cases hw : w ∈ offEnds hc
    · refine ⟨k ⟨w, hw⟩, fun _ => rfl, fun b p hp h => ((hjk _ _).2 ⟨?_, ?_⟩).symm⟩
      · have h0 := (mem_offEnds_iff (hc := hc) hi hdis).1 (h ▸ hw)
        show halfLineCoord (shift b p).1 ≠ 1
        rw [halfLineCoord_shift hp]
        split_ifs <;> intro h' <;> linarith
      · exact (side_shift hp ((mem_offEnds_iff (hc := hc) hi hdis).1 (h ▸ hw))).trans h
    · obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 (not_not.1 hw)
      have hq1 : halfLineCoord q.1 < 1 := lt_of_le_of_lt hq one_pos
      refine ⟨j ⟨shift b q, shift_mem_band hq1⟩, fun h => absurd h hw, fun b' p hp h => ?_⟩
      have hp0 : halfLineCoord p.1 = 0 := le_antisymm (not_lt.1 fun h0 =>
        hw (h ▸ (mem_offEnds_iff (hc := hc) hi hdis).2 h0)) (halfLineCoord_nonneg _)
      have hq0 : halfLineCoord q.1 = 0 := le_antisymm hq (halfLineCoord_nonneg _)
      have hb : b' = b := by
        cases b <;> cases b'
        · rfl
        · exact absurd ⟨p, h⟩ (disjoint_left.1 hdis ⟨q, rfl⟩)
        · exact absurd ⟨q, rfl⟩ (disjoint_left.1 hdis ⟨p, h⟩)
        · rfl
      subst hb
      obtain rfl := hi _ h
      rfl
  choose g hg hg' using key
  exact ⟨g, fun w => hg w w.2, fun b p hp => hg' _ b p hp rfl⟩

end Glue

section Properties

variable [T2Space W] [CompactSpace N] [ChartedSpace G N]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) W] {E H : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {hc : ∀ b, Continuous (c b)} {j : band N → M}
  {k : offEnds hc → M} {g : W → M} (hgk : ∀ w : offEnds hc, g w = k w)
  (hgj : ∀ b p (hp : halfLineCoord p.1 < 1), g (c b p) = j ⟨shift b p, shift_mem_band hp⟩)

omit [ChartedSpace G N] in
include hgk in
/-- Off the ends the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glue (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k) {w : W}
    (hw : w ∈ offEnds hc) : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ g w :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (j := Subtype.val) (w := (⟨w, hw⟩ : offEnds hc))
    (isLocalDiffeomorph_subtype_val _ _) (hk ⟨w, hw⟩) (.of_forall hgk)

include hgk hgj

/-- **The gluing map is smooth.** -/
theorem contMDiff_glue
    (hcd : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ j)
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k) : ContMDiff ((𝓡∂ 1).prod J) I ∞ g := by
  intro w
  by_cases hw : w ∈ offEnds hc
  · exact (isLocalDiffeomorphAt_glue hgk hk hw).contMDiffAt
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hw)
  have hp1 : halfLineCoord p.1 < 1 := lt_of_le_of_lt hp one_pos
  rw [← (hcd b p).contMDiffAt_comp_iff]
  let j' : EuclideanHalfSpace 1 × N → M := extend Subtype.val j fun _ => g (c b p)
  have he (q : band N) : j' q = j q := Subtype.val_injective.extend_apply _ _ q
  have hj' : ContMDiffAt ((𝓡∂ 1).prod J) I ∞ j' (shift b p) :=
    (contMDiffAt_subtype_iff (x := (⟨shift b p, shift_mem_band hp1⟩ : band N))).1
      ((hj _).contMDiffAt.congr_of_eventuallyEq (.of_forall he))
  refine (hj'.comp p (contMDiffAt_shift hp1)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
    continuous_const).mem_nhds hp1] with q hq
  exact (hgj b q hq).trans (he ⟨shift b q, shift_mem_band hq⟩).symm

omit [ChartedSpace G N] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) W] [TopologicalSpace M]

theorem surjective_glue (hcov : ∀ m, m ∈ range j ∨ m ∈ range k) : Surjective g := by
  intro m
  rcases hcov m with ⟨⟨p, hp⟩, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨b, q, hq, rfl⟩ := exists_shift_eq hp
    exact ⟨c b q, hgj b q hq⟩
  · exact ⟨w, hgk w⟩

/-- Only the two ends are glued. -/
theorem eq_or_of_glue_eq (hji : Injective j) (hki : Injective k)
    (hjk : ∀ p w, j p = k w ↔ halfLineCoord p.1.1 ≠ 1 ∧ side c p = w) {w w' : W}
    (h : g w = g w') : w = w' ∨
      ∃ b y, w = c b (halfLineMk 0, y) ∧ w' = c (!b) (halfLineMk 0, y) := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0' : halfLineCoord (halfLineMk 0) < 1 := by
    rw [h0]
    exact one_pos
  have h2 : ∀ b (y : N) (w : offEnds hc), g w ≠ g (c b (halfLineMk 0, y)) := fun b y w hw => by
    rw [hgk, hgj b (halfLineMk 0, y) h0'] at hw
    refine ((hjk _ _).1 hw.symm).1 ?_
    show halfLineCoord (shift b (halfLineMk 0, y)).1 = 1
    rw [halfLineCoord_shift h0', h0]
    simp
  by_cases hw : w ∈ offEnds hc <;> by_cases hw' : w' ∈ offEnds hc
  · exact .inl (congrArg Subtype.val (hki ((hgk ⟨w, hw⟩).symm.trans (h.trans (hgk ⟨w', hw'⟩)))))
  · obtain ⟨b, y, rfl⟩ := exists_eq_of_notMem_offEnds hw'
    exact absurd h (h2 b y ⟨w, hw⟩)
  · obtain ⟨b, y, rfl⟩ := exists_eq_of_notMem_offEnds hw
    exact absurd h.symm (h2 b y ⟨w', hw'⟩)
  · obtain ⟨b, y, rfl⟩ := exists_eq_of_notMem_offEnds hw
    obtain ⟨b', y', rfl⟩ := exists_eq_of_notMem_offEnds hw'
    rw [hgj b _ h0', hgj b' _ h0'] at h
    obtain rfl : y = y' := congrArg (fun p => p.1.2) (hji h)
    rcases eq_or_ne b' b with rfl | hb
    · exact .inl rfl
    · exact .inr ⟨b, y, rfl, by rw [Bool.eq_not.2 hb]⟩

end Properties

section Ends

variable {M : Type} {j : band N → M} {g : W → M}
  (hgj : ∀ b p (hp : halfLineCoord p.1 < 1), g (c b p) = j ⟨shift b p, shift_mem_band hp⟩)

include hgj

omit [TopologicalSpace W] in
/-- The two ends are glued at their points. -/
theorem glue_end_eq (b : Bool) (y : N) :
    g (c b (halfLineMk 0, y)) = g (c (!b) (halfLineMk 0, y)) := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0' : halfLineCoord (halfLineMk 0) < 1 := by
    rw [h0]
    exact one_pos
  rw [hgj b _ h0', hgj (!b) _ h0']
  refine congrArg j (Subtype.ext (Prod.ext (congrArg halfLineMk ?_) rfl))
  simp [h0]

omit [TopologicalSpace W] in
/-- The boundary points of the core are those of the ends. -/
theorem isBoundaryPoint_glue_iff [ChartedSpace G N] {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ j) (b : Bool) (y : N) :
    I.IsBoundaryPoint (g (c b (halfLineMk 0, y))) ↔ J.IsBoundaryPoint y := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0' : halfLineCoord (halfLineMk 0) < 1 := by
    rw [h0]
    exact one_pos
  rw [hgj b _ h0', ← (hj _).isBoundaryPoint_iff (by simp),
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  show shift b (halfLineMk 0, y) ∈ ((𝓡∂ 1).prod J).boundary _ ↔ _
  rw [ModelWithCorners.boundary_prod]
  refine ⟨fun h => h.elim And.right fun h => ?_, fun h => .inl ⟨mem_univ _, h⟩⟩
  have h1 : halfLineCoord (shift b (halfLineMk 0, y)).1 = 0 :=
    (mem_boundary_euclideanHalfSpace_iff _).1 h.1
  rw [halfLineCoord_shift h0', h0] at h1
  simp at h1

end Ends

end Manifold.SelfGluing
