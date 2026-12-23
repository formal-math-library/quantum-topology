/-
Translates of moves along a Euclidean factor.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Glue

/-!
# Translates of moves along a Euclidean factor

A block is the part over a set of coordinates up to a height; over a compact set it is compact.
A move which is the identity outside the block of a small ball can be repeated at separated
translations: the sum is a family over the whole part of the factor.

## Main definitions

* `Topology.EuclideanFactor.block`, `Topology.EuclideanFactor.shiftFamily`.

## Main results

* `Topology.EuclideanFactor.exists_translates`: the sum of the translates of a move.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology.EuclideanFactor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace} (P : EuclideanFactor V Y)

/-- The part over `B` up to the height `h`. -/
def block (B : Set V) (h : ℝ) : Set Y.carrier :=
  {y | y ∈ P.domain ∧ P.coord y ∈ B ∧ P.height y ≤ h}

variable {P}

theorem block_subset_domain (B : Set V) (h : ℝ) : P.block B h ⊆ P.domain := fun _ hy => hy.1

theorem isClosed_block {B : Set V} (hB : IsCompact B) (h : ℝ) : IsClosed (P.block B h) :=
  (P.isCompact_block B hB h).isClosed

theorem block_mono {B B' : Set V} {h h' : ℝ} (hB : B ⊆ B') (hh : h ≤ h') :
    P.block B h ⊆ P.block B' h' :=
  fun _ hy => ⟨hy.1, hB hy.2.1, hy.2.2.trans hh⟩

variable (P)

/-- The translation by `v`, as a family over the domain. -/
def shiftFamily (v : V) : PartialFamily E Y :=
  PartialFamily.ofMaps (fun z => P.shift v z.2) (fun z => P.shift (-v) z.2)
    (univ ×ˢ P.domain) (univ ×ˢ P.domain)
    (isOpen_univ.prod P.isOpen_domain) (isOpen_univ.prod P.isOpen_domain)
    (fun z hz => ⟨⟨trivial, P.shift_mem _ hz.2⟩, by
      rw [P.shift_shift _ _ hz.2, neg_add_cancel, P.shift_zero hz.2]⟩)
    (fun z hz => ⟨⟨trivial, P.shift_mem _ hz.2⟩, by
      rw [P.shift_shift _ _ hz.2, add_neg_cancel, P.shift_zero hz.2]⟩)
    (P.continuousOn_shift.comp (continuousOn_const.prodMk continuousOn_snd)
      fun z hz => ⟨trivial, hz.2⟩)
    (P.continuousOn_shift.comp (continuousOn_const.prodMk continuousOn_snd)
      fun z hz => ⟨trivial, hz.2⟩)
    ((P.smooth_shift E univ (fun _ => v) isOpen_univ contDiffOn_const).mono
      fun z hz => ⟨hz.2, trivial⟩)
    ((P.smooth_shift E univ (fun _ => -v) isOpen_univ contDiffOn_const).mono
      fun z hz => ⟨hz.2, trivial⟩)

variable {P}

/-- A point translated back lies in a ball exactly when it lies in the translated ball. -/
theorem mem_block_shift_neg {a v : V} {s h : ℝ} {y : Y.carrier} (hy : y ∈ P.domain) :
    P.shift (-v) y ∈ P.block (closedBall a s) h ↔ y ∈ P.block (closedBall (a + v) s) h := by
  simp only [block, mem_ofPred_eq, mem_closedBall, P.shift_mem _ hy, hy, true_and,
    P.coord_shift _ hy, P.height_shift _ hy, dist_eq_norm]
  rw [show P.coord y + -v - a = P.coord y - (a + v) by abel]

/-- A move supported in the block of a ball, translated. -/
theorem exists_translate [ProperSpace V] {Φ : PartialFamily E Y} {a : V} {s h : ℝ}
    (hΦ : Φ.IsMove) (hout : ∀ z, z.2 ∉ P.block (closedBall a s) h → Φ.fn z = z.2) (v : V) :
    ∃ Ψ : PartialFamily E Y, Ψ.IsMove ∧
      (∀ z, z.2 ∈ P.domain → Ψ.fn z = P.shift v (Φ.fn (z.1, P.shift (-v) z.2))) ∧
      ∀ z, z.2 ∉ P.block (closedBall (a + v) s) h → Ψ.fn z = z.2 := by
  have hdom : ∀ z : E × Y.carrier, z.2 ∈ P.domain → Φ.fn z ∈ P.domain := fun z hz =>
    ((hΦ.mk_fn_mem_iff (W := univ ×ˢ P.domain)
      (fun w hw => hout w fun hw' => hw ⟨trivial, hw'.1⟩) z).2 ⟨trivial, hz⟩).2
  have hdom' : ∀ z : E × Y.carrier, z.2 ∈ P.domain → Φ.symm.fn z ∈ P.domain := fun z hz => by
    by_contra hcon
    have h1 := hout (z.1, Φ.symm.fn z) fun hw => hcon hw.1
    rw [hΦ.fn_symm_fn] at h1
    exact hcon (by rwa [← show z.2 = Φ.symm.fn z from h1])
  let F : PartialFamily E Y :=
    (P.shiftFamily (E := E) (-v)).trans (Φ.trans (P.shiftFamily v))
  have hfn : ∀ z : E × Y.carrier, z.2 ∈ P.domain →
      F.fn z = P.shift v (Φ.fn (z.1, P.shift (-v) z.2)) := fun z hz => by
    rw [PartialFamily.fn_trans (show z ∈ (P.shiftFamily (E := E) (-v)).source from ⟨trivial, hz⟩),
      PartialFamily.fn_trans (hΦ.mem_source _)]
    rfl
  have hs : F.source = univ ×ˢ P.domain := by
    ext z
    rw [PartialFamily.mem_trans_source, PartialFamily.mem_trans_source]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hΦ.mem_source _, trivial,
      hdom _ (P.shift_mem _ hz.2)⟩⟩
  have ht : F.target = univ ×ˢ P.domain := by
    ext z
    change z ∈ F.symm.source ↔ _
    rw [show F.symm = ((P.shiftFamily v).symm.trans Φ.symm).trans (P.shiftFamily (-v)).symm from rfl,
      PartialFamily.mem_trans_source, PartialFamily.mem_trans_source]
    refine ⟨fun hz => hz.1.1, fun hz => ⟨⟨hz, hΦ.mem_target _⟩, trivial, ?_⟩⟩
    rw [PartialFamily.fn_trans (show z ∈ (P.shiftFamily v).symm.source from hz)]
    exact hdom' _ (P.shift_mem _ hz.2)
  obtain ⟨Ψ, hΨ, hΨin, hΨout⟩ := F.exists_extendRefl P.isOpen_domain hs ht
    (isClosed_block (isCompact_closedBall (a + v) s) h) (block_subset_domain _ _) fun z hz hzC => by
      have hz' : z.2 ∈ P.domain := (hs ▸ hz).2
      rw [hfn z hz', hout _ fun hc => hzC ((mem_block_shift_neg hz').1 hc),
        P.shift_shift _ _ hz', add_neg_cancel, P.shift_zero hz']
  exact ⟨Ψ, hΨ, fun z hz => (hΨin z hz).trans (hfn z hz), hΨout⟩

/-- **Translates of a move add up**: if the translations `c i` have mutual distances at least `p`
and the move is supported in the block of a ball of radius less than `p / 2`, there is a family
over the domain which is the translated move near each translated ball and the identity
elsewhere. -/
theorem exists_translates [ProperSpace V] {ι : Type*} (c : ι → V) {p s : ℝ}
    (hc : ∀ i j, i ≠ j → p ≤ dist (c i) (c j)) (hsp : 2 * s < p) {Φ : PartialFamily E Y} {a : V}
    {h : ℝ} (hΦ : Φ.IsMove) (hout : ∀ z, z.2 ∉ P.block (closedBall a s) h → Φ.fn z = z.2) :
    ∃ G : PartialFamily E Y, G.source = univ ×ˢ P.domain ∧ G.target = univ ×ˢ P.domain ∧
      (∀ z, z.2 ∈ P.domain → ∀ i, dist (P.coord z.2) (a + c i) ≤ s →
        G.fn z = P.shift (c i) (Φ.fn (z.1, P.shift (-(c i)) z.2))) ∧
      ∀ z, z.2 ∈ P.domain → (∀ i, s < dist (P.coord z.2) (a + c i)) → G.fn z = z.2 := by
  choose Ψ hΨ hΨin hΨout using fun i => exists_translate hΦ hout (c i)
  have hsep : ∀ (u : V) (i j : ι), dist u (a + c i) + dist u (a + c j) < p → i = j := by
    intro u i j hu
    by_contra hij
    have h1 := (hc i j hij).trans_eq (dist_add_left a (c i) (c j)).symm
    linarith [dist_triangle_left (a + c i) (a + c j) u]
  have hsum : PartialFamily.HasSeparatedSupports Ψ
      (fun i => P.block (closedBall (a + c i) s) h) P.domain := by
    refine ⟨hΨ, P.isOpen_domain, fun i => block_subset_domain _ _, fun i j hij => ?_,
      fun y hy => ?_, hΨout⟩
    · exact disjoint_left.2 fun y hi hj => hij (hsep (P.coord y) i j
        (by linarith [mem_closedBall.1 hi.2.1, mem_closedBall.1 hj.2.1]))
    by_cases hex : ∃ i, y ∈ P.block (closedBall (a + c i) s) h
    · obtain ⟨i, hi⟩ := hex
      have hev : ∀ᶠ y' in 𝓝 y, dist (P.coord y') (P.coord y) < p - 2 * s :=
        (P.continuousOn_coord.continuousAt (P.isOpen_domain.mem_nhds hy)).eventually
          (ball_mem_nhds _ (by linarith))
      refine hev.mono fun y' hy' j hj => ?_
      rwa [← hsep (P.coord y) i j (by
        linarith [mem_closedBall.1 hi.2.1, mem_closedBall.1 hj.2.1,
          dist_triangle_left (P.coord y) (a + c j) (P.coord y')])]
    · push Not at hex
      -- at most one ball is near enough to be met close to `y`, and its block is closed
      by_cases hnear : ∃ i, dist (P.coord y) (a + c i) < p / 2
      · obtain ⟨i, hi⟩ := hnear
        have hev : ∀ᶠ y' in 𝓝 y, dist (P.coord y') (P.coord y) < p / 2 - s :=
          (P.continuousOn_coord.continuousAt (P.isOpen_domain.mem_nhds hy)).eventually
            (ball_mem_nhds _ (by linarith))
        filter_upwards [hev, (isClosed_block (isCompact_closedBall (a + c i) s) h).isOpen_compl
          |>.mem_nhds (hex i)] with y' hy' hy'' j hj
        refine absurd ?_ hy''
        rwa [hsep (P.coord y) i j (by
          linarith [mem_closedBall.1 hj.2.1,
            dist_triangle_left (P.coord y) (a + c j) (P.coord y')])]
      · push Not at hnear
        have hev : ∀ᶠ y' in 𝓝 y, dist (P.coord y') (P.coord y) < p / 2 - s :=
          (P.continuousOn_coord.continuousAt (P.isOpen_domain.mem_nhds hy)).eventually
            (ball_mem_nhds _ (by linarith))
        refine hev.mono fun y' hy' j hj => absurd (hnear j) (not_le.2 ?_)
        linarith [mem_closedBall.1 hj.2.1, dist_triangle_left (P.coord y) (a + c j) (P.coord y')]
  refine ⟨PartialFamily.sumMoves hsum, rfl, rfl, fun z hz i hi => ?_, fun z hz hfar => ?_⟩
  · rw [PartialFamily.sumMoves_fn, hsum.sumFn_eq (i := i) fun j hj => hsep (P.coord z.2) j i
      (by linarith [mem_closedBall.1 hj.2.1])]
    exact hΨin i z hz
  · rw [PartialFamily.sumMoves_fn]
    exact PartialFamily.HasSeparatedSupports.sumFn_of_forall
      fun i hi => (hfar i).not_ge (mem_closedBall.1 hi.2.1)

end Topology.EuclideanFactor
