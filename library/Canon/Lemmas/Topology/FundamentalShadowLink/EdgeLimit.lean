/-
The lifted pieces extended over the edges into the completion.
-/
import Canon.Lemmas.Hyperbolic.Branched.CompletionLoops
import Canon.Lemmas.Topology.FundamentalShadowLink.BlockModel
import Canon.Lemmas.Topology.FundamentalShadowLink.ConeCover

/-!
# Lifted pieces up to their edges

In the completion of the lifted metric of a cone manifold on the space of a fundamental shadow
link, with meridians of infinite order, every lifted piece extends continuously to its edges off
the cusps.  Neighbouring pieces agree there, the meridian of an edge fixes it, and the edges of
the pieces make up all points that the completion adds.

## Main definitions

* `FundamentalShadowLink.blockPoint`, `FundamentalShadowLink.OpenPiece.toOpenBlock`.
* `FundamentalShadowLink.extendPiece`.

## Main results

* `FundamentalShadowLink.hasSmoothChart_smoothInclusion`, `exists_axisChart_singular`.
* `FundamentalShadowLink.meridianFree`.
* `FundamentalShadowLink.continuous_extendPiece`, `extendPiece_toOpenBlock`, `proj_extendPiece`,
  `extendPiece_hexFlip`, `deckIsometry_extendPiece`,
  `deckIsometry_meridian_extendPiece`, `exists_extendPiece_eq`.
-/

noncomputable section

open Set Topology Filter Hyperbolic Hyperbolic.ConeModel Hyperbolic.Branched
open Hyperbolic.InfiniteCone (punctured axisPt ofPolar shift)
open UniformSpace (Completion)

namespace FundamentalShadowLink

/-- A convex combination with a point of the piece of positive weight lies in the piece. -/
theorem mem_openPiece_of_combination (z : OpenPiece) (q : Block) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) : (fun m => t * z.1 m + (1 - t) * q.1 m) ∈ openPiece := by
  have h1' : 0 ≤ 1 - t := sub_nonneg.2 h1
  refine ⟨⟨fun m => ⟨?_, ?_⟩, ?_⟩, fun k l hk hl => z.2.2 k l ?_ ?_⟩
  · exact add_nonneg (mul_nonneg h0.le (z.2.1.1 m).1) (mul_nonneg h1' (q.2.1 m).1)
  · nlinarith [(z.2.1.1 m).2, (q.2.1 m).2]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, z.2.1.2, q.2.2]
    ring
  · nlinarith [(z.2.1.1 k).1, (q.2.1 k).1]
  · nlinarith [(z.2.1.1 l).1, (q.2.1 l).1]

/-- The points of the piece near a point of the block. -/
def nearSet (q : Block) (η : ℝ) : Set OpenPiece := {q' | dist q'.1 q.1 < η}

/-- They form a preconnected set. -/
theorem isPreconnected_nearSet (q : Block) (η : ℝ) : IsPreconnected (nearSet q η) :=
  isPreconnected_setOf_convex (convex_ball q.1 η)

/-- Near any point of the block there are points of the piece, on the same hexagons and triangles
as the point and a given point of the piece. -/
theorem exists_mem_nearSet (q : Block) {η : ℝ} (hη : 0 < η) (z : OpenPiece) :
    ∃ q' ∈ nearSet q η, ∀ m, q.1 m = z.1 m → q'.1 m = q.1 m := by
  set d := dist z.1 q.1
  set t := min 1 (η / (d + 1) / 2)
  have hd : 0 ≤ d := dist_nonneg
  have ht : 0 < t := lt_min one_pos (by positivity)
  refine ⟨⟨_, mem_openPiece_of_combination z q ht (min_le_left _ _)⟩, ?_, fun m hm => ?_⟩
  · refine lt_of_le_of_lt (b := t * d) ((dist_pi_le_iff (by positivity)).2 fun m => ?_) ?_
    · rw [Real.dist_eq, show t * z.1 m + (1 - t) * q.1 m - q.1 m = t * (z.1 m - q.1 m) by ring,
        abs_mul, abs_of_pos ht, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist z.1 q.1 m) ht.le
    · calc t * d ≤ η / (d + 1) / 2 * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd
        _ < η := by rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  · show t * z.1 m + (1 - t) * q.1 m = q.1 m
    rw [← hm]
    ring

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] (e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y)

/-- The singular points. -/
def singularSet : Set Y := e '' {z | (z : D.Space) ∈ D.link}

variable (D a) in
/-- A point of the piece as a point of the block without the cusps. -/
def OpenPiece.toOpenBlock (v : Fin g) (q : OpenPiece) : D.OpenBlock a v :=
  ⟨q.block, fun h => D.mk_block_notMem_link v false q h.1⟩

/-- A point of the block without the cusps in the cone manifold. -/
def blockPoint (v : Fin g) (b : Bool) : C(D.OpenBlock a v, Y) :=
  ⟨fun q => e ⟨Quot.mk D.Glued (v, q.1, b), D.notMem_cusps_layer a q b⟩,
    e.continuous.comp ((continuous_quot_mk.comp (continuous_const.prodMk
      (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)⟩

/-- On the piece it is the inclusion of the complement. -/
theorem blockPoint_toOpenBlock (v : Fin g) (b : Bool) (q : OpenPiece) :
    blockPoint e v b (OpenPiece.toOpenBlock D a v q) = smoothInclusion e (D.pieceMap v b q) :=
  rfl

/-- With a vanishing coordinate the two layers agree. -/
theorem blockPoint_layer {v : Fin g} {q : D.OpenBlock a v} {m : Fin 4} (hm : q.1.1 m = 0)
    (b b' : Bool) : blockPoint e v b q = blockPoint e v b' q :=
  congrArg e (Subtype.ext (D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨m, hm⟩⟩)))

/-- The singular points of a block are those on two hexagons. -/
theorem blockPoint_mem_singularSet_iff {v : Fin g} {b : Bool} {q : D.OpenBlock a v} :
    blockPoint e v b q ∈ singularSet e ↔ ∃ k l, k ≠ l ∧ q.1.1 k = 0 ∧ q.1.1 l = 0 :=
  e.injective.mem_set_image.trans (D.mk_mem_link_iff _)

/-- The singular points come from edges of blocks. -/
theorem exists_blockPoint_eq {y : Y} (hy : y ∈ singularSet e) :
    ∃ (v : Fin g) (q : D.OpenBlock a v) (k l : Fin 4),
      k ≠ l ∧ q.1.1 k = 0 ∧ q.1.1 l = 0 ∧ blockPoint e v false q = y := by
  obtain ⟨⟨z, hz⟩, hzl, rfl⟩ := hy
  obtain ⟨⟨v, q, b⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨k, l, hkl, hk, hl⟩ := (D.mk_mem_link_iff _).1 hzl
  have hmk : Quot.mk D.Glued (v, q, false) = Quot.mk D.Glued (v, q, b) :=
    D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨k, hk⟩⟩)
  exact ⟨v, ⟨q, fun h => hz (hmk ▸ h)⟩, k, l, hkl, hk, hl, congrArg e (Subtype.ext hmk)⟩

/-- A point of a block off two hexagons lies in the piece. -/
theorem mem_openPiece_of_notMem_singularSet {v : Fin g} {b : Bool} {q : D.OpenBlock a v}
    (h : blockPoint e v b q ∉ singularSet e) : q.1.1 ∈ openPiece :=
  ⟨q.1.2, fun k l hk hl => by_contra fun hkl =>
    h ((blockPoint_mem_singularSet_iff e).2 ⟨k, l, hkl, hk, hl⟩)⟩

/-- Continuity on a block, measured by the coordinates. -/
theorem exists_dist_apply_lt {Z : Type*} [PseudoMetricSpace Z] {v : Fin g}
    {F : D.OpenBlock a v → Z} (hF : Continuous F) (q : D.OpenBlock a v) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ z : D.OpenBlock a v, dist z.1.1 q.1.1 < η → dist (F z) (F q) < ε := by
  have hind : IsInducing fun x : D.OpenBlock a v => x.1.1 :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have h := hF.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F q) hε)
  rw [hind.nhds_eq_comap, mem_comap] at h
  obtain ⟨T, hT, hsub⟩ := h
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hT
  exact ⟨η, hη, fun z hz => hsub (show z.1.1 ∈ T from hball hz)⟩

/-- Near an edge point both layers are near its image. -/
theorem exists_nearSet_subset {v : Fin g} (q : D.OpenBlock a v) {m : Fin 4} (hm : q.1.1 m = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ η > (0 : ℝ), ∀ (b b' : Bool), ∀ q' ∈ nearSet q.1 η,
      dist (blockPoint e v b (OpenPiece.toOpenBlock D a v q')) (blockPoint e v b' q) < R := by
  have key : ∀ b : Bool, ∃ η > (0 : ℝ), ∀ q' ∈ nearSet q.1 η,
      dist (blockPoint e v b (OpenPiece.toOpenBlock D a v q')) (blockPoint e v b q) < R := fun b =>
    let ⟨η, hη, hd⟩ := exists_dist_apply_lt (blockPoint e v b).continuous q hR
    ⟨η, hη, fun q' hq' => hd _ hq'⟩
  choose η hη hd using key
  refine ⟨min (η false) (η true), lt_min (hη _) (hη _), fun b b' q' hq' => ?_⟩
  rw [blockPoint_layer e hm b' b]
  refine hd b q' (lt_of_lt_of_le (show dist q'.1 q.1.1 < min (η false) (η true) from hq') ?_)
  cases b
  exacts [min_le_left _ _, min_le_right _ _]

variable {α : Y → ℝ} (hcone : IsConeManifold Y (singularSet e) α)

include hcone in
/-- The points of the complement are smooth. -/
theorem hasSmoothChart_smoothInclusion (x : D.Complement) :
    HasSmoothChart Y (smoothInclusion e x) :=
  hcone.1 _ fun h => absurd h
    (show smoothInclusion e x ∈ (singularSet e)ᶜ from (range_smoothInclusion e).subset ⟨x, rfl⟩)

include hcone in
/-- The singular points have unrolled cone charts. -/
theorem exists_axisChart_singular {y : Y} (hy : y ∈ singularSet e) :
    ∃ C : AxisChart Y (singularSet e) y, C.angle = α y :=
  exists_axisChart (hcone.2 y hy).1 hy (hcone.2 y hy).2

variable {E : Type*} [TopologicalSpace E] {p : E → D.Complement}

omit [TopologicalSpace E] in
/-- The covered set is the set of smooth points. -/
theorem range_smoothInclusion_comp (hsurj : Function.Surjective p) :
    range (smoothInclusion e ∘ p) = (singularSet e)ᶜ := by
  rw [range_comp, hsurj.range_eq, image_univ, range_smoothInclusion e]
  rfl

variable [SimplyConnectedSpace E] (hp : IsCoveringMap p)
  (h : IsLiftCover (smoothInclusion e ∘ p))
  (hrange : range (smoothInclusion e ∘ p) = (singularSet e)ᶜ)

omit [SimplyConnectedSpace E] in
include h hrange in
/-- A lifted piece near an edge that meets a sheet stays in it. -/
theorem image_nearSet_subset {y : Y} {C : AxisChart Y (singularSet e) y}
    {s : InfiniteCone → E} (hs : IsAxisSheet C (smoothInclusion e ∘ p) s) {L : D.PieceLift p}
    {q : Block} {η : ℝ}
    (hball : ∀ q' ∈ nearSet q η, dist
      (blockPoint e L.vertex L.layer (OpenPiece.toOpenBlock D a L.vertex q')) y < C.radius)
    {q₁ : OpenPiece} (hq₁ : q₁ ∈ nearSet q η) (hmem : L.toMap q₁ ∈ s '' punctured C.radius) :
    ∀ q' ∈ nearSet q η, L.toMap q' ∈ s '' punctured C.radius := fun _ hq' =>
  hs.subset_image h hrange ((isPreconnected_nearSet q η).image _ L.toMap.continuous.continuousOn)
    (by
      rintro _ ⟨r, hr, rfl⟩
      rw [Metric.mem_ball]
      refine lt_of_eq_of_lt ?_ (hball r hr)
      rw [Function.comp_apply, L.proj, blockPoint_toOpenBlock])
    ⟨_, ⟨q₁, hq₁, rfl⟩, hmem⟩ ⟨_, hq', rfl⟩

include hp h hrange in
/-- **The loop about a singular point has infinite order** if the meridians have. -/
theorem meridianFree
    (hfree : ∀ (L : D.PieceLift p) (k l : Fin 4), k ≠ l →
      ¬IsOfFinOrder (PieceLift.meridian hp L k l))
    {y : Y} (hy : y ∈ singularSet e) (C : AxisChart Y (singularSet e) y) :
    MeridianFree C (smoothInclusion e ∘ p) := by
  intro c hc hcp K hK
  have hinj := (isOpenEmbedding_smoothInclusion e).injective
  set R := C.radius
  let circ : ℝ → InfiniteCone := fun θ => ofPolar (R / 2) θ 0 (half_pos C.radius_pos).le
  have hcirc : ∀ θ, circ θ ∈ punctured R := circle_mem_punctured C
  obtain ⟨s, hs, hs0⟩ := exists_isAxisSheet h hrange (hcirc 0) (hcp 0)
  have hsc : (fun θ => s (circ θ)) = c := by
    refine hp.eq_of_comp_eq (hs.continuousOn.comp_continuous ?_ hcirc) hc
      (funext fun θ => hinj ((hs.proj_eq _ (hcirc θ)).trans (hcp θ).symm)) 0 hs0
    exact continuousOn_univ.1 (InfiniteCone.continuousOn_ofPolar
      (fun _ => (half_pos C.radius_pos).le) continuousOn_const continuousOn_id continuousOn_const)
  have hshift : ∀ (j : ℤ), circ (j * C.angle) = shift (j * C.angle) (circ 0) := fun j => by
    simp [circ, InfiniteCone.shift_apply, ofPolar, (half_pos C.radius_pos).ne', R]
  obtain ⟨τ, hτ⟩ := PieceLift.exists_deck hp (c 0) (c C.angle) (hinj <| by
    show (smoothInclusion e ∘ p) (c 0) = (smoothInclusion e ∘ p) (c C.angle)
    rw [hcp, hcp]
    exact (C.fold_shift _).symm.trans (congrArg C.fold (by simpa [circ] using (hshift 1).symm)))
  have hdeck : ∀ φ : deckTransformations p, ∀ x,
      smoothInclusion e (p (φ.1 x)) = smoothInclusion e (p x) := fun φ x =>
    congrArg (smoothInclusion e) (congrFun φ.2 x)
  have hτs : IsAxisSheet C (smoothInclusion e ∘ p) fun P => τ.1 (s P) :=
    ⟨τ.1.continuous.comp_continuousOn hs.continuousOn,
      fun P hP => (hdeck τ (s P)).trans (hs.proj_eq P hP)⟩
  have hcomm : ∀ P ∈ punctured R, τ.1 (s P) = s (shift ((1 : ℤ) * C.angle) P) := by
    refine hτs.eqOn h hrange (hs.comp_shift 1) (hcirc 0) ?_
    show τ.1 (s (circ 0)) = s (shift _ (circ 0))
    rw [← hshift, congrFun hsc, congrFun hsc, Int.cast_one, one_mul, hτ]
  have hpow : ∀ (j : ℤ), (τ ^ j).1 (c 0) = c (j * C.angle) := by
    have hstep : ∀ j : ℤ, τ.1 (c (j * C.angle)) = c ((j + 1 : ℤ) * C.angle) := fun j => by
      rw [← congrFun hsc (j * C.angle), hcomm _ (hcirc _), ← congrFun hsc]
      refine congrArg s ?_
      simp [circ, InfiniteCone.shift_apply, ofPolar, (half_pos C.radius_pos).ne', R, add_mul]
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [add_comm, zpow_add, zpow_one, add_comm (1 : ℤ), ← hstep, ← ih]
      rfl
    | pred j ih =>
      refine τ.1.injective ?_
      rw [hstep, sub_add_cancel, ← ih, sub_eq_neg_add, zpow_add, zpow_neg_one]
      exact τ.1.apply_symm_apply _
  have hτK : τ ^ K = 1 := PieceLift.deck_ext hp (c 0) ((hpow K).trans hK)
  obtain ⟨v, q, k, l, hkl, hk, hl, rfl⟩ := exists_blockPoint_eq e hy
  obtain ⟨η, hη, hball⟩ := exists_nearSet_subset e q hk C.radius_pos
  obtain ⟨qk, hqk, hqk0⟩ := exists_mem_nearSet q.1 hη (hexCentre k)
  obtain ⟨ql, hql, hql0⟩ := exists_mem_nearSet q.1 hη (hexCentre l)
  have hk' : qk ∈ hexagon k := (hqk0 k (by simp [hk])).trans hk
  have hl' : ql ∈ hexagon l := (hql0 l (by simp [hl])).trans hl
  obtain ⟨P, hP, hPq⟩ : smoothInclusion e (D.pieceMap v false qk) ∈ C.fold '' punctured R := by
    rw [C.image_fold_punctured]
    exact ⟨hball false false qk hqk, (range_smoothInclusion e).subset ⟨_, rfl⟩⟩
  let L : D.PieceLift p := PieceLift.lift hp v false qk (s P)
    (hinj ((hs.proj_eq P hP).trans hPq))
  have hLv : L.vertex = v := PieceLift.lift_vertex hp _
  have hin : ∀ (L : D.PieceLift p), L.vertex = v → ∀ {r : OpenPiece}, r ∈ nearSet q.1 η →
      L.toMap r ∈ s '' punctured R → ∀ q' ∈ nearSet q.1 η, L.toMap q' ∈ s '' punctured R :=
    fun L hv r hr hmem => image_nearSet_subset e h hrange hs
      (fun q' hq' => by subst hv; exact hball _ _ q' hq') hr hmem
  have h0 : L.toMap qk ∈ s '' punctured R := ⟨P, hP, (PieceLift.lift_toMap hp _).symm⟩
  have h1 : ∀ q' ∈ nearSet q.1 η, (PieceLift.hexFlip hp L k).toMap q' ∈ s '' punctured R :=
    hin _ (by rw [PieceLift.hexFlip_vertex, hLv]) hqk (by rwa [PieceLift.hexFlip_toMap hp hk'])
  have h2 : ∀ q' ∈ nearSet q.1 η,
      (PieceLift.hexFlip hp (PieceLift.hexFlip hp L k) l).toMap q' ∈ s '' punctured R :=
    hin _ (by rw [PieceLift.hexFlip_vertex, PieceLift.hexFlip_vertex, hLv]) hql
      (by rw [PieceLift.hexFlip_toMap hp hl']; exact h1 ql hql)
  obtain ⟨Q, hQ, hQe⟩ := h2 qk hqk
  rw [← PieceLift.meridian_smul hp, PieceLift.smul_toMap, PieceLift.lift_toMap] at hQe
  set μ := PieceLift.meridian hp L k l
  obtain ⟨j, rfl⟩ := C.exists_shift_eq hP.1 hQ.1 (by
    rw [← hs.proj_eq P hP, ← hs.proj_eq Q hQ, hQe]
    exact (hdeck μ _).symm)
  have hμ : μ = τ ^ j := by
    refine PieceLift.deck_ext hp (s P) (hQe.symm.trans ?_)
    have hφs : IsAxisSheet C (smoothInclusion e ∘ p) fun P => (τ ^ j).1 (s P) :=
      ⟨(τ ^ j).1.continuous.comp_continuousOn hs.continuousOn,
        fun P hP => (hdeck _ (s P)).trans (hs.proj_eq P hP)⟩
    refine (hφs.eqOn h hrange (hs.comp_shift j) (hcirc 0) ?_ hP).symm
    show (τ ^ j).1 (s (circ 0)) = s (shift _ (circ 0))
    rw [← hshift, congrFun hsc, congrFun hsc, hpow]
  by_contra hK0
  refine hfree L k l hkl (show IsOfFinOrder μ from ?_)
  rw [hμ]
  exact (isOfFinOrder_iff_zpow_eq_one.2 ⟨K, hK0, hτK⟩).zpow

include hp h hrange hcone in
/-- The singular points have charts about which the loop has infinite order. -/
theorem exists_meridianFree_chart
    (hfree : ∀ (L : D.PieceLift p) (k l : Fin 4), k ≠ l →
      ¬IsOfFinOrder (PieceLift.meridian hp L k l))
    {y : Y} (hy : y ∈ singularSet e) :
    ∃ C : AxisChart Y (singularSet e) y, MeridianFree C (smoothInclusion e ∘ p) :=
  let ⟨C, _⟩ := exists_axisChart_singular e hcone hy
  ⟨C, meridianFree e hp h hrange hfree hy C⟩

omit [SimplyConnectedSpace E] in
include hrange in
/-- A piece near an edge inside a sheet tends to the image of the centre. -/
theorem tendsto_of_isAxisSheet {y : Y} {C : AxisChart Y (singularSet e) y} {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ C.radius) {Φ : InfiniteCone → Completion (LiftedSpace h)} {s : InfiniteCone → E}
    (hs : IsAxisSheet C (smoothInclusion e ∘ p) s)
    (hΦd : ∀ P ∈ Metric.ball (axisPt 0) ρ, ∀ Q ∈ Metric.ball (axisPt 0) ρ,
      dist (Φ P) (Φ Q) = dist P Q)
    (hΦs : ∀ P ∈ punctured ρ, Φ P = ((↑) : LiftedSpace h → _) (s P))
    {L : D.PieceLift p} {q : D.OpenBlock a L.vertex} (hy : blockPoint e L.vertex L.layer q = y)
    {η : ℝ}
    (hball : ∀ q' ∈ nearSet q.1 η, dist
      (blockPoint e L.vertex L.layer (OpenPiece.toOpenBlock D a L.vertex q')) y < ρ)
    {q₁ : OpenPiece} (hq₁ : q₁ ∈ nearSet q.1 η) (hmem : L.toMap q₁ ∈ s '' punctured C.radius)
    (hη : 0 < η) :
    Tendsto (fun r : OpenPiece =>
        ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (L.toMap r))
      (comap (fun r : OpenPiece => r.1) (𝓝 q.1.1)) (𝓝 (Φ (axisPt 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ∀ᶠ x in 𝓝 q, dist (blockPoint e L.vertex L.layer x) y < ε :=
    ((blockPoint e L.vertex L.layer).continuous.tendsto' q y hy).eventually
      (Metric.ball_mem_nhds y hε)
  rw [(IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun x : D.OpenBlock a L.vertex
      => x.1.1).nhds_eq_comap, eventually_comap] at hcont
  rw [eventually_comap]
  filter_upwards [hcont, Metric.ball_mem_nhds q.1.1 hη] with w hw hw' r hr
  subst hr
  have hr' : r ∈ nearSet q.1 η := hw'
  obtain ⟨P, hP, hPe⟩ := image_nearSet_subset e h hrange hs
    (fun q' hq' => (hball q' hq').trans_le hρR) hq₁ hmem r hr'
  have hfold : C.fold P = blockPoint e L.vertex L.layer (OpenPiece.toOpenBlock D a L.vertex r) := by
    rw [← hs.proj_eq P hP, hPe, Function.comp_apply, L.proj, blockPoint_toOpenBlock]
  have hdist : dist P (axisPt 0) = dist (C.fold P) y := (C.dist_fold_center hP.1).symm
  have hPρ : P ∈ punctured ρ := ⟨by rw [Metric.mem_ball, hdist, hfold]; exact hball r hr', hP.2⟩
  rw [← hPe, ← hΦs P hPρ, hΦd P hPρ.1 _ (Metric.mem_ball_self hρ), hdist, hfold]
  exact hw (OpenPiece.toOpenBlock D a L.vertex r) rfl

/-- The part of a block without the cusps in the piece. -/
def smoothPart (v : Fin g) : Set (D.OpenBlock a v) := {q | q.1.1 ∈ openPiece}

omit [SimplyConnectedSpace E] in
/-- The piece is dense in the block without the cusps. -/
theorem dense_smoothPart (v : Fin g) : Dense (smoothPart (D := D) (a := a) v) := by
  intro q
  rw [(IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun x : D.OpenBlock a v
      => x.1.1).closure_eq_preimage_closure_image, mem_preimage, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨q', hq', -⟩ := exists_mem_nearSet q.1 hη (hexCentre 0)
  exact ⟨q'.1, ⟨OpenPiece.toOpenBlock D a v q', q'.2, rfl⟩, by rw [dist_comm]; exact hq'⟩

/-- The lifted piece on the block without its edges, continued by a constant. -/
def pieceValue (L : D.PieceLift p) (q : D.OpenBlock a L.vertex) : Completion (LiftedSpace h) :=
  open Classical in
  if hq : q.1.1 ∈ openPiece then ((↑) : LiftedSpace h → _) (L.toMap ⟨q.1.1, hq⟩)
  else ((↑) : LiftedSpace h → _) (L.toMap (hexCentre 0))

omit [SimplyConnectedSpace E] in
/-- On the piece it is the lift. -/
theorem pieceValue_of_mem (L : D.PieceLift p) {q : D.OpenBlock a L.vertex}
    (hq : q.1.1 ∈ openPiece) :
    pieceValue e h L q = ((↑) : LiftedSpace h → _) (L.toMap ⟨q.1.1, hq⟩) :=
  dif_pos hq

/-- **The lifted piece extended over the edges.** -/
def extendPiece (L : D.PieceLift p) : D.OpenBlock a L.vertex → Completion (LiftedSpace h) :=
  extendFrom (smoothPart L.vertex) (pieceValue e h L)

variable [CompleteSpace Y]

include hp hrange hcone in
/-- The lifted piece has limits at all points of the block without the cusps. -/
theorem exists_tendsto_pieceValue
    (hfree : ∀ (L : D.PieceLift p) (k l : Fin 4), k ≠ l →
      ¬IsOfFinOrder (PieceLift.meridian hp L k l))
    (L : D.PieceLift p) (q : D.OpenBlock a L.vertex) :
    ∃ x, Tendsto (pieceValue e h L) (𝓝[smoothPart L.vertex] q) (𝓝 x) := by
  have hind : IsInducing fun x : D.OpenBlock a L.vertex => x.1.1 :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hlim : ∀ x, Tendsto (fun r : OpenPiece =>
      ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (L.toMap r))
        (comap (fun r : OpenPiece => r.1) (𝓝 q.1.1)) (𝓝 x) →
      Tendsto (pieceValue e h L) (𝓝[smoothPart L.vertex] q) (𝓝 x) := fun x hx => by
    rw [tendsto_def]
    intro U hU
    obtain ⟨T, hT, hsub⟩ := mem_comap.1 (hx hU)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨_, hind.nhds_eq_comap q ▸ preimage_mem_comap hT, fun z ⟨hz, hzA⟩ => ?_⟩
    have hz' : z.1.1 ∈ openPiece := hzA
    rw [mem_preimage, pieceValue_of_mem e h L hz']
    exact hsub (show (⟨z.1.1, hz'⟩ : OpenPiece).1 ∈ T from hz)
  by_cases hq : q.1.1 ∈ openPiece
  · refine ⟨_, hlim (((↑) : LiftedSpace h → _) (L.toMap ⟨q.1.1, hq⟩)) ?_⟩
    rw [← nhds_subtype_eq_comap]
    exact (((Completion.continuous_coe (LiftedSpace h)).comp L.toMap.continuous).tendsto
      (⟨q.1.1, hq⟩ : OpenPiece))
  · have hy : blockPoint e L.vertex L.layer q ∈ singularSet e :=
      by_contra fun hy => hq (mem_openPiece_of_notMem_singularSet e hy)
    obtain ⟨k, l, -, hk, -⟩ := (blockPoint_mem_singularSet_iff e).1 hy
    obtain ⟨C, -⟩ := exists_axisChart_singular e hcone hy
    have hR := C.radius_pos
    obtain ⟨η, hη, hball⟩ := exists_nearSet_subset e q hk (R := C.radius / 4) (by linarith)
    obtain ⟨q₁, hq₁, -⟩ := exists_mem_nearSet q.1 hη (hexCentre 0)
    obtain ⟨P, hP, hPq⟩ :
        smoothInclusion e (p (L.toMap q₁)) ∈ C.fold '' punctured C.radius := by
      rw [C.image_fold_punctured]
      refine ⟨?_, hrange ▸ mem_range_self (f := smoothInclusion e ∘ p) (L.toMap q₁)⟩
      rw [L.proj, ← blockPoint_toOpenBlock, Metric.mem_ball]
      exact (hball _ _ q₁ hq₁).trans_le (by linarith)
    obtain ⟨s, hs, hs₁⟩ := exists_isAxisSheet h hrange hP (e := L.toMap q₁) hPq.symm
    obtain ⟨Φ, hΦd, hΦs, -⟩ :=
      hs.exists_extension (h := h) hrange (meridianFree e hp h hrange hfree hy C)
    exact ⟨_, hlim _ (tendsto_of_isAxisSheet e h hrange (by linarith) (by linarith) hs hΦd hΦs rfl
      (fun q' hq' => hball _ _ q' hq') hq₁ ⟨P, hP, hs₁⟩ hη)⟩

variable (hfree : ∀ (L : D.PieceLift p) (k l : Fin 4), k ≠ l →
  ¬IsOfFinOrder (PieceLift.meridian hp L k l))

include hp hrange hcone hfree in
/-- **The extension is continuous.** -/
theorem continuous_extendPiece (L : D.PieceLift p) : Continuous (extendPiece e h L) :=
  continuous_extendFrom (dense_smoothPart L.vertex)
    fun q => exists_tendsto_pieceValue e hcone hp h hrange hfree L q

omit [SimplyConnectedSpace E] [CompleteSpace Y] in
/-- **The extension extends the lift.** -/
theorem extendPiece_toOpenBlock (L : D.PieceLift p) (q : OpenPiece) :
    extendPiece e h L (OpenPiece.toOpenBlock D a L.vertex q) =
      ((↑) : LiftedSpace h → _) (L.toMap q) := by
  refine extendFrom_eq (dense_smoothPart L.vertex _) ?_
  have hval : Continuous fun z : smoothPart (D := D) (a := a) L.vertex => z.1.1.1 :=
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing
      fun x : D.OpenBlock a L.vertex => x.1.1).continuous.comp continuous_subtype_val
  have hc : ContinuousOn (pieceValue e h L) (smoothPart L.vertex) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((Completion.continuous_coe (LiftedSpace h)).comp (L.toMap.continuous.comp
      (hval.subtype_mk fun z => z.2))).congr fun z => ?_
    show _ = pieceValue e h L z.1
    rw [pieceValue_of_mem e h L z.2]
    rfl
  have h2 := hc (OpenPiece.toOpenBlock D a L.vertex q) q.2
  rw [ContinuousWithinAt, pieceValue_of_mem e h L
    (show (OpenPiece.toOpenBlock D a L.vertex q).1.1 ∈ openPiece from q.2)] at h2
  exact h2

include hp hrange hcone hfree in
/-- The extension lies over the block. -/
theorem proj_extendPiece (L : D.PieceLift p) (q : D.OpenBlock a L.vertex) :
    LiftedSpace.proj (extendPiece e h L q) = blockPoint e L.vertex L.layer q := by
  refine congrFun (Continuous.ext_on (dense_smoothPart L.vertex)
    (LiftedSpace.lipschitz_proj_completion.continuous.comp
      (continuous_extendPiece e hcone hp h hrange hfree L))
    (blockPoint e L.vertex L.layer).continuous fun z hz => ?_) q
  have := extendPiece_toOpenBlock e h L ⟨z.1.1, hz⟩
  rw [show OpenPiece.toOpenBlock D a L.vertex ⟨z.1.1, hz⟩ = z from rfl] at this
  rw [Function.comp_apply, this]
  exact (LiftedSpace.proj_coe (h := h) _).trans (congrArg (smoothInclusion e) (L.proj _))

omit [SimplyConnectedSpace E] [CompleteSpace Y] in
/-- The extensions of one lift at one point agree. -/
theorem extendPiece_congr {L L' : D.PieceLift p} (hL : L = L') {q : D.OpenBlock a L.vertex}
    {q' : D.OpenBlock a L'.vertex} (hq : q.1 = q'.1) :
    extendPiece e h L q = extendPiece e h L' q' := by
  subst hL
  rw [Subtype.ext hq]

include hp hrange hcone hfree in
/-- **Across a hexagon the extensions agree.** -/
theorem extendPiece_hexFlip (L : D.PieceLift p) {j : Fin 4} (q : D.OpenBlock a L.vertex)
    (q' : D.OpenBlock a (PieceLift.hexFlip hp L j).vertex) (hqq : q'.1 = q.1)
    (hq : q.1.1 j = 0) : extendPiece e h (PieceLift.hexFlip hp L j) q' = extendPiece e h L q := by
  have h1 := continuous_extendPiece e hcone hp h hrange hfree L
  have h2 := continuous_extendPiece e hcone hp h hrange hfree (PieceLift.hexFlip hp L j)
  have key : ∀ ε > (0 : ℝ), dist (extendPiece e h (PieceLift.hexFlip hp L j) q')
      (extendPiece e h L q) ≤ 0 + ε := fun ε hε => by
    obtain ⟨η₁, hη₁, hd₁⟩ := exists_dist_apply_lt h1 q (half_pos hε)
    obtain ⟨η₂, hη₂, hd₂⟩ := exists_dist_apply_lt h2 q' (half_pos hε)
    obtain ⟨r, hr, hr0⟩ := exists_mem_nearSet q.1 (lt_min hη₁ hη₂) (hexCentre j)
    have e1 := hd₁ (OpenPiece.toOpenBlock D a L.vertex r) (hr.trans_le (min_le_left _ _))
    have e2 := hd₂ (OpenPiece.toOpenBlock D a (PieceLift.hexFlip hp L j).vertex r) (by
      show dist r.1 q'.1.1 < η₂
      rw [hqq]
      exact hr.trans_le (min_le_right _ _))
    rw [extendPiece_toOpenBlock] at e1 e2
    rw [PieceLift.hexFlip_toMap hp (show r ∈ hexagon j from (hr0 j (by simp [hq])).trans hq)] at e2
    linarith [dist_triangle_left (extendPiece e h (PieceLift.hexFlip hp L j) q')
      (extendPiece e h L q) (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (L.toMap r))]
  exact dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => key ε hε)

include hp hrange hcone hfree in
include hp hrange hcone hfree in
/-- **Deck transformations move the extensions.** -/
theorem deckIsometry_extendPiece (φ : deckTransformations p) (L : D.PieceLift p)
    (hφ : ∀ x, (smoothInclusion e ∘ p) (φ.1 x) = (smoothInclusion e ∘ p) x)
    (q : D.OpenBlock a L.vertex) :
    LiftedSpace.deckIsometry φ.1 hφ (extendPiece e h L q) = extendPiece e h (φ • L) q := by
  refine congrFun (Continuous.ext_on (dense_smoothPart L.vertex)
    ((LiftedSpace.deckIsometry (h := h) φ.1 hφ).continuous.comp
      (continuous_extendPiece e hcone hp h hrange hfree L))
    (continuous_extendPiece e hcone hp h hrange hfree (φ • L)) fun z hz => ?_) q
  rw [Function.comp_apply, show z = OpenPiece.toOpenBlock D a L.vertex ⟨z.1.1, hz⟩ from rfl,
    extendPiece_toOpenBlock]
  exact (LiftedSpace.deckIsometry_coe (h := h) φ.1 hφ _).trans
    (extendPiece_toOpenBlock e h (φ • L) ⟨z.1.1, hz⟩).symm

include hp hrange hcone hfree in
/-- **The meridian of an edge fixes it.** -/
theorem deckIsometry_meridian_extendPiece (L : D.PieceLift p) {k l : Fin 4}
    (q : D.OpenBlock a L.vertex) (hk : q.1.1 k = 0) (hl : q.1.1 l = 0)
    (hφ : ∀ x, (smoothInclusion e ∘ p) ((PieceLift.meridian hp L k l).1 x) =
      (smoothInclusion e ∘ p) x) :
    LiftedSpace.deckIsometry (PieceLift.meridian hp L k l).1 hφ (extendPiece e h L q) =
      extendPiece e h L q := by
  rw [deckIsometry_extendPiece e hcone hp h hrange hfree]
  let q₁ : D.OpenBlock a (PieceLift.hexFlip hp L k).vertex :=
    ⟨q.1, by rw [PieceLift.hexFlip_vertex]; exact q.2⟩
  let q₂ : D.OpenBlock a (PieceLift.hexFlip hp (PieceLift.hexFlip hp L k) l).vertex :=
    ⟨q.1, by rw [PieceLift.hexFlip_vertex, PieceLift.hexFlip_vertex]; exact q.2⟩
  rw [extendPiece_congr e h (PieceLift.meridian_smul hp) (q' := q₂) rfl,
    extendPiece_hexFlip e hcone hp h hrange hfree _ q₁ q₂ rfl hl,
    extendPiece_hexFlip e hcone hp h hrange hfree _ q q₁ rfl hk]

include hp hrange hcone hfree in
/-- **The completion adds only the edges of the pieces.** -/
theorem exists_extendPiece_eq (x : Completion (LiftedSpace h))
    (hx : x ∉ range ((↑) : LiftedSpace h → Completion (LiftedSpace h))) :
    ∃ (L : D.PieceLift p) (q : D.OpenBlock a L.vertex) (k l : Fin 4),
      k ≠ l ∧ q.1.1 k = 0 ∧ q.1.1 l = 0 ∧ extendPiece e h L q = x := by
  have hy : LiftedSpace.proj x ∈ singularSet e := by
    rw [LiftedSpace.range_coe, mem_preimage, hrange] at hx
    exact not_not.1 hx
  obtain ⟨C, -⟩ := exists_axisChart_singular e hcone hy
  have hR := C.radius_pos
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange (meridianFree e hp h hrange hfree hy C) (x := x) rfl
  obtain ⟨v, q, k, l, hkl, hk, hl, hq⟩ := exists_blockPoint_eq e hy
  obtain ⟨η, hη, hball⟩ := exists_nearSet_subset e q hk (R := C.radius / 8) (by linarith)
  obtain ⟨q₁, hq₁, -⟩ := exists_mem_nearSet q.1 hη (hexCentre 0)
  obtain ⟨P, hP, hPq⟩ : smoothInclusion e (D.pieceMap v false q₁) ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]
    refine ⟨?_, ?_⟩
    · rw [← blockPoint_toOpenBlock, Metric.mem_ball]
      exact (lt_of_eq_of_lt (congrArg (dist _) hq.symm) (hball false false q₁ hq₁)).trans_le
        (by linarith)
    · exact (range_smoothInclusion e).subset ⟨_, rfl⟩
  obtain ⟨L, rfl, hLb, hL₁⟩ := PieceLift.exists_lift hp v false q₁ (e := s P)
    ((isOpenEmbedding_smoothInclusion e).injective ((hb.isAxisSheet.proj_eq P hP).trans hPq))
  refine ⟨L, q, k, l, hkl, hk, hl, ?_⟩
  have hy' : blockPoint e L.vertex L.layer q = LiftedSpace.proj x := by rw [hLb]; exact hq
  have ht := tendsto_of_isAxisSheet e h hrange (ρ := C.radius / 8) (by linarith) (by linarith)
    hb.isAxisSheet hb.dist_eq hb.eq_coe hy'
    (fun q' hq' => lt_of_eq_of_lt (congrArg (dist _) hy'.symm) (hball _ _ q' hq')) hq₁ ⟨P, hP, hL₁.symm⟩ hη
  rw [hb.map_center] at ht
  refine extendFrom_eq (dense_smoothPart L.vertex q) ?_
  rw [tendsto_def]
  intro U hU
  obtain ⟨T, hT, hsub⟩ := mem_comap.1 (ht hU)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨_, (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing
    fun x : D.OpenBlock a L.vertex => x.1.1).nhds_eq_comap q ▸ preimage_mem_comap hT,
    fun z ⟨hz, hzA⟩ => ?_⟩
  have hz' : z.1.1 ∈ openPiece := hzA
  rw [mem_preimage, pieceValue_of_mem e h L hz']
  exact hsub (show (⟨z.1.1, hz'⟩ : OpenPiece).1 ∈ T from hz)

end FundamentalShadowLink
