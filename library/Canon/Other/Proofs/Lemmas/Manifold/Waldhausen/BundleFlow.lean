import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BandDescent
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSigns
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap

/-!
# The flow of a fibred cut

When the core of a band is the product of the middle with the interval, the space is the middle
times the interval with one end glued to the other. Flowing once round is an isotopy from the
identity that carries the middle onto itself and moves a vertex of its tree to a neighbour.

## Main results

* `Canon.SurfaceBand.exists_flow`
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.SurfaceBand

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {S : Set M} (u : SurfaceBand (∅ : Set M) S)

omit [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The product glued at its ends: the map to the space and its first properties. -/
private theorem exists_gluing (Ψ : S × I ≃ₜ u.core) (g : S ≃ₜ S)
    (h0 : ∀ x, (Ψ (x, 0) : M) = u.band (x, ⟨-1, by norm_num⟩))
    (h1 : ∀ x, (Ψ (x, 1) : M) = u.band (g x, ⟨1, by norm_num⟩)) :
    (∀ x, u.squeezeMap (Ψ (x, 0)) = x) ∧ (∀ x, u.squeezeMap (Ψ (x, 1)) = g x) ∧
      (∀ p, (u.squeezeMap (Ψ p) : M) ∈ S ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p q, p.2 ≠ 1 → q.2 ≠ 1 → u.squeezeMap (Ψ p) = u.squeezeMap (Ψ q) → p = q) ∧
      ∀ y : M, ∃ p : S × I, p.2 ≠ 1 ∧ u.squeezeMap (Ψ p) = y := by
  have hz : ∀ (x : S) (t : Icc (-2 : ℝ) 2), squeeze (t : ℝ) = 0 →
      u.squeezeMap (u.band (x, t)) = (x : M) := fun x t ht => by
    rw [squeezeMap_band, ← u.band_zero x]
    exact congrArg u.band (Prod.ext rfl (Subtype.ext ht))
  have e0 : ∀ x, u.squeezeMap (Ψ (x, 0)) = x := fun x => by
    rw [h0]
    exact hz _ _ squeeze_neg_one
  have e1 : ∀ x, u.squeezeMap (Ψ (x, 1)) = g x := fun x => by
    rw [h1]
    exact hz _ _ squeeze_one
  have hedge : ∀ p, (Ψ p : M) ∈ u.edge ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    constructor
    · rintro (⟨h, -⟩ | ⟨q, hq, hqp⟩)
      · exact absurd h (notMem_empty _)
      · rcases (abs_eq one_pos.le).1 hq with h | h
        · refine .inr (congrArg Prod.snd (Ψ.injective (Subtype.ext ?_) : p = (g.symm q.1, 1)))
          rw [h1, g.apply_symm_apply, ← hqp]
          exact congrArg u.band (Prod.ext rfl (Subtype.ext h))
        · refine .inl (congrArg Prod.snd (Ψ.injective (Subtype.ext ?_) : p = (q.1, 0)))
          rw [h0, ← hqp]
          exact congrArg u.band (Prod.ext rfl (Subtype.ext h))
    · obtain ⟨x, t⟩ := p
      rintro (rfl | rfl)
      · exact .inr ⟨(x, ⟨-1, by norm_num⟩), by simp, (h0 x).symm⟩
      · exact .inr ⟨(g x, ⟨1, by norm_num⟩), by simp, (h1 x).symm⟩
  have hmem : ∀ p, (u.squeezeMap (Ψ p) : M) ∈ S ↔ p.2 = 0 ∨ p.2 = 1 := fun p =>
    (u.squeezeMap_mem_iff (Ψ p).2).trans (hedge p)
  refine ⟨e0, e1, hmem, fun p q hp hq hpq => ?_, fun y => ?_⟩
  · by_cases hS : u.squeezeMap (Ψ p) ∈ S
    · have hp0 := ((hmem p).1 hS).resolve_right hp
      have hq0 := ((hmem q).1 (hpq ▸ hS)).resolve_right hq
      rw [show p = (p.1, 0) from Prod.ext rfl hp0, show q = (q.1, 0) from Prod.ext rfl hq0, e0,
        e0] at hpq
      exact Prod.ext (Subtype.ext hpq) (hp0.trans hq0.symm)
    · refine Ψ.injective (Subtype.ext ?_)
      rw [← u.slide_spread_squeezeMap (Ψ p).2 fun h => hS ((u.squeezeMap_mem_iff (Ψ p).2).2 h),
        hpq, u.slide_spread_squeezeMap (Ψ q).2 fun h =>
          hS (hpq ▸ (u.squeezeMap_mem_iff (Ψ q).2).2 h)]
  · obtain ⟨p, hp⟩ : ∃ p, u.squeezeMap (Ψ p) = y := by
      obtain ⟨p, hp⟩ := Ψ.surjective ⟨_, u.slide_spread_mem_core y⟩
      exact ⟨p, by rw [hp]; exact u.squeezeMap_slide_spread y⟩
    by_cases h : p.2 = 1
    · refine ⟨(g p.1, 0), zero_ne_one, ?_⟩
      rw [e0, ← hp, show p = (p.1, 1) from Prod.ext rfl h, e1]
    · exact ⟨p, h, hp⟩

/-- The product carried onto the space by the squeeze. -/
private def glue (Ψ : S × I ≃ₜ u.core) : C(S × I, M) :=
  u.squeezeMap.comp ⟨fun p => (Ψ p : M), continuous_subtype_val.comp Ψ.continuous⟩

/-- The line of a point between two heights. -/
private def line (Ψ : S × I ≃ₜ u.core) (x : S) (a b : I) :
    Path (u.glue Ψ (x, a)) (u.glue Ψ (x, b)) where
  toFun t := u.glue Ψ (x, projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * a + t * b))
  continuous_toFun := (u.glue Ψ).continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

omit [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- Strictly between the ends a line misses the middle. -/
private theorem line_mem_compl (Ψ : S × I ≃ₜ u.core)
    (hmem : ∀ p, (u.squeezeMap (Ψ p) : M) ∈ S ↔ p.2 = 0 ∨ p.2 = 1) (x : S) (a b : I)
    (ha : a ≠ 0) (ha' : a ≠ 1) (hb' : b ≠ 0) (hb'' : b ≠ 1) (t : I) :
    u.line Ψ x a b t ∈ Sᶜ := by
  intro ht
  have hab : (1 - (t : ℝ)) * a + t * b ∈ Ioo (0 : ℝ) 1 :=
    (convex_Ioo (0 : ℝ) 1) ⟨a.2.1.lt_of_ne' fun e => ha (Subtype.ext e),
        a.2.2.lt_of_ne fun e => ha' (Subtype.ext e)⟩
      ⟨b.2.1.lt_of_ne' fun e => hb' (Subtype.ext e), b.2.2.lt_of_ne fun e => hb'' (Subtype.ext e)⟩
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  rcases (hmem _).1 ht with e | e <;>
    · have := congrArg Subtype.val e
      rw [projIcc_of_mem zero_le_one ⟨hab.1.le, hab.2.le⟩] at this
      norm_num at this
      linarith [hab.1, hab.2]

omit [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The middle of a line is on the side of either end at which the line meets the middle. -/
private theorem of_line_eq_side (hS : IsCompact S) {x₀ : M} (Ψ : S × I ≃ₜ u.core) (g : S ≃ₜ S)
    (h0 : ∀ x, (Ψ (x, 0) : M) = u.band (x, ⟨-1, by norm_num⟩))
    (h1 : ∀ x, (Ψ (x, 1) : M) = u.band (g x, ⟨1, by norm_num⟩))
    (hmem : ∀ p, (u.squeezeMap (Ψ p) : M) ∈ S ↔ p.2 = 0 ∨ p.2 = 1) (x : S) (a : I) {h : I}
    (hhalf : h ≠ 0 ∧ h ≠ 1) (hhS : u.glue Ψ (x, h) ∈ (u.twoSidedCut hS).surfaceᶜ) {b : ℝ}
    (hb : b ≠ 0) (hab : a = 0 ∧ b = -1 ∨ a = 1 ∧ b = 1) (P : Quotient x₀ (u.glue Ψ (x, a)))
    (hx : u.glue Ψ (x, a) ∈ (u.twoSidedCut hS).surface) :
    Piece.of hhS (P.trans (qmk (u.line Ψ x a h))) =
      (u.twoSidedCut hS).side hb (Piece.of hx P) := by
  set C := u.twoSidedCut hS
  let c : S × I → M := fun p => u.glue Ψ p
  have hc : Continuous c := (u.glue Ψ).continuous
  let line : ∀ (x : S) (a b : I), Path (c (x, a)) (c (x, b)) := u.line Ψ
  have hin : ∀ (x : S) (a b : I), a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      ∀ t, line x a b t ∈ C.surfaceᶜ := u.line_mem_compl Ψ hmem
  have hev : ∀ᶠ r : I in 𝓝 a,
      (Ψ (x, r) : M) ∈ u.band '' {q | |(q.2 : ℝ)| < 2 ∧ 0 < b * q.2} := by
    have hV : IsOpen (u.band '' {q | |(q.2 : ℝ)| < 2 ∧ 0 < b * q.2}) := by
      obtain ⟨W, hW, hWV⟩ := u.isClosedEmbedding.isInducing.isOpen_iff.1
        ((isOpen_lt continuous_const (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd))) :
            IsOpen {q : S × Icc (-2 : ℝ) 2 | 0 < b * q.2})
      rw [show u.band '' {q | |(q.2 : ℝ)| < 2 ∧ 0 < b * q.2} =
        W ∩ u.band '' {q | |(q.2 : ℝ)| < 2} from ?_]
      · exact hW.inter u.isOpen_inside
      · ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨(hWV.ge hz.2 : z ∈ u.band ⁻¹' W), z, hz.1, rfl⟩
        · rintro ⟨hw, z, hz, rfl⟩
          exact ⟨z, ⟨hz, (hWV.le hw : z ∈ {q : S × Icc (-2 : ℝ) 2 | 0 < b * q.2})⟩, rfl⟩
    refine (continuous_subtype_val.comp (Ψ.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
    show (Ψ (x, a) : M) ∈ _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, ⟨by norm_num, by norm_num⟩, (h0 x).symm⟩
    · exact ⟨_, ⟨by norm_num, by norm_num⟩, (h1 x).symm⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- a short start of the line
  set m : ℝ := min (1 / 2) (δ / 2) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (half_pos hδ)
  have ha01 : (a : ℝ) = 0 ∧ b = -1 ∨ (a : ℝ) = 1 ∧ b = 1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let w : I := ⟨(a : ℝ) - b * m, by
    rcases ha01 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
      constructor <;> linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]⟩
  have hw : w ≠ 0 ∧ w ≠ 1 := by
    constructor <;> intro e <;> have e' : (a : ℝ) - b * m = _ := congrArg Subtype.val e <;>
      rcases ha01 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb] at e' <;> norm_num at e' <;>
      linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have hnear : ∀ t, ∃ q : S × Icc (-2 : ℝ) 2,
      line x a w t = u.band (q.1, ⟨squeeze q.2, squeeze_mem q.2.2⟩) ∧ |squeeze (q.2 : ℝ)| < 2 ∧
        (0 < b * (q.2 : ℝ) ∧ u.band q ∈ u.core) := by
    intro t
    let r : I := projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * a + t * w)
    have hr : dist r a < δ := by
      have hmem' : (1 - (t : ℝ)) * a + t * w ∈ Icc (0 : ℝ) 1 :=
        (convex_Icc (0 : ℝ) 1) a.2 w.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)
      rw [Subtype.dist_eq, Real.dist_eq, show (r : ℝ) = _ from
        congrArg Subtype.val (projIcc_of_mem zero_le_one hmem')]
      show |(1 - (t : ℝ)) * a + t * w - a| < δ
      rw [show (1 - (t : ℝ)) * (a : ℝ) + t * (w : ℝ) - a = -(t * (b * m)) by
        show _ + _ * ((a : ℝ) - b * m) - _ = _; ring, abs_neg, abs_mul, abs_mul,
        show |b| = 1 by rcases ha01 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e], one_mul,
        abs_of_nonneg t.2.1, abs_of_pos hm0]
      nlinarith [t.2.2, t.2.1, min_le_right (1 / 2 : ℝ) (δ / 2)]
    obtain ⟨q, ⟨hq2, hqb⟩, hq⟩ := hball hr
    have hcore : u.band q ∈ u.core := by rw [hq]; exact (Ψ (x, r)).2
    refine ⟨q, ?_, ?_, hqb, hcore⟩
    · show u.squeezeMap (Ψ (x, r)) = _
      rw [← hq, squeezeMap_band]
    · obtain ⟨hl, hr'⟩ := abs_lt.1 hq2
      have h' := squeeze_mem q.2.2
      refine (abs_le.2 h').lt_of_ne fun e => ?_
      unfold squeeze at e
      rcases le_abs'.1 ((u.band_mem_core_iff q).1 hcore) with hh | hh
      · rw [max_eq_right (by linarith), min_eq_left (by linarith),
          abs_of_nonpos (by linarith)] at e
        linarith
      · rw [max_eq_left (by linarith), min_eq_right (by linarith),
          abs_of_nonneg (by linarith)] at e
        linarith
  have hrange : ∀ t, line x a w t ∈ range C.collar := fun t => by
    obtain ⟨q, hq, hlt, -⟩ := hnear t
    obtain ⟨r, hr, -⟩ :=
      u.exists_collar_eq_band hS q.1 (t := ⟨squeeze q.2, squeeze_mem q.2.2⟩) hlt
    exact ⟨_, hr.trans hq.symm⟩
  obtain ⟨q, hq, hlt, hqb, hcore⟩ := hnear 1
  rw [(line x a w).target] at hq
  obtain ⟨r, hr, hr0⟩ :=
    u.exists_collar_eq_band hS q.1 (t := ⟨squeeze q.2, squeeze_mem q.2.2⟩) hlt
  have hwS : c (x, w) ∈ C.surfaceᶜ := fun e => by
    rcases (hmem _).1 e with e' | e'
    exacts [hw.1 e', hw.2 e']
  have hsq : squeeze (q.2 : ℝ) ≠ 0 := fun e => hwS (by
    rw [hq]
    exact (u.band_mem_iff_mem _).2 e)
  have hbr : 0 < b * r := by
    have hr1 := hr0 hsq
    have hone := (u.band_mem_core_iff q).1 hcore
    have hsign : 0 < b * squeeze (q.2 : ℝ) := by
      rcases ha01 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have h' : 1 < -(q.2 : ℝ) := by
          rw [neg_one_mul] at hqb
          rw [abs_of_neg (by linarith)] at hone
          exact hone.lt_of_ne fun e => hsq (by
            rw [show (q.2 : ℝ) = -1 by linarith, squeeze_neg_one])
        have := squeeze_pos h'
        rw [squeeze_neg] at this
        linarith
      · have h' : 1 < (q.2 : ℝ) := by
          rw [one_mul] at hqb
          rw [abs_of_pos hqb] at hone
          exact hone.lt_of_ne fun e => hsq (by rw [← e, squeeze_one])
        simpa using squeeze_pos h'
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hr1 with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact mul_pos (pos_of_mul_pos_left hsign p2.le) p1
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hsign p2.le) p1
  have key : ∀ {y : M} (hy : y ∈ C.surfaceᶜ) (η : Path (c (x, a)) y),
      (∀ t, η t ∈ range C.collar) → C.collar (q.1, r) = y →
      Piece.of hy (P.trans (qmk η)) = C.side hb (Piece.of hx P) := by
    intro y hy η hη hy'
    subst hy'
    exact C.of_trans_collar hx hb (right_ne_zero_of_mul hbr.ne') hbr η hη P
  have h1' := key hwS (line x a w) hrange (hr.trans hq.symm)
  rw [← h1']
  rw [← Piece.of_trans hwS hhS (P.trans (qmk (line x a w))) (line x w h)
    (hin x w h hw.1 hw.2 hhalf.1 hhalf.2), Path.Homotopic.Quotient.trans_assoc]
  refine congrArg (fun η => Piece.of hhS (P.trans η)) ?_
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  let j : C(I, M) := ⟨fun r => c (x, r), hc.comp (by fun_prop)⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let seg : ∀ a b : I, Path a b := fun a b =>
    ⟨⟨fun t => projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * a + t * b), by fun_prop⟩, by simp,
      by simp⟩
  have hh := (SimplyConnectedSpace.paths_homotopic (seg a h) ((seg a w).trans (seg w h))).map j
  rw [Path.map_trans] at hh
  exact hh

/-- A fibred cut has a flow: an isotopy of the identity that keeps the middle and moves a vertex
of its tree to a neighbour. -/
theorem exists_flow (hS : IsCompact S) (hne : S.Nonempty) {x₀ : M}
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (Ψ : S × I ≃ₜ u.core) (g : S ≃ₜ S)
    (h0 : ∀ x, (Ψ (x, 0) : M) = u.band (x, ⟨-1, by norm_num⟩))
    (h1 : ∀ x, (Ψ (x, 1) : M) = u.band (g x, ⟨1, by norm_num⟩)) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧
      ∃ hφ : φ '' (u.twoSidedCut hS).surface = (u.twoSidedCut hS).surface,
      ∃ (K : (ContinuousMap.id M).Homotopy (φ : C(M, M)))
        (v : Piece x₀ (u.twoSidedCut hS).surfaceᶜ),
        ((u.twoSidedCut hS).graph x₀).Adj v
          (Piece.push (IsLoopTrack.of_homotopy K) ((u.twoSidedCut hS).mapsTo_compl hφ) v) := by
  obtain ⟨e0, e1, hmem, hinj, hsurj⟩ := u.exists_gluing Ψ g h0 h1
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let c : S × I → M := fun p => u.glue Ψ p
  have hc : Continuous c := (u.glue Ψ).continuous
  -- one step further along the lines
  let c₂ : S × ℝ → M := fun p =>
    if p.2 ≤ 1 then c (p.1, projIcc 0 1 zero_le_one p.2)
    else c (g p.1, projIcc 0 1 zero_le_one (p.2 - 1))
  have hc₂ : Continuous c₂ := by
    refine Continuous.if_le (hc.comp (by fun_prop)) (hc.comp (by fun_prop)) continuous_snd
      continuous_const fun p hp => ?_
    show u.squeezeMap (Ψ _) = u.squeezeMap (Ψ _)
    rw [hp, sub_self, projIcc_right, projIcc_left]
    exact (e1 p.1).trans (e0 (g p.1)).symm
  have hlow : ∀ {x} {r : I}, c₂ (x, (r : ℝ)) = c (x, r) := fun {x r} => by
    simp only [c₂, if_pos r.2.2, projIcc_val]
  choose sec hsec1 hsec using hsurj
  let F : I → M → M := fun t y => c₂ ((sec y).1, ((sec y).2 : ℝ) + t)
  have hF : ∀ t x r, F t (c (x, r)) = c₂ (x, (r : ℝ) + t) := fun t x r => by
    by_cases hr : r = 1
    · have hs : sec (c (x, r)) = (g x, 0) := by
        refine hinj _ _ (hsec1 _) zero_ne_one ((hsec _).trans ?_)
        subst hr
        exact (e1 x).trans (e0 (g x)).symm
      simp only [F, hs]
      subst hr
      rcases eq_or_ne (t : ℝ) 0 with ht | ht
      · simp only [ht, add_zero, hlow]
        exact (e0 (g x)).trans (e1 x).symm
      · have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne' ht
        rw [show ((0 : I) : ℝ) + t = (t : ℝ) by simp, hlow]
        simp [c₂, ht0]
    · simp only [F, hinj _ (x, r) (hsec1 (c (x, r))) hr (hsec _)]
  have hFc : Continuous fun p : I × M => F p.1 p.2 := by
    have hP : IsQuotientMap (Prod.map id c : I × (S × I) → I × M) :=
      IsQuotientMap.of_surjective_continuous
        (fun p => ⟨(p.1, sec p.2), Prod.ext rfl (hsec p.2)⟩) (continuous_id.prodMap hc)
    rw [hP.continuous_iff]
    have : ((fun p : I × M => F p.1 p.2) ∘ Prod.map id c) =
        fun q => c₂ (q.2.1, (q.2.2 : ℝ) + q.1) := funext fun q => hF q.1 q.2.1 q.2.2
    rw [this]
    exact hc₂.comp (by fun_prop)
  have hb : ∀ t, Bijective (F t) := fun t => by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · -- each point has one place before the end
      have norm : ∀ p : S × I, p.2 ≠ 1 → ∃ q : S × I, q.2 ≠ 1 ∧ F t (c p) = c q ∧
          (((q.2 : ℝ) = p.2 + t ∧ q.1 = p.1) ∨ ((q.2 : ℝ) = p.2 + t - 1 ∧ q.1 = g p.1)) := by
        intro p hp
        have hp' : (p.2 : ℝ) < 1 := p.2.2.2.lt_of_ne fun e => hp (Subtype.ext e)
        rw [hF]
        by_cases hlt : (p.2 : ℝ) + t < 1
        · let r : I := ⟨(p.2 : ℝ) + t, by linarith [p.2.2.1, t.2.1], hlt.le⟩
          exact ⟨(p.1, r), fun e => hlt.ne (congrArg Subtype.val e :),
            hlow (r := r), .inl ⟨rfl, rfl⟩⟩
        · let r : I := ⟨(p.2 : ℝ) + t - 1, by linarith, by linarith [t.2.2]⟩
          refine ⟨(g p.1, r), fun e => ?_, ?_, .inr ⟨rfl, rfl⟩⟩
          · have : (p.2 : ℝ) + t - 1 = 1 := congrArg Subtype.val e
            linarith [t.2.2]
          · rcases (not_lt.1 hlt).eq_or_lt with he | he
            · have hr : r = 0 := Subtype.ext (by show (p.2 : ℝ) + t - 1 = 0; linarith)
              rw [hr, ← he]
              simp only [c₂, le_refl, if_true, projIcc_right]
              exact (e1 p.1).trans (e0 (g p.1)).symm
            · simp only [c₂, if_neg (not_le.2 he)]
              exact congrArg (fun z => c (g p.1, z))
                (projIcc_of_mem zero_le_one r.2)
      obtain ⟨q, hq1, hq, hqc⟩ := norm (sec y) (hsec1 y)
      obtain ⟨q', hq'1, hq', hqc'⟩ := norm (sec y') (hsec1 y')
      rw [show c (sec y) = y from hsec y] at hq
      rw [show c (sec y') = y' from hsec y'] at hq'
      obtain rfl := hinj q q' hq1 hq'1 (hq.symm.trans (h.trans hq'))
      have hy : ((sec y).2 : ℝ) < 1 :=
        (sec y).2.2.2.lt_of_ne fun e => hsec1 y (Subtype.ext e)
      have hy' : ((sec y').2 : ℝ) < 1 :=
        (sec y').2.2.2.lt_of_ne fun e => hsec1 y' (Subtype.ext e)
      have : sec y = sec y' := by
        rcases hqc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hqc' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · exact Prod.ext (hb.symm.trans hb') (Subtype.ext (by linarith))
        · linarith [(sec y).2.2.1]
        · linarith [(sec y').2.2.1]
        · exact Prod.ext (g.injective (hb.symm.trans hb')) (Subtype.ext (by linarith))
      rw [← hsec y, this, hsec]
    · obtain ⟨⟨x, r⟩, hr1, rfl⟩ : ∃ p : S × I, p.2 ≠ 1 ∧ c p = y := ⟨sec y, hsec1 y, hsec y⟩
      rcases le_or_gt (t : ℝ) r with h | h
      · let r' : I := ⟨(r : ℝ) - t, by linarith, by linarith [t.2.1, r.2.2]⟩
        refine ⟨c (x, r'), ?_⟩
        rw [hF, show ((r' : I) : ℝ) + t = r by simp [r'], hlow]
      · let r' : I := ⟨(r : ℝ) - t + 1, by linarith [r.2.1, t.2.2], by linarith⟩
        refine ⟨c (g.symm x, r'), ?_⟩
        rw [hF, show ((r' : I) : ℝ) + t = r + 1 by simp [r']; ring]
        rcases eq_or_ne (r : ℝ) 0 with hr | hr
        · simp only [c₂, hr, zero_add, le_refl, if_true, projIcc_right]
          rw [show r = 0 from Subtype.ext hr]
          show u.squeezeMap (Ψ (g.symm x, 1)) = u.squeezeMap (Ψ (x, 0))
          rw [e1, e0, g.apply_symm_apply]
        · have : (0 : ℝ) < r := r.2.1.lt_of_ne' hr
          simp only [c₂, if_neg (show ¬(r : ℝ) + 1 ≤ 1 by linarith), add_sub_cancel_right,
            projIcc_val, g.apply_symm_apply]
  have hF0 : ∀ y, F 0 y = y := fun y => by
    obtain ⟨x, r, rfl⟩ : ∃ x r, c (x, r) = y := ⟨_, _, hsec y⟩
    rw [hF, show ((r : ℝ) + ((0 : I) : ℝ)) = r by simp, hlow]
  let φ : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ (hb 1)) from
    hFc.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
  have hφc : ∀ x (r : I), φ (c (x, r)) = c (g x, r) := fun x r => by
    show F 1 (c (x, r)) = _
    rw [hF, show ((1 : I) : ℝ) = 1 from rfl]
    rcases eq_or_ne (r : ℝ) 0 with hr | hr
    · obtain rfl : r = 0 := Subtype.ext hr
      simp only [c₂, Set.Icc.coe_zero, zero_add, le_refl, if_true, projIcc_right]
      exact (e1 x).trans (e0 (g x)).symm
    · have : (0 : ℝ) < r := r.2.1.lt_of_ne' hr
      simp only [c₂, if_neg (show ¬(r : ℝ) + 1 ≤ 1 by linarith), add_sub_cancel_right, projIcc_val]
  have hφ : φ '' (u.twoSidedCut hS).surface = (u.twoSidedCut hS).surface := by
    show φ '' S = S
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, r, rfl⟩ : ∃ x r, c (x, r) = y := ⟨_, _, hsec y⟩
      rw [hφc]
      exact (hmem (g x, r)).2 ((hmem (x, r)).1 hy)
    · refine ⟨g.symm ⟨y, hy⟩, Subtype.prop _, ?_⟩
      rw [← e0 (g.symm ⟨y, hy⟩)]
      show φ (c (g.symm ⟨y, hy⟩, 0)) = y
      rw [hφc, g.apply_symm_apply]
      exact e0 _
  let K : (ContinuousMap.id M).Homotopy (φ : C(M, M)) :=
    ⟨⟨fun p => F p.1 p.2, hFc⟩, hF0, fun _ => rfl⟩
  -- the line of a point and its two ends
  set C := u.twoSidedCut hS
  let line : ∀ (x : S) (a b : I), Path (c (x, a)) (c (x, b)) := u.line Ψ
  let h : I := ⟨1 / 2, by norm_num⟩
  have hhalf : h ≠ 0 ∧ h ≠ 1 := by
    constructor <;> intro e <;> norm_num [h, Subtype.ext_iff] at e
  have hhS : ∀ x, c (x, h) ∈ C.surfaceᶜ := fun x hx =>
    ((hmem (x, h)).1 hx).elim hhalf.1 hhalf.2
  have hend : ∀ (x : S) (a : I) (b : ℝ) (hb : b ≠ 0), (a = 0 ∧ b = -1 ∨ a = 1 ∧ b = 1) →
      ∀ (P : Quotient x₀ (c (x, a))) (hx : c (x, a) ∈ C.surface),
      Piece.of (hhS x) (P.trans (qmk (line x a h))) = C.side hb (Piece.of hx P) :=
    fun x a b hb hab P hx => u.of_line_eq_side hS Ψ g h0 h1 hmem x a hhalf (hhS x) hb hab P hx
  obtain ⟨⟨s, hs⟩⟩ := hne.to_subtype
  obtain ⟨P₀⟩ := PathConnectedSpace.joined x₀ (c (⟨s, hs⟩, h))
  set x : S := ⟨s, hs⟩
  -- its vertex is an end of the edge after it and that edge's other end is the flowed vertex
  let P₁ : Quotient x₀ (c (x, 1)) := (qmk P₀).trans (qmk (line x h 1))
  have hx1 : c (x, 1) ∈ C.surface := (hmem (x, 1)).2 (.inr rfl)
  have hgx : c (x, 1) = c (g x, 0) := (e1 x).trans (e0 (g x)).symm
  have hplus := hend x 1 1 one_ne_zero (.inr ⟨rfl, rfl⟩) P₁ hx1
  have hback : P₁.trans (qmk (line x 1 h)) = qmk P₀ := by
    rw [Path.Homotopic.Quotient.trans_assoc, show qmk (line x 1 h) = (qmk (line x h 1)).symm from
      congrArg qmk (Path.ext (funext fun t => by
        show c (x, _) = c (x, _)
        refine congrArg (fun r => c (x, r)) (congrArg (projIcc 0 1 zero_le_one) ?_)
        simp only [unitInterval.coe_symm_eq]
        ring)), Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [hback] at hplus
  have hx0 : c (g x, 0) ∈ C.surface := hgx ▸ hx1
  have hminus := hend (g x) 0 (-1) (neg_ne_zero.2 one_ne_zero) (.inl ⟨rfl, rfl⟩)
    (P₁.cast rfl hgx.symm) hx0
  refine ⟨φ, .of_bijective F hFc hb hF0 (fun _ => rfl) (fun _ _ h => absurd h (notMem_empty _)),
    hφ, K, Piece.of (hhS x) (qmk P₀), ?_⟩
  have hpush : Piece.push (IsLoopTrack.of_homotopy K) (C.mapsTo_compl hφ)
      (Piece.of (hhS x) (qmk P₀)) = C.minus (Piece.of hx0 (P₁.cast rfl hgx.symm)) := by
    refine Eq.trans ?_ hminus
    rw [Piece.push_of, evalAt_trans_map K]
    have key : ∀ {y z : M} (hy : y ∈ C.surfaceᶜ) (hz : z ∈ C.surfaceᶜ) (e : z = y)
        (q : Quotient x₀ y) (q' : Quotient x₀ z), q' = q.cast rfl e →
          Piece.of hz q' = Piece.of hy q := by
      rintro y _ hy hz rfl q q' rfl
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    refine key _ _ (hφc x h) _ _ ?_
    have cast2 : ∀ {a b b' d : M} (e : b' = b) (p : Quotient a b) (q : Quotient b' d),
        (p.cast rfl e).trans q = p.trans (q.cast e.symm rfl) := by
      rintro a b _ d rfl p q
      simp
    rw [cast2, quotient_trans_cast_right, Path.Homotopic.Quotient.trans_assoc]
    refine congrArg (fun η => (qmk P₀).trans η) ?_
    rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    show F t (c (x, h)) = _
    rw [hF]
    erw [Path.trans_apply]
    split_ifs with ht
    · show _ = c (x, _)
      have hv : (1 - 2 * (t : ℝ)) * h + 2 * t * ((1 : I) : ℝ) = (h : ℝ) + t := by
        simp [h]; ring
      rw [show c₂ (x, (h : ℝ) + t) = c (x, projIcc 0 1 zero_le_one ((h : ℝ) + t)) from
        if_pos (show (h : ℝ) + t ≤ 1 by simp only [h]; linarith)]
      exact congrArg (fun r => c (x, projIcc 0 1 zero_le_one r)) hv.symm
    · show _ = c (g x, _)
      have hv : (1 - (2 * (t : ℝ) - 1)) * ((0 : I) : ℝ) + (2 * t - 1) * h = (h : ℝ) + t - 1 := by
        simp [h]; ring
      rw [show c₂ (x, (h : ℝ) + t) = c (g x, projIcc 0 1 zero_le_one ((h : ℝ) + t - 1)) from
        if_neg (show ¬(h : ℝ) + t ≤ 1 by simp only [h]; push Not at ht ⊢; linarith)]
      exact congrArg (fun r => c (g x, projIcc 0 1 zero_le_one r)) hv.symm
  rw [hpush]
  have gen : ∀ {y z : M} (hy : y ∈ C.surface) (hz : z ∈ C.surface) (e : z = y)
      (q : Quotient x₀ y), Piece.of hy q = Piece.of hz (q.cast rfl e) := by
    rintro y _ hy hz rfl q
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have hsame := gen hx1 hx0 hgx.symm P₁
  rw [show Piece.of (hhS x) (qmk P₀) = C.plus (Piece.of hx1 P₁) from hplus, hsame]
  exact (C.adj_ends hloc _).symm

end Canon.SurfaceBand

end
