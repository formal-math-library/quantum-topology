/-
The curves of the part of a surface diagram between two straight levels.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Arcs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The curves of a slab

The part of a diagram between two straight levels `a < b` is stretched to the heights from `0` to
`1` by `(p, t) ↦ (p, (t - a) / (b - a))`. Here are the differential of this map, the ribbons near a
straight level, the reparametrised and stretched arcs, and the cut-off by which the framings of
the arcs are made horizontal near their ends on the levels.

## Main definitions

* `RibbonGraphB.slabMap`, `RibbonGraphB.slabDeriv`: the stretching and its differential.
* `RibbonGraphB.SurfaceDiagram.IsCutEnd`: an end of a piece on one of the levels.
* `RibbonGraphB.SurfaceDiagram.arcStrand`, `RibbonGraphB.SurfaceDiagram.arcFraming`: the curve
  and the framing of a piece.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_cutoff`: the cut-off exists.
* `RibbonGraphB.SurfaceDiagram.IsArc.speed_pos_iff`: the direction in which an arc ends.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {a b : ℝ}

/-! ### The stretching of a slab -/

/-- The map `(p, t) ↦ (p, (t - a) / (b - a))` of `M × ℝ`. -/
def slabMap (a b : ℝ) (q : M × ℝ) : M × ℝ :=
  (q.1, (q.2 - a) / (b - a))

/-- The differential of the stretching of a slab. -/
def slabDeriv (a b : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((b - a)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem slabDeriv_apply (v : ℝ × ℝ × ℝ) :
    slabDeriv a b v = (v.1, v.2.1, (b - a)⁻¹ * v.2.2) := rfl

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
theorem slabMap_injective (hab : a < b) : Injective (slabMap a b : M × ℝ → M × ℝ) := by
  intro p q h
  simp only [slabMap, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by
    have := (div_left_inj' (sub_pos.2 hab).ne').1 h.2
    linarith)

theorem slabDeriv_injective (hab : a < b) : Injective (slabDeriv a b) := by
  intro v w h
  simp only [slabDeriv_apply, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1
    (mul_left_cancel₀ (inv_ne_zero (sub_pos.2 hab).ne') h.2.2))

theorem det3_slabDeriv (x y z : ℝ × ℝ × ℝ) :
    det3 (slabDeriv a b x) (slabDeriv a b y) (slabDeriv a b z) = (b - a)⁻¹ * det3 x y z := by
  simp only [slabDeriv_apply, det3]
  ring

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
theorem slabMap_snd_level (hab : a < b) (top : Bool) (p : M) :
    (slabMap a b (p, if top then b else a)).2 = level top := by
  cases top <;> simp [slabMap, level, (sub_pos.2 hab).ne']

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
theorem slabMap_snd_mem_Ioo (hab : a < b) {q : M × ℝ} (hq : q.2 ∈ Ioo a b) :
    (slabMap a b q).2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.2 hq.1) (sub_pos.2 hab),
    (div_lt_one (sub_pos.2 hab)).2 (by linarith [hq.2])⟩

/-- The differential of a stretched map into `M × ℝ`. -/
theorem spaceDeriv_slabMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → M × ℝ} {x : F} (hg : DifferentiableAt ℝ (fun y => (g y).2) x) (w : F) :
    spaceDeriv (fun y => slabMap a b (g y)) x w = slabDeriv a b (spaceDeriv g x w) := by
  have e : fderiv ℝ (fun y => ((g y).2 - a) / (b - a)) x =
      (b - a)⁻¹ • fderiv ℝ (fun y => (g y).2) x := by
    have h1 : (fun y => ((g y).2 - a) / (b - a)) = fun y => (b - a)⁻¹ • ((g y).2 - a) :=
      funext fun y => by rw [smul_eq_mul, div_eq_inv_mul]
    rw [h1, fderiv_fun_const_smul (hg.sub_const a), fderiv_sub_const]
  simp only [spaceDeriv, slabDeriv_apply, slabMap, e]
  rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The differential of the stretching, read in the charts of the surface. -/
theorem spaceMapDeriv_slabMap (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (slabMap a b) q v = slabDeriv a b v := by
  have h1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y : M × ℝ => y.1) q =
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ := mfderiv_fst
  have h2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun y : M × ℝ => (y.2 - a) / (b - a)) q =
      (b - a)⁻¹ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ := by
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (t - a) / (b - a)) q.2
        ((b - a)⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
      HasFDerivAt.hasMFDerivAt ((((hasFDerivAt_id (𝕜 := ℝ) q.2).sub_const a).const_smul
        (b - a)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun t => div_eq_inv_mul _ _))
    exact (hlin.comp q (hasMFDerivAt_snd q)).mfderiv
  show ((_ : ℝ × ℝ).1, (_ : ℝ × ℝ).2, _) = _
  simp only [slabMap, h1, h2, slabDeriv_apply]
  rfl

namespace SurfaceDiagram

variable [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B)

/-! ### Straight levels on the parameters of a ribbon -/

/-- At the parameter `y` the ribbon moves vertically and its framing has a horizontal part. -/
structure IsStraightAt (r : Fin S.graph.ribbons) (y : ℝ) : Prop where
  velocity : spaceDeriv (S.strand r) y 1 = (0, 0, S.speed r y)
  speed_ne : S.speed r y ≠ 0
  framing_ne : ((S.framing r y).1, (S.framing r y).2.1) ≠ (0 : ℝ × ℝ)

variable {S} {r : Fin S.graph.ribbons} {t x : ℝ}

/-- Near a crossing of a straight level, among the parameters of the ribbon, the ribbon is over
one point and the horizontal part of its framing is constant. -/
theorem IsStraightLevel.straight_domain (h : S.IsStraightLevel t) (hx : x ∈ S.domain r)
    (hxt : (S.strand r x).2 = t) :
    ∀ᶠ y in 𝓝[S.domain r] x, (S.strand r y).1 = (S.strand r x).1 ∧
      (S.framing r y).1 = (S.framing r x).1 ∧ (S.framing r y).2.1 = (S.framing r x).2.1 := by
  cases hr : S.graph.annular r
  · rw [S.domain_eq_Icc hr] at hx ⊢
    exact h.straight r x hx hxt
  · rw [S.domain_eq_univ hr, nhdsWithin_univ]
    have key : ∀ n : ℤ, x + n ∈ Icc (0 : ℝ) 1 →
        ∀ᶠ y in 𝓝[(fun y : ℝ => y + (n : ℝ)) ⁻¹' Icc (0 : ℝ) 1] x,
        (S.strand r y).1 = (S.strand r x).1 ∧ (S.framing r y).1 = (S.framing r x).1 ∧
          (S.framing r y).2.1 = (S.framing r x).2.1 := by
      intro n hn
      have ht : Tendsto (fun y : ℝ => y + n) (𝓝[(fun y : ℝ => y + (n : ℝ)) ⁻¹' Icc (0 : ℝ) 1] x)
          (𝓝[Icc (0 : ℝ) 1] (x + n)) :=
        (continuous_add_const (n : ℝ)).continuousWithinAt.tendsto_nhdsWithin fun y hy => hy
      have hst := h.straight r _ hn (by rw [(S.annular_add_int hr x n).1]; exact hxt)
      refine (ht.eventually hst).mono fun y hy => ?_
      obtain ⟨e1, e2, -⟩ := S.annular_add_int hr y n
      obtain ⟨e3, e4, -⟩ := S.annular_add_int hr x n
      rw [e1, e2, e3, e4] at hy
      exact hy
    -- the two intervals of length one around `x`
    have hx1 := Int.floor_le x
    have hx2 := Int.lt_floor_add_one x
    by_cases hint : (⌊x⌋ : ℝ) = x
    · have k1 := key (-⌊x⌋) ⟨by push_cast; linarith, by push_cast; linarith⟩
      have k2 := key (-⌊x⌋ + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [eventually_nhdsWithin_iff] at k1 k2
      filter_upwards [k1, k2, Ioo_mem_nhds (sub_one_lt x) (lt_add_one x)] with y h1 h2 hy
      rcases le_total x y with h' | h'
      · exact h1 ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
      · exact h2 ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
    · have k1 := key (-⌊x⌋) ⟨by push_cast; linarith, by push_cast; linarith⟩
      refine k1.filter_mono (le_of_eq (nhdsWithin_eq_nhds.2 ?_).symm)
      have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne hx1 hint
      filter_upwards [Ioo_mem_nhds hlt hx2] with y hy
      exact ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩

/-- Near a crossing of a straight level the ribbon is straight. -/
theorem IsStraightLevel.eventually_isStraightAt (h : S.IsStraightLevel t) (hx : x ∈ S.domain r)
    (hxt : (S.strand r x).2 = t) : ∀ᶠ y in 𝓝[S.domain r] x, S.IsStraightAt r y := by
  obtain ⟨n, hn, h1, h2, h3⟩ := S.exists_shift_mem_Icc hx
  have hsp : ∀ᶠ y in 𝓝[S.domain r] x, S.speed r y ≠ 0 :=
    ((S.continuous_speed r).continuousAt.eventually_ne
      (h.toIsRegularLevel.speed_ne_domain hx hxt)).filter_mono nhdsWithin_le_nhds
  have hhor : ((S.framing r x).1, (S.framing r x).2.1) ≠ (0 : ℝ × ℝ) := by
    rw [← h2]
    exact h.framing_ne_zero r hn (by rw [h1]; exact hxt)
  have hst := h.straight_domain hx hxt
  filter_upwards [hsp, hst, eventually_eventually_nhdsWithin.2 hst, self_mem_nhdsWithin]
    with y hy1 hy2 hy3 hyd
  refine ⟨?_, hy1, by rw [hy2.2.1, hy2.2.2]; exact hhor⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (S.domain r) y := by
    refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ?_
    unfold domain at hyd ⊢
    split_ifs at hyd ⊢
    exacts [uniqueDiffWithinAt_univ, uniqueDiffOn_Icc zero_lt_one y hyd]
  have h0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => (S.strand r z).1) (S.domain r) y 0 :=
    (hasMFDerivWithinAt_const (S.strand r y).1 (S.domain r) y).congr_of_eventuallyEq
      (hy3.mono fun z hz => hz.1.trans hy2.1.symm) rfl
  have e := hu.eq
    ((S.strand_contMDiff r).1.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    h0
  refine Prod.ext ?_ (Prod.ext ?_ (S.spaceDeriv_snd_snd r y)) <;>
  · unfold spaceDeriv
    rw [e]
    rfl

/-- An arc ending on a level runs upwards there exactly when it ends at the top with its last
point or at the bottom with its first. -/
theorem IsArc.speed_pos_iff {u v : ℝ} (h : S.IsArc a b r u v)
    (ha : S.IsRegularLevel a) (hb : S.IsRegularLevel b) {e top : Bool}
    (hx : (S.strand r (if e then v else u)).2 = if top then b else a) :
    0 < S.speed r (if e then v else u) ↔ e = top := by
  set x := if e then v else u with hxdef
  set x' := if e then u else v with hx'def
  have hxd : x ∈ S.domain r := by
    cases e
    exacts [h.mem_left, h.mem_right]
  have hne : S.speed r x ≠ 0 := by
    cases top
    exacts [ha.speed_ne_domain hxd hx, hb.speed_ne_domain hxd hx]
  have hmem : x ∈ Icc u v ∧ x' ∈ Icc u v := by
    cases e <;> simp [hxdef, hx'def, h.lt.le]
  have hcone : x' - x ∈ posTangentConeAt (Icc u v) x :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc u v).segment_subset hmem.1 hmem.2)
  have hd := (S.hasDerivAt_height r x).hasFDerivAt.hasFDerivWithinAt (s := Icc u v)
  have key : if top then (x' - x) * S.speed r x ≤ 0 else 0 ≤ (x' - x) * S.speed r x := by
    cases top
    · have hmin : IsLocalMinOn (fun y => (S.strand r y).2) (Icc u v) x :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
          (le_of_eq hx).trans (h.mem_slab hy).1
      simpa [mul_comm] using hmin.hasFDerivWithinAt_nonneg hd hcone
    · have hmax : IsLocalMaxOn (fun y => (S.strand r y).2) (Icc u v) x :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
          (h.mem_slab hy).2.trans (ge_of_eq hx)
      simpa [mul_comm] using hmax.hasFDerivWithinAt_nonpos hd hcone
  rcases lt_or_gt_of_ne hne with h' | h' <;> cases top <;> cases e <;>
    simp [hxdef, hx'def] at key h' ⊢ <;> nlinarith [h.lt]

/-! ### Coupons in a slab -/

/-- A coupon with a point in a closed slab between levels that it avoids lies strictly inside. -/
theorem plaque_mem_slab (ha : S.IsRegularLevel a) (hb : S.IsRegularLevel b)
    {c : Fin S.graph.coupons} {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ unitSquare)
    (h : (S.plaque c q₀).2 ∈ Icc a b) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (S.plaque c q).2 ∈ Ioo a b := by
  have hconn : _root_.IsPreconnected ((fun q => (S.plaque c q).2) '' unitSquare) :=
    (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected).image _
      (S.plaque_contMDiff c).2.continuous.continuousOn
  constructor
  · by_contra hle
    obtain ⟨q', hq', h'⟩ := hconn.ordConnected.out (mem_image_of_mem _ hq)
      (mem_image_of_mem _ hq₀) ⟨not_lt.1 hle, h.1⟩
    exact ha.avoid c q' hq' h'
  · by_contra hle
    obtain ⟨q', hq', h'⟩ := hconn.ordConnected.out (mem_image_of_mem _ hq₀)
      (mem_image_of_mem _ hq) ⟨h.2, not_lt.1 hle⟩
    exact hb.avoid c q' hq' h'

/-! ### The curve and the framing of a piece -/

variable (S a b)

/-- The end of a piece. -/
def pieceEnd (p : ℝ × ℝ) (e : Bool) : ℝ :=
  if e then p.2 else p.1

/-- The end `e` of the piece `p` lies on one of the two levels. -/
def IsCutEnd (r : Fin S.graph.ribbons) (p : ℝ × ℝ) (e : Bool) : Prop :=
  ¬ S.IsLoop a b r ∧
    ((S.strand r (pieceEnd p e)).2 = a ∨ (S.strand r (pieceEnd p e)).2 = b)

/-- The parameter of the ribbon at the parameter `s` of a piece. -/
def pieceParam (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  p.1 + (p.2 - p.1) * s

theorem pieceParam_level (p : ℝ × ℝ) (e : Bool) : pieceParam p (level e) = pieceEnd p e := by
  cases e <;> simp [pieceParam, pieceEnd, level]

variable {S a b}

theorem IsPiece.lt {p : ℝ × ℝ} (h : S.IsPiece a b r p) : p.1 < p.2 := by
  rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
  exacts [zero_lt_one, h.lt]

theorem IsPiece.param_mem {p : ℝ × ℝ} (h : S.IsPiece a b r p) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : pieceParam p s ∈ Icc p.1 p.2 := by
  refine ⟨?_, ?_⟩ <;> unfold pieceParam <;> nlinarith [h.lt, hs.1, hs.2]

theorem IsPiece.Icc_subset_domain {p : ℝ × ℝ} (h : S.IsPiece a b r p) :
    Icc p.1 p.2 ⊆ S.domain r := by
  rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
  exacts [S.Icc_subset_domain r, h.Icc_subset_domain]

/-- A piece is in the closed slab, and strictly between the levels except at its cut ends. -/
theorem IsPiece.mem_Ioo_or {p : ℝ × ℝ} (h : S.IsPiece a b r p) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (S.strand r (pieceParam p s)).2 ∈ Ioo a b ∨
      ∃ e, s = level e ∧ S.IsCutEnd a b r p e := by
  rcases h with ⟨hl, -⟩ | ⟨h, -⟩
  · exact Or.inl (hl.2 _)
  · have hmid : s ∈ Ioo (0 : ℝ) 1 → pieceParam p s ∈ Ioo p.1 p.2 := fun hs' => by
      constructor <;> unfold pieceParam <;> nlinarith [h.lt, hs'.1, hs'.2]
    obtain ⟨e, rfl⟩ | hs' : (∃ e, s = level e) ∨ s ∈ Ioo (0 : ℝ) 1 := by
      rcases hs.1.eq_or_lt' with h1 | h1
      · exact Or.inl ⟨false, h1⟩
      rcases hs.2.eq_or_lt with h2 | h2
      · exact Or.inl ⟨true, h2⟩
      exact Or.inr ⟨h1, h2⟩
    · rw [pieceParam_level]
      rcases h.end_cases e with hc | hc | ⟨-, -, hc⟩
      exacts [Or.inr ⟨e, rfl, h.not_isLoop, Or.inl hc⟩, Or.inr ⟨e, rfl, h.not_isLoop, Or.inr hc⟩,
        Or.inl hc]
    · exact Or.inl (h.inside _ (hmid hs'))

variable (S a b)

/-- The conditions on the cut-off of a piece: it is `1` near the ends on the levels and is not
zero only where the ribbon is straight; it vanishes at the other ends and on loops. -/
structure IsCutoff (r : Fin S.graph.ribbons) (p : ℝ × ℝ) (σ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  eq_one : ∀ e, S.IsCutEnd a b r p e → ∀ᶠ s in 𝓝 (level e), σ s = 1
  straight : ∀ s ∈ Icc (0 : ℝ) 1, σ s ≠ 0 → S.IsStraightAt r (pieceParam p s)
  eq_zero : ∀ e, ¬ S.IsCutEnd a b r p e → σ (level e) = 0
  loop : S.IsLoop a b r → σ = 0

variable {S a b}

/-- **A cut-off exists.** -/
theorem exists_cutoff (ha : S.IsStraightLevel a) (hb : S.IsStraightLevel b) {p : ℝ × ℝ}
    (h : S.IsPiece a b r p) : ∃ σ, S.IsCutoff a b r p σ := by
  classical
  have key : ∀ e, ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.IsCutEnd a b r p e →
      ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| ≤ δ → S.IsStraightAt r (pieceParam p s) := by
    intro e
    by_cases he : S.IsCutEnd a b r p e
    · have hxd : pieceEnd p e ∈ S.domain r := by
        rw [← pieceParam_level]
        exact h.Icc_subset_domain (h.param_mem (level_mem_Icc e))
      have hev : ∀ᶠ y in 𝓝[S.domain r] (pieceEnd p e), S.IsStraightAt r y :=
        he.2.elim (ha.eventually_isStraightAt hxd) (hb.eventually_isStraightAt hxd)
      have ht : Tendsto (pieceParam p) (𝓝[Icc (0 : ℝ) 1] (level e))
          (𝓝[S.domain r] (pieceEnd p e)) := by
        rw [← pieceParam_level p e]
        exact ((by unfold pieceParam; fun_prop : Continuous (pieceParam p))
          |>.continuousWithinAt).tendsto_nhdsWithin
            fun s hs => h.Icc_subset_domain (h.param_mem hs)
      obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (ht.eventually hev)
      filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ _ s hs hsd
      exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hsd.trans_lt hδ.2, hs⟩
    · exact Eventually.of_forall fun δ h' => absurd h' he
  obtain ⟨δ, hδ, hf, ht⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and
      ((key false).and (key true))).exists
  set w : Bool → ℝ → ℝ := fun e s =>
    1 - Real.smoothTransition (2 * (-outward e * (s - level e)) / δ - 1) with hw
  refine ⟨fun s => (if S.IsCutEnd a b r p false then w false s else 0) +
      (if S.IsCutEnd a b r p true then w true s else 0), ?_⟩
  have hw1 : ∀ e, ∀ᶠ s in 𝓝 (level e), w e s = 1 := by
    intro e
    filter_upwards [Metric.ball_mem_nhds (level e) (half_pos hδ.1)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [hw]
    simp only [sub_eq_self]
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one hδ.1]
    cases e <;> simp [outward, level] at hs ⊢ <;> linarith
  have hw0 : ∀ e s, δ ≤ -outward e * (s - level e) → w e s = 0 := by
    intro e s hs
    rw [hw]
    simp only [sub_eq_zero]
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith
  have hother : ∀ e, ∀ᶠ s in 𝓝 (level e), w (!e) s = 0 := by
    intro e
    filter_upwards [Metric.ball_mem_nhds (level e) (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    refine hw0 _ _ ?_
    cases e <;> simp [outward, level] at hs ⊢ <;> linarith [hδ.2]
  constructor
  · have : ∀ e, ContDiff ℝ ∞ (w e) := fun e =>
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const
          δ).sub contDiff_const))
    refine ContDiff.add ?_ ?_ <;> split_ifs <;> first | exact this _ | exact contDiff_const
  · intro e he
    filter_upwards [hw1 e, hother e] with s h1 h2
    cases e <;> simp only [Bool.not_false, Bool.not_true] at h2 <;> simp [he, h1, h2]
  · intro s hs hne
    by_contra hns
    apply hne
    have : ∀ e, S.IsCutEnd a b r p e → w e s = 0 := by
      intro e he
      refine hw0 e s (le_of_not_gt fun hlt => hns ?_)
      cases e
      · refine hf he s hs (le_of_eq_of_le ?_ hlt.le)
        simp [outward, level, abs_of_nonneg hs.1]
      · refine ht he s hs (le_of_eq_of_le ?_ hlt.le)
        simp [outward, level, abs_of_nonpos (sub_nonpos.2 hs.2)]
    split_ifs with h1 h2 h2
    · rw [this _ h1, this _ h2, add_zero]
    · rw [this _ h1, add_zero]
    · rw [this _ h2, add_zero]
    · exact add_zero 0
  · intro e he
    have := (hother e).self_of_nhds
    cases e <;> simp only [Bool.not_false, Bool.not_true] at this <;> simp [he, this]
  · intro hl
    funext s
    simp [IsCutEnd, hl]

variable (S a b)

/-- The stretched curve of a piece. -/
def arcStrand (r : Fin S.graph.ribbons) (p : ℝ × ℝ) (s : ℝ) : M × ℝ :=
  slabMap a b (S.strand r (pieceParam p s))

/-- The framing of a piece: stretched, and horizontal where the cut-off is `1`. -/
def arcFraming (r : Fin S.graph.ribbons) (p : ℝ × ℝ) (σ : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((S.framing r (pieceParam p s)).1, (S.framing r (pieceParam p s)).2.1,
    (1 - σ s) * (S.framing r (pieceParam p s)).2.2 * (b - a)⁻¹)

variable {S a b}

/-- The velocity of a piece. -/
theorem spaceDeriv_arcStrand (r : Fin S.graph.ribbons) (p : ℝ × ℝ) (s : ℝ) :
    spaceDeriv (S.arcStrand a b r p) s 1 =
      (p.2 - p.1) • slabDeriv a b (spaceDeriv (S.strand r) (pieceParam p s) 1) := by
  have haff : HasDerivAt (pieceParam p) (p.2 - p.1) s := by
    show HasDerivAt (fun s => p.1 + (p.2 - p.1) * s) _ s
    simpa using ((hasDerivAt_id s).const_mul (p.2 - p.1)).const_add p.1
  have hg : DifferentiableAt ℝ (fun y => (S.strand r (pieceParam p y)).2) s :=
    ((S.strand_contMDiff r).2.differentiable (by simp)).differentiableAt.comp s
      haff.differentiableAt
  unfold arcStrand
  rw [spaceDeriv_slabMap hg, ← map_smul]
  congr 1
  have e : spaceDeriv (fun y => S.strand r (pieceParam p y)) s 1 =
      spaceDeriv (S.strand r) (pieceParam p s) (p.2 - p.1) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r (pieceParam p y)).1) s =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r y).1) (pieceParam p s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (pieceParam p) s) :=
      mfderiv_comp s ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
        haff.differentiableAt.mdifferentiableAt
    have h2 : fderiv ℝ (fun y => (S.strand r (pieceParam p y)).2) s =
        (fderiv ℝ (fun y => (S.strand r y).2) (pieceParam p s)).comp
          (fderiv ℝ (pieceParam p) s) :=
      fderiv_comp s ((S.strand_contMDiff r).2.differentiable (by simp)).differentiableAt
        haff.differentiableAt
    have h3 : fderiv ℝ (pieceParam p) s (1 : ℝ) = p.2 - p.1 := by
      rw [fderiv_apply_one_eq_deriv, haff.deriv]
    unfold spaceDeriv
    rw [h1, h2, mfderiv_eq_fderiv]
    let L : ℝ →L[ℝ] ℝ × ℝ :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r y).1) (pieceParam p s)
    have h4 : (L.comp (fderiv ℝ (pieceParam p) s)) (1 : ℝ) = L (p.2 - p.1) := congrArg L h3
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h3]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (congrArg Prod.fst h4 :)
    · exact (congrArg Prod.snd h4 :)
  rw [e]
  unfold spaceDeriv
  let L : ℝ →L[ℝ] ℝ × ℝ :=
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r y).1) (pieceParam p s)
  let L' : ℝ →L[ℝ] ℝ := fderiv ℝ (fun y => (S.strand r y).2) (pieceParam p s)
  have hL : L (p.2 - p.1) = (p.2 - p.1) • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hL' : L' (p.2 - p.1) = (p.2 - p.1) • L' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ hL')
  · exact (congrArg Prod.fst hL :)
  · exact (congrArg Prod.snd hL :)

/-- The framing of a piece differs from the stretched framing by a multiple of the velocity. -/
theorem IsCutoff.exists_framing_eq {p : ℝ × ℝ} {σ : ℝ → ℝ} (hσ : S.IsCutoff a b r p σ)
    (hp : S.IsPiece a b r p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, S.arcFraming a b r p σ s = slabDeriv a b (S.framing r (pieceParam p s)) +
      c • spaceDeriv (S.arcStrand a b r p) s 1 := by
  by_cases h0 : σ s = 0
  · refine ⟨0, ?_⟩
    simp [arcFraming, h0, slabDeriv_apply, mul_comm]
  · have h := hσ.straight s hs h0
    refine ⟨-σ s * (S.framing r (pieceParam p s)).2.2 /
      ((p.2 - p.1) * S.speed r (pieceParam p s)), ?_⟩
    have h1 : p.2 - p.1 ≠ 0 := (sub_pos.2 hp.lt).ne'
    have h2 := h.speed_ne
    rw [spaceDeriv_arcStrand, h.velocity]
    simp only [arcFraming, slabDeriv_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
      add_zero, Prod.mk.injEq, true_and]
    field_simp
    ring

end SurfaceDiagram

end RibbonGraphB

end
