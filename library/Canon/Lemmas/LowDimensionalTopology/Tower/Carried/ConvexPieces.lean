/-
Offsets over convex pieces with translations in the fundamental group.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.BasedClass
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.FrameTransport
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Convex pieces of a connected set

A path connected set is a union of finitely many closed convex pieces.  A segment inside a piece
has a class, and over a common point two pieces differ by a translation in the fundamental group.
The lifts of the pieces glue to a simply connected space, so changes between the lifts that add up
at common points come from offsets of the lifts.

* `LowDimensionalTopology.Tower.IsConvexPieces`: the pieces.
* `LowDimensionalTopology.Tower.IsConvexPieces.pieceShift`: the translation between two pieces.
* `LowDimensionalTopology.Tower.IsConvexPieces.exists_offsets`: **changes between the lifts come from
  offsets**.
-/

open Filter Topology Set
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {D : τ → Set V}

/-- A set is the union of finitely many closed convex pieces, none of them empty. -/
structure IsConvexPieces (P : Set V) (D : τ → Set V) : Prop where
  /-- There are finitely many pieces. -/
  finite : Finite τ
  /-- They are closed. -/
  isClosed : ∀ t, IsClosed (D t)
  /-- They are convex. -/
  convex : ∀ t, Convex ℝ (D t)
  /-- None is empty. -/
  nonempty : ∀ t, (D t).Nonempty
  /-- They cover the set and lie in it. -/
  iUnion_eq : ⋃ t, D t = P

namespace IsConvexPieces

variable (h : IsConvexPieces P D)
include h

/-- A piece lies in the set. -/
theorem subset (t : τ) : D t ⊆ P :=
  h.iUnion_eq ▸ subset_iUnion D t

/-- Every point lies in a piece. -/
theorem exists_mem (x : P) : ∃ t, (x : V) ∈ D t :=
  mem_iUnion.1 (h.iUnion_eq.symm ▸ x.2)

/-- The chosen piece at a point. -/
def pieceAt (x : P) : τ := (h.exists_mem x).choose

/-- The chosen piece holds the point. -/
theorem mem_pieceAt (x : P) : (x : V) ∈ D (h.pieceAt x) := (h.exists_mem x).choose_spec

/-- A point of a piece. -/
def pieceCentre (t : τ) : P :=
  ⟨(h.nonempty t).choose, h.subset t (h.nonempty t).choose_spec⟩

/-- The chosen point lies in its piece. -/
theorem mem_pieceCentre (t : τ) : (h.pieceCentre t : V) ∈ D t := (h.nonempty t).choose_spec

/-- The segment between two points of a piece. -/
def pieceSegment {t : τ} {p q : P} (hp : (p : V) ∈ D t) (hq : (q : V) ∈ D t) : Path p q where
  toFun r := ⟨Path.segment (p : V) q r, h.subset t ((h.convex t).segment_subset hp hq
    (Path.range_segment (p : V) q ▸ mem_range_self r))⟩
  continuous_toFun := (Path.segment (p : V) q).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment (p : V) q).source
  target' := Subtype.ext (Path.segment (p : V) q).target

/-- The segment stays in every convex set with its ends. -/
theorem pieceSegment_mem {t : τ} {p q : P} (hp : (p : V) ∈ D t) (hq : (q : V) ∈ D t) {S : Set V}
    (hS : Convex ℝ S) (hpS : (p : V) ∈ S) (hqS : (q : V) ∈ S) (r : I) :
    (h.pieceSegment hp hq r : V) ∈ S :=
  hS.segment_subset hpS hqS (Path.range_segment (p : V) q ▸ mem_range_self r)

omit h [NormedSpace ℝ V] in
/-- Two paths in a contractible part of the set are homotopic in it. -/
theorem homotopic_of_contractible {S : Set V} (hSP : S ⊆ P) [ContractibleSpace S] {x y : P}
    {γ γ' : Path x y} (hγ : ∀ r, (γ r : V) ∈ S) (hγ' : ∀ r, (γ' r : V) ∈ S) :
    γ.Homotopic γ' := by
  have hx : (x : V) ∈ S := by simpa using hγ 0
  have hy : (y : V) ∈ S := by simpa using hγ 1
  let incl : C(S, P) := ⟨fun z => ⟨z.1, hSP z.2⟩, by fun_prop⟩
  let lift (δ : Path x y) (hδ : ∀ r, (δ r : V) ∈ S) : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun r => ⟨(δ r : V), hδ r⟩
      continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val δ.source :)
      target' := Subtype.ext (congrArg Subtype.val δ.target :) }
  have := (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift γ' hγ')).map incl
  exact this

/-- Near a point the set is star-shaped, and all pieces that come near it hold it. -/
theorem exists_star (x : P) : ∃ r : ℝ, 0 < r ∧
    ∀ t, ∀ z ∈ D t, z ∈ Metric.ball (x : V) r → (x : V) ∈ D t := by
  have := h.finite
  have hev : ∀ᶠ z in 𝓝 (x : V), ∀ t, z ∈ D t → (x : V) ∈ D t := eventually_all.2 fun t => by
    by_cases hx : (x : V) ∈ D t
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(h.isClosed t).isOpen_compl.mem_nhds hx] with z hz hz'
      exact absurd hz' hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨r, hr, fun t z hz hzr => hball hzr t hz⟩

/-- **A point has a simply connected neighbourhood that holds the segments between its points.** -/
theorem exists_nhds (x : P) : ∃ U ∈ 𝓝 x, IsRelSimplyConnected U ∧
    ∀ (t : τ) (p q : P) (hp : (p : V) ∈ D t) (hq : (q : V) ∈ D t), p ∈ U → q ∈ U →
      ∀ r, h.pieceSegment hp hq r ∈ U := by
  obtain ⟨r, hr, hrt⟩ := h.exists_star x
  refine ⟨Subtype.val ⁻¹' Metric.ball (x : V) r,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    fun y z γ γ' hγ hγ' => ?_, fun t p q hp hq hpU hqU s =>
      h.pieceSegment_mem hp hq (convex_ball _ _) hpU hqU s⟩
  have hstar : StarConvex ℝ (x : V) (P ∩ Metric.ball (x : V) r) := by
    refine starConvex_iff_segment_subset.2 fun y hy => subset_inter ?_
      ((convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hy.2)
    obtain ⟨t, ht⟩ := h.exists_mem ⟨y, hy.1⟩
    exact ((h.convex t).segment_subset (hrt t y ht hy.2) ht).trans (h.subset t)
  have : ContractibleSpace ↥(P ∩ Metric.ball (x : V) r) :=
    hstar.contractibleSpace ⟨x, x.2, Metric.mem_ball_self hr⟩
  exact homotopic_of_contractible (S := P ∩ Metric.ball (x : V) r) inter_subset_left
    (fun s => ⟨(γ s).2, hγ s⟩)
    fun s => ⟨(γ' s).2, hγ' s⟩

variable [PathConnectedSpace P] (x₀ : P)

open Classical in
/-- The class of the segment from the chosen point of a piece to a point of it. -/
def place (t : τ) (p : P) : FundamentalGroup P x₀ :=
  if hp : (p : V) ∈ D t then basedClass x₀ (h.pieceSegment (h.mem_pieceCentre t) hp) else 1

/-- A segment in a piece moves the place by its class. -/
theorem place_mul_segment {t : τ} {p q : P} (hp : (p : V) ∈ D t) (hq : (q : V) ∈ D t) :
    h.place x₀ t p * basedClass x₀ (h.pieceSegment hp hq) = h.place x₀ t q := by
  have : ContractibleSpace (D t) := (h.convex t).contractibleSpace (h.nonempty t)
  have hc := h.mem_pieceCentre t
  rw [place, place, dif_pos hp, dif_pos hq, ← basedClass_trans]
  refine basedClass_homotopic x₀ (homotopic_of_contractible (h.subset t) (fun r => ?_)
    fun r => h.pieceSegment_mem _ _ (h.convex t) (h.mem_pieceCentre t) hq r)
  rw [Path.trans_apply]
  split_ifs <;> exact h.pieceSegment_mem _ _ (h.convex t) (by assumption) (by assumption) _

/-- The chosen point has the trivial place. -/
theorem place_pieceCentre (t : τ) : h.place x₀ t (h.pieceCentre t) = 1 :=
  mul_eq_left.1 ((congrArg (h.place x₀ t (h.pieceCentre t) * ·)
    (dif_pos (h.mem_pieceCentre t))).trans (h.place_mul_segment x₀ _ (h.mem_pieceCentre t)))

open Classical in
/-- The translation from one piece to another over their common points. -/
def pieceShift (t t' : τ) : FundamentalGroup P x₀ :=
  if ht : (D t ∩ D t').Nonempty then
    h.place x₀ t ⟨ht.choose, h.subset t ht.choose_spec.1⟩ *
      (h.place x₀ t' ⟨ht.choose, h.subset t ht.choose_spec.1⟩)⁻¹
  else 1

/-- The translation is the quotient of the places at any common point. -/
theorem pieceShift_eq {t t' : τ} {p : P} (hp : (p : V) ∈ D t) (hp' : (p : V) ∈ D t') :
    h.pieceShift x₀ t t' = h.place x₀ t p * (h.place x₀ t' p)⁻¹ := by
  have ht : (D t ∩ D t').Nonempty := ⟨p, hp, hp'⟩
  rw [pieceShift, dif_pos ht]
  set q : P := ⟨ht.choose, h.subset t ht.choose_spec.1⟩
  rw [← h.place_mul_segment x₀ (t := t) hp (q := q) ht.choose_spec.1,
    ← h.place_mul_segment x₀ (t := t') hp' (q := q) ht.choose_spec.2]
  have : basedClass x₀ (h.pieceSegment (t := t) hp (q := q) ht.choose_spec.1) =
      basedClass x₀ (h.pieceSegment (t := t') hp' (q := q) ht.choose_spec.2) := rfl
  rw [this]
  group

/-- Translations over a common point compose. -/
theorem pieceShift_mul {a b d : τ} {p : P} (ha : (p : V) ∈ D a) (hb : (p : V) ∈ D b)
    (hd : (p : V) ∈ D d) :
    h.pieceShift x₀ a b * h.pieceShift x₀ b d = h.pieceShift x₀ a d := by
  rw [h.pieceShift_eq x₀ ha hb, h.pieceShift_eq x₀ hb hd, h.pieceShift_eq x₀ ha hd]
  group

variable {A : Type*} [AddCommGroup A] {T : τ → τ → FundamentalGroup P x₀ → A}

/-- A lift with a value, moved from one piece to another. -/
def pieceMove (T : τ → τ → FundamentalGroup P x₀ → A) (t t' : τ)
    (w : FundamentalGroup P x₀ × A) : FundamentalGroup P x₀ × A :=
  (w.1 * h.pieceShift x₀ t t', w.2 + T t t' w.1)

variable (hT : ∀ a b d k, (D a ∩ D b ∩ D d).Nonempty →
  T a b k + T b d (k * h.pieceShift x₀ a b) = T a d k)
include hT

/-- Moves over a common point compose. -/
theorem pieceMove_comp {a b d : τ} {p : P} (ha : (p : V) ∈ D a) (hb : (p : V) ∈ D b)
    (hd : (p : V) ∈ D d) (w : FundamentalGroup P x₀ × A) :
    h.pieceMove x₀ T b d (h.pieceMove x₀ T a b w) = h.pieceMove x₀ T a d w := by
  simp only [pieceMove, mul_assoc, h.pieceShift_mul x₀ ha hb hd, add_assoc,
    hT a b d _ ⟨p, ⟨ha, hb⟩, hd⟩]

/-- A move of a piece to itself does nothing. -/
theorem pieceMove_self {a : τ} {p : P} (ha : (p : V) ∈ D a) (w : FundamentalGroup P x₀ × A) :
    h.pieceMove x₀ T a a w = w := by
  have h1 : h.pieceShift x₀ a a = 1 := by rw [h.pieceShift_eq x₀ ha ha, mul_inv_cancel]
  have h2 := hT a a a w.1 ⟨p, ⟨ha, ha⟩, ha⟩
  rw [h1, mul_one, add_eq_left] at h2
  simp [pieceMove, h1, h2]

open Classical in
/-- The change of frame over a point, as a permutation of the lifts with values. -/
def pieceChange (x : P) (i j : τ) : Equiv.Perm (FundamentalGroup P x₀ × A) :=
  if hij : (x : V) ∈ D i ∧ (x : V) ∈ D j then
    { toFun := h.pieceMove x₀ T j i
      invFun := h.pieceMove x₀ T i j
      left_inv := fun w => by
        rw [h.pieceMove_comp x₀ hT hij.2 hij.1 hij.2, h.pieceMove_self x₀ hT hij.2]
      right_inv := fun w => by
        rw [h.pieceMove_comp x₀ hT hij.1 hij.2 hij.1, h.pieceMove_self x₀ hT hij.1] }
  else 1

/-- The change of frame is the move. -/
theorem pieceChange_apply {x : P} {i j : τ} (hi : (x : V) ∈ D i) (hj : (x : V) ∈ D j)
    (w : FundamentalGroup P x₀ × A) :
    h.pieceChange x₀ hT x i j • w = h.pieceMove x₀ T j i w := by
  rw [Equiv.Perm.smul_def, pieceChange, dif_pos ⟨hi, hj⟩]
  rfl

/-- The changes of frame form a frame cocycle. -/
theorem isFrameCocycle : IsFrameCocycle (fun t => Subtype.val ⁻¹' D t)
    (h.pieceChange x₀ hT) h.pieceAt where
  finite := h.finite
  isClosed t := (h.isClosed t).preimage continuous_subtype_val
  mem := h.mem_pieceAt
  trans x i j k hi hj hk := Equiv.ext fun w => by
    rw [Equiv.Perm.mul_apply, ← Equiv.Perm.smul_def, ← Equiv.Perm.smul_def,
      ← Equiv.Perm.smul_def, h.pieceChange_apply x₀ hT hj hk, h.pieceChange_apply x₀ hT hi hj,
      h.pieceChange_apply x₀ hT hi hk, h.pieceMove_comp x₀ hT hk hj hi]
  local_eq x i j hi hj := Eventually.of_forall fun y yi yj => Equiv.ext fun w => by
    rw [← Equiv.Perm.smul_def, ← Equiv.Perm.smul_def, h.pieceChange_apply x₀ hT yi yj,
      h.pieceChange_apply x₀ hT hi hj]

/-- **The lift is carried by the class of the path.** -/
theorem carried_fst {x y : P} {γ : Path x y} {a b : FundamentalGroup P x₀ × A}
    (hab : Carried (fun p q => h.pieceChange x₀ hT p (h.pieceAt p) (h.pieceAt q)) γ a b) :
    b.1 * h.place x₀ (h.pieceAt y) y =
      a.1 * h.place x₀ (h.pieceAt x) x * basedClass x₀ γ := by
  obtain ⟨ν, hν, rfl, rfl⟩ := hab
  let K : I → FundamentalGroup P x₀ := fun t =>
    (ν t).1 * h.place x₀ (h.pieceAt (γ t)) (γ t) * (basedClass x₀ (γ.subpath 0 t))⁻¹
  have hK : IsLocallyConstant K := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    obtain ⟨U, hU, hUs, hUseg⟩ := h.exists_nhds (γ t)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (γ.continuous.continuousAt.preimage_mem_nhds hU)
    filter_upwards [hν t, Metric.ball_mem_nhds t hε, (γ.continuous.tendsto t).eventually
      ((h.isFrameCocycle x₀ hT).eventually_frames (γ t))] with u hu hut hfr
    set j := h.pieceAt (γ u)
    have hju : (γ u : V) ∈ D j := h.mem_pieceAt _
    have hjt : (γ t : V) ∈ D j := (hfr j hju).1
    have hsub : basedClass x₀ (γ.subpath 0 u) =
        basedClass x₀ (γ.subpath 0 t) * basedClass x₀ (h.pieceSegment hjt hju) := by
      rw [← basedClass_trans, eq_comm]
      refine basedClass_homotopic x₀ (Path.Homotopic.trans ?_
        ⟨Path.Homotopy.subpathTransSubpath γ 0 t u⟩)
      refine Path.Homotopic.hcomp (Path.Homotopic.refl _) (hUs _ _
        (fun r => hUseg j _ _ hjt hju (hball (Metric.mem_ball_self hε)) (hball hut) r) fun r => ?_)
      obtain ⟨w, hw, hwr⟩ : γ.subpath t u r ∈ γ '' uIcc t u :=
        Path.range_subpath γ t u ▸ mem_range_self r
      rw [← hwr]
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hut ⊢
      rcases le_total t u with htu | htu
      · rw [uIcc_of_le htu] at hw
        rw [abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hw.1))]
        rw [abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 htu))] at hut
        linarith [Subtype.coe_le_coe.2 hw.2]
      · rw [uIcc_of_ge htu] at hw
        rw [abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 hw.2))]
        rw [abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 htu))] at hut
        linarith [Subtype.coe_le_coe.2 hw.1]
    have hmove : (ν t).1 = (ν u).1 * h.pieceShift x₀ j (h.pieceAt (γ t)) := by
      rw [hu, h.pieceChange_apply x₀ hT (h.mem_pieceAt _) hjt]
      rfl
    simp only [K]
    rw [hsub, hmove, h.pieceShift_eq x₀ hjt (h.mem_pieceAt _),
      show h.place x₀ (h.pieceAt (γ u)) (γ u) = _ from (h.place_mul_segment x₀ hjt hju).symm]
    group
  have h01 := hK.apply_eq_of_preconnectedSpace 1 0
  simp only [K, Path.subpath_zero_one, basedClass_cast, Path.subpath_self, basedClass_refl,
    inv_one, mul_one, Path.source, Path.target] at h01
  rw [mul_inv_eq_iff_eq_mul] at h01
  exact h01

/-- **Changes between the lifts of the pieces come from offsets.** -/
theorem exists_offsets : ∃ u : τ → FundamentalGroup P x₀ → A,
    ∀ t t' k, (D t ∩ D t').Nonempty →
      u t' (k * h.pieceShift x₀ t t') = u t k + T t t' k := by
  have hF := h.isFrameCocycle x₀ hT
  have hφ := hF.isLocalCocycle
  choose δ hδ using fun t (k : FundamentalGroup P x₀) =>
    exists_basedClass_eq x₀ x₀ (h.pieceCentre t) k
  let a₀ : FundamentalGroup P x₀ × A := ((h.place x₀ (h.pieceAt x₀) x₀)⁻¹, 0)
  choose z hz using fun t k => exists_carried hφ (δ t k) a₀
  let w : τ → FundamentalGroup P x₀ → FundamentalGroup P x₀ × A := fun t k =>
    h.pieceMove x₀ T (h.pieceAt (h.pieceCentre t)) t (z t k)
  have hz1 : ∀ t k, (z t k).1 * h.place x₀ (h.pieceAt (h.pieceCentre t)) (h.pieceCentre t) = k :=
    fun t k => by rw [h.carried_fst x₀ hT (hz t k), inv_mul_cancel, one_mul, hδ]
  have hw1 : ∀ t k, (w t k).1 = k := fun t k => by
    show (z t k).1 * h.pieceShift x₀ _ t = k
    rw [h.pieceShift_eq x₀ (h.mem_pieceAt _) (h.mem_pieceCentre t), h.place_pieceCentre x₀ t,
      inv_one, mul_one, hz1]
  refine ⟨fun t k => (w t k).2, fun t t' k htt => ?_⟩
  obtain ⟨p, hpt, hpt'⟩ := htt
  let q : P := ⟨p, h.subset t hpt⟩
  set k' := k * h.pieceShift x₀ t t' with hk'
  have hseg : ∀ (i : τ) (hi : (q : V) ∈ D i) (l : FundamentalGroup P x₀),
      Carried (fun p q => h.pieceChange x₀ hT p (h.pieceAt p) (h.pieceAt q))
        ((δ i l).trans (h.pieceSegment (h.mem_pieceCentre i) hi)) a₀
        (h.pieceMove x₀ T i (h.pieceAt q) (w i l)) := by
    intro i hi l
    refine (hz i l).trans hφ ?_
    have := hF.carried_of_forall_mem (γ := h.pieceSegment (h.mem_pieceCentre i) hi) (i := i)
      (fun r => h.pieceSegment_mem _ _ (h.convex i) (h.mem_pieceCentre i) hi r) (w i l)
    rwa [h.pieceChange_apply x₀ hT (h.mem_pieceAt _) (h.mem_pieceCentre i),
      h.pieceChange_apply x₀ hT (h.mem_pieceAt _) hi,
      show h.pieceMove x₀ T i (h.pieceAt (h.pieceCentre i)) (w i l) = z i l by
        rw [h.pieceMove_comp x₀ hT (h.mem_pieceAt _) (h.mem_pieceCentre i) (h.mem_pieceAt _),
          h.pieceMove_self x₀ hT (h.mem_pieceAt _)]] at this
  have hhom : ((δ t k).trans (h.pieceSegment (h.mem_pieceCentre t) (q := q) hpt)).Homotopic
      ((δ t' k').trans (h.pieceSegment (h.mem_pieceCentre t') (q := q) hpt')) := by
    refine homotopic_of_basedClass_eq x₀ ?_
    have e : ∀ (i : τ) (hi : (q : V) ∈ D i),
        basedClass x₀ (h.pieceSegment (h.mem_pieceCentre i) hi) = h.place x₀ i q :=
      fun i hi => by rw [place, dif_pos hi]
    rw [basedClass_trans, basedClass_trans, hδ, hδ, e t hpt, e t' hpt', hk',
      h.pieceShift_eq x₀ (p := q) hpt hpt']
    group
  have heq := Carried.eq_of_homotopic hφ hhom (hseg t hpt k) (hseg t' hpt' k')
  have key := congrArg (h.pieceMove x₀ T (h.pieceAt q) t') heq
  rw [h.pieceMove_comp x₀ hT (p := q) hpt (h.mem_pieceAt _) hpt',
    h.pieceMove_comp x₀ hT (p := q) hpt' (h.mem_pieceAt _) hpt',
    h.pieceMove_self x₀ hT (p := q) hpt'] at key
  show (w t' k').2 = _
  rw [← key]
  show (w t k).2 + T t t' (w t k).1 = _
  rw [hw1]

end IsConvexPieces

end LowDimensionalTopology.Tower
