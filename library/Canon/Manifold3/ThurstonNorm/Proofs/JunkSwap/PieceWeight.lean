/-
The weight of a piece of a cut sheet.
-/
import Canon.Lemmas.Topology.CompactComponents
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Pieces
import Canon.Manifold3.ThurstonNorm.Proofs.PieceReduced

/-!
# The weight of a piece

The weight of a piece is twice its Euler characteristic less those of its two ends.  On a reduced
sheet a piece each of whose parts has an end has weight at most zero.

## Main definitions

* `Manifold3.JunkSwap.HasPieceWeight`, `Manifold3.JunkSwap.IsTouched`

## Main results

* `Manifold3.JunkSwap.finite_connectedComponents_crossingSet`
* `Manifold3.JunkSwap.HasPieceWeight.add`
* `Manifold3.JunkSwap.IsSheetPiece.weight_nonpos`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

/-- A part open and closed in a set and the rest have the sum of their Euler characteristics. -/
theorem hasEulerChar_add_of_isClopen {M : Type} [TopologicalSpace M] {X Y : Set M} (hYX : Y ⊆ X)
    (hY : IsClopen (Subtype.val ⁻¹' Y : Set X)) {a b : ℤ} (ha : HasEulerChar Y a)
    (hb : HasEulerChar ↥(X \ Y) b) : HasEulerChar X (a + b) := by
  refine HasEulerChar.of_disjoint hY.isOpen hY.compl.isOpen (union_compl_self _)
    disjoint_compl_right (ha.of_homeomorph ((Homeomorph.setCongr (inter_eq_right.2 hYX).symm).trans
      (interSubtypeHomeomorph X Y).symm)) (hb.of_homeomorph ?_)
  exact (Homeomorph.setCongr (sdiff_eq X Y)).trans (interSubtypeHomeomorph X Yᶜ).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r : ℝ}

/-- The weight of a piece. -/
def HasPieceWeight (D : CrossingFlows f g r) (X : Set N) (m : ℤ) : Prop :=
  ∃ p a b, HasEulerChar X p ∧ HasEulerChar (endSet D X true) a ∧
    HasEulerChar (endSet D X false) b ∧ m = 2 * p - a - b

/-- Every non-empty part of the piece that is one has an end. -/
def IsTouched (D : CrossingFlows f g r) (X : Set N) : Prop :=
  ∀ Y, IsSheetPiece f g Y → Y ⊆ X → Y.Nonempty → ∃ s, (endSet D Y s).Nonempty

variable {D : CrossingFlows f g r}

/-- A piece has one weight only. -/
theorem HasPieceWeight.unique {X : Set N} {m m' : ℤ} (h : HasPieceWeight D X m)
    (h' : HasPieceWeight D X m') : m = m' := by
  obtain ⟨p, a, b, hp, ha, hb, rfl⟩ := h
  obtain ⟨p', a', b', hp', ha', hb', rfl⟩ := h'
  rw [hp.unique hp', ha.unique ha', hb.unique hb']

/-- A smaller piece has smaller ends. -/
theorem endSet_mono {X Y : Set N} (h : Y ⊆ X) (s : Bool) : endSet D Y s ⊆ endSet D X s :=
  fun _ hc => ⟨hc.1, h hc.2⟩

/-- The ends of a difference are the differences of the ends. -/
theorem endSet_diff (X Y : Set N) (s : Bool) :
    endSet D (X \ Y) s = endSet D X s \ endSet D Y s :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩,
    fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩⟩

/-- Weights of a part and the rest add up. -/
theorem HasPieceWeight.add {X Y : Set N} (hX : IsSheetPiece f g X) (hY : IsSheetPiece f g Y)
    (hYX : Y ⊆ X) {m n : ℤ} (hm : HasPieceWeight D Y m) (hn : HasPieceWeight D (X \ Y) n) :
    HasPieceWeight D X (m + n) := by
  obtain ⟨p, a, b, hp, ha, hb, rfl⟩ := hm
  obtain ⟨p', a', b', hp', ha', hb', rfl⟩ := hn
  rw [endSet_diff] at ha' hb'
  have hend : ∀ s, IsClopen (Subtype.val ⁻¹' endSet D Y s : Set (endSet D X s)) := fun s =>
    (hY.isCrossingPart_endSet D s).isClopen.preimage
      (continuous_inclusion (hX.isCrossingPart_endSet D s).subset)
  exact ⟨p + p', a + a', b + b', hasEulerChar_add_of_isClopen hYX
      (hY.isClopen.preimage (continuous_inclusion hX.subset)) hp hp',
    hasEulerChar_add_of_isClopen (endSet_mono hYX true) (hend true) ha ha',
    hasEulerChar_add_of_isClopen (endSet_mono hYX false) (hend false) hb hb', by ring⟩

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  (hfg : Circle.IsTransversePair f g)

include hfg in
/-- A piece has a weight. -/
theorem IsSheetPiece.exists_hasPieceWeight {X : Set N} (hX : IsSheetPiece f g X)
    (D : CrossingFlows f g r) (o : Manifold.Orientation (𝓡∂ 3) N) :
    ∃ m, HasPieceWeight D X m := by
  obtain ⟨p, hp⟩ := hX.exists_hasEulerChar D hfg o
  obtain ⟨a, ha⟩ := (hX.isCrossingPart_endSet D true).exists_hasEulerChar D hfg.contMDiff_left
    hfg.contMDiff_right
  obtain ⟨b, hb⟩ := (hX.isCrossingPart_endSet D false).exists_hasEulerChar D hfg.contMDiff_left
    hfg.contMDiff_right
  exact ⟨_, p, a, b, hp, ha, hb, rfl⟩

omit [T2Space N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- The crossing has finitely many components. -/
theorem finite_connectedComponents_crossingSet (D : CrossingFlows f g r) :
    Finite (ConnectedComponents (crossingSet f g)) := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  refine (isClosed_crossingSet f g).isCompact
    |>.finite_connectedComponents_of_forall_exists_isPreconnected fun p hp => ?_
  have hpbox : p ∈ crossingBox f g r := mem_crossingBox_of_level D hp.2 (by
    rw [Circle.phase_eq_zero_iff.2 hp.1, abs_zero]; exact D.pos)
  set V := connectedComponentIn (crossingBox f g r) p
  have hV : IsOpen V := (Circle.isOpen_crossingBox f g r).connectedComponentIn
  have hVsub : V ⊆ crossingBox f g r := connectedComponentIn_subset _ _
  have hfoot : ∀ x ∈ V, D.foot x ∈ V := fun x hx => by
    have hc := D.foot_mem (hVsub hx)
    have hstar : ∀ t ∈ Icc (0 : ℝ) 1, |t * phase f x| < r ∧ |t * phase g x| < r := fun t ht => by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hVsub hx).1,
        (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hVsub hx).2⟩
    have hseg := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image
      (fun t => D.place (D.foot x) (t * phase f x, t * phase g x))
      (D.continuous_place.comp (continuous_const.prodMk ((continuous_id.mul continuous_const).prodMk
        (continuous_id.mul continuous_const)))).continuousOn
    show D.foot x ∈ connectedComponentIn (crossingBox f g r) p
    rw [connectedComponentIn_eq hx]
    refine hseg.subset_connectedComponentIn
      (x := x) ⟨1, right_mem_Icc.2 zero_le_one, by simp [D.place_foot]⟩ ?_
      ⟨0, left_mem_Icc.2 zero_le_one, by
        simp [Circle.CrossingFlows.place, D.left.flow_zero, D.right.flow_zero]⟩
    rintro _ ⟨t, ht, rfl⟩
    exact D.place_mem hc (hstar t ht).1 (hstar t ht).2
  refine ⟨V, hV, mem_connectedComponentIn hpbox, ?_⟩
  rw [show crossingSet f g ∩ V = D.foot '' V from Subset.antisymm
    (fun c hc => ⟨c, hc.2, by
      simp [Circle.CrossingFlows.foot, Circle.phase_eq_zero_iff.2 hc.1.1,
        Circle.phase_eq_zero_iff.2 hc.1.2, D.left.flow_zero, D.right.flow_zero]⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨D.foot_mem (hVsub hx), hfoot x hx⟩)]
  exact isPreconnected_connectedComponentIn.image _ (D.continuousOn_foot.mono hVsub)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- Next to the crossing the projection off the crossing is read at the middle of the half axis. -/
theorem side_eq_place (D : CrossingFlows f g r) {x : N} (hg : g x = 1)
    (hlt : |phase f x| < r / 2) (hne : phase f x ≠ 0) :
    D.side x = D.place (D.foot x) (arcEnd r (decide (0 < phase f x)), 0) := by
  have h0 := D.place_foot (x := x)
  rw [Circle.phase_eq_zero_iff.2 hg] at h0
  simp only [Circle.CrossingFlows.side, Circle.phase_eq_zero_iff.2 hg, neg_zero,
    D.right.flow_zero]
  have key : ∀ t, D.left.flow t x = D.left.flow (t + phase f x) (D.foot x) := fun t => by
    conv_lhs => rw [← h0]
    simp only [Circle.CrossingFlows.place, D.right.flow_zero, ← D.left.flow_add]
  rw [key]
  simp only [Circle.CrossingFlows.place, D.right.flow_zero]
  congr 1
  rw [Circle.CrossingFlows.outward, max_eq_right hlt.le]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [decide_eq_false (not_lt.2 h.le), abs_of_neg h, arcEnd]
    simp [div_neg, div_self h.ne]
  · rw [decide_eq_true h, abs_of_pos h, arcEnd]
    simp [div_self h.ne']

/-- The components of the crossing next to a piece, with the side. -/
private def endComponents (D : CrossingFlows f g r) (X : Set N) :
    Set (ConnectedComponents (crossingSet f g) × Bool) :=
  {q | ∃ c : crossingSet f g, ConnectedComponents.mk c = q.1 ∧ (c : N) ∈ endSet D X q.2}

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- Leaving out a part with an end leaves out a component of the ends. -/
private theorem endComponents_ssubset {X Y : Set N} (hY : IsSheetPiece f g Y) (hYX : Y ⊆ X)
    {s : Bool} (hne : (endSet D (X \ Y) s).Nonempty) : endComponents D Y ⊂ endComponents D X := by
  refine ssubset_iff_subset_ne.2 ⟨fun q ⟨c, hc, hc'⟩ => ⟨c, hc, endSet_mono hYX _ hc'⟩, fun e => ?_⟩
  obtain ⟨c, hc⟩ := hne
  rw [endSet_diff] at hc
  obtain ⟨d, hd, hd'⟩ := e.symm.subset
    (show (ConnectedComponents.mk (⟨c, hc.1.1⟩ : crossingSet f g), s) ∈ endComponents D X from
      ⟨⟨c, hc.1.1⟩, rfl, hc.1⟩)
  exact hc.2 ((hY.isCrossingPart_endSet D s).isClopen.connectedComponent_subset hd'
    (ConnectedComponents.coe_eq_coe'.1 hd.symm))

/-- The closed trimmed piece. -/
private def cutPart (X : Set N) (f : C(N, Circle)) (ε : ℝ) : Set N :=
  X ∩ {x | ε ≤ |phase f x|}

/-- On a reduced sheet a touched piece has weight at most zero. -/
theorem IsSheetPiece.weight_nonpos {X : Set N} (hX : IsSheetPiece f g X)
    (hfg : Circle.IsTransversePair f g) (o : Manifold.Orientation (𝓡∂ 3) N)
    (hred : IsPieceReduced g f) (htouch : IsTouched D X) {m : ℤ} (hm : HasPieceWeight D X m) :
    m ≤ 0 := by
  obtain ⟨ε₀, hε₀, hred⟩ := hred
  have hr := D.pos
  set ε := min (ε₀ / 2) (r / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεr : ε ≤ r / 4 := min_le_right _ _
  have hεε : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hεπ : ε < 1 / 2 := by linarith [D.le]
  have hπ := Real.pi_pos
  have hcos : ∀ x, ((f x : ℂ).re ≤ cos (2 * π * ε) ↔ ε ≤ |phase f x|) ∧
      ((f x : ℂ).re = cos (2 * π * ε) ↔ |phase f x| = ε) := fun x => by
    have hre : (f x : ℂ).re = cos (2 * π * |phase f x|) := by
      conv_lhs => rw [← Circle.exp_phase f x, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        ← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have h1 : 2 * π * |phase f x| ∈ Icc 0 π :=
      ⟨by positivity, by nlinarith [Circle.abs_phase_le f x]⟩
    have h2 : 2 * π * ε ∈ Icc 0 π := ⟨by positivity, by nlinarith⟩
    rw [hre]
    constructor
    · rw [Real.strictAntiOn_cos.le_iff_ge h1 h2]
      exact ⟨fun h => le_of_mul_le_mul_left h (by positivity),
        fun h => mul_le_mul_of_nonneg_left h (by positivity)⟩
    · rw [Real.injOn_cos.eq_iff h1 h2]
      exact ⟨fun h => mul_left_cancel₀ (by positivity) h, fun h => h ▸ rfl⟩
  set A : Set N := {y | g y = 1 ∧ (f y : ℂ).re ≤ cos (2 * π * ε)}
  have hA : A = cutPart (cutSheet f g) f ε := Set.ext fun y => by
    simp only [A, mem_ofPred_eq, (hcos y).1, cutPart, cutSheet, mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1, fun e => by
      rw [Circle.phase_eq_zero_iff.2 e, abs_zero] at h; linarith [h.2]⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  have hclopen : ∀ {Y : Set N}, IsSheetPiece f g Y →
      IsClopen (Subtype.val ⁻¹' cutPart Y f ε : Set A) := fun {Y} hY => by
    have hsub : A ⊆ cutSheet f g := hA ▸ inter_subset_left
    rw [show (Subtype.val ⁻¹' cutPart Y f ε : Set A) =
        inclusion hsub ⁻¹' (Subtype.val ⁻¹' Y) from Set.ext fun y =>
      ⟨fun h => h.1, fun h => ⟨h, (hA.subset y.2).2⟩⟩]
    exact hY.isClopen.preimage (continuous_inclusion hsub)
  have hAclosed : IsClosed A :=
    (isClosed_eq g.continuous continuous_const).inter (isClosed_le
      (Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous)) continuous_const)
  -- at a touched piece of connected trimmed part
  have hconn : ∀ {Y : Set N}, IsSheetPiece f g Y → ∀ {n : ℤ}, HasPieceWeight D Y n →
      (∃ s, (endSet D Y s).Nonempty) → IsPreconnected (cutPart Y f ε) → n ≤ 0 := by
    intro Y hY n hn ⟨s, c, hc⟩ hpre
    obtain ⟨p, a, b, hp, ha, hb, rfl⟩ := hn
    have hsub : cutPart Y f ε ⊆ A := hA ▸ inter_subset_inter_left _ hY.subset
    obtain ⟨t, htε, ht0⟩ : ∃ t : ℝ, |t| = ε ∧ (0 < t ↔ s = true) :=
      ⟨if s then ε else -ε, by cases s <;> simp [hε.le],
        by cases s <;> simp [hε, hε.le]⟩
    obtain ⟨e1, e2⟩ := D.phase_place hc.1 (q := (t, 0)) (by rw [htε]; linarith)
      (by simpa using hr)
    have htr : |phase f (D.place c (t, 0))| < r := by rw [e1, htε]; linarith
    have hxY : D.place c (t, 0) ∈ Y := by
      have hne : phase f (D.place c (t, 0)) ≠ 0 := fun h0 => by
        rw [e1] at h0
        rw [show t = 0 from h0, abs_zero] at htε
        linarith
      rw [hY.mem_iff_foot D (Circle.phase_eq_zero_iff.1 e2) htr hne,
        D.foot_place hc.1 (by rw [htε]; linarith) (by simpa using hr), e1]
      rwa [show decide (0 < t) = s by cases s <;> simp_all]
    have hx : D.place c (t, 0) ∈ cutPart Y f ε := ⟨hxY, by
      show ε ≤ |phase f _|; rw [e1, htε]⟩
    have hP : connectedComponentIn A (D.place c (t, 0)) = cutPart Y f ε := by
      refine Subset.antisymm (fun y hy => ?_) (hpre.subset_connectedComponentIn hx hsub)
      rw [connectedComponentIn_eq_image (hsub hx)] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (hclopen hY).connectedComponent_subset (show (⟨_, hsub hx⟩ : A) ∈ _ from hx) hz
    have hred' := hred ε ⟨hε, hεε⟩ (D.place c (t, 0))
    simp only at hred'
    rw [show {y | g y = 1 ∧ (f y : ℂ).re ≤ cos (2 * π * ε)} = A from rfl, hP] at hred'
    have hzero : cutPart Y f ε ∩ {y | (f y : ℂ).re = cos (2 * π * ε)} =
        endBands D Y {ε} {-ε} := by
      rw [← hY.inter_eq_endBands D (singleton_subset_iff.2 ⟨hε, by linarith⟩)
        (singleton_subset_iff.2 ⟨by linarith, by linarith⟩)]
      ext y
      simp only [cutPart, mem_inter_iff, mem_ofPred_eq, (hcos y).2, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hy, -⟩, h⟩
        exact ⟨hy, by rw [h]; linarith, abs_eq hε.le |>.1 h⟩
      · rintro ⟨hy, -, h⟩
        have : |phase f y| = ε := abs_eq hε.le |>.2 h
        exact ⟨⟨hy, this.ge⟩, this⟩
    have hz := hasEulerChar_endBands D (convex_singleton ε) (singleton_nonempty _)
      (singleton_subset_iff.2 ⟨hε, by linarith⟩) (convex_singleton (-ε)) (singleton_nonempty _)
      (singleton_subset_iff.2 ⟨by linarith, by linarith⟩) ha hb
    have htrim := hY.hasEulerChar_trimmed D (ρ := r / 2) ⟨by linarith, by linarith⟩
      (convex_Ico ε r) (fun u hu => ⟨by linarith [hu.1], hu.2⟩)
      (fun u hu => ⟨hε.trans_le hu.1, hu.2⟩) (convex_Ioc (-r) (-ε))
      (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) ha hb hp
    rw [show {x | x ∈ Y ∧ (|phase f x| < r → phase f x ∈ Ico ε r ∪ Ioc (-r) (-ε))} =
      cutPart Y f ε from Set.ext fun y => by
        simp only [cutPart, mem_inter_iff, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc,
          and_congr_right_iff]
        refine fun _ => ⟨fun h => ?_, fun h hu => ?_⟩
        · rcases lt_or_ge |phase f y| r with hu | hu
          · rcases h hu with ⟨h1, -⟩ | ⟨-, h1⟩
            · exact h1.trans (le_abs_self _)
            · exact (le_neg.1 h1).trans (neg_le_abs _)
          · linarith
        · exact (le_abs.1 h).imp (fun h1 => ⟨h1, (abs_lt.1 hu).2⟩)
            fun h1 => ⟨(abs_lt.1 hu).1, by linarith⟩] at htrim
    have := hred' ⟨D.place c (t, 0), hx, (hcos _).2.2 (by rw [e1, htε])⟩ p (a + b) htrim
      (hzero ▸ hz)
    linarith
  -- split along a disconnection of the trimmed part
  have := finite_connectedComponents_crossingSet D
  suffices ∀ (k : ℕ) (Y : Set N), IsSheetPiece f g Y → IsTouched D Y →
      (endComponents D Y).ncard ≤ k → ∀ n, HasPieceWeight D Y n → n ≤ 0 from
    this _ X hX htouch le_rfl m hm
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Y hY htY hk n hn
    by_cases hpre : IsPreconnected (cutPart Y f ε)
    · rcases Y.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨p, a, b, hp, ha, hb, rfl⟩ := hn
        have : IsEmpty ↥(∅ : Set N) := inferInstance
        have he : ∀ s, IsEmpty ↥(endSet D (∅ : Set N) s) := fun s =>
          (isEmpty_subtype _).2 fun c hc => hc.2
        have := he true
        have := he false
        rw [hp.unique hasEulerChar_of_isEmpty, ha.unique hasEulerChar_of_isEmpty,
          hb.unique hasEulerChar_of_isEmpty]
        norm_num
      · exact hconn hY hn (htY Y hY Subset.rfl hne) hpre
    · have hcl : IsClosed (cutPart Y f ε) := by
        have h := hAclosed.isClosedEmbedding_subtypeVal.isClosedMap _ (hclopen hY).isClosed
        rwa [Subtype.image_preimage_coe,
          inter_eq_right.2 (hA ▸ inter_subset_inter_left _ hY.subset)] at h
      rw [isPreconnected_closed_iff] at hpre
      push Not at hpre
      obtain ⟨P, Q, hP, hQ, hcov, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hdisj⟩ := hpre
      set B := cutPart Y f ε
      have hd : ∀ y ∈ B, y ∈ P → y ∉ Q := fun y hy h1 h2 => by
        have h : y ∈ B ∩ (P ∩ Q) := ⟨hy, h1, h2⟩
        rwa [hdisj] at h
      have hclB : IsClopen (Subtype.val ⁻¹' P : Set B) := ⟨hP.preimage continuous_subtype_val, by
        rw [show (Subtype.val ⁻¹' P : Set B) = (Subtype.val ⁻¹' Q)ᶜ from Set.ext fun y =>
          ⟨fun h => hd y y.2 h, fun h => (hcov y.2).resolve_right h⟩]
        exact (hQ.preimage continuous_subtype_val).isOpen_compl⟩
      -- the part of the piece over `P`
      have hside : ∀ y ∈ Y, D.side y ∈ B := fun y hy => by
        have hne : phase f y ≠ 0 := fun h0 => (hY.subset hy).2 (Circle.phase_eq_zero_iff.1 h0)
        have hv : |phase g y| < r := by
          rw [Circle.phase_eq_zero_iff.2 (hY.subset hy).1, abs_zero]; exact hr
        obtain ⟨h1, h2, h3⟩ := D.phase_side hv hne
        refine ⟨?_, show ε ≤ _ by linarith⟩
        rcases lt_or_ge |phase f y| (r / 2) with hlt | hge
        · have hu : |phase f y| < r := by linarith
          rw [side_eq_place D (hY.subset hy).1 hlt hne]
          exact ((hY.mem_iff_foot D (hY.subset hy).1 hu hne).1 hy).2
        · rwa [D.side_of_level (hY.subset hy).1 hge]
      set Z := {y | y ∈ Y ∧ D.side y ∈ P}
      have hZ : IsSheetPiece f g Z := by
        refine ⟨fun y hy => hY.subset hy.1, ?_⟩
        let Φ : (Subtype.val ⁻¹' Y : Set (cutSheet f g)) → B := fun y => ⟨D.side y, hside _ y.2⟩
        have hΦ : Continuous Φ := by
          refine Continuous.subtype_mk ?_ _
          exact D.continuousOn_side.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun y =>
              ⟨by rw [Circle.phase_eq_zero_iff.2 y.1.2.1, abs_zero]; exact hr,
                fun h => y.1.2.2 (Circle.phase_eq_zero_iff.1 h)⟩
        have himg : (Subtype.val ⁻¹' Z : Set (cutSheet f g)) =
            Subtype.val '' (Φ ⁻¹' (Subtype.val ⁻¹' P)) := Set.ext fun y =>
          ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩⟩
        rw [himg]
        exact ⟨hY.isClopen.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
            (hclB.isClosed.preimage hΦ),
          hY.isClopen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hclB.isOpen.preimage hΦ)⟩
      -- a point of the trimmed part is on the side of its projection
      have hPside : ∀ y ∈ B, (y ∈ P ↔ D.side y ∈ P) := fun y hy => by
        rcases lt_or_ge |phase f y| (r / 2) with hlt | hge
        · have hu : |phase f y| < r := by linarith
          have hyne : phase f y ≠ 0 := fun h0 => by
            have := hy.2
            rw [mem_ofPred_eq, h0, abs_zero] at this
            linarith
          have hv : |phase g y| < r := by
            rw [Circle.phase_eq_zero_iff.2 (hY.subset hy.1).1, abs_zero]; exact hr
          have hg1 := (hY.subset hy.1).1
          set c := D.foot y
          have hc : c ∈ crossingSet f g := D.foot_mem (mem_crossingBox_of_level D hg1 hu)
          have hfoot := (hY.mem_iff_foot D hg1 hu hyne).1 hy.1
          have hend : ε ≤ |arcEnd r (decide (0 < phase f y))| ∧
              |arcEnd r (decide (0 < phase f y))| < r := by
            rw [abs_arcEnd D]
            constructor <;> linarith
          have hyε : ε ≤ |phase f y| := hy.2
          -- the phases on the segment from the point to its projection
          have hseg : ∀ t ∈ uIcc (phase f y) (arcEnd r (decide (0 < phase f y))),
              ε ≤ |t| ∧ |t| < r ∧ decide (0 < t) = decide (0 < phase f y) := fun t ht => by
            rcases lt_or_gt_of_ne hyne with h | h
            · rw [decide_eq_false (not_lt.2 h.le)] at ht ⊢
              rw [abs_of_neg h] at hyε hlt
              simp only [arcEnd, Bool.false_eq_true, if_false] at ht
              rw [uIcc_of_ge (by linarith)] at ht
              rw [abs_of_neg (by linarith [ht.2])]
              exact ⟨by linarith [ht.2], by linarith [ht.1],
                decide_eq_false (by linarith [ht.2])⟩
            · rw [decide_eq_true h] at ht ⊢
              rw [abs_of_pos h] at hyε hlt
              simp only [arcEnd, if_true] at ht
              rw [uIcc_of_le (by linarith)] at ht
              rw [abs_of_pos (by linarith [ht.1])]
              exact ⟨by linarith [ht.1], by linarith [ht.2], decide_eq_true (by linarith [ht.1])⟩
          refine mem_iff_mem_of_isPreconnected hclB (isPreconnected_uIcc.image
            (fun t => D.place c (t, 0)) (D.continuous_place.comp
              (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn)
            ?_ ⟨phase f y, left_mem_uIcc, ?_⟩
            ⟨arcEnd r (decide (0 < phase f y)), right_mem_uIcc,
              (side_eq_place D hg1 hlt hyne).symm⟩
          · rintro _ ⟨t, ht, rfl⟩
            obtain ⟨h1, h2, h3⟩ := hseg t ht
            obtain ⟨e1, e2⟩ := D.phase_place hc (q := (t, 0)) h2 (by simpa using hr)
            refine ⟨(hY.mem_iff_foot D (Circle.phase_eq_zero_iff.1 e2) (by rw [e1]; exact h2)
              (fun h0 => by rw [e1] at h0; rw [show t = 0 from h0, abs_zero] at h1; linarith)).2 ?_,
              by show ε ≤ |phase f _|; rw [e1]; exact h1⟩
            rw [D.foot_place hc h2 (by simpa using hr), e1, show decide (0 < t) = _ from h3]
            exact hfoot
          · conv_rhs => rw [← D.place_foot (x := y), Circle.phase_eq_zero_iff.2 hg1]
        · rw [D.side_of_level (hY.subset hy.1).1 hge]
      have hneZ : Z.Nonempty := ⟨p₀, hp₀.1.1, (hPside p₀ hp₀.1).1 hp₀.2⟩
      have hneW : (Y \ Z).Nonempty := ⟨q₀, hq₀.1.1, fun h =>
        hd q₀ hq₀.1 ((hPside q₀ hq₀.1).2 h.2) hq₀.2⟩
      have hW : IsSheetPiece f g (Y \ Z) := hY.diff hZ
      have hZY : Z ⊆ Y := fun y hy => hy.1
      have htsub : ∀ {V}, V ⊆ Y → IsTouched D V := fun hV U hU hUV hUne =>
        htY U hU (hUV.trans hV) hUne
      obtain ⟨mZ, hmZ⟩ := hZ.exists_hasPieceWeight hfg D o
      obtain ⟨mW, hmW⟩ := hW.exists_hasPieceWeight hfg D o
      rw [hn.unique (hmZ.add hY hZ hZY hmW)]
      have hfinset : (endComponents D Y).Finite := toFinite _
      obtain ⟨s, hs⟩ := htY _ hW sdiff_subset hneW
      obtain ⟨s', hs'⟩ := htY _ hZ hZY hneZ
      have hlt1 := ncard_lt_ncard (endComponents_ssubset hZ hZY hs) hfinset
      have hlt2 := ncard_lt_ncard (endComponents_ssubset hW sdiff_subset
        (s := s') (by rwa [sdiff_sdiff_right_self, inter_eq_right.2 hZY])) hfinset
      have h1 := ih _ (hlt1.trans_le hk) Z hZ (htsub hZY) le_rfl mZ hmZ
      have h2 := ih _ (hlt2.trans_le hk) _ hW (htsub sdiff_subset) le_rfl mW hmW
      linarith

end Manifold3.JunkSwap

end
