import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionPicture
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SmoothingPush

/-!
# A crossing seen in a clear square

In coordinates with the eye above a straight box is a cube scaled and moved. When a tangle is the
model of a crossing there and has no other point seen over the square, the only double point in the
square is the centre, and pushing the four arms onto the model of a smoothing carries the points
other than the double points onto those of the smoothed tangle other than two middles.

## Main definitions

* `Canon.boxCoord`, `Canon.IsSeenInSquare`, `Canon.squareSmoothing`, `Canon.IsModelSquare`
-/

noncomputable section

open Set Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates in the cube of scale `ε` about `c`. -/
def boxCoord (c : E) (ε : ℝ) (q : E) : E := ε⁻¹ • (q - c)

variable {c : E} {ε : ℝ}

@[fun_prop]
lemma continuous_boxCoord : Continuous (boxCoord c ε) := by
  unfold boxCoord
  fun_prop

@[simp] lemma boxCoord_apply (q : E) (i : Fin 3) : boxCoord c ε q i = ε⁻¹ * (q i - c i) := by
  simp [boxCoord]

lemma boxCoord_add_smul (hε : ε ≠ 0) (u : E) : boxCoord c ε (c + ε • u) = u := by
  simp [boxCoord, smul_smul, hε]

lemma add_smul_boxCoord (hε : ε ≠ 0) (q : E) : c + ε • boxCoord c ε q = q := by
  simp [boxCoord, smul_smul, hε]

/-- The point is seen from above over the open square. -/
def IsSeenInSquare (c : E) (ε : ℝ) (q : E) : Prop :=
  |boxCoord c ε q 0| < 1 ∧ |boxCoord c ε q 1| < 1

lemma isSeenInSquare_congr {q q' : E} (h0 : q' 0 = q 0) (h1 : q' 1 = q 1) :
    IsSeenInSquare c ε q' ↔ IsSeenInSquare c ε q := by
  simp [IsSeenInSquare, h0, h1]

lemma isSeenInSquare_add_smul (hε : ε ≠ 0) {u : E} (hu : u ∈ Skein.modelBox) :
    IsSeenInSquare c ε (c + ε • u) := by
  rw [IsSeenInSquare, boxCoord_add_smul hε]
  exact ⟨hu 0, hu 1⟩

lemma isOpen_isSeenInSquare : IsOpen {q | IsSeenInSquare c ε q} := by
  show IsOpen ({q : E | |boxCoord c ε q 0| < 1} ∩ {q | |boxCoord c ε q 1| < 1})
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

open Classical in
/-- The arms pushed onto the smoothing `β` in the square, the other points left alone. -/
def squareSmoothing (β : Bool) (c : E) (ε : ℝ) (q : E) : E :=
  if IsSeenInSquare c ε q then c + ε • Skein.smoothingPush β (boxCoord c ε q) else q

/-- Seen over the square the set `F` is the model `S`. -/
structure IsModelSquare (S : Set E) (c : E) (ε : ℝ) (F : Set E) : Prop where
  scale_pos : 0 < ε
  mem_iff : ∀ q, IsSeenInSquare c ε q → (q ∈ F ↔ boxCoord c ε q ∈ S ∩ Skein.modelBox)

namespace IsModelSquare

variable {F G : Set E} {β : Bool} (hF : IsModelSquare Skein.crossingModel c ε F)

include hF

lemma scale_ne : ε ≠ 0 := hF.scale_pos.ne'

lemma add_smul_mem {u : E} (hu : u ∈ Skein.crossingModel ∩ Skein.modelBox) : c + ε • u ∈ F :=
  (hF.mem_iff _ (isSeenInSquare_add_smul hF.scale_ne hu.2)).2
    (by rwa [boxCoord_add_smul hF.scale_ne])

/-- The only double point in the square is over the centre. -/
lemma mem_branchPoints_iff {q : E} (hq : IsSeenInSquare c ε q) :
    q ∈ branchPoints F ↔ q ∈ F ∧ boxCoord c ε q 0 = 0 ∧ boxCoord c ε q 1 = 0 := by
  have hε := hF.scale_ne
  constructor
  · rintro ⟨hqF, q', hq', hne, e0, e1⟩
    refine ⟨hqF, ?_⟩
    have hu := ((hF.mem_iff q hq).1 hqF).1
    have hv := ((hF.mem_iff q' ((isSeenInSquare_congr e0 e1).2 hq)).1 hq').1
    have f0 : boxCoord c ε q' 0 = boxCoord c ε q 0 := by simp [e0]
    have f1 : boxCoord c ε q' 1 = boxCoord c ε q 1 := by simp [e1]
    by_contra hcon
    refine hne ?_
    have huv : boxCoord c ε q' = boxCoord c ε q := by
      have hn : boxCoord c ε q 0 ≠ 0 ∨ boxCoord c ε q 1 ≠ 0 := not_and_or.1 hcon
      rcases Skein.crossing_cases hu hn with ⟨a, a', an⟩ | ⟨a, a', an⟩ <;>
        rcases Skein.crossing_cases hv (f0 ▸ f1 ▸ hn) with ⟨b, b', bn⟩ | ⟨b, b', bn⟩
      · ext i; fin_cases i
        exacts [f0, f1, b'.trans (f0 ▸ a'.symm)]
      · exact absurd (f0.symm.trans b) an
      · exact absurd (f0.trans a) bn
      · ext i; fin_cases i
        exacts [f0, f1, b'.trans a'.symm]
    have := congrArg (fun v => c + ε • v) huv
    simpa only [add_smul_boxCoord hε] using this
  · rintro ⟨hqF, h0, h1⟩
    refine ⟨hqF, ?_⟩
    set u := boxCoord c ε q with hu
    have hmem := ((hF.mem_iff q hq).1 hqF).1
    have hb0 := Skein.bend_pos (show (0 : ℝ) ^ 2 < 1 / 4 by norm_num)
    obtain ⟨z, hz, hzne⟩ : ∃ z, Skein.modelPoint 0 0 z ∈ Skein.crossingModel ∩ Skein.modelBox ∧
        z ≠ u 2 := by
      have hmem0 : Skein.modelPoint 0 0 0 ∈ Skein.crossingModel ∩ Skein.modelBox :=
        ⟨.inr ⟨rfl, rfl⟩, Skein.modelPoint_mem_modelBox.2 (by simp)⟩
      have hmem1 : Skein.modelPoint 0 0 (Skein.bend (0 ^ 2)) ∈
          Skein.crossingModel ∩ Skein.modelBox := by
        refine ⟨.inl ⟨rfl, rfl⟩, Skein.modelPoint_mem_modelBox.2 ⟨by simp, by simp, ?_⟩⟩
        rw [abs_of_pos hb0]
        exact (Skein.bend_le _).trans_lt (by norm_num)
      by_cases h : u 2 = 0
      exacts [⟨_, hmem1, h.symm ▸ hb0.ne'⟩, ⟨0, hmem0, Ne.symm h⟩]
    refine ⟨_, hF.add_smul_mem hz, fun e => hzne ?_, ?_, ?_⟩
    · have := congrArg (fun w => boxCoord c ε w 2) e
      simpa only [boxCoord_add_smul hε, ← hu, Skein.modelPoint_two] using this
    · simp only [hu, boxCoord_apply, mul_eq_zero, inv_eq_zero, hε, false_or, sub_eq_zero] at h0
      simp [h0]
    · simp only [hu, boxCoord_apply, mul_eq_zero, inv_eq_zero, hε, false_or, sub_eq_zero] at h1
      simp [h1]

/-- A point in the square without second branch is on an arm. -/
lemma mem_arm {q : E} (hq : IsSeenInSquare c ε q) (hqF : q ∈ F) (hd : q ∉ branchPoints F) :
    boxCoord c ε q ∈ Skein.crossingModel ∩ Skein.modelBox ∧
      (boxCoord c ε q 0 ≠ 0 ∨ boxCoord c ε q 1 ≠ 0) :=
  ⟨(hF.mem_iff q hq).1 hqF, not_and_or.1 fun h => hd ((hF.mem_branchPoints_iff hq).2 ⟨hqF, h⟩)⟩

/-- The smoothing keeps the square and its outside. -/
lemma isSeenInSquare_squareSmoothing {q : E} (hqF : q ∈ F) (hd : q ∉ branchPoints F) :
    IsSeenInSquare c ε (squareSmoothing β c ε q) ↔ IsSeenInSquare c ε q := by
  unfold squareSmoothing
  split_ifs with h
  · have := hF.mem_arm h hqF hd
    exact iff_of_true (isSeenInSquare_add_smul hF.scale_ne
      (Skein.smoothingPush_mem this.1 this.2).2) h
  · rfl

lemma squareSmoothing_injOn {q q' : E} (hq : q ∈ F) (hd : q ∉ branchPoints F) (hq' : q' ∈ F)
    (hd' : q' ∉ branchPoints F) (h : squareSmoothing β c ε q = squareSmoothing β c ε q') :
    q = q' := by
  have hs : IsSeenInSquare c ε q ↔ IsSeenInSquare c ε q' := by
    rw [← hF.isSeenInSquare_squareSmoothing (β := β) hq hd, h,
      hF.isSeenInSquare_squareSmoothing hq' hd']
  unfold squareSmoothing at h
  by_cases h1 : IsSeenInSquare c ε q
  · rw [if_pos h1, if_pos (hs.1 h1)] at h
    have a := hF.mem_arm h1 hq hd
    have b := hF.mem_arm (hs.1 h1) hq' hd'
    have h2 := congrArg (boxCoord c ε) h
    rw [boxCoord_add_smul hF.scale_ne, boxCoord_add_smul hF.scale_ne] at h2
    have := congrArg (fun v => c + ε • v) (Skein.smoothingPush_injOn a.1.1 a.2 b.1.1 b.2 h2)
    simpa only [add_smul_boxCoord hF.scale_ne] using this
  · rwa [if_neg h1, if_neg (h1 ∘ hs.2)] at h

lemma squareSmoothing_ne_middle {q : E} (hq : q ∈ F) (hd : q ∉ branchPoints F) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    squareSmoothing β c ε q ≠ c + ε • Skein.smoothingMiddle β σ := fun e => by
  have h : IsSeenInSquare c ε q := (hF.isSeenInSquare_squareSmoothing (β := β) hq hd).1
    (e ▸ isSeenInSquare_add_smul hF.scale_ne (Skein.smoothingMiddle_mem_modelBox β hσ))
  rw [squareSmoothing, if_pos h] at e
  have h2 := congrArg (boxCoord c ε) e
  rw [boxCoord_add_smul hF.scale_ne, boxCoord_add_smul hF.scale_ne] at h2
  have a := hF.mem_arm h hq hd
  exact Skein.smoothingPush_ne_middle a.1.1 a.2 hσ h2

/-- Away from the middle of the square the smoothing moves nothing. -/
lemma squareSmoothing_eq_self {q : E} (hq : q ∈ F)
    (h : 1 / 2 ≤ |boxCoord c ε q 0| ∨ 1 / 2 ≤ |boxCoord c ε q 1|) :
    squareSmoothing β c ε q = q := by
  unfold squareSmoothing
  split_ifs with hs
  · rw [Skein.smoothingPush_eq_self ((hF.mem_iff q hs).1 hq).1 h, add_smul_boxCoord hF.scale_ne]
  · rfl

/-- Near a point outside the square the smoothing moves nothing. -/
lemma eventually_squareSmoothing_eq_self {q : E} (hs : ¬ IsSeenInSquare c ε q) :
    ∀ᶠ v in 𝓝 q, v ∈ F → squareSmoothing β c ε v = v := by
  obtain ⟨i, hi, hor⟩ : ∃ i : Fin 3, 1 / 2 < |boxCoord c ε q i| ∧ (i = 0 ∨ i = 1) := by
    rcases not_and_or.1 hs with h | h
    exacts [⟨0, by linarith [not_lt.1 h], .inl rfl⟩, ⟨1, by linarith [not_lt.1 h], .inr rfl⟩]
  filter_upwards [(isOpen_lt (f := fun _ : E => (1 / 2 : ℝ))
    (g := fun v => |boxCoord c ε v i|) continuous_const (by fun_prop)).mem_nhds hi] with v hv hvF
  rcases hor with rfl | rfl
  exacts [hF.squareSmoothing_eq_self hvF (.inl (le_of_lt hv)),
    hF.squareSmoothing_eq_self hvF (.inr (le_of_lt hv))]

lemma continuousWithinAt_squareSmoothing {q : E} (hq : q ∈ F) (hd : q ∉ branchPoints F) :
    ContinuousWithinAt (squareSmoothing β c ε) F q := by
  by_cases hs : IsSeenInSquare c ε q
  · have a := hF.mem_arm hs hq hd
    have hc : ContinuousAt (fun v => c + ε • Skein.smoothingPush β (boxCoord c ε v)) q :=
      continuousAt_const.add ((((Skein.continuousAt_smoothingPush
        (Skein.smoothingFlip_sub_ne a.1.1 a.2).1).comp
          continuous_boxCoord.continuousAt).const_smul ε))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [isOpen_isSeenInSquare.mem_nhds hs] with v hv
    rw [squareSmoothing, if_pos hv]
  · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (by
      rw [squareSmoothing, if_neg hs]; rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hF.eventually_squareSmoothing_eq_self hs),
      self_mem_nhdsWithin] with v h hv
    exact h hv

variable (hG : IsModelSquare (Skein.smoothingModelOf β) c ε G)
  (hout : ∀ q, ¬ IsSeenInSquare c ε q → (q ∈ F ↔ q ∈ G))

include hG hout

omit hF in
/-- The smoothed set has the double points outside the square. -/
lemma branchPoints_eq : branchPoints G = {q ∈ branchPoints F | ¬ IsSeenInSquare c ε q} := by
  ext q
  constructor
  · rintro ⟨hq, q', hq', hne, e0, e1⟩
    have hs : ¬ IsSeenInSquare c ε q := fun hs => hne <| by
      have a := (hG.mem_iff q hs).1 hq
      have b := (hG.mem_iff q' ((isSeenInSquare_congr e0 e1).2 hs)).1 hq'
      obtain ⟨σ, w, -, -, ha⟩ := Skein.exists_smoothingStrand_eq a
      obtain ⟨σ', w', -, -, hb⟩ := Skein.exists_smoothingStrand_eq b
      have h2 : boxCoord c ε q' = boxCoord c ε q := by
        ext i
        fin_cases i
        · simp [e0]
        · simp [e1]
        · show boxCoord c ε q' 2 = boxCoord c ε q 2
          rw [← ha, ← hb]
          simp [Skein.smoothingStrand]
      have := congrArg (fun v => c + ε • v) h2
      simpa only [add_smul_boxCoord hG.scale_pos.ne'] using this
    exact ⟨⟨(hout q hs).2 hq, q', (hout q' (hs ∘ (isSeenInSquare_congr e0 e1).1)).2 hq', hne, e0,
      e1⟩, hs⟩
  · rintro ⟨⟨hq, q', hq', hne, e0, e1⟩, hs⟩
    exact ⟨(hout q hs).1 hq, q', (hout q' (hs ∘ (isSeenInSquare_congr e0 e1).1)).1 hq', hne, e0,
      e1⟩

lemma squareSmoothing_mem {q : E} (hq : q ∈ F) (hd : q ∉ branchPoints F) :
    squareSmoothing β c ε q ∈ G ∧ squareSmoothing β c ε q ∉ branchPoints G := by
  unfold squareSmoothing
  split_ifs with hs
  · have a := hF.mem_arm hs hq hd
    have b := Skein.smoothingPush_mem (β := β) a.1 a.2
    have hs' := isSeenInSquare_add_smul (c := c) hF.scale_ne b.2
    exact ⟨(hG.mem_iff _ hs').2 (by rwa [boxCoord_add_smul hF.scale_ne]),
      fun h => ((hG.branchPoints_eq hout).subset h).2 hs'⟩
  · exact ⟨(hout q hs).1 hq, fun h => hd ((hG.branchPoints_eq hout).subset h).1⟩

/-- Each point of the smoothed set is a middle, a double point or a pushed point. -/
lemma exists_of_mem {q : E} (hq : q ∈ G) :
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ q = c + ε • Skein.smoothingMiddle β σ) ∨ q ∈ branchPoints G ∨
      ∃ v ∈ F, v ∉ branchPoints F ∧ squareSmoothing β c ε v = q := by
  have hε := hF.scale_ne
  by_cases hs : IsSeenInSquare c ε q
  · obtain ⟨σ, w, hσ, hw, e⟩ := Skein.exists_smoothingStrand_eq ((hG.mem_iff q hs).1 hq)
    rcases eq_or_ne w 0 with rfl | hw0
    · exact .inl ⟨σ, hσ, by rw [Skein.smoothingMiddle, e, add_smul_boxCoord hε]⟩
    · obtain ⟨u, hu, hne, he⟩ := Skein.exists_smoothingPush_eq (β := β) hσ hw hw0
      have hsu := isSeenInSquare_add_smul (c := c) hε hu.2
      refine .inr (.inr ⟨c + ε • u, hF.add_smul_mem hu, fun h => ?_, ?_⟩)
      · have h' := ((hF.mem_branchPoints_iff hsu).1 h).2
        rw [boxCoord_add_smul hε] at h'
        exact hne.elim (absurd h'.1) (absurd h'.2)
      · rw [squareSmoothing, if_pos hsu, boxCoord_add_smul hε, he, e, add_smul_boxCoord hε]
  · by_cases hd : q ∈ branchPoints F
    · exact .inr (.inl ((hG.branchPoints_eq hout).superset ⟨hd, hs⟩))
    · exact .inr (.inr ⟨q, (hout q hs).2 hq, hd, if_neg hs⟩)

end IsModelSquare

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- The points of a tangle form a compact set. -/
lemma isCompact_frontImage : IsCompact T.frontImage := by
  suffices h : T.image = ⋃ d, T.curve d '' Icc (0 : ℝ) 1 by
    rw [frontImage, h]
    exact (isCompact_iUnion fun d => isCompact_Icc.image
      (T.contDiff_curve d).continuous).image frontToVertical.continuous
  refine subset_antisymm (iUnion_mono fun d => image_mono ?_) (iUnion_subset fun d => ?_)
  · rcases d with i | i
    exacts [subset_rfl, Ico_subset_Icc_self]
  · rintro _ ⟨t, ht, rfl⟩
    have hp : t ∈ T.paramSet d := by
      rcases d with i | i
      exacts [ht, mem_univ _]
    obtain ⟨_, hs, e⟩ := T.frontPoint_mem (p := (d, t)) hp
    exact frontToVertical_injective e ▸ hs

variable {T} {K S : Set E} {p : E}

/-- In coordinates with the eye above a straight box is a cube scaled and moved. -/
lemma frontToVertical_slabBoxPoint (p : E) (ε : ℝ) (u : E) :
    frontToVertical (slabBoxPoint p ε u) = frontToVertical p + ε • u := by
  ext i
  fin_cases i <;> simp
  ring

/-- A tangle that is a model in a straight box, with no other point seen over its square, shows the
model in the square and its other points outside. -/
lemma isModelSquare_of_image (hε : 0 < ε)
    (hT : T.image = K ∪ slabBoxPoint p ε '' (S ∩ Skein.modelBox))
    (hK : ∀ x ∈ K, ε ≤ |x 0 - p 0| ∨ ε ≤ |x 2 - p 2|) :
    IsModelSquare S (frontToVertical p) ε T.frontImage ∧
      ∀ q, ¬ IsSeenInSquare (frontToVertical p) ε q →
        (q ∈ T.frontImage ↔ q ∈ frontToVertical '' K) := by
  have himg : T.frontImage = frontToVertical '' K ∪
      (fun u => frontToVertical p + ε • u) '' (S ∩ Skein.modelBox) := by
    rw [frontImage, hT, image_union, image_image]
    simp only [frontToVertical_slabBoxPoint]
  have hclear : ∀ q ∈ frontToVertical '' K, ¬ IsSeenInSquare (frontToVertical p) ε q := by
    rintro _ ⟨x, hx, rfl⟩ ⟨h0, h1⟩
    simp only [boxCoord_apply, abs_mul, abs_inv, abs_of_pos hε] at h0 h1
    rw [inv_mul_lt_iff₀ hε, mul_one] at h0 h1
    simp at h0 h1
    rcases hK x hx with h | h <;> linarith
  refine ⟨⟨hε, fun q hq => ?_⟩, fun q hq => ?_⟩ <;> rw [himg, mem_union]
  · refine ⟨fun h => ?_, fun h => .inr ⟨_, h, add_smul_boxCoord hε.ne' q⟩⟩
    obtain ⟨u, hu, rfl⟩ := h.resolve_left fun h' => hclear q h' hq
    rwa [boxCoord_add_smul hε.ne']
  · refine or_iff_left ?_
    rintro ⟨u, hu, rfl⟩
    exact hq (isSeenInSquare_add_smul hε.ne' hu.2)

end Tangle

end Canon
