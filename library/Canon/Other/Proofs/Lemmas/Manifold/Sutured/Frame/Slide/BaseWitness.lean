import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BaseCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareTube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TopArcs
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# Two sided sets in the square of the base

The part of a square under its top arc, pushed in its tube to a nearby slice and squeezed off the
core, gives the square of the base of a slide chart. The sheet comes to the edge in it if it does
under the arc, and a two sided set of the square that starts on the ray below the top level gives
one in it.

## Main results

* `Canon.Sutured.Frame.IsSquareTube.exists_squareCollar`
* `Canon.Sutured.Frame.IsSquareTube.exists_arc_to_edge`
* `Canon.Sutured.Frame.IsSquareTube.sheet_meets_edge`
* `Canon.Sutured.Frame.IsSquareTube.exists_isTwoSided_slice`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The part under the profile in the slice `s = s₁`, from `Y = κ₁` on. -/
def underSlice (a : ℝ → ℝ) (κ₁ r s₁ : ℝ) : Set (ℂ × ℝ) :=
  {p | p.2 = s₁ ∧ p.1.re ∈ Icc κ₁ r ∧ p.1.im ∈ Icc 0 (a p.1.re)}

/-- The way of a point of the square to the slice `s = s₁` right of `Y = κ₁`. -/
private def push (κ₁ s₁ u : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (((q.1.re + u * (max q.1.re κ₁ - q.1.re) : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I, u * s₁)

/-- A map without zeros on the unit interval has one sign. -/
private theorem mul_pos_of_ne_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0) : 0 < g 0 * g 1 := by
  by_contra! hle
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  have h : (0 : ℝ) ∈ g '' Icc 0 1 := by
    rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact isPreconnected_Icc.intermediate_value h01.2 h01.1 hg ⟨h2, h1⟩
    · exact isPreconnected_Icc.intermediate_value h01.1 h01.2 hg ⟨h1, h2⟩
  obtain ⟨u, hu, hu0⟩ := h
  exact h0 u hu hu0

/-- A two sided set stays so with a connected set that meets it and misses the sheet. -/
private theorem isTwoSided_union {φ : N → ℂ} {T V S : Set N} (hV : P.IsTwoSided φ T V)
    (hSc : IsCompact S) (hSp : IsPreconnected S) (hne : (V ∩ S).Nonempty)
    (hS : ∀ z ∈ S, φ z ≠ 1) : P.IsTwoSided φ T (V ∪ S) := by
  obtain ⟨p, hpV, hpS⟩ := hne
  refine ⟨hV.isCompact.union hSc,
    IsPreconnected.union p hpV hpS hV.isPreconnected hSp, fun z hz h1 => ?_,
    fun w hw hw1 τ hτ => ?_⟩
  · obtain ⟨hh, hs⟩ := hV.sides z (hz.resolve_right fun h => hS z h h1) h1
    exact ⟨hh, hs.imp id fun hs s hs' => (hs s hs').mono fun u hu => ⟨.inl hu.1, hu.2⟩⟩
  · obtain ⟨w', hw'V, hw'1, hcc⟩ : ∃ w' ∈ V, φ w' ≠ 1 ∧
        connectedComponentIn ((V ∪ S) \ φ ⁻¹' {1}) w =
          connectedComponentIn ((V ∪ S) \ φ ⁻¹' {1}) w' := by
      rcases hw with h | h
      · exact ⟨w, h, hw1, rfl⟩
      · exact ⟨p, hpV, hS p hpS, connectedComponentIn_eq (hSp.subset_connectedComponentIn h
          (show S ⊆ (V ∪ S) \ φ ⁻¹' {1} from fun u hu => ⟨.inr hu, hS u hu⟩) hpS)⟩
    have hsub : connectedComponentIn (V \ φ ⁻¹' {1}) w' ⊆
        connectedComponentIn ((V ∪ S) \ φ ⁻¹' {1}) w :=
      hcc ▸ connectedComponentIn_mono _ (sdiff_subset_sdiff_left subset_union_left)
    rcases hV.seen w' hw'V hw'1 τ hτ with ⟨u, hu, h⟩ | ⟨z, hz, h1, hf⟩
    · exact .inl ⟨u, hsub hu, h⟩
    · exact .inr ⟨z, .inl hz, h1, hf.mono fun u hu => ⟨hsub hu.1, hu.2⟩⟩

namespace Frame.IsSquareTube

variable {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
  {e f : OpenPartialHomeomorph (ℂ × ℝ) N} {v : ℂ} {T c : ℝ} {W D A₀ : Set N} {a : ℝ → ℝ}
  {c₁ η r δ τ κ₁ s₁ : ℝ} {C : Finset ℝ} {q : ℂ × ℝ}
  (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f)
include hsq

/-- The profile is at most the top level. -/
private theorem profile_le (Y : ℝ) : a Y ≤ T / c := by
  rw [← hsq.profile_left _ (min_le_right Y η)]
  exact hsq.antitone_profile (min_le_left _ _)

/-- Under the profile `Y` is at most `r`. -/
private theorem re_le (hq : q ∈ underProfile a) : q.1.re ≤ r :=
  not_lt.1 fun h => (hsq.profile_edge.2.2 _ h).not_ge (hq.2.1.trans hq.2.2.1)

/-- The part under the profile is in the box. -/
private theorem mem_box (hq : q ∈ underProfile a) : q ∈ squareBox a r δ := by
  have hδ := hsq.small.1
  exact ⟨⟨hq.1, by linarith [hsq.re_le hq]⟩,
    ⟨by linarith [hq.2.1], by linarith [hq.2.2.1, le_max_left (a q.1.re) 0]⟩,
    by rw [hq.2.2.2, abs_zero]; exact hδ.le⟩

/-- The part under the profile is compact. -/
private theorem isCompact_underProfile : IsCompact (underProfile a) := by
  have ha := hsq.contDiff_profile.continuous
  have hcl : IsClosed (underProfile a) := by
    simp only [underProfile, ofPred_and]
    exact ((isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (ha.comp (by fun_prop))).inter
          (isClosed_eq continuous_snd continuous_const))))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := r)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T / c))).image
      (f := fun x : ℝ × ℝ => (((x.1 : ℂ) + (x.2 : ℂ) * Complex.I, 0) : ℂ × ℝ))
      (by fun_prop) |>.of_isClosed_subset hcl fun p hp => ?_
  exact ⟨(p.1.re, p.1.im), ⟨⟨hp.1, hsq.re_le hp⟩, hp.2.1, hp.2.2.1.trans (hsq.profile_le _)⟩,
    Prod.ext (Complex.re_add_im p.1) hp.2.2.2.symm⟩

/-- The way of a point under the profile stays under it in its slice, and moves only left of
`η`. -/
private theorem push_mem (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ) (hq : q ∈ underProfile a)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    push κ₁ s₁ u q ∈ squareBox a r δ ∧
      ((push κ₁ s₁ u q).1, (0 : ℝ)) ∈ underProfile a ∧ (push κ₁ s₁ u q).1.im = q.1.im ∧
      ((push κ₁ s₁ u q).1 = q.1 ∨ ((push κ₁ s₁ u q).1.re ≤ η ∧ q.1.re ≤ η)) := by
  obtain ⟨hδ, hδη, hηr, -⟩ := hsq.small
  set Y := q.1.re + u * (max q.1.re κ₁ - q.1.re)
  have hre : (push κ₁ s₁ u q).1.re = Y := by simp [push, Y]
  have him : (push κ₁ s₁ u q).1.im = q.1.im := by simp [push]
  have hcase : Y = q.1.re ∨ (Y ≤ η ∧ q.1.re ≤ η) := by
    rcases le_total κ₁ q.1.re with h | h
    · exact .inl (by simp [Y, max_eq_left h])
    · refine .inr ⟨?_, h.trans hκ.2⟩
      simp only [Y, max_eq_right h]
      nlinarith [hu.2, hκ.2]
  have hY0 : 0 ≤ Y := by
    have := mul_nonneg hu.1 (sub_nonneg.2 (le_max_left q.1.re κ₁))
    linarith [hq.1]
  have ha : q.1.im ≤ a Y := hcase.elim (fun h => h ▸ hq.2.2.1) fun ⟨h, _⟩ =>
    hsq.profile_left _ h ▸ hq.2.2.1.trans (hsq.profile_le _)
  have hunder : ((push κ₁ s₁ u q).1, (0 : ℝ)) ∈ underProfile a :=
    ⟨by rw [hre]; exact hY0, by rw [him]; exact hq.2.1, by rw [hre, him]; exact ha, rfl⟩
  obtain ⟨h1, h2, -⟩ := hsq.mem_box hunder
  refine ⟨⟨h1, h2, ?_⟩, hunder, him, hcase.imp (fun h => Complex.ext (hre.trans h) him)
    fun h => ⟨hre.symm ▸ h.1, h.2⟩⟩
  show |u * s₁| ≤ δ
  rw [abs_of_nonneg (mul_nonneg hu.1 hs.1)]
  exact (mul_le_of_le_one_left hs.1 hu.2).trans hs.2

/-- The way of a point runs in the chart. -/
private theorem continuousOn_push (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ)
    (hq : q ∈ underProfile a) : ContinuousOn (fun u => f (push κ₁ s₁ u q)) (Icc 0 1) :=
  f.continuousOn.comp (by unfold push; fun_prop) fun _ hu =>
    hsq.box_subset (hsq.push_mem hκ hs hq hu).1

/-- A point moved to the slice is under the profile there. -/
private theorem push_mem_slice (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ) (hq : q ∈ underProfile a) :
    push κ₁ s₁ 1 q ∈ underSlice a κ₁ r s₁ := by
  obtain ⟨-, hu, -, -⟩ := hsq.push_mem hκ hs hq (right_mem_Icc.2 zero_le_one)
  exact ⟨one_mul _, ⟨by simp [push], hsq.re_le (q := (_, 0)) hu⟩, hu.2.1, hu.2.2.1⟩

/-- The move to the slice is continuous on the part under the arc. -/
private theorem continuousOn_move (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ) :
    ContinuousOn (fun w => f (push κ₁ s₁ 1 (f.symm w))) (f '' underProfile a) := by
  refine f.continuousOn.comp ((show Continuous (push κ₁ s₁ 1) by
    unfold push; fun_prop).comp_continuousOn (f.symm.continuousOn.mono (image_subset_iff.2
      fun x hx => f.map_source (hsq.box_subset (hsq.mem_box hx))))) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [f.left_inv (hsq.box_subset (hsq.mem_box hx))]
  exact hsq.box_subset (hsq.push_mem hκ hs hx (right_mem_Icc.2 zero_le_one)).1

/-- Nothing in the box above the edge is below it. -/
private theorem height_nonneg {p : ℂ × ℝ} (hp : p ∈ squareBox a r δ) (h : 0 ≤ p.1.im) :
    0 ≤ P.height (f p) := by
  rcases h.lt_or_eq with h | h
  · exact ((hsq.pos_iff p (hsq.box_subset hp)).2 h).le
  · exact ((hsq.eq_zero_iff p (hsq.box_subset hp)).2 h.symm).ge

/-- Under the arc, left of `η`, the sheet is at the levels of the finger. -/
private theorem sheet_finger (he : F.IsFingerChart φ i M Lv e) (hT : T ∈ Lv) (hv : v ∈ M)
    (hc : 0 < c) (hq : q ∈ underProfile a) (h : q.1.re ≤ η) :
    φ (f q) = 1 ↔ c * q.1.im ∈ Lv := by
  obtain ⟨hδ, hδη, hηr, hη1, -, hc₁⟩ := hsq.small
  rw [hsq.finger q (hsq.mem_box hq) h]
  have h1 : q.1.re / c₁ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h0 : 0 ≤ q.1.re / c₁ := div_nonneg hq.1 (by linarith)
  have hcT : c * q.1.im ≤ T := by
    rw [mul_comm, ← le_div_iff₀ hc]
    exact hq.2.2.1.trans (hsq.profile_le _)
  refine he.sheet_iff _ ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩ (mul_nonneg hc.le hq.2.1)
  · simp [hq.2.2.2, he.norm_ray v hv]
    rw [show (1 : ℂ) + (q.1.re : ℂ) / (c₁ : ℂ) = ((1 + q.1.re / c₁ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · linarith [mul_nonneg hc.le hq.2.1]
  · linarith [(he.levels hT).2]

/-- **The collar of a slice**: along `s` the part under the profile in a slice comes down to the
square. -/
theorem exists_squareCollar [T2Space N] (hφ : P.IsSheet φ) (hκ : κ₁ ∈ Ioc 0 η) (hs : s₁ ∈ Ioc 0 δ)
    {X : Set N} (hX : f '' underProfile a ⊆ X) :
    ∃ H, F.IsSquareCollar φ (f '' underSlice a κ₁ r s₁)
      (f '' {p ∈ underSlice a κ₁ r s₁ | p.1.im = a p.1.re}) X A₀ H := by
  set at' : ℂ × ℝ → ℝ → ℂ × ℝ := fun p u => (p.1, (1 - u) * s₁)
  have hu0 : ∀ p ∈ underSlice a κ₁ r s₁, ((p.1, 0) : ℂ × ℝ) ∈ underProfile a :=
    fun p hp => ⟨hκ.1.le.trans hp.2.1.1, hp.2.2.1, hp.2.2.2, rfl⟩
  have hbox : ∀ p ∈ underSlice a κ₁ r s₁, ∀ u ∈ Icc (0 : ℝ) 1, at' p u ∈ squareBox a r δ :=
    fun p hp u hu => by
    obtain ⟨h1, h2, -⟩ := hsq.mem_box (hu0 p hp)
    refine ⟨h1, h2, ?_⟩
    show |(1 - u) * s₁| ≤ δ
    rw [abs_of_nonneg (mul_nonneg (by linarith [hu.2]) hs.1.le)]
    exact (mul_le_of_le_one_left hs.1.le (by linarith [hu.1])).trans hs.2
  have hzero : ∀ p ∈ underSlice a κ₁ r s₁, at' p 0 = p := fun p hp => by
    simp [at', ← hp.1]
  have hsrc : ∀ p ∈ underSlice a κ₁ r s₁, p ∈ f.source := fun p hp =>
    hsq.box_subset (hzero p hp ▸ hbox p hp 0 (left_mem_Icc.2 zero_le_one))
  set H : N × ℝ → N := fun w => f (at' (f.symm w.1) w.2)
  have hH : ∀ p ∈ underSlice a κ₁ r s₁, ∀ u, H (f p, u) = f (at' p u) := fun p hp u => by
    simp only [H, f.left_inv (hsrc p hp)]
  have hsheet : ∀ p ∈ underSlice a κ₁ r s₁, ∀ u ∈ Icc (0 : ℝ) 1,
      φ (f (at' p u)) = 1 ↔ φ (f p) = 1 := fun p hp u hu => by
    rw [hsq.sheet_iff _ (hbox p hp u hu) hp.2.2.1]
    conv_rhs => rw [← hzero p hp, hsq.sheet_iff _ (hbox p hp 0 (left_mem_Icc.2 zero_le_one))
      hp.2.2.1]
  have hmem : MapsTo (fun w : N × ℝ => at' (f.symm w.1) w.2)
      ((f '' underSlice a κ₁ r s₁) ×ˢ Icc 0 1) f.source := by
    rintro ⟨_, u⟩ ⟨⟨p, hp, rfl⟩, hu⟩
    simp only [f.left_inv (hsrc p hp)]
    exact hsq.box_subset (hbox p hp u hu)
  -- a function without zeros along the way keeps its sign
  have hway : ∀ p ∈ underSlice a κ₁ r s₁, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : N → ℝ, Continuous k →
      (∀ x ∈ Icc (0 : ℝ) 1, k (f (at' p x)) ≠ 0) → ∀ t : ℝ,
      (0 < t * k (f (at' p u)) ↔ 0 < t * k (f p)) := fun p hp u hu k hk hne t => by
    have hx : ∀ x ∈ Icc (0 : ℝ) 1, x * u ∈ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨mul_nonneg hx.1 hu.1, mul_le_one₀ hx.2 hu.1 hu.2⟩
    have h := mul_pos_of_ne_zero (g := fun x => k (f (at' p (x * u))))
      (hk.comp_continuousOn (f.continuousOn.comp (by simp only [at']; fun_prop)
        fun x hx' => hsq.box_subset (hbox p hp _ (hx x hx')))) fun x hx' => hne _ (hx x hx')
    simp only [zero_mul, one_mul, hzero p hp] at h
    constructor <;> intro h' <;>
      nlinarith [mul_pos (mul_self_pos.2 (left_ne_zero_of_mul h'.ne')) h]
  refine ⟨H, f.continuousOn.comp ?_ hmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsy : ContinuousOn f.symm (f '' underSlice a κ₁ r s₁) :=
      f.symm.continuousOn.mono (image_subset_iff.2 fun p hp => f.map_source (hsrc p hp))
    exact ((show Continuous fun q : (ℂ × ℝ) × ℝ => at' q.1 q.2 by
      simp only [at']; fun_prop).comp_continuousOn
        ((hsy.comp continuousOn_fst (s := (f '' underSlice a κ₁ r s₁) ×ˢ Icc (0 : ℝ) 1)
          fun w hw => hw.1).prodMk continuousOn_snd) :)
  · rintro ⟨_, u⟩ ⟨⟨p, hp, rfl⟩, hu⟩ ⟨_, u'⟩ ⟨⟨p', hp', rfl⟩, hu'⟩ h
    rw [hH p hp, hH p' hp'] at h
    have h' := f.injOn (hsq.box_subset (hbox p hp u hu)) (hsq.box_subset (hbox p' hp' u' hu')) h
    simp only [at', Prod.mk.injEq, mul_eq_mul_right_iff, hs.1.ne', or_false] at h'
    rw [show p = p' from Prod.ext h'.1 (hp.1.trans hp'.1.symm), show u = u' by linarith [h'.2]]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hH p hp, hzero p hp]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hH p hp, show at' p 1 = (p.1, 0) by simp [at']]
    refine ⟨hX (mem_image_of_mem f (hu0 p hp)), fun h => mem_image_of_mem f ⟨hp, ?_⟩, ?_⟩
    · rw [← hsq.image_arc] at h
      obtain ⟨q, ⟨hq, hqa⟩, hqp⟩ := h
      obtain rfl := f.injOn (hsq.box_subset (hsq.mem_box hq))
        (hsq.box_subset (hsq.mem_box (hu0 p hp))) hqp
      exact hqa
    · rintro ⟨q, ⟨hq, hqa⟩, hqp⟩
      obtain rfl := f.injOn (hsrc q hq) (hsrc p hp) hqp
      exact hsq.image_arc ▸ mem_image_of_mem f ⟨hu0 q hq, hqa⟩
  · rintro _ ⟨p, hp, rfl⟩ u hu
    rw [hH p hp]
    exact hsq.off_discs _ (hbox p hp u (Ico_subset_Icc_self hu)) hp.2.2.1
      (mul_ne_zero (by linarith [hu.2]) hs.1.ne')
  · rintro _ ⟨p, hp, rfl⟩ u hu j
    rw [hH p hp]
    exact hsq.core_neg _ (hbox p hp u hu) hp.2.2.1 (hκ.1.trans_le hp.2.1.1) j
  · rintro _ ⟨p, hp, rfl⟩ u hu
    rw [hH p hp]
    exact hsheet p hp u hu
  · rintro _ ⟨p, hp, rfl⟩ h1
    have hre : ∀ᶠ w in 𝓝[f '' underSlice a κ₁ r s₁] f p, ∀ u ∈ Icc (0 : ℝ) 1,
        0 < (φ (H (w, u))).re := by
      have hev : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (φ (f (at' q u))).re := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually
          (P := fun q u => 0 < (φ (f (at' q u))).re) fun u hu => ?_
        have hc' : ContinuousAt (fun z : (ℂ × ℝ) × ℝ => at' z.1 z.2) (p, u) := by
          simp only [at']; fun_prop
        refine (Complex.continuous_re.continuousAt.comp (hφ.contMDiff.continuous.continuousAt.comp
          (ContinuousAt.comp (f := fun z : (ℂ × ℝ) × ℝ => at' z.1 z.2)
            (f.continuousAt (hsq.box_subset (hbox p hp u hu))) hc'))).eventually_const_lt ?_
        simp [(hsheet p hp u hu).2 h1]
      have ht := (f.continuousAt_symm (f.map_source (hsrc p hp))).tendsto
      rw [f.left_inv (hsrc p hp)] at ht
      filter_upwards [(ht.eventually hev).filter_mono nhdsWithin_le_nhds] with w hw
      exact hw
    filter_upwards [hre, self_mem_nhdsWithin] with w hre hwQ
    obtain ⟨q, hq, rfl⟩ := hwQ
    intro u hu t
    rw [hH q hq]
    by_cases hq1 : φ (f q) = 1
    · simp [(hsheet q hq u hu).2 hq1, hq1]
    refine hway q hq u hu (fun w => (φ w).im)
      (Complex.continuous_im.comp hφ.contMDiff.continuous) (fun x hx h0 => hq1 <|
        (hsheet q hq x hx).1 (hφ.eq_one_of_im_eq_zero
          (hsq.height_nonneg (hbox q hq x hx) hq.2.2.1) h0 ?_)) t
    exact (hH q hq x ▸ hre x hx).le
  · rintro _ ⟨p, hp, rfl⟩ u hu
    rw [hH p hp, hsq.eq_zero_iff _ (hsq.box_subset (hbox p hp u hu)),
      hsq.eq_zero_iff _ (hsrc p hp)]
  · rintro _ ⟨p, hp, rfl⟩ h0 u hu t
    have him : p.1.im = 0 := (hsq.eq_zero_iff _ (hsrc p hp)).1 h0
    rw [hH p hp]
    have hC : ∀ x ∈ Icc (0 : ℝ) 1, (P.sign (f (at' p x)) = 0 ↔ p.1.re ∈ C) := fun x hx =>
      hsq.suture_iff _ (hbox p hp x hx) him
    by_cases hp0 : p.1.re ∈ C
    · have h := (hC 0 (left_mem_Icc.2 zero_le_one)).2 hp0
      rw [hzero p hp] at h
      rw [(hC u hu).2 hp0, h]
    · exact hway p hp u hu P.sign P.continuous_sign (fun x hx h => hp0 ((hC x hx).1 h)) t

variable (he : F.IsFingerChart φ i M Lv e) (hT : T ∈ Lv) (hv : v ∈ M) (hc : 0 < c)
include he hT hv hc

/-- On its way a point is on the sheet always or never. -/
private theorem sheet_push (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ) (hq : q ∈ underProfile a)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : φ (f (push κ₁ s₁ u q)) = 1 ↔ φ (f q) = 1 := by
  obtain ⟨hbox, hunder, him, hcase⟩ := hsq.push_mem hκ hs hq hu
  rw [hsq.sheet_iff _ hbox (him ▸ hq.2.1)]
  rcases hcase with h | ⟨h1, h2⟩
  · rw [h, show ((q.1, (0 : ℝ)) : ℂ × ℝ) = q from Prod.ext rfl hq.2.2.2.symm]
  · rw [hsq.sheet_finger he hT hv hc hunder h1, hsq.sheet_finger he hT hv hc hq h2, him]

omit he hT hv hc in
/-- On the edge the sign is zero on the whole way or keeps its sign. -/
private theorem sign_push (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ) (hq : q ∈ underProfile a)
    (h0 : q.1.im = 0) {t : ℝ} (ht : t * P.sign (f q) ≤ 0) :
    t * P.sign (f (push κ₁ s₁ 1 q)) ≤ 0 := by
  set g := fun u => P.sign (f (push κ₁ s₁ u q))
  have hzero : ∀ u ∈ Icc (0 : ℝ) 1, g u = 0 ↔ q.1.re ∈ C := fun u hu => by
    obtain ⟨hbox, -, him, hcase⟩ := hsq.push_mem hκ hs hq hu
    refine (hsq.suture_iff _ hbox (him.trans h0)).trans ?_
    rcases hcase with h | ⟨h1, h2⟩
    · rw [h]
    · exact iff_of_false (fun h => (hsq.sutures_between _ h).1.not_ge h1)
        fun h => (hsq.sutures_between _ h).1.not_ge h2
  have h01 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  by_cases hC : q.1.re ∈ C
  · show t * g 1 ≤ 0
    rw [(hzero 1 h01).2 hC, mul_zero]
  · have hg : ContinuousOn g (Icc 0 1) :=
      P.continuous_sign.comp_continuousOn (hsq.continuousOn_push hκ hs hq)
    have hpos := mul_pos_of_ne_zero hg fun u hu h => hC ((hzero u hu).1 h)
    have hq0 : g 0 = P.sign (f q) := by
      simp only [g, push, zero_mul, add_zero, Complex.re_add_im]
      rw [← hq.2.2.2]
    rw [← hq0] at ht
    by_contra! h
    have h2 := mul_pos (mul_self_pos.2 (left_ne_zero_of_mul h.ne')) hpos
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht h.le]

/-- Near a point of the sheet under the profile the imaginary part keeps its sign on the way. -/
private theorem eventually_im_push (hφ : P.IsSheet φ) (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ)
    (hq : q ∈ underProfile a) (h1 : φ (f q) = 1) :
    ∀ᶠ p in 𝓝[underProfile a] q, ∀ t : ℝ,
      (0 < t * (φ (f p)).im → 0 < t * (φ (f (push κ₁ s₁ 1 p))).im) ∧
      (0 ≤ t * (φ (f p)).im → 0 ≤ t * (φ (f (push κ₁ s₁ 1 p))).im) := by
  have hre : ∀ᶠ p in 𝓝 q, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (φ (f (push κ₁ s₁ u p))).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun p u => 0 < (φ (f (push κ₁ s₁ u p))).re) fun u hu => ?_
    have hc' : ContinuousAt (fun z : (ℂ × ℝ) × ℝ => push κ₁ s₁ z.2 z.1) (q, u) := by
      unfold push; fun_prop
    refine (Complex.continuous_re.continuousAt.comp (hφ.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun z : (ℂ × ℝ) × ℝ => push κ₁ s₁ z.2 z.1)
        (f.continuousAt (hsq.box_subset (hsq.push_mem hκ hs hq hu).1)) hc'))).eventually_const_lt ?_
    simp [(hsq.sheet_push he hT hv hc hκ hs hq hu).2 h1]
  filter_upwards [hre.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hre hp t
  set g := fun u => (φ (f (push κ₁ s₁ u p))).im
  have hp0 : f (push κ₁ s₁ 0 p) = f p := by
    simp only [push, zero_mul, add_zero, Complex.re_add_im]
    rw [← hp.2.2.2]
  by_cases hp1 : φ (f p) = 1
  · simp [(hsq.sheet_push he hT hv hc hκ hs hp (right_mem_Icc.2 zero_le_one)).2 hp1, hp1]
  have hg : ContinuousOn g (Icc 0 1) := Complex.continuous_im.comp_continuousOn
    (hφ.contMDiff.continuous.comp_continuousOn (hsq.continuousOn_push hκ hs hp))
  have hpos := mul_pos_of_ne_zero hg fun u hu h0 => hp1 <| by
    obtain ⟨hbox, -, him, -⟩ := hsq.push_mem hκ hs hp hu
    exact (hsq.sheet_push he hT hv hc hκ hs hp hu).1 (hφ.eq_one_of_im_eq_zero
      (hsq.height_nonneg hbox (him ▸ hp.2.1)) h0 (hre u hu).le)
  rw [show g 0 = (φ (f p)).im from congrArg (fun z => (φ z).im) hp0] at hpos
  constructor <;> intro h
  · exact pos_of_mul_pos_right (a := t * (φ (f p)).im)
      (by nlinarith [mul_pos (mul_self_pos.2 (left_ne_zero_of_mul h.ne')) hpos]) h.le
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h' := mul_pos (mul_self_pos.2 ht) hpos
      nlinarith

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- If the sheet in the square has no circle and no arc from the ray back to it, each of its
arcs under the top arc comes to the edge. -/
theorem exists_arc_to_edge (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (hD : D = connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)))
    (hA₀ : A₀ = connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)))
    (harcs : ∀ x ∈ D, φ x = 1 → (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩
      {y | P.height y = 0 ∨ ∃ j, F.core j y = 0}).Nonempty)
    (hret : ∀ x ∈ Lv, ∀ y ∈ Lv,
      e (v, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, y)) → x = y)
    (hq : q ∈ underProfile a) (hqA : f q ∉ A₀) (h1 : φ (f q) = 1) :
    ∃ K ⊆ f '' underProfile a, IsPreconnected K ∧ f q ∈ K ∧ K ⊆ φ ⁻¹' {1} ∧
      (K ∩ P.edge).Nonempty := by
  set L := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  set U := f '' underProfile a
  have hzD : f q ∈ D := hsq.image_under (mem_image_of_mem f hq)
  have hDsub : D ⊆ discSet P F.core F.disc := hD ▸ connectedComponentIn_subset _ _
  have hzL : f q ∈ L := ⟨hDsub hzD, h1⟩
  set K := connectedComponentIn L (f q)
  have hKD : K ⊆ D := by
    rw [hD, connectedComponentIn_eq (hD ▸ hzD)]
    exact connectedComponentIn_mono _ inter_subset_left
  have hKA : ∀ w ∈ K, w ∉ A₀ := fun w hw hA => hqA <| by
    rw [hA₀, connectedComponentIn_eq (hA₀ ▸ hA), ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzL
  have hUc : IsClosed U := (hsq.isCompact_underProfile.image_of_continuousOn
    (f.continuousOn.mono fun p hp => hsq.box_subset (hsq.mem_box hp))).isClosed
  have hKU : K ⊆ U := fun w hw => by
    obtain ⟨O', hO', hO'o, hzO'⟩ : ∃ O' : Set N, (∀ w ∈ O', w ∈ K → w ∈ U) ∧ IsOpen O' ∧
        ∀ w ∈ K, w ∈ U → w ∈ O' :=
      ⟨interior {w | w ∈ D → w ∈ U}, fun w hw hwK => interior_subset hw (hKD hwK),
        isOpen_interior,
        fun w hw hwU => mem_interior_iff_mem_nhds.2 (hsq.under_open w hwU (hKA w hw))⟩
    by_contra hwU
    obtain ⟨x, hxK, hxO, hxU⟩ := isPreconnected_connectedComponentIn O' Uᶜ hO'o hUc.isOpen_compl
      (fun x hx => (em (x ∈ U)).imp (hzO' x hx) id)
      ⟨f q, mem_connectedComponentIn hzL, hzO' _ (mem_connectedComponentIn hzL)
        (mem_image_of_mem f hq)⟩ ⟨w, hw, hwU⟩
    exact hxU (hO' x hxO hxK)
  refine ⟨K, hKU, isPreconnected_connectedComponentIn, mem_connectedComponentIn hzL,
    (connectedComponentIn_subset _ _).trans inter_subset_right, ?_⟩
  obtain ⟨y, hyK, hy⟩ := harcs _ hzD h1
  replace hyK : y ∈ K := connectedComponentIn_mono _ (inter_subset_inter_left _ hDsub) hyK
  rcases hy with hy | ⟨j, hj⟩
  · exact ⟨y, hyK, hy⟩
  -- the only cores under the arc are those of the ray
  have hcore : ∀ w ∈ K, ∀ j, F.core j w = 0 → ∃ x ∈ Lv, e (v, x) = w := fun w hw j hj => by
    obtain ⟨p, hp, rfl⟩ := hKU hw
    have hbox := hsq.mem_box hp
    have hp0 : p.1.re = 0 := le_antisymm
      (not_lt.1 fun h => (hsq.core_neg p hbox hp.2.1 h j).ne hj) hp.1
    obtain ⟨hδ, hδη, -⟩ := hsq.small
    have hη : p.1.re ≤ η := by linarith
    refine ⟨c * p.1.im, (hsq.sheet_finger he hT hv hc hp hη).1
      (connectedComponentIn_subset _ _ hw).2, ?_⟩
    rw [hsq.finger p hbox hη]
    simp [hp0, hp.2.2.2]
  obtain ⟨x₀, hx₀, hxy⟩ := hcore y hyK j hj
  by_contra hno
  have hKy : connectedComponentIn L (e (v, x₀)) = K := by
    rw [hxy]; exact (connectedComponentIn_eq hyK).symm
  obtain ⟨u, hu, x₁, hx₁, α, -, hα, -, hne⟩ := he.exists_arc_end hφ htr hv hx₀
    (by rw [hKy]; exact disjoint_left.2 fun w hw hwe => hno ⟨w, hw, hwe⟩)
  have huK : e (u, x₁) ∈ connectedComponentIn L (e (v, x₀)) := hα ▸ (α ⟨1, by simp⟩).2
  have hx₁' := he.level_mem_Icc hx₁
  have hub : ((u, x₁) : ℂ × ℝ) ∈ fingerBox := by
    simpa using Frame.IsFingerChart.ray_mem_fingerBox (he.norm_ray u hu)
      (show (1 : ℝ) ∈ Icc (1 : ℝ) 4 by norm_num) hx₁'
  obtain ⟨x, hx, hxu⟩ := hcore _ (hKy ▸ huK) i
    ((he.core_iff _ hub hx₁'.1).2.2 (he.norm_ray u hu))
  exact hne (by rw [← hxu, hret x hx x₀ hx₀ (hxu ▸ huK)])

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- In a slice right of the core the sheet under the profile comes to the edge, if under the
arc it does. -/
theorem sheet_meets_edge (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ)
    (hedge : ∀ q ∈ underProfile a, f q ∉ A₀ → φ (f q) = 1 →
      ∃ K ⊆ f '' underProfile a, IsPreconnected K ∧ f q ∈ K ∧ K ⊆ φ ⁻¹' {1} ∧
        (K ∩ P.edge).Nonempty)
    {z : N} (hz : z ∈ f '' underSlice a κ₁ r s₁) (h1 : φ z = 1) :
    (connectedComponentIn (f '' underSlice a κ₁ r s₁ ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty := by
  obtain ⟨hδ, hδη, hηr, -⟩ := hsq.small
  obtain ⟨p, ⟨hp2, hp1, hp3⟩, rfl⟩ := hz
  set Q := f '' underSlice a κ₁ r s₁
  set q : ℂ × ℝ := (p.1, 0) with hqdef
  have hq : q ∈ underProfile a := ⟨hκ.1.trans hp1.1, hp3.1, hp3.2, rfl⟩
  have h01 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hpush : push κ₁ s₁ 1 q = p := by
    simp only [push, q, one_mul, add_sub_cancel, max_eq_left hp1.1, Complex.re_add_im, ← hp2]
  have hslice := fun x (hx : x ∈ underProfile a) => hsq.push_mem_slice hκ hs hx
  have hq1 : φ (f q) = 1 := (hsq.sheet_push he hT hv hc hκ hs hq h01).1 (hpush.symm ▸ h1)
  by_cases hA : f q ∈ A₀
  · -- along the copy of the arc
    have him : p.1.im = a p.1.re := by
      rw [← hsq.image_arc] at hA
      obtain ⟨x, ⟨hx, hxa⟩, hxq⟩ := hA
      obtain rfl := f.injOn (hsq.box_subset (hsq.mem_box hx))
        (hsq.box_subset (hsq.mem_box hq)) hxq
      exact hxa
    have ha := hsq.contDiff_profile.continuous
    set γ := fun t : ℝ => ((((t : ℂ) + (a t : ℂ) * Complex.I), s₁) : ℂ × ℝ)
    have hmem : ∀ t ∈ Icc p.1.re r, γ t ∈ squareBox a r δ ∧ γ t ∈ underSlice a κ₁ r s₁ ∧
        φ (f (γ t)) = 1 := fun t ht => by
      have hat : 0 ≤ a t := hsq.profile_edge.1 ▸ hsq.antitone_profile ht.2
      have hbox : γ t ∈ squareBox a r δ := ⟨⟨by simp [γ]; linarith [hκ.1, hp1.1, ht.1],
        by simp [γ]; linarith [ht.2]⟩, ⟨by simp [γ]; linarith,
          by simp [γ]; linarith [le_max_left (a t) 0]⟩, (abs_of_nonneg hs.1).trans_le hs.2⟩
      refine ⟨hbox, ⟨rfl, ⟨by simp [γ]; linarith [hp1.1, ht.1], by simpa [γ] using ht.2⟩,
        by simpa [γ] using hat, by simp [γ]⟩, ?_⟩
      exact (hsq.top_iff _ hbox (by simpa [γ] using hat) (by simp [γ])).2 (by simp [γ])
    have hpre : IsPreconnected ((f ∘ γ) '' Icc p.1.re r) := isPreconnected_Icc.image _
      (f.continuousOn.comp (by fun_prop) fun t ht => hsq.box_subset (hmem t ht).1)
    refine ⟨f (γ r), hpre.subset_connectedComponentIn
      (show f p ∈ (f ∘ γ) '' Icc p.1.re r from ⟨p.1.re, left_mem_Icc.2 hp1.2, ?_⟩)
      (show (f ∘ γ) '' Icc p.1.re r ⊆ Q ∩ φ ⁻¹' {1} from
        image_subset_iff.2 fun t ht => ⟨mem_image_of_mem f (hmem t ht).2.1, (hmem t ht).2.2⟩)
      (mem_image_of_mem _ (right_mem_Icc.2 hp1.2)), ?_⟩
    · simp [γ, ← him, Complex.re_add_im, ← hp2]
    · exact (hsq.eq_zero_iff _ (hsq.box_subset (hmem r (right_mem_Icc.2 hp1.2)).1)).2
        (by simp [γ, hsq.profile_edge.1])
  · obtain ⟨K, hKU, hKp, hqK, hK1, w, hwK, hw0⟩ := hedge q hq hA hq1
    set Φ := fun w => f (push κ₁ s₁ 1 (f.symm w))
    have hΦ : ∀ x ∈ underProfile a, Φ (f x) = f (push κ₁ s₁ 1 x) := fun x hx => by
      simp only [Φ, f.left_inv (hsq.box_subset (hsq.mem_box hx))]
    have hcont : ContinuousOn Φ K := (hsq.continuousOn_move hκ hs).mono hKU
    refine ⟨Φ w, (hKp.image Φ hcont).subset_connectedComponentIn
      ⟨f q, hqK, (hΦ q hq).trans (congrArg f hpush)⟩ ?_ (mem_image_of_mem Φ hwK), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hKU hy
      rw [hΦ x hx]
      exact ⟨mem_image_of_mem f (hslice x hx),
        (hsq.sheet_push he hT hv hc hκ hs hx h01).2 (hK1 hy)⟩
    · obtain ⟨x, hx, rfl⟩ := hKU hwK
      obtain ⟨hbox, -, him, -⟩ := hsq.push_mem hκ hs hx h01
      show P.height (Φ (f x)) = 0
      rw [hΦ x hx, hsq.eq_zero_iff _ (hsq.box_subset hbox), him]
      exact (hsq.eq_zero_iff x (hsq.box_subset (hsq.mem_box hx))).1 hw0

omit [IsManifold (𝓡 3) ∞ N] in
/-- A two sided set of the square that starts on the ray below the top level gives one in the
slice, relative to the copy of the arc. -/
theorem exists_isTwoSided_slice (hφ : P.IsSheet φ) (hκ : κ₁ ∈ Icc 0 η) (hs : s₁ ∈ Icc 0 δ)
    (hray : ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ y ∈ Icc (0 : ℝ) T, e ((ρ : ℂ) * v, y) ∈ D)
    {V : Set N} (hVD : V ⊆ D) (hV : P.IsTwoSided φ A₀ V) {ρ y : ℝ} (hρ : ρ ∈ Icc (1 : ℝ) 4)
    (hy : y ∈ Ico 0 T) (hgap : ∀ l ∈ Lv, l < T → l < y) (hyV : e ((ρ : ℂ) * v, y) ∈ V) :
    ∃ V' ⊆ f '' underSlice a κ₁ r s₁,
      P.IsTwoSided φ (f '' {p ∈ underSlice a κ₁ r s₁ | p.1.im = a p.1.re}) V' ∧
      f ((κ₁ : ℂ) + ((y / c : ℝ) : ℂ) * Complex.I, s₁) ∈ V' := by
  obtain ⟨hδ, hδη, hηr, -⟩ := hsq.small
  obtain ⟨ha0, hapos, -⟩ := hsq.profile_edge
  have ha := hsq.contDiff_profile.continuous
  have h01 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hsrc : underProfile a ⊆ f.source := fun p hp => hsq.box_subset (hsq.mem_box hp)
  set U := f '' underProfile a
  have hUK : IsCompact U :=
    hsq.isCompact_underProfile.image_of_continuousOn (f.continuousOn.mono hsrc)
  have hUt : U ⊆ f.target := image_subset_iff.2 fun p hp => f.map_source (hsrc hp)
  have hA₀U : A₀ ⊆ U := hsq.image_arc ▸ image_mono fun p hp => hp.1
  have harc1 : ∀ z ∈ A₀, φ z = 1 := fun z hz => by
    rw [← hsq.image_arc] at hz
    obtain ⟨p, ⟨hp, hpa⟩, rfl⟩ := hz
    exact (hsq.top_iff p (hsq.mem_box hp) hp.2.1 hpa.ge).2 hpa
  have hA₀c : IsCompact A₀ := hsq.image_arc ▸
    (hsq.isCompact_underProfile.inter_right (isClosed_eq (by fun_prop)
      (ha.comp (by fun_prop)))).image_of_continuousOn (f.continuousOn.mono fun p hp => hsrc hp.1)
  -- the segment down to the core
  set seg := (fun t : ℝ => e ((t : ℂ) * v, y)) '' Icc 1 ρ
  have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2, (he.levels hT).2]⟩
  have hseg : ∀ t ∈ Icc 1 ρ, t ∈ Icc (1 : ℝ) 4 := fun t ht => ⟨ht.1, ht.2.trans hρ.2⟩
  have hbox : ∀ t ∈ Icc 1 ρ, ((t : ℂ) * v, y) ∈ fingerBox := fun t ht =>
    Frame.IsFingerChart.ray_mem_fingerBox (he.norm_ray v hv) (hseg t ht) hy1
  have hsegc : ContinuousOn (fun t : ℝ => e ((t : ℂ) * v, y)) (Icc 1 ρ) :=
    e.continuousOn.comp (by fun_prop) fun t ht => he.box_subset (hbox t ht)
  have hV₁ : P.IsTwoSided φ A₀ (V ∪ seg) := isTwoSided_union hV
    (isCompact_Icc.image_of_continuousOn hsegc) (isPreconnected_Icc.image _ hsegc)
    ⟨_, hyV, ρ, right_mem_Icc.2 hρ.1, rfl⟩ <| by
      rintro _ ⟨t, ht, rfl⟩ h1
      exact (hgap y ((he.sheet_iff _ (hbox t ht) hy.1).1 h1) hy.2).false
  set V₁ := V ∪ seg
  have hV₁D : V₁ ⊆ D := union_subset hVD (image_subset_iff.2 fun t ht =>
    hray t (hseg t ht) y ⟨hy.1, hy.2.le⟩)
  -- the part of the arc up to the last point on it
  obtain ⟨S, hSA, hSc, hSp, hWS, hSne, hSpos⟩ : ∃ S ⊆ A₀, IsCompact S ∧ IsPreconnected S ∧
      V₁ ∩ A₀ ⊆ S ∧ (S.Nonempty → (V₁ ∩ S).Nonempty) ∧ ∀ z ∈ S, 0 < P.height z := by
    rcases (V₁ ∩ A₀).eq_empty_or_nonempty with h | h
    · exact ⟨∅, empty_subset _, isCompact_empty, isPreconnected_empty, h.subset,
        fun h' => absurd h' not_nonempty_empty, fun _ h' => h'.elim⟩
    obtain ⟨z₀, hz₀, hmax⟩ := (hV₁.isCompact.inter_right hA₀c.isClosed).exists_isMaxOn h
      (f := fun z => (f.symm z).1.re)
      (Complex.continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn
        (f.symm.continuousOn.mono fun z hz => hUt (hA₀U hz.2))))
    have hz₀h := (hV₁.sides z₀ hz₀.1 (harc1 z₀ hz₀.2)).1
    obtain ⟨p₀, ⟨hp₀, hp₀a⟩, hp₀z⟩ := hsq.image_arc.ge hz₀.2
    have hp₀r : p₀.1.re < r := (hsq.re_le hp₀).lt_of_ne fun h => by
      have := (hsq.pos_iff p₀ (hsrc hp₀)).1 (hp₀z.symm ▸ hz₀h)
      rw [hp₀a, h, ha0] at this
      exact this.false
    set γ := fun t : ℝ => ((((t : ℂ) + (a t : ℂ) * Complex.I), 0) : ℂ × ℝ)
    have hγ : ∀ t ∈ Icc 0 p₀.1.re, γ t ∈ underProfile a ∧ 0 < (γ t).1.im := fun t ht => by
      have hat := hapos t (ht.2.trans_lt hp₀r)
      exact ⟨⟨by simpa [γ] using ht.1, by simpa [γ] using hat.le, by simp [γ], rfl⟩,
        by simpa [γ] using hat⟩
    have hcont : ContinuousOn (f ∘ γ) (Icc 0 p₀.1.re) :=
      f.continuousOn.comp (by fun_prop) fun t ht => hsrc (hγ t ht).1
    have harc : ∀ p ∈ underProfile a, p.1.im = a p.1.re → p = γ p.1.re := fun p hp hpa =>
      Prod.ext (by simp [γ, ← hpa, Complex.re_add_im]) hp.2.2.2
    have hmemS : ∀ p ∈ underProfile a, p.1.im = a p.1.re → p.1.re ≤ p₀.1.re →
        f p ∈ (f ∘ γ) '' Icc 0 p₀.1.re := fun p hp hpa hle =>
      ⟨p.1.re, ⟨hp.1, hle⟩, congrArg f (harc p hp hpa).symm⟩
    refine ⟨(f ∘ γ) '' Icc 0 p₀.1.re, ?_, isCompact_Icc.image_of_continuousOn hcont,
      isPreconnected_Icc.image _ hcont, ?_,
      fun _ => ⟨z₀, hz₀.1, hp₀z ▸ hmemS p₀ hp₀ hp₀a le_rfl⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hsq.image_arc ▸ mem_image_of_mem f ⟨(hγ t ht).1, by simp [γ]⟩
    · rintro z ⟨hzV, hzA⟩
      obtain ⟨p, ⟨hp, hpa⟩, rfl⟩ := hsq.image_arc.ge hzA
      have := hmax (show f p ∈ V₁ ∩ A₀ from ⟨hzV, hzA⟩)
      simp only [mem_ofPred_eq, ← hp₀z, f.left_inv (hsrc hp), f.left_inv (hsrc hp₀)] at this
      exact hmemS p hp hpa this
    · rintro _ ⟨t, ht, rfl⟩
      exact (hsq.pos_iff _ (hsrc (hγ t ht).1)).2 (hγ t ht).2
  -- the part under the arc
  set G := interior {w | w ∈ D → w ∈ U}
  have hG : ∀ w ∈ U, w ∉ A₀ → w ∈ G := fun w hw hw' =>
    mem_interior_iff_mem_nhds.2 (hsq.under_open w hw hw')
  have hGU : ∀ w ∈ D, w ∈ G → w ∈ U := fun w hw hwG => interior_subset hwG hw
  set A := V₁ ∩ U ∪ S
  have hAc : IsCompact A := (hV₁.isCompact.inter_right hUK.isClosed).union hSc
  have hAU : A ⊆ U := union_subset inter_subset_right (hSA.trans hA₀U)
  have hAp : IsPreconnected A := by
    refine isPreconnected_of_union_of_inter hAc.isClosed
      (B := (V₁ \ G) ∪ S) ((hV₁.isCompact.diff isOpen_interior).union hSc).isClosed ?_ ?_
    · rw [show A ∪ (V₁ \ G ∪ S) = V₁ ∪ S from ext fun x => by
        refine ⟨fun h => ?_, fun h => h.elim (fun hV => ?_) fun h => .inl (.inr h)⟩
        · rcases h with (h | h) | (h | h)
          exacts [.inl h.1, .inr h, .inl h.1, .inr h]
        · by_cases hx : x ∈ G
          exacts [.inl (.inl ⟨hV, hGU x (hV₁D hV) hx⟩), .inr (.inl ⟨hV, hx⟩)]]
      rcases S.eq_empty_or_nonempty with h | h
      · rw [h, union_empty]; exact hV₁.isPreconnected
      · obtain ⟨x, hx1, hx2⟩ := hSne h
        exact IsPreconnected.union x hx1 hx2 hV₁.isPreconnected hSp
    · rw [show A ∩ (V₁ \ G ∪ S) = S from ext fun x => by
        refine ⟨?_, fun h => ⟨.inr h, .inr h⟩⟩
        rintro ⟨⟨hV, hU⟩ | h, ⟨-, hx⟩ | h'⟩
        exacts [hWS ⟨hV, not_not.1 fun h => hx (hG x hU h)⟩, h', h, h']]
      exact hSp
  -- the move to the slice
  set Φ := fun w => f (push κ₁ s₁ 1 (f.symm w))
  have hΦ : ∀ x ∈ underProfile a, Φ (f x) = f (push κ₁ s₁ 1 x) := fun x hx => by
    simp only [Φ, f.left_inv (hsrc hx)]
  have hΦc : ContinuousOn Φ U := hsq.continuousOn_move hκ hs
  have hΦ1 : ∀ w ∈ U, (φ (Φ w) = 1 ↔ φ w = 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ x hx]
    exact hsq.sheet_push he hT hv hc hκ hs hx h01
  have hsign : ∀ z ∈ U, φ z = 1 → ∀ᶠ w in 𝓝[U] z, ∀ t : ℝ,
      (0 < t * (φ w).im → 0 < t * (φ (Φ w)).im) ∧
      (0 ≤ t * (φ w).im → 0 ≤ t * (φ (Φ w)).im) := by
    rintro _ ⟨x, hx, rfl⟩ h1
    have ht : Tendsto f.symm (𝓝[U] f x) (𝓝[underProfile a] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall ?_⟩
      · have := (f.continuousAt_symm (f.map_source (hsrc hx))).tendsto
        rw [f.left_inv (hsrc hx)] at this
        exact this.mono_left nhdsWithin_le_nhds
      · rintro _ ⟨p, hp, rfl⟩
        rwa [f.left_inv (hsrc hp)]
    filter_upwards [ht.eventually (hsq.eventually_im_push he hT hv hc hφ hκ hs hx h1),
      self_mem_nhdsWithin] with w hw hwU
    obtain ⟨p, hp, rfl⟩ := hwU
    rw [f.left_inv (hsrc hp)] at hw
    rwa [hΦ p hp]
  -- the start
  have hstart : e (v, y) ∈ V₁ := .inr ⟨1, left_mem_Icc.2 hρ.1, by simp⟩
  set q₀ : ℂ × ℝ := (((y / c : ℝ) : ℂ) * Complex.I, 0)
  have hq₀ : q₀ ∈ underProfile a := ⟨by simp [q₀], by simpa [q₀] using div_nonneg hy.1 hc.le,
    by simp [q₀, hsq.profile_left 0 (by linarith)]; gcongr; exact hy.2.le, rfl⟩
  have hfq₀ : f q₀ = e (v, y) := by
    rw [hsq.finger q₀ (hsq.mem_box hq₀) (by simp [q₀]; linarith)]
    simp [q₀, mul_div_cancel₀ _ hc.ne']
  refine ⟨Φ '' A, ?_, ⟨hAc.image_of_continuousOn (hΦc.mono hAU),
    hAp.image Φ (hΦc.mono hAU), ?_, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hAU hw
    rw [hΦ x hx]
    exact mem_image_of_mem f (hsq.push_mem_slice hκ hs hx)
  · rintro _ ⟨z, hz, rfl⟩ h1
    have hz1 := (hΦ1 z (hAU hz)).1 h1
    obtain ⟨x, hx, rfl⟩ := hAU hz
    obtain ⟨hbox', hu, him, hcase⟩ := hsq.push_mem hκ hs hx h01
    have hpos : 0 < P.height (f x) := hz.elim (fun h => (hV₁.sides _ h.1 hz1).1) (hSpos _)
    refine ⟨?_, ?_⟩
    · rw [hΦ x hx, hsq.pos_iff _ (hsq.box_subset hbox'), him]
      exact (hsq.pos_iff x (hsrc hx)).1 hpos
    by_cases hA : f x ∈ A₀
    · left
      obtain ⟨p, ⟨hp, hpa⟩, hpx⟩ := hsq.image_arc.ge hA
      obtain rfl := f.injOn (hsrc hp) (hsrc hx) hpx
      rw [hΦ p hp]
      refine mem_image_of_mem f ⟨hsq.push_mem_slice hκ hs hx, ?_⟩
      rcases hcase with h | ⟨h', h''⟩
      · rw [h, hpa]
      · rw [him, hpa, hsq.profile_left _ h', hsq.profile_left _ h'']
    · right
      intro s hs'
      obtain ⟨hzV, hzU⟩ : f x ∈ V₁ ∩ U := hz.resolve_right fun h => hA (hSA h)
      have hfreq := ((hV₁.sides _ hzV hz1).2.resolve_left hA s hs').and_eventually
        (isOpen_interior.mem_nhds (hG _ hzU hA) : G ∈ 𝓝 (f x))
      have hfreq' : ∃ᶠ w in 𝓝[U] f x, w ∈ A ∧ 0 < s * (φ w).im :=
        frequently_nhdsWithin_iff.2 <| hfreq.mono fun w ⟨⟨hw, hws⟩, hwG⟩ =>
          ⟨⟨.inl ⟨hw, hGU w (hV₁D hw) hwG⟩, hws⟩, hGU w (hV₁D hw) hwG⟩
      exact (hΦc _ hzU).tendsto.frequently ((hfreq'.and_eventually (hsign _ hzU hz1)).mono
        fun w ⟨⟨hw, hws⟩, hev⟩ => ⟨mem_image_of_mem Φ hw, (hev s).1 hws⟩)
  · rintro _ ⟨w, hw, rfl⟩ hw1 t ht
    replace hw1 : φ w ≠ 1 := fun h => hw1 ((hΦ1 w (hAU hw)).2 h)
    obtain ⟨hwV, hwU⟩ : w ∈ V₁ ∩ U := hw.resolve_right fun h => hw1 (harc1 w (hSA h))
    set K := connectedComponentIn (V₁ \ φ ⁻¹' {1}) w
    have hKV : K ⊆ V₁ \ φ ⁻¹' {1} := connectedComponentIn_subset _ _
    have hKA : ∀ u ∈ K, u ∉ A₀ := fun u hu h => (hKV hu).2 (harc1 u h)
    have hwK : w ∈ K := mem_connectedComponentIn ⟨hwV, hw1⟩
    have hKU : K ⊆ U := fun u hu => by
      by_contra huU
      obtain ⟨x, hxK, hxG, hxU⟩ := isPreconnected_connectedComponentIn G Uᶜ isOpen_interior
        hUK.isClosed.isOpen_compl
        (fun x hx => (em (x ∈ U)).imp (fun h => hG x h (hKA x hx)) id)
        ⟨w, hwK, hG w hwU (hKA w hwK)⟩ ⟨u, hu, huU⟩
      exact hxU (hGU x (hV₁D (hKV hxK).1) hxG)
    have hK' : Φ '' K ⊆ connectedComponentIn (Φ '' A \ φ ⁻¹' {1}) (Φ w) :=
      (isPreconnected_connectedComponentIn.image Φ (hΦc.mono hKU)).subset_connectedComponentIn
        (mem_image_of_mem Φ hwK) <| by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨mem_image_of_mem Φ (.inl ⟨(hKV hu).1, hKU hu⟩),
            fun h => (hKV hu).2 ((hΦ1 u (hKU hu)).1 h)⟩
    rcases hV₁.seen w hwV hw1 t ht with ⟨u, hu, hu0, hut⟩ | ⟨z, hz, hz1, hfreq⟩
    · obtain ⟨x, hx, rfl⟩ := hKU hu
      have h0 := (hsq.eq_zero_iff x (hsrc hx)).1 hu0
      obtain ⟨hbox', -, him, -⟩ := hsq.push_mem hκ hs hx h01
      refine .inl ⟨Φ (f x), hK' (mem_image_of_mem Φ hu), ?_, ?_⟩ <;> rw [hΦ x hx]
      · exact (hsq.eq_zero_iff _ (hsq.box_subset hbox')).2 (him.trans h0)
      · exact hsq.sign_push hκ hs hx h0 hut
    · have hzU : z ∈ U := hUK.isClosed.closure_eq.subset
        (mem_closure_iff_frequently.2 (hfreq.mono fun u hu => hKU hu.1))
      refine .inr ⟨Φ z, mem_image_of_mem Φ (.inl ⟨hz, hzU⟩), (hΦ1 z hzU).2 hz1, ?_⟩
      have hfreq' := frequently_nhdsWithin_iff.2 (hfreq.mono fun u hu => (⟨hu, hKU hu.1⟩ :
        (u ∈ K ∧ 0 ≤ t * (φ u).im) ∧ u ∈ U))
      exact (hΦc _ hzU).tendsto.frequently ((hfreq'.and_eventually (hsign z hzU hz1)).mono
        fun u ⟨⟨hu, hut⟩, hev⟩ => ⟨hK' (mem_image_of_mem Φ hu), (hev t).2 hut⟩)
  · refine ⟨e (v, y), .inl ⟨hstart, hfq₀ ▸ mem_image_of_mem f hq₀⟩, ?_⟩
    rw [← hfq₀, hΦ q₀ hq₀]
    simp [q₀, push, max_eq_right hκ.1]

end Frame.IsSquareTube

end Canon.Sutured

end
