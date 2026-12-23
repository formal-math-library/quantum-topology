import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageChord
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageCoords

/-!
# Trees in standard position exist in every degree

A chord in standard position grows to a tree of degree `2` that realises the motion of the first
stage seen from its leaf, and such a tree for one stage grows to one for the next: the layers over
the side segment are the motion of the stage backwards and forwards, and the twists about the
leaf commute with that motion once it is shifted past the new slot.

## Main results

* `Canon.Clasper.exists_isStage`
-/

noncomputable section

open Set
open scoped commutatorElement

namespace Canon.Clasper

open PlaneMotion (twist halfTurn stageMotion claspMotion slots slotPoint MeetsInLines
  IsTracks Homotopic TrackGroup stemDrop)

variable {F G H : PlaneMotion}

/-! ### Motions seen in other coordinates -/

private theorem eq_of_toFun (h : ∀ z v, F.toFun z v = G.toFun z v) : F = G := by
  obtain ⟨f, fi, _, _, _, hf, _, _⟩ := F
  obtain ⟨g, gi, _, _, hg, _, _, _⟩ := G
  obtain rfl : f = g := funext₂ h
  obtain rfl : fi = gi := funext₂ fun z v =>
    (hg z (fi z v)).symm.trans (congrArg (gi z) (hf z v))
  rfl

private theorem changeCoordinates_invFun (z : ℝ) (v : ℂ) :
    (F.changeCoordinates G).invFun z v = G.toFun 1 (F.invFun z (G.invFun 1 v)) := rfl

private theorem symm_changeCoordinates :
    F.symm.changeCoordinates G = (F.changeCoordinates G).symm :=
  eq_of_toFun fun z v => by
    simp only [PlaneMotion.changeCoordinates_toFun, PlaneMotion.symm_toFun,
      changeCoordinates_invFun, G.left_inv]

private theorem changeCoordinates_distrib :
    (F.changeCoordinates G).changeCoordinates H =
      (F.changeCoordinates H).changeCoordinates (G.changeCoordinates H) :=
  eq_of_toFun fun z v => by
    simp only [PlaneMotion.changeCoordinates_toFun, changeCoordinates_invFun, H.left_inv]

private theorem commutator_changeCoordinates :
    (F.commutator G).changeCoordinates H =
      (F.changeCoordinates H).commutator (G.changeCoordinates H) :=
  eq_of_toFun fun z v => by
    simp only [PlaneMotion.commutator, PlaneMotion.changeCoordinates_toFun,
      PlaneMotion.trans_toFun, PlaneMotion.symm_toFun, changeCoordinates_invFun, H.left_inv]

/-- A twist seen in coordinates rotated about its centre is the twist about the new centre. -/
private theorem twist_changeCoordinates {c c' ε : ℂ} (hε : ‖ε‖ = 1)
    (hG : ∀ v, G.toFun 1 v = c' + ε * (v - c)) (a b b' d : ℝ) (k : ℤ) :
    (twist c a b b' d k).changeCoordinates G = twist c' a b b' d k :=
  eq_of_toFun fun z v => by
    obtain ⟨u, rfl⟩ : ∃ u, G.toFun 1 u = v := ⟨_, G.right_inv 1 v⟩
    rw [PlaneMotion.changeCoordinates_toFun, G.left_inv, hG, hG]
    simp only [PlaneMotion.twist_toFun, PlaneMotion.turn, add_sub_cancel_left, norm_mul, hε,
      one_mul]
    ring

private theorem stageShift_invFun_one (v : ℂ) : stageShift.invFun 1 v = v - 1 :=
  stageShift.injective 1 (by rw [stageShift.right_inv, stageShift_toFun_one, sub_add_cancel])

private theorem shift_eq_self {z : ℝ} {q : ℂ} (h : F.toFun z (q - 1) = q - 1) :
    (F.changeCoordinates stageShift).toFun z q = q := by
  rw [PlaneMotion.changeCoordinates_toFun, stageShift_invFun_one, h, stageShift_toFun_one,
    sub_add_cancel]

/-- The narrow twist shifted by `1` is the clasp of the two outer slots turned about. -/
private theorem claspMotion_halfTurn (i : ℕ) :
    (claspMotion i).changeCoordinates (halfTurn (i + 3)) =
      narrowTwist.changeCoordinates stageShift := by
  rw [narrowTwist, claspMotion,
    twist_changeCoordinates (c' := ((5 / 4 : ℝ) : ℂ)) (ε := -1) (by simp) (fun v => ?_),
    twist_changeCoordinates (G := stageShift) (c' := ((5 / 4 : ℝ) : ℂ)) (ε := 1) (by simp)
      (fun v => ?_)]
  · rw [stageShift_toFun_one]
    push_cast
    ring
  · rw [PlaneMotion.halfTurn_toFun_one]
    apply Complex.ext <;> simp [PlaneMotion.middle]
    ring

private theorem stageWord_zero (pos : Bool) : stageWord pos 0 =
    if pos then narrowTwist.changeCoordinates stageShift
      else (narrowTwist.changeCoordinates stageShift).symm := by
  cases pos
  · rw [if_neg Bool.false_ne_true, stageWord, stageMotion, if_neg Bool.false_ne_true,
      symm_changeCoordinates, claspMotion_halfTurn]
  · rw [if_pos rfl, stageWord, stageMotion, if_pos rfl, claspMotion_halfTurn]

/-- A stage is the inverse commutator of the one before, shifted, with the shifted narrow twist. -/
private theorem stageWord_succ (pos : Bool) (n : ℕ) : stageWord pos (n + 1) =
    (((stageWord pos n).changeCoordinates stageShift).commutator
      (narrowTwist.changeCoordinates stageShift)).symm := by
  have hS : (stageWord pos n).changeCoordinates stageShift =
      (stageMotion pos n).changeCoordinates (halfTurn (((n + 1 : ℕ) : ℝ) + 3)) :=
    eq_of_toFun fun z v => by
      rw [stageWord, PlaneMotion.changeCoordinates_changeCoordinates]
      refine congrFun (congrFun (PlaneMotion.changeCoordinates_toFun_congr (K := univ)
        (fun _ u hu => absurd (mem_univ u) hu) fun u _ => ?_) z) v
      rw [PlaneMotion.trans_toFun_one, stageShift_toFun_one, PlaneMotion.halfTurn_toFun_one,
        PlaneMotion.halfTurn_toFun_one]
      push_cast
      ring
  rw [hS, ← claspMotion_halfTurn (n + 1), ← commutator_changeCoordinates,
    ← symm_changeCoordinates]
  rfl

/-! ### Where the motions act -/

/-- The part of the plane over which the motion of a stage acts, seen from the leaf. -/
private def wordArea (n : ℕ) : Set ℂ :=
  {w | w.re ∈ Icc (3 / 10 : ℝ) (n + 9 / 4) ∧ w.im ∈ Icc (-19 / 20 : ℝ) (19 / 20)}

/-- The plane near the twists, off the disc of the leaf and the axis of its bundles. -/
private def layerRoom (m : ℕ) : Set ℂ :=
  stageWindow m \ {w | w.re ∈ Icc (-2 : ℝ) (1 / 8) ∧ w.im ∈ Icc (0 : ℝ) 6}

/-- The strip of the side segment without its upper edge. -/
private def sideRoom (m : ℕ) : Set ℂ := sideStrip m \ {w | 1 ≤ w.im}

private theorem supportedIn_stageWord (pos : Bool) (n : ℕ) :
    (stageWord pos n).SupportedIn (wordArea n) :=
  ((PlaneMotion.supportedIn_stageMotion pos n).changeCoordinates _).mono <| by
    rintro _ ⟨w, ⟨⟨a, b⟩, c, d⟩, rfl⟩
    rw [PlaneMotion.halfTurn_toFun_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

private theorem stageWord_rest (pos : Bool) {n : ℕ} {q : ℂ} (h : q.re ≤ 1 / 4) (z : ℝ) :
    (stageWord pos n).toFun z q = q :=
  supportedIn_stageWord pos n z q fun hm => by linarith [hm.1.1]

private theorem stageWord_toFun_one (pos : Bool) (n p : ℕ) :
    (stageWord pos n).toFun 1 (slotPoint p) = slotPoint p := by
  by_cases hp : p < n + 2
  · have e : (halfTurn ((n : ℝ) + 3)).invFun 1 (slotPoint p) = slotPoint (n + 1 - p) := by
      rw [PlaneMotion.halfTurn_invFun_one]
      apply Complex.ext <;> simp [slotPoint, Nat.cast_sub (show p ≤ n + 1 by omega)]
      ring
    rw [stageWord, PlaneMotion.changeCoordinates_toFun, e, PlaneMotion.stageMotion_toFun_one, ← e,
      PlaneMotion.right_inv]
  · refine supportedIn_stageWord pos n 1 _ fun hm => ?_
    have hp' : (n : ℝ) + 2 ≤ p := by exact_mod_cast not_lt.1 hp
    have := hm.1.2
    simp only [slotPoint] at this
    linarith

private theorem wideTwist_rest {q : ℂ}
    (h : q.re ∈ Icc (-2 : ℝ) (1 / 8) ∧ |q.im| ≤ 6 ∨ q.im ≤ -200 ∨ 2 ≤ q.re) (z : ℝ) :
    wideTwist.toFun z q = q := by
  rcases h with ⟨a, c⟩ | h | h
  · exact wideTwist_fixed a c z
  · exact wideTwist_toFun_eq_self (.inr (by nlinarith)) z
  · exact wideTwist_toFun_eq_self (.inr (by nlinarith)) z

private theorem narrowTwist_rest {q : ℂ}
    (h : q.re = 0 ∧ |q.im| ≤ 1 / 16 ∨ 1 ≤ |q.im| ∨ 2 ≤ q.re ∨ q.re ≤ -3 / 4) (z : ℝ) :
    narrowTwist.toFun z q = q :=
  narrowTwist_toFun_eq_self (by
    rcases h with ⟨a, c⟩ | h | h | h
    · exact .inl (by rw [a]; nlinarith [sq_abs q.im, abs_nonneg q.im])
    · exact .inr (by nlinarith [sq_abs q.im, sq_nonneg (q.re - 1 / 4)])
    · exact .inr (by nlinarith [sq_nonneg q.im])
    · exact .inr (by nlinarith [sq_nonneg q.im])) z

private theorem supportedIn_wideTwist {m : ℕ} (hm : 1 ≤ m) :
    wideTwist.SupportedIn (layerRoom m) := fun z q hq => by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hne
  refine hq ⟨?_, fun ⟨a, b⟩ => hne (wideTwist_fixed a (abs_le.2 ⟨by linarith [b.1], b.2⟩) z)⟩
  have h : ¬ (401 / 4) ^ 2 ≤ (q.re + 99) ^ 2 + q.im ^ 2 := fun h =>
    hne (wideTwist_toFun_eq_self (.inr h) z)
  have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 401 / 4)
    (show (q.re + 99) ^ 2 < (401 / 4) ^ 2 by nlinarith [sq_nonneg q.im]) (by norm_num))
  have hy := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 401 / 4)
    (show q.im ^ 2 < (401 / 4) ^ 2 by nlinarith [sq_nonneg (q.re + 99)]) (by norm_num))
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩

private theorem supportedIn_narrowTwist {m : ℕ} (hm : 1 ≤ m) :
    narrowTwist.SupportedIn (sideRoom m) := fun z q hq => by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hne
  have h : ¬ 9 / 10 ≤ (q.re - 1 / 4) ^ 2 + q.im ^ 2 := fun h =>
    hne (narrowTwist_toFun_eq_self (.inr h) z)
  have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 19 / 20)
    (show (q.re - 1 / 4) ^ 2 < (19 / 20) ^ 2 by nlinarith [sq_nonneg q.im]) (by norm_num))
  have hy := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 19 / 20)
    (show q.im ^ 2 < (19 / 20) ^ 2 by nlinarith [sq_nonneg (q.re - 1 / 4)]) (by norm_num))
  exact hq ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩,
    fun h1 => by linarith [hy.2, h1.out]⟩

private theorem supportedIn_twists_west :
    wideTwist.SupportedIn {w | w.re ≤ 5 / 4} ∧ narrowTwist.SupportedIn {w | w.re ≤ 5 / 4} := by
  constructor <;> intro z q hq <;> have hq' : 5 / 4 < q.re := not_le.1 hq
  · exact wideTwist_toFun_eq_self (.inr (by nlinarith [sq_nonneg q.im])) z
  · exact narrowTwist_toFun_eq_self (.inr (by nlinarith [sq_nonneg q.im])) z

private theorem supportedIn_shifted (pos : Bool) (n : ℕ) :
    ((stageWord pos n).changeCoordinates stageShift).SupportedIn {w | 13 / 10 ≤ w.re} :=
  fun z q hq => shift_eq_self (supportedIn_stageWord pos n z _ fun hm => hq <| by
    have := hm.1.1
    simp at this
    show (13 / 10 : ℝ) ≤ q.re
    linarith)

private theorem supportedIn_cc {A D : Set ℂ} (hF : F.SupportedIn A) (hAD : A ⊆ D)
    (hG : G.SupportedIn D) : (F.changeCoordinates G).SupportedIn D :=
  ((hF.mono hAD).changeCoordinates G).mono <| by
    rintro _ ⟨w, hw, rfl⟩
    exact hG.mem 1 hw

private theorem wordArea_subset (n : ℕ) :
    wordArea n ⊆ layerRoom (n + 2) ∧ wordArea n ⊆ sideRoom (n + 2) := by
  refine ⟨fun w ⟨⟨a, b⟩, c, d⟩ => ⟨⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩,
      fun h => by linarith [h.1.2]⟩,
    fun w ⟨⟨a, b⟩, c, d⟩ => ⟨⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩,
      fun h => by linarith [h.out]⟩⟩ <;> push_cast <;> linarith

private theorem rooms_subset (m : ℕ) :
    layerRoom m ⊆ stageWindow m \ leafPlan ∧ sideRoom m ⊆ stageWindow m \ leafPlan := by
  constructor
  · rintro w ⟨hw, h⟩
    exact ⟨hw, fun ⟨hx, hy⟩ => h ⟨hx, by linarith [hy.1], hy.2⟩⟩
  · rintro w ⟨⟨⟨a, b⟩, c, d⟩, h⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun hp => h hp.2.1⟩

/-! ### The points of the stage and the classes of motions there -/

/-- The slots, the points that the bundles pass, the side segment and points far to the south. -/
private def IsStagePoint (q : ℂ) : Prop :=
  (∃ p, q = slotPoint p) ∨
    q.re ≤ 1 / 8 ∧ (-2 ≤ q.re ∧ q.im ∈ Icc (1 : ℝ) 6 ∨ q.re = 0 ∧ |q.im| ≤ 1 / 16 ∨ q.im ≤ -200)

private theorem isStagePoint_slot {m : ℕ} {q : ℂ} (hq : q ∈ slots m) : IsStagePoint q := by
  obtain ⟨p, rfl⟩ := hq
  exact .inl ⟨p, rfl⟩

private theorem twists_back {q : ℂ} (h : IsStagePoint q) :
    wideTwist.toFun 1 q = q ∧ narrowTwist.toFun 1 q = q := by
  rcases h with ⟨p, rfl⟩ | ⟨a, ⟨b, c⟩ | ⟨b, c⟩ | b⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [show slotPoint 0 = 1 by apply Complex.ext <;> simp [slotPoint]]
      exact twists_toFun_one_one
    · have h2 : 2 ≤ (slotPoint p).re := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp
        simp only [slotPoint]
        linarith
      exact ⟨wideTwist_rest (.inr (.inr h2)) 1, narrowTwist_rest (.inr (.inr (.inl h2))) 1⟩
  · exact ⟨wideTwist_rest (.inl ⟨⟨b, a⟩, abs_le.2 ⟨by linarith [c.1], c.2⟩⟩) 1,
      narrowTwist_rest (.inr (.inl (c.1.trans (le_abs_self _)))) 1⟩
  · exact ⟨wideTwist_rest (.inl ⟨⟨by linarith, a⟩, c.trans (by norm_num)⟩) 1,
      narrowTwist_rest (.inl ⟨b, c⟩) 1⟩
  · exact ⟨wideTwist_rest (.inr (.inl b)) 1,
      narrowTwist_rest (.inr (.inl (le_abs.2 (.inr (by linarith))))) 1⟩

private theorem stageWord_back (pos : Bool) (n : ℕ) {q : ℂ} (h : IsStagePoint q) :
    (stageWord pos n).toFun 1 q = q := by
  rcases h with ⟨p, rfl⟩ | ⟨a, -⟩
  exacts [stageWord_toFun_one pos n p, stageWord_rest pos (by linarith) 1]

/-- The shifted narrow twist and shifted stage bring the points back. -/
private theorem shifted_back (pos : Bool) (n : ℕ) {q : ℂ} (h : IsStagePoint q) :
    ((stageWord pos n).changeCoordinates stageShift).toFun 1 q = q ∧
      (narrowTwist.changeCoordinates stageShift).toFun 1 q = q := by
  rcases h with ⟨p, rfl⟩ | ⟨a, -⟩
  · rcases p with _ | p
    · have e : slotPoint 0 - 1 = 0 := by apply Complex.ext <;> simp [slotPoint]
      exact ⟨shift_eq_self (by rw [e]; exact stageWord_rest pos (by norm_num) 1),
        shift_eq_self (by rw [e]; exact narrowTwist_rest (.inl (by simp)) 1)⟩
    · have e : slotPoint (p + 1) - 1 = slotPoint p := by
        apply Complex.ext <;> simp [slotPoint]
      exact ⟨shift_eq_self (by rw [e]; exact stageWord_toFun_one pos n p),
        shift_eq_self (by rw [e]; exact (twists_back (.inl ⟨p, rfl⟩)).2)⟩
  · exact ⟨shift_eq_self (stageWord_rest pos (by simp; linarith) 1),
      shift_eq_self (narrowTwist_rest (.inr (.inr (.inr (by simp; linarith)))) 1)⟩

variable {P : Set ℂ}

/-- On `P` the motion has the class `x`. -/
private def HasClass (P : Set ℂ) (F : PlaneMotion) (x : TrackGroup (subset_univ P)) : Prop :=
  ∃ h : IsTracks univ P F.tracks, TrackGroup.mk h = x

private theorem supportedIn_univ (F : PlaneMotion) : F.SupportedIn univ :=
  fun _ v hv => absurd (mem_univ v) hv

private theorem exists_hasClass (h : ∀ q ∈ P, F.toFun 1 q = q) : ∃ x, HasClass P F x :=
  ⟨_, PlaneMotion.isTracks_tracks (supportedIn_univ F) (subset_univ P) h, rfl⟩

namespace HasClass

variable {x y : TrackGroup (subset_univ P)}

private theorem toFun_one (hx : HasClass P F x) {q : ℂ} (hq : q ∈ P) : F.toFun 1 q = q :=
  TrackGroup.toFun_one hx.1 hq

private theorem symm (hx : HasClass P F x) : HasClass P F.symm x⁻¹ := by
  obtain ⟨h, rfl⟩ := hx
  have h' : IsTracks univ P F.symm.tracks :=
    PlaneMotion.isTracks_tracks (supportedIn_univ _) (subset_univ P) fun q hq => by
      rw [PlaneMotion.symm_toFun_one, PlaneMotion.invFun_one_eq_self (TrackGroup.toFun_one h hq)]
  exact ⟨h', TrackGroup.mk_symm h h'⟩

private theorem trans (hx : HasClass P F x) (hy : HasClass P G y) :
    HasClass P (F.trans G) (x * y) := by
  obtain ⟨hF, rfl⟩ := hx
  obtain ⟨hG, rfl⟩ := hy
  have h : IsTracks univ P (F.trans G).tracks :=
    PlaneMotion.isTracks_tracks (supportedIn_univ _) (subset_univ P) fun q hq => by
      rw [PlaneMotion.trans_toFun_one, TrackGroup.toFun_one hF hq, TrackGroup.toFun_one hG hq]
  exact ⟨h, TrackGroup.mk_trans hF hG h⟩

private theorem changeCoordinates (hx : HasClass P F x) (hy : HasClass P G y) :
    HasClass P (F.changeCoordinates G) (y⁻¹ * x * y) := by
  obtain ⟨hF, rfl⟩ := hx
  obtain ⟨hG, rfl⟩ := hy
  have h := hF.changeCoordinates (supportedIn_univ G) fun q hq => TrackGroup.toFun_one hG hq
  exact ⟨h, TrackGroup.mk_changeCoordinates hF hG (supportedIn_univ F) (supportedIn_univ G) h⟩

private theorem commutator (hx : HasClass P F x) (hy : HasClass P G y) :
    HasClass P (F.commutator G) ⁅y⁻¹, x⁻¹⁆ := by
  obtain ⟨h, -⟩ := ((hy.symm.trans hx.symm).trans hy).trans hx
  obtain ⟨hF, rfl⟩ := hx
  obtain ⟨hG, rfl⟩ := hy
  exact ⟨h, TrackGroup.mk_commutator hF hG h⟩

private theorem homotopic (hx : HasClass P F x) (hy : HasClass P G y) (e : x = y) :
    Homotopic univ P F.tracks G.tracks :=
  (TrackGroup.mk_eq_mk (hS := subset_univ P) hx.1 hy.1).1 ((hx.2.trans e).trans hy.2.symm)

private theorem commute {K L : Set ℂ} (hx : HasClass P F x) (hy : HasClass P G y)
    (hF : F.SupportedIn K) (hG : G.SupportedIn L) (hd : Disjoint K L) : Commute x y := by
  obtain ⟨hF', rfl⟩ := hx
  obtain ⟨hG', rfl⟩ := hy
  exact TrackGroup.mk_comm_of_disjoint hF' hG' hF hG hd

/-- The class of the two layers of a tree that grows, in their new form. -/
private theorem layerForm {G₁ G₂ : PlaneMotion} {a b g₁ g₂ : TrackGroup (subset_univ P)}
    (ha : HasClass P wideTwist a) (hb : HasClass P narrowTwist b)
    (h₁ : HasClass P (G₁.changeCoordinates stageShift) g₁)
    (h₂ : HasClass P (G₂.changeCoordinates stageShift) g₂) :
    HasClass P (Clasper.layerForm G₁ G₂)
      (a⁻¹ * (g₁ * ((b * a⁻¹)⁻¹ * g₂ * (b * a⁻¹))) * a) :=
  (h₁.trans (h₂.changeCoordinates (hb.trans ha.symm))).changeCoordinates ha

/-- The class of a motion in the form of a stage. -/
private theorem stageForm {a b : TrackGroup (subset_univ P)} (ha : HasClass P wideTwist a)
    (hb : HasClass P narrowTwist b) (hx : HasClass P F x) :
    HasClass P (Clasper.stageForm F) (a⁻¹ * x⁻¹ * a * (b⁻¹ * x * b)) :=
  (hx.symm.changeCoordinates ha).trans (hx.changeCoordinates hb)

end HasClass

private theorem stageForm_back (pos : Bool) (n : ℕ) {q : ℂ} (h : IsStagePoint q) :
    (stageForm (stageWord pos n)).toFun 1 q = q := by
  obtain ⟨a, ha⟩ := exists_hasClass (P := {q}) (F := wideTwist) (by simpa using (twists_back h).1)
  obtain ⟨b, hb⟩ := exists_hasClass (P := {q}) (F := narrowTwist) (by simpa using (twists_back h).2)
  obtain ⟨x, hx⟩ := exists_hasClass (P := {q}) (F := stageWord pos n)
    (by simpa using stageWord_back pos n h)
  exact (ha.stageForm hb hx).toFun_one rfl

/-- Over the point on the second axis the wide twist is the narrow one seen from there. -/
private theorem exists_hasClass_drop {m : ℕ} {yp : ℝ} (hyp : yp ∈ Ioo (2 : ℝ) 6) {R : Set ℂ}
    (hR : ∀ q ∈ R, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) :
    ∃ a : TrackGroup (subset_univ (insert ⟨0, yp⟩ (slots m) ∪ R)),
      HasClass _ wideTwist a ∧ HasClass _ (narrowTwist.changeCoordinates (stemDrop yp).symm) a := by
  have h : Homotopic univ (insert ⟨0, yp⟩ (slots m) ∪ R) wideTwist.tracks
      (narrowTwist.changeCoordinates (stemDrop yp).symm).tracks := by
    refine homotopic_wideTwist_narrowTwist convex_univ (subset_univ _) (subset_univ _)
      ⟨by linarith [hyp.1], hyp.2⟩ ?_
    rintro q ((rfl | ⟨⟨p, hp⟩, rfl⟩) | hq)
    · exact .inr (.inr (.inl rfl))
    · rcases p with _ | p
      · exact .inl (by apply Complex.ext <;> simp [slotPoint])
      · refine .inr (.inl ⟨?_, rfl⟩)
        simp only [slotPoint]
        push_cast
        linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)]
    · exact .inr (.inr (.inr (hR q hq)))
  exact ⟨_, ⟨h.left, rfl⟩, ⟨h.right, ((TrackGroup.mk_eq_mk _ _).2 h).symm⟩⟩

private theorem isStagePoint_drop {m : ℕ} {yp : ℝ} (hyp : yp ∈ Ioo (2 : ℝ) 6) {R : Set ℂ}
    (hR : ∀ q ∈ R, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) {q : ℂ}
    (hq : q ∈ insert ⟨0, yp⟩ (slots m) ∪ R) : IsStagePoint q := by
  obtain (rfl | hq) | hq := hq
  · exact .inr ⟨by norm_num, .inl ⟨by norm_num, by linarith [hyp.1], hyp.2.le⟩⟩
  · exact isStagePoint_slot hq
  · exact .inr ⟨by linarith [(hR q hq).1.2], .inr (.inr (hR q hq).2)⟩

private theorem stageWord_drop (pos : Bool) (n : ℕ) (yp : ℝ) :
    (stageWord pos n).changeCoordinates (stemDrop yp).symm = stageWord pos n :=
  eq_of_toFun fun z v => by
    have e := PlaneMotion.changeCoordinates_toFun_congr (G := (stemDrop yp).symm)
      (H := PlaneMotion.refl) (supportedIn_stageWord pos n) fun w hw => by
        rw [PlaneMotion.refl_toFun, PlaneMotion.symm_toFun_one]
        refine PlaneMotion.invFun_one_eq_self (PlaneMotion.shearIm_toFun_of_eq_zero _ _ ?_)
        rw [PlaneMotion.stemBump_of_le_abs (le_abs.2 (.inl (by linarith [hw.1.1]))), mul_zero]
    rw [e]
    rfl

/-! ### The induction -/

/-- A tree that realises two layers gives a stage when they agree over the second axis and their
new form has the class of that stage. -/
private theorem exists_isStage_of_layers {pos : Bool} {n : ℕ}
    {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents} {f : Fin 3 → ℝ → ℝ}
    {C : Set ℂ} {G₁ G₁' G₂ : PlaneMotion}
    (h : Realises T v f C (slots (n + 1)) (G₁.trans G₂)) (hdeg : T.treeDegree = n + 1)
    (hleaf : IsStageLeaf f) (hwin : stageWindow (n + 1) ⊆ C) {K : Knot} {m' : ℕ}
    (hm' : n + 2 ≤ m') (hK : MeetsInLines K (PlaneMotion.rect m') (slots m'))
    (hG₁ : G₁.SupportedIn (layerRoom (n + 1))) (hG₁' : G₁'.SupportedIn (sideRoom (n + 1)))
    (hG₂ : G₂.SupportedIn (sideRoom (n + 1))) (h0' : G₁'.toFun 1 0 = 0)
    (h0 : ∀ z, G₂.toFun z 0 = 0)
    (hback : ∀ q, IsStagePoint q →
      G₁.toFun 1 q = q ∧ G₁'.toFun 1 q = q ∧ G₂.toFun 1 q = q)
    (hfirst : ∀ yp ∈ Ioo (2 : ℝ) 6, ∀ R : Set ℂ,
      (∀ q ∈ R, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) →
      ∃ x, HasClass (insert ⟨0, yp⟩ (slots (n + 1)) ∪ R) G₁ x ∧
        HasClass _ (G₁'.changeCoordinates (stemDrop yp).symm) x)
    (hlayer : ∀ P : Set ℂ, (∀ q ∈ P, IsStagePoint q) →
      ∃ x : TrackGroup (subset_univ P), HasClass P (layerForm G₁' G₂) x ∧
        HasClass P (stageForm (stageWord pos n)) x) :
    ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
      (f : Fin 3 → ℝ → ℝ) (C : Set ℂ), IsStage pos n T v f C := by
  obtain ⟨K₀, hK₀, -⟩ := hK.exists_firstSlots (m := n + 1) (by omega) h.upright.isCompact
    fun q hq => by
      obtain ⟨a, b, c⟩ := re_of_mem_slots hq
      exact interior_mono hwin (mem_interior_stageWindow ⟨by linarith, by linarith⟩
        (by rw [c]; norm_num))
  have hslot : ∀ q ∈ slots (n + 1), IsStagePoint q := fun q => isStagePoint_slot
  have h2 : 1 ≤ n + 2 := by omega
  have hF : (stageForm (stageWord pos n)).SupportedIn (stageWindow (n + 2) \ leafPlan) :=
    ((supportedIn_cc (supportedIn_stageWord pos n).symm (wordArea_subset n).1
        (supportedIn_wideTwist h2)).mono (rooms_subset _).1).trans
      ((supportedIn_cc (supportedIn_stageWord pos n) (wordArea_subset n).2
        (supportedIn_narrowTwist h2)).mono (rooms_subset _).2)
  obtain ⟨T', v', f', C', hdeg', hleaf', hwin', h'⟩ := h.exists_stageGrow hleaf hwin hK₀
    (hG₁.mono fun w hw => ⟨hw.1, fun hz => hw.2 ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩⟩)
    (hG₁'.mono sdiff_subset) (hG₂.mono sdiff_subset) h0
    (fun q hq => (hback q (hslot q hq)).1) (fun q hq => (hback q (hslot q hq)).2.1) h0'
    (fun q hq => (hback q (hslot q hq)).2.2)
    (fun yp hyp R hR _ => by
      obtain ⟨x, hx, hx'⟩ := hfirst yp hyp R hR
      exact hx.homotopic hx' rfl)
    (F := stageForm (stageWord pos n)) hF
    (fun w hw hw' => stageForm_back pos n (.inr ⟨by rw [hw]; norm_num, .inr (.inl ⟨hw, hw'⟩)⟩))
    (fun q hq => stageForm_back pos n (isStagePoint_slot hq))
    fun R Q hR hQ _ => by
      obtain ⟨x, hx, hx'⟩ := hlayer (slots (n + 1 + 1) ∪ R ∪ Q) <| by
        rintro q ((hq | hq) | hq)
        · exact isStagePoint_slot hq
        · obtain ⟨a, b⟩ := hR q hq
          exact .inr ⟨(abs_le.1 a).2, .inl ⟨by linarith [(abs_le.1 a).1], by rw [b]; norm_num⟩⟩
        · obtain ⟨a, b⟩ := hQ q hq
          exact .inr ⟨by rw [a]; norm_num, .inr (.inl ⟨a, b⟩)⟩
      exact hx.homotopic hx' rfl
  exact ⟨T', v', f', C', h', hleaf', hwin', hdeg'.trans (by rw [hdeg])⟩

/-- The chord in standard position grows to the first stage. -/
private theorem exists_isStage_zero (pos : Bool) {K : Knot} {m' : ℕ} (hm' : 2 ≤ m')
    (hK : MeetsInLines K (PlaneMotion.rect m') (slots m')) :
    ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
      (f : Fin 3 → ℝ → ℝ) (C : Set ℂ), IsStage pos 0 T v f C := by
  obtain ⟨T, v, f, C, hdeg, hleaf, hwin, -, h⟩ := exists_stageChord (!pos)
  have hn := supportedIn_narrowTwist (m := 0 + 1) le_rfl
  have hw := supportedIn_wideTwist (m := 0 + 1) le_rfl
  have hn0 : ∀ z, narrowTwist.toFun z 0 = 0 := fun z =>
    narrowTwist_rest (.inl ⟨rfl, by norm_num⟩) z
  cases pos
  · refine exists_isStage_of_layers (G₁ := wideTwist) (G₁' := narrowTwist)
      (G₂ := narrowTwist.symm) h hdeg hleaf hwin hm' hK hw hn hn.symm (hn0 1)
      (fun z => by rw [PlaneMotion.symm_toFun, PlaneMotion.invFun_one_eq_self (hn0 1), hn0])
      (fun q hq => ⟨(twists_back hq).1, (twists_back hq).2, by
        rw [PlaneMotion.symm_toFun_one, PlaneMotion.invFun_one_eq_self (twists_back hq).2]⟩)
      (fun yp hyp R hR => exists_hasClass_drop hyp hR) fun P hP => ?_
    obtain ⟨a, ha⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).1
    obtain ⟨b, hb⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).2
    obtain ⟨c, hc⟩ := exists_hasClass fun q hq => (shifted_back true 0 (hP q hq)).2
    refine ⟨_, ha.layerForm hb hc (by rw [symm_changeCoordinates]; exact hc.symm), ?_⟩
    have := ha.stageForm hb hc.symm
    rw [stageWord_zero, if_neg Bool.false_ne_true]
    convert this using 1
    group
  · refine exists_isStage_of_layers (G₁ := wideTwist.symm) (G₁' := narrowTwist.symm)
      (G₂ := narrowTwist) h hdeg hleaf hwin hm' hK hw.symm hn.symm hn
      (by rw [PlaneMotion.symm_toFun_one, PlaneMotion.invFun_one_eq_self (hn0 1)]) hn0
      (fun q hq => ⟨by
          rw [PlaneMotion.symm_toFun_one, PlaneMotion.invFun_one_eq_self (twists_back hq).1], by
          rw [PlaneMotion.symm_toFun_one, PlaneMotion.invFun_one_eq_self (twists_back hq).2],
        (twists_back hq).2⟩)
      (fun yp hyp R hR => ?_) fun P hP => ?_
    · obtain ⟨a, ha, hb⟩ := exists_hasClass_drop (m := 0 + 1) hyp hR
      exact ⟨a⁻¹, ha.symm, by rw [symm_changeCoordinates]; exact hb.symm⟩
    obtain ⟨a, ha⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).1
    obtain ⟨b, hb⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).2
    obtain ⟨c, hc⟩ := exists_hasClass fun q hq => (shifted_back true 0 (hP q hq)).2
    refine ⟨_, ha.layerForm hb (by rw [symm_changeCoordinates]; exact hc.symm) hc, ?_⟩
    have := ha.stageForm hb hc
    rw [stageWord_zero, if_pos rfl]
    convert this using 1
    group

/-- A tree for one stage grows to one for the next. -/
private theorem IsStage.exists_succ {pos : Bool} {n : ℕ}
    {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents} {f : Fin 3 → ℝ → ℝ}
    {C : Set ℂ} (h : IsStage pos n T v f C) {K : Knot} {m' : ℕ} (hm' : n + 3 ≤ m')
    (hK : MeetsInLines K (PlaneMotion.rect m') (slots m')) :
    ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
      (f : Fin 3 → ℝ → ℝ) (C : Set ℂ), IsStage pos (n + 1) T v f C := by
  set X := stageWord pos n
  have hX : X.SupportedIn (wordArea n) := supportedIn_stageWord pos n
  have h2 : 1 ≤ n + 2 := by omega
  have hn0 : narrowTwist.invFun 1 0 = 0 :=
    PlaneMotion.invFun_one_eq_self (narrowTwist_rest (.inl ⟨rfl, by norm_num⟩) 1)
  have h0 : ∀ {G : PlaneMotion}, G.SupportedIn (wordArea n) → ∀ z,
      (G.changeCoordinates narrowTwist).toFun z 0 = 0 := fun {G} hG z => by
    rw [PlaneMotion.changeCoordinates_toFun, hn0, hG z 0 fun hm => by
      have := hm.1.1
      norm_num at this]
    exact narrowTwist_rest (.inl ⟨rfl, by norm_num⟩) 1
  refine exists_isStage_of_layers (n := n + 1) (G₁ := X.symm.changeCoordinates wideTwist)
    (G₁' := X.symm.changeCoordinates narrowTwist) (G₂ := X.changeCoordinates narrowTwist)
    h.realises h.degree h.leaf h.window hm' hK
    (supportedIn_cc hX.symm (wordArea_subset n).1 (supportedIn_wideTwist h2))
    (supportedIn_cc hX.symm (wordArea_subset n).2 (supportedIn_narrowTwist h2))
    (supportedIn_cc hX (wordArea_subset n).2 (supportedIn_narrowTwist h2))
    (h0 hX.symm 1) (h0 hX) (fun q hq => ?_) (fun yp hyp R hR => ?_) fun P hP => ?_
  · obtain ⟨a, ha⟩ := exists_hasClass (P := {q}) (F := wideTwist)
      (by simpa using (twists_back hq).1)
    obtain ⟨b, hb⟩ := exists_hasClass (P := {q}) (F := narrowTwist)
      (by simpa using (twists_back hq).2)
    obtain ⟨x, hx⟩ := exists_hasClass (P := {q}) (F := X) (by simpa using stageWord_back pos n hq)
    exact ⟨(hx.symm.changeCoordinates ha).toFun_one rfl,
      (hx.symm.changeCoordinates hb).toFun_one rfl, (hx.changeCoordinates hb).toFun_one rfl⟩
  · obtain ⟨a, ha, ha'⟩ := exists_hasClass_drop (m := n + 1 + 1) hyp hR
    obtain ⟨x, hx⟩ := exists_hasClass (F := X) fun q hq =>
      stageWord_back pos n (isStagePoint_drop hyp hR hq)
    refine ⟨_, hx.symm.changeCoordinates ha, ?_⟩
    rw [changeCoordinates_distrib, symm_changeCoordinates, stageWord_drop]
    exact hx.symm.changeCoordinates ha'
  · obtain ⟨a, ha⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).1
    obtain ⟨b, hb⟩ := exists_hasClass fun q hq => (twists_back (hP q hq)).2
    obtain ⟨y, hy⟩ := exists_hasClass fun q hq => (shifted_back pos n (hP q hq)).1
    obtain ⟨c, hc⟩ := exists_hasClass fun q hq => (shifted_back pos n (hP q hq)).2
    have h₁ : HasClass P ((X.symm.changeCoordinates narrowTwist).changeCoordinates stageShift)
        (c⁻¹ * y⁻¹ * c) := by
      rw [changeCoordinates_distrib, symm_changeCoordinates]
      exact hy.symm.changeCoordinates hc
    have h₂ : HasClass P ((X.changeCoordinates narrowTwist).changeCoordinates stageShift)
        (c⁻¹ * y * c) := by
      rw [changeCoordinates_distrib]
      exact hy.changeCoordinates hc
    refine ⟨_, ha.layerForm hb h₁ h₂, ?_⟩
    have := ha.stageForm hb (hy.commutator hc).symm
    rw [← stageWord_succ] at this
    convert this using 1
    have hd : Disjoint {w : ℂ | 13 / 10 ≤ w.re} {w : ℂ | w.re ≤ 5 / 4} :=
      disjoint_left.2 fun w hw hw' => by linarith [hw.out, hw'.out]
    have hya := hy.commute ha (supportedIn_shifted pos n) supportedIn_twists_west.1 hd
    have hyb := hy.commute hb (supportedIn_shifted pos n) supportedIn_twists_west.2 hd
    have hab : y * (a * b⁻¹) * y⁻¹ = a * b⁻¹ := by
      rw [(hya.mul_right hyb.inv_right).eq, mul_inv_cancel_right]
    calc a⁻¹ * (c⁻¹ * y⁻¹ * c * ((b * a⁻¹)⁻¹ * (c⁻¹ * y * c) * (b * a⁻¹))) * a
        = a⁻¹ * c⁻¹ * y⁻¹ * c * (a * b⁻¹) * c⁻¹ * y * c * b := by group
      _ = a⁻¹ * c⁻¹ * y⁻¹ * c * (y * (a * b⁻¹) * y⁻¹) * c⁻¹ * y * c * b := by rw [hab]
      _ = _ := by rw [commutatorElement_def]; group

/-- In every degree from two on there is a tree in standard position that realises the motion of
the stage, over any knot with enough lines. -/
theorem exists_isStage (pos : Bool) (n : ℕ) {K : Knot}
    (hK : MeetsInLines K (PlaneMotion.rect (n + 3)) (slots (n + 3))) :
    ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
      (f : Fin 3 → ℝ → ℝ) (C : Set ℂ), IsStage pos n T v f C := by
  suffices ∀ k m', k + 2 ≤ m' → MeetsInLines K (PlaneMotion.rect m') (slots m') →
      ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
        (f : Fin 3 → ℝ → ℝ) (C : Set ℂ), IsStage pos k T v f C from
    this n (n + 3) (by omega) hK
  intro k
  induction k with
  | zero => exact fun m' hm' hK => exists_isStage_zero pos hm' hK
  | succ k ih =>
    intro m' hm' hK
    obtain ⟨T, v, f, C, h⟩ := ih m' (by omega) hK
    exact h.exists_succ hm' hK

end Canon.Clasper
