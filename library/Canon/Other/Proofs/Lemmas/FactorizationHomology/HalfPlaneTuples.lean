import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.Topology.GroupoidGeneration
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Paths of tuples of distinct points of the upper half plane

The half turn of two neighbours in the standard tuple of an order is one of the two ways past each
other: any path on which only these two change their comparison, the left one staying below, is
homotopic to it between paths which keep an order. So a property of paths which holds on these and
on the half turns holds on straight motions of one point among fixed others.

## Main definitions

* `Canon.HalfPlaneTuple`: tuples of distinct points of the upper half plane.
* `Canon.HalfPlaneTuple.standard`: the standard tuple of an order.
* `Canon.HalfPlaneTuple.halfTurn`: the half turn of two neighbours.

## Main results

* `Canon.HalfPlaneTuple.holdsAlong_segment`: a property at the straight motions of one point.
* `Canon.HalfPlaneTuple.holdsAlong_move`: a property at the motions of one point in a convex set.
-/

open Set Topology Complex Filter CategoryTheory
open scoped unitInterval

noncomputable section

namespace Canon

/-- Tuples of distinct points of the upper half plane. -/
abbrev HalfPlaneTuple (r : ℕ) : Type :=
  {z : Fin r → ℂ // Function.Injective z ∧ ∀ i, 0 < (z i).im}

namespace HalfPlaneTuple

variable {r : ℕ}

/-- The standard tuple of an order: the points `k + I` in that order. -/
def standard (ν : Equiv.Perm (Fin r)) : HalfPlaneTuple r :=
  ⟨fun i => ((ν.symm i : ℕ) : ℂ) + Complex.I, fun i j h => ν.symm.injective
    (Fin.ext (by exact_mod_cast add_right_cancel h)), fun i => by simp⟩

/-- The path stays in the cell of the order of its start. -/
def KeepsOrder {a b : HalfPlaneTuple r} (p : Path a b) : Prop :=
  ∀ t i j, lexKey (a.1 i) < lexKey (a.1 j) → lexKey ((p t).1 i) < lexKey ((p t).1 j)

variable (ν : Equiv.Perm (Fin r)) (m m' : Fin r)

/-- The tuples in which only the points `ν m` and `ν m'` may be out of the order `ν`, and in which
the first is not straight above the second. -/
def crossingCell : Set (Fin r → ℂ) :=
  {z | (∀ i, 0 < (z i).im) ∧ (∀ a b, a < b → ¬(a = m ∧ b = m') → (z (ν a)).re < (z (ν b)).re) ∧
    ((z (ν m)).re = (z (ν m')).re → (z (ν m)).im < (z (ν m')).im)}

variable {ν m m'}

theorem injective_of_mem_crossingCell {z : Fin r → ℂ} (hz : z ∈ crossingCell ν m m') :
    Function.Injective z := by
  intro i j h
  by_contra hij
  obtain ⟨a, rfl⟩ := ν.surjective i
  obtain ⟨b, rfl⟩ := ν.surjective j
  have hab : a ≠ b := fun e => hij (congrArg ν e)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · by_cases hp : a = m ∧ b = m'
    · exact (hz.2.2 (by rw [← hp.1, ← hp.2, h])).ne (by rw [← hp.1, ← hp.2, h])
    · exact (hz.2.1 a b hlt hp).ne (congrArg re h)
  · by_cases hp : b = m ∧ a = m'
    · exact (hz.2.2 (by rw [← hp.1, ← hp.2, h])).ne (by rw [← hp.1, ← hp.2, h])
    · exact (hz.2.1 b a hlt hp).ne (congrArg re h.symm)

/-- A tuple of a crossing cell. -/
def ofCrossingCell : C(crossingCell ν m m', HalfPlaneTuple r) :=
  ⟨fun z => ⟨z.1, injective_of_mem_crossingCell z.2, z.2.1⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The centre of a crossing cell: the two points above each other between their places. -/
def crossingCentre (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (i : Fin r) : ℂ :=
  if ν.symm i = m then ((m : ℕ) : ℂ) + 1 / 2 + Complex.I
  else if ν.symm i = m' then ((m : ℕ) : ℂ) + 1 / 2 + 2 * Complex.I
  else ((ν.symm i : ℕ) : ℂ) + Complex.I

theorem mem_crossingCell_of_re {z : Fin r → ℂ} (hm : (m' : ℕ) = m + 1) (him : ∀ i, 0 < (z i).im)
    (hre : ∀ a, a ≠ m → a ≠ m' → (z (ν a)).re = (a : ℕ))
    (hpair : ∀ a, a = m ∨ a = m' → (z (ν a)).re ∈ Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1))
    (h : (z (ν m)).re = (z (ν m')).re → (z (ν m)).im < (z (ν m')).im) :
    z ∈ crossingCell ν m m' := by
  refine ⟨him, fun a b hab hp => ?_, h⟩
  have hab' : (a : ℕ) < b := hab
  by_cases ha : a = m ∨ a = m' <;> by_cases hb : b = m ∨ b = m'
  · simp only [Fin.ext_iff] at ha hb hp
    omega
  · obtain ⟨-, hu⟩ := hpair a ha
    push Not at hb
    rw [hre b hb.1 hb.2]
    have h₁ : (m : ℕ) + 2 ≤ (b : ℕ) := by
      simp only [Fin.ext_iff, ne_eq] at ha hb
      omega
    have : ((m : ℕ) : ℝ) + 2 ≤ (b : ℕ) := by exact_mod_cast h₁
    linarith
  · obtain ⟨hl, -⟩ := hpair b hb
    push Not at ha
    rw [hre a ha.1 ha.2]
    have h₁ : (a : ℕ) + 1 ≤ (m : ℕ) := by
      simp only [Fin.ext_iff, ne_eq] at ha hb
      omega
    have : ((a : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast h₁
    linarith
  · push Not at ha hb
    rw [hre a ha.1 ha.2, hre b hb.1 hb.2]
    exact_mod_cast hab'

theorem crossingCentre_mem (hm : (m' : ℕ) = m + 1) :
    crossingCentre ν m m' ∈ crossingCell ν m m' := by
  have hne : m' ≠ m := fun e => by simp [e] at hm
  refine mem_crossingCell_of_re hm (fun i => ?_) (fun a ha ha' => ?_) (fun a ha => ?_) fun _ => ?_
  · simp only [crossingCentre]
    split_ifs <;> simp
  · simp [crossingCentre, ha, ha']
  · rcases ha with rfl | rfl <;> simp [crossingCentre, hne] <;> norm_num
  · simp [crossingCentre, hne]

theorem starConvex_crossingCell (hm : (m' : ℕ) = m + 1) :
    StarConvex ℝ (crossingCentre ν m m') (crossingCell ν m m') := by
  have hne : m' ≠ m := fun e => by simp [e] at hm
  obtain ⟨h₁, h₂, h₃⟩ := crossingCentre_mem (ν := ν) hm
  intro z hz s t hs ht hst
  simp only [crossingCell, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, add_im, add_re,
    real_smul, re_ofReal_mul, im_ofReal_mul]
  refine ⟨fun i => ?_, fun a b hab hp => ?_, fun h => ?_⟩
  · rcases hs.eq_or_lt with rfl | hs'
    · simp_all [hz.1 i]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (h₁ i)) (mul_nonneg ht (hz.1 i).le)
  · rcases hs.eq_or_lt with rfl | hs'
    · simp_all [hz.2.1 a b hab hp]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₂ a b hab hp) hs')
        (mul_le_mul_of_nonneg_left (hz.2.1 a b hab hp).le ht)
  · have he : (crossingCentre ν m m' (ν m)).re = (crossingCentre ν m m' (ν m')).re := by
      simp [crossingCentre, hne]
    rcases ht.eq_or_lt with rfl | ht'
    · simp_all
    · have hz' := hz.2.2 (mul_left_cancel₀ ht'.ne' (by rw [he] at h; linarith))
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h₃ he).le hs)
        (mul_lt_mul_of_pos_left hz' ht')

/-- Paths in one crossing cell with the same ends are homotopic. -/
theorem homotopic_of_mem_crossingCell (hm : (m' : ℕ) = m + 1) {a b : HalfPlaneTuple r}
    (p q : Path a b) (hp : ∀ t, (p t).1 ∈ crossingCell ν m m')
    (hq : ∀ t, (q t).1 ∈ crossingCell ν m m') : p.Homotopic q := by
  have := (starConvex_crossingCell (ν := ν) hm).contractibleSpace ⟨_, crossingCentre_mem hm⟩
  let lift (w : Path a b) (hw : ∀ t, (w t).1 ∈ crossingCell ν m m') :
      Path (⟨a.1, by simpa using hw 0⟩ : crossingCell ν m m') ⟨b.1, by simpa using hw 1⟩ :=
    { toFun := fun t => ⟨(w t).1, hw t⟩
      continuous_toFun := (continuous_subtype_val.comp w.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val w.source :)
      target' := Subtype.ext (congrArg Subtype.val w.target :) }
  have h := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (ofCrossingCell (ν := ν) (m := m) (m' := m'))
  exact h

/-- The height of the points in the half turn, as complex numbers relative to their middle. -/
def halfTurnOffset (t : I) : ℂ := exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I) / 2

/-- The half turn of the neighbours `ν m` and `ν m'` of the standard tuple, the left one passing
below. -/
def halfTurnPoint (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (t : I) (i : Fin r) : ℂ :=
  if ν.symm i = m then ((m : ℕ) : ℂ) + 1 / 2 + Complex.I - halfTurnOffset t
  else if ν.symm i = m' then ((m : ℕ) : ℂ) + 1 / 2 + Complex.I + halfTurnOffset t
  else ((ν.symm i : ℕ) : ℂ) + Complex.I

theorem halfTurnPoint_mem (hm : (m' : ℕ) = m + 1) (t : I) :
    halfTurnPoint ν m m' t ∈ crossingCell ν m m' := by
  have hne : m' ≠ m := fun e => by simp [e] at hm
  have hθ : Real.pi * (t : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩
  have hre : (halfTurnOffset t).re = Real.cos (Real.pi * t) / 2 := by
    simp [halfTurnOffset, exp_re]
  have him : (halfTurnOffset t).im = Real.sin (Real.pi * t) / 2 := by
    simp [halfTurnOffset, exp_im]
  have hs := Real.sin_nonneg_of_mem_Icc hθ
  have hs' := Real.sin_le_one (Real.pi * t)
  have hc := Real.abs_cos_le_one (Real.pi * t)
  rw [abs_le] at hc
  refine mem_crossingCell_of_re hm (fun i => ?_) (fun a ha ha' => ?_) (fun a ha => ?_) fun h => ?_
  · simp only [halfTurnPoint]
    split_ifs <;> simp [him] <;> linarith
  · simp [halfTurnPoint, ha, ha']
  · rcases ha with rfl | rfl <;> simp [halfTurnPoint, hne, hre] <;> constructor <;> linarith
  · simp [halfTurnPoint, hne, hre, him] at h ⊢
    have h0 : Real.cos (Real.pi * t) = 0 := by linarith
    have := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [h0] at this
    nlinarith

/-- The half turn as a path of tuples. -/
def halfTurn (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1) :
    Path (standard ν) (standard (ν * Equiv.swap m m')) where
  toFun t := ⟨halfTurnPoint ν m m' t, injective_of_mem_crossingCell (halfTurnPoint_mem hm t),
    (halfTurnPoint_mem hm t).1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    simp only [halfTurnPoint, halfTurnOffset]
    split_ifs <;> fun_prop
  source' := Subtype.ext <| funext fun i => by
    have hne : m' ≠ m := fun e => by simp [e] at hm
    simp only [halfTurnPoint, halfTurnOffset, standard]
    split_ifs with h h' <;> simp [*] <;> ring
  target' := Subtype.ext <| funext fun i => by
    have hne : m' ≠ m := fun e => by simp [e] at hm
    simp only [halfTurnPoint, halfTurnOffset, standard]
    split_ifs with h h' <;> simp [Equiv.Perm.mul_def, Equiv.swap_apply_def, *] <;> ring

/-- The real parts increase strictly in the order `ν`. -/
def StrictlyOrdered (ν : Equiv.Perm (Fin r)) (z : Fin r → ℂ) : Prop :=
  StrictMono fun a => (z (ν a)).re

theorem strictlyOrdered_standard (ν : Equiv.Perm (Fin r)) : StrictlyOrdered ν (standard ν).1 :=
  fun a b hab => by simpa [standard] using hab

theorem StrictlyOrdered.mem_crossingCell {z : Fin r → ℂ} (h : StrictlyOrdered ν z)
    (him : ∀ i, 0 < (z i).im) (hne : m < m') : z ∈ crossingCell ν m m' :=
  ⟨him, fun _ _ hab _ => h hab, fun e => absurd e (h hne).ne⟩

theorem StrictlyOrdered.mem_crossingCell_swap {z : Fin r → ℂ} (hm : (m' : ℕ) = m + 1)
    (h : StrictlyOrdered (ν * Equiv.swap m m') z) (him : ∀ i, 0 < (z i).im) :
    z ∈ crossingCell ν m m' := by
  have hne : m ≠ m' := fun e => by simp [e] at hm
  have e : ∀ a, ν a = (ν * Equiv.swap m m') (Equiv.swap m m' a) := fun a => by
    simp [Equiv.Perm.mul_def]
  refine ⟨him, fun a b hab hp => ?_, fun he => ?_⟩
  · rw [e a, e b]
    refine h ?_
    have hab' : (a : ℕ) < b := hab
    simp only [Equiv.swap_apply_def, Fin.ext_iff] at hp ⊢
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  · rw [e m, e m', Equiv.swap_apply_left, Equiv.swap_apply_right] at he
    exact absurd he (h (show m < m' from Fin.lt_def.2 (by omega))).ne'

/-- The straight path between two tuples which are strictly in one order. -/
def line {a b : HalfPlaneTuple r} (ha : StrictlyOrdered ν a.1) (hb : StrictlyOrdered ν b.1) :
    Path a b where
  toFun t := ⟨AffineMap.lineMap a.1 b.1 (t : ℝ),
    fun i j h => by
      by_contra hij
      obtain ⟨x, rfl⟩ := ν.surjective i
      obtain ⟨y, rfl⟩ := ν.surjective j
      have hxy : x ≠ y := fun e => hij (congrArg ν e)
      refine hxy ((StrictMono.injective (f := fun c => ((AffineMap.lineMap a.1 b.1 (t : ℝ) :
        Fin r → ℂ) (ν c)).re) ?_) (congrArg re h))
      intro c d hcd
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, add_re, real_smul,
        re_ofReal_mul]
      rcases t.2.1.eq_or_lt with e | e
      · simpa [← e] using ha hcd
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ha hcd).le (sub_nonneg.2 t.2.2))
          (mul_lt_mul_of_pos_left (hb hcd) e),
    fun i => by
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, add_im, real_smul,
        im_ofReal_mul]
      rcases t.2.1.eq_or_lt with e | e
      · simpa [← e] using a.2.2 i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) (a.2.2 i).le)
          (mul_pos e (b.2.2 i))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem strictlyOrdered_line {a b : HalfPlaneTuple r} (ha : StrictlyOrdered ν a.1)
    (hb : StrictlyOrdered ν b.1) (t : I) : StrictlyOrdered ν (line ha hb t).1 := fun c d hcd => by
  show ((AffineMap.lineMap a.1 b.1 (t : ℝ) : Fin r → ℂ) (ν c)).re <
    ((AffineMap.lineMap a.1 b.1 (t : ℝ) : Fin r → ℂ) (ν d)).re
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, add_re, real_smul,
    re_ofReal_mul]
  rcases t.2.1.eq_or_lt with e | e
  · simpa [← e] using ha hcd
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ha hcd).le (sub_nonneg.2 t.2.2))
      (mul_lt_mul_of_pos_left (hb hcd) e)

theorem keepsOrder_line {a b : HalfPlaneTuple r} (ha : StrictlyOrdered ν a.1)
    (hb : StrictlyOrdered ν b.1) : KeepsOrder (line ha hb) := fun t i j h => by
  obtain ⟨c, rfl⟩ := ν.surjective i
  obtain ⟨d, rfl⟩ := ν.surjective j
  refine lexKey_lt_lexKey.2 (.inl (strictlyOrdered_line ha hb t ?_))
  rcases lt_trichotomy c d with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (lexKey_lt_lexKey.2 (.inl (ha h'))))

section Property

variable {W : MorphismProperty (FundamentalGroupoid (HalfPlaneTuple r))} [W.IsMultiplicative]
  (hinv : ∀ {x y : FundamentalGroupoid (HalfPlaneTuple r)} (f : x ⟶ y),
    W f → W (Groupoid.inv f))
  (hcell : ∀ {a b : HalfPlaneTuple r} (p : Path a b), KeepsOrder p → HoldsAlong W p)
  (hturn : ∀ ν m m' hm, HoldsAlong W (halfTurn (r := r) ν m m' hm))

include hcell hturn in
omit hinv in
/-- A path in a crossing cell from one order to the other. -/
theorem holdsAlong_crossingCell (hm : (m' : ℕ) = m + 1) {a b : HalfPlaneTuple r} (p : Path a b)
    (hp : ∀ t, (p t).1 ∈ crossingCell ν m m') (ha : StrictlyOrdered ν a.1)
    (hb : StrictlyOrdered (ν * Equiv.swap m m') b.1) : HoldsAlong W p := by
  let l₁ := line ha (strictlyOrdered_standard ν)
  let l₂ := line (strictlyOrdered_standard (ν * Equiv.swap m m')) hb
  refine HoldsAlong.of_homotopic (homotopic_of_mem_crossingCell hm p
    ((l₁.trans (halfTurn ν m m' hm)).trans l₂) hp fun t => ?_)
    (((hcell l₁ (keepsOrder_line _ _)).trans (hturn ν m m' hm)).trans
      (hcell l₂ (keepsOrder_line _ _)))
  have h₁ (u : I) : (l₁ u).1 ∈ crossingCell ν m m' :=
    (strictlyOrdered_line _ _ u).mem_crossingCell (l₁ u).2.2 (Fin.lt_def.2 (by omega))
  have h₂ (u : I) : (l₂ u).1 ∈ crossingCell ν m m' :=
    (strictlyOrdered_line _ _ u).mem_crossingCell_swap hm (l₂ u).2.2
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]
    split_ifs
    · exact h₁ _
    · exact halfTurnPoint_mem hm _
  · exact h₂ _

include hcell hturn in
omit hinv in
/-- A path on which only two neighbours change their comparison, the left one below. -/
theorem holdsAlong_crossing {a b : HalfPlaneTuple r} (p : Path a b) {x y : Fin r}
    (hinj : Function.Injective fun i => (a.1 i).re) (hxy : (a.1 x).re < (a.1 y).re)
    (hbetween : ∀ l, ¬((a.1 x).re < (a.1 l).re ∧ (a.1 l).re < (a.1 y).re))
    (hrest : ∀ t u v, (a.1 u).re < (a.1 v).re → ¬(u = x ∧ v = y) →
      ((p t).1 u).re < ((p t).1 v).re)
    (hbelow : ∀ t, ((p t).1 x).re = ((p t).1 y).re → ((p t).1 x).im < ((p t).1 y).im)
    (hend : (b.1 y).re < (b.1 x).re) : HoldsAlong W p := by
  let ν := Tuple.sort fun i => (a.1 i).re
  have hν : StrictlyOrdered ν a.1 :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp ν.injective)
  obtain ⟨m, rfl⟩ := ν.surjective x
  obtain ⟨m', rfl⟩ := ν.surjective y
  have hlt : m < m' := hν.lt_iff_lt.1 hxy
  have hm : (m' : ℕ) = m + 1 := by
    by_contra hne
    have : (m : ℕ) + 1 < m' := by
      have : (m : ℕ) < m' := hlt
      omega
    let l : Fin r := ⟨(m : ℕ) + 1, this.trans m'.2⟩
    exact hbetween (ν l) ⟨hν (show m < l from Nat.lt_succ_self _), hν (show l < m' from this)⟩
  have hp (t : I) : (p t).1 ∈ crossingCell ν m m' :=
    ⟨(p t).2.2, fun c d hcd hn => hrest t _ _ (hν hcd) fun h =>
      hn ⟨ν.injective h.1, ν.injective h.2⟩, hbelow t⟩
  refine holdsAlong_crossingCell hcell hturn hm p hp hν ?_
  have hb := hp 1
  rw [p.target] at hb
  have hne : m ≠ m' := hlt.ne
  intro c d hcd
  have hcd' : (c : ℕ) < d := hcd
  show (b.1 (ν (Equiv.swap m m' c))).re < (b.1 (ν (Equiv.swap m m' d))).re
  rcases eq_or_ne c m with rfl | hc <;> rcases eq_or_ne d m' with rfl | hd
  · simpa using hend
  all_goals
    refine hb.2.1 _ _ ?_ ?_ <;>
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at * <;> split_ifs <;> omega

include hinv hcell hturn in
/-- A straight motion of one point to the right past exactly one fixed point. -/
theorem holdsAlong_segment_one {w : Fin r → ℂ} {j k : Fin r} (hk : k ≠ j) {a b : HalfPlaneTuple r}
    (p : Path a b) {u u' : ℂ}
    (hp : ∀ t : I, (p t).1 = Function.update w j (AffineMap.lineMap u u' (t : ℝ)))
    (hw : ∀ i l, i ≠ j → l ≠ j → (w i).re = (w l).re → i = l)
    (hu : ∀ l, l ≠ j → (w l).re ≠ u.re ∧ (w l).re ≠ u'.re)
    (h₁ : u.re < (w k).re) (h₂ : (w k).re < u'.re)
    (hout : ∀ l, l ≠ j → l ≠ k → (w l).re < u.re ∨ u'.re < (w l).re) : HoldsAlong W p := by
  have hpj (t : I) : ((p t).1 j).re = (1 - (t : ℝ)) * u.re + t * u'.re := by
    simp [hp, AffineMap.lineMap_apply_module]
  have hpo (t : I) {l : Fin r} (hl : l ≠ j) : (p t).1 l = w l := by
    rw [hp, Function.update_of_ne hl]
  have ha : a.1 = Function.update w j u := by rw [← p.source, hp]; simp
  have hb : b.1 = Function.update w j u' := by rw [← p.target, hp]; simp
  have hrange (t : I) : u.re ≤ ((p t).1 j).re ∧ ((p t).1 j).re ≤ u'.re := by
    rw [hpj]
    constructor <;> nlinarith [t.2.1, t.2.2]
  let t₀ : I := ⟨((w k).re - u.re) / (u'.re - u.re),
    div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have ht₀ : ((p t₀).1 j).re = (w k).re := by
    rw [hpj]
    have : u'.re - u.re ≠ 0 := by linarith
    simp only [t₀]
    field_simp
    ring
  have huniq (t : I) (h : ((p t).1 j).re = (w k).re) : t = t₀ := by
    refine Subtype.ext ?_
    rw [← ht₀, hpj, hpj] at h
    have : u'.re - u.re ≠ 0 := by linarith
    exact mul_right_cancel₀ this (by linarith)
  -- the comparisons with the other points are kept
  have hrest (s t : I) (x y : Fin r) (hxy : ((p s).1 x).re < ((p s).1 y).re)
      (hp' : x = j → y ≠ k) (hp'' : y = j → x ≠ k) : ((p t).1 x).re < ((p t).1 y).re := by
    obtain ⟨s₁, s₂⟩ := hrange s
    obtain ⟨e₁, e₂⟩ := hrange t
    rcases eq_or_ne x j with rfl | hx <;> rcases eq_or_ne y x with rfl | hy
    · exact absurd hxy (lt_irrefl _)
    · rw [hpo t hy]
      rw [hpo s hy] at hxy
      rcases hout y hy (hp' rfl) with h | h <;> linarith
    · exact absurd hxy (lt_irrefl _)
    · rw [hpo t hx]
      rw [hpo s hx] at hxy
      rcases eq_or_ne y j with rfl | hyj
      · rcases hout x hx (hp'' rfl) with h | h <;> linarith
      · rw [hpo t hyj]
        rw [hpo s hyj] at hxy
        exact hxy
  have hinj (t : I) (h : ((p t).1 j).re ≠ (w k).re) :
      Function.Injective fun i => ((p t).1 i).re := by
    obtain ⟨e₁, e₂⟩ := hrange t
    intro x y e
    dsimp only at e
    rcases eq_or_ne x j with rfl | hx <;> rcases eq_or_ne y x with rfl | hy
    · rfl
    · rw [hpo t hy] at e
      rcases eq_or_ne y k with rfl | hyk
      · exact absurd e h
      · rcases hout y hy hyk with h' | h' <;> linarith
    · rfl
    · rw [hpo t hx] at e
      rcases eq_or_ne y j with rfl | hyj
      · rcases eq_or_ne x k with rfl | hxk
        · exact absurd e.symm h
        · rcases hout x hx hxk with h' | h' <;> linarith
      · rw [hpo t hyj] at e
        exact hw x y hx hyj e
  rcases lt_trichotomy ((p t₀).1 j).im (w k).im with h | h | h
  · refine holdsAlong_crossing hcell hturn p (x := j) (y := k) ?_ ?_ ?_ (fun t x y hxy hne => ?_)
      (fun t e => ?_) ?_
    · have := hinj 0
      rw [p.source] at this
      exact this (by rw [ha, Function.update_self]; exact h₁.ne)
    · rwa [ha, Function.update_self, Function.update_of_ne hk]
    · rintro l ⟨l₁, l₂⟩
      rw [ha, Function.update_self] at l₁
      rw [ha, Function.update_of_ne hk] at l₂
      rcases eq_or_ne l j with rfl | hlj
      · simp at l₁
      rw [Function.update_of_ne hlj] at l₁ l₂
      rcases eq_or_ne l k with rfl | hlk
      · exact lt_irrefl _ l₂
      rcases hout l hlj hlk with h' | h' <;> linarith
    · refine hrest 0 t x y (by rwa [p.source]) (fun hx hy => hne ⟨hx, hy⟩) fun hy hx => ?_
      subst hx hy
      rw [ha, Function.update_self, Function.update_of_ne hk] at hxy
      linarith
    · rw [hpo t hk] at e ⊢
      rw [huniq t e]
      exact h
    · rwa [hb, Function.update_self, Function.update_of_ne hk]
  · refine absurd ((p t₀).2.1 (Complex.ext ?_ ?_ : (p t₀).1 j = (p t₀).1 k)) hk.symm
    · rw [ht₀, hpo t₀ hk]
    · rw [h, hpo t₀ hk]
  · refine HoldsAlong.of_homotopic (q := p.symm.symm)
          (by rw [Path.symm_symm]) (HoldsAlong.symm hinv ?_)
    refine holdsAlong_crossing hcell hturn p.symm (x := k) (y := j) ?_ ?_ ?_
      (fun t x y hxy hne => ?_) (fun t e => ?_) ?_
    · have := hinj 1
      rw [p.target] at this
      exact this (by rw [hb, Function.update_self]; exact h₂.ne')
    · rwa [hb, Function.update_self, Function.update_of_ne hk]
    · rintro l ⟨l₁, l₂⟩
      rw [hb, Function.update_of_ne hk] at l₁
      rw [hb, Function.update_self] at l₂
      rcases eq_or_ne l j with rfl | hlj
      · simp at l₂
      rw [Function.update_of_ne hlj] at l₁ l₂
      rcases eq_or_ne l k with rfl | hlk
      · exact lt_irrefl _ l₁
      rcases hout l hlj hlk with h' | h' <;> linarith
    · refine hrest 1 _ x y (by rwa [p.target]) (fun hx hy => ?_) fun hy hx => hne ⟨hx, hy⟩
      subst hx hy
      rw [hb, Function.update_self, Function.update_of_ne hk] at hxy
      linarith
    · simp only [Path.symm_apply, Function.comp_apply] at e ⊢
      rw [hpo _ hk] at e ⊢
      rw [huniq _ e.symm]
      exact h
    · rwa [ha, Function.update_self, Function.update_of_ne hk]

open scoped Classical in
include hinv hcell hturn in
/-- A straight motion of one point among fixed points with different real parts. -/
theorem holdsAlong_segment_of_generic (w : Fin r → ℂ) (j : Fin r) :
    ∀ (N : ℕ) {a b : HalfPlaneTuple r} (p : Path a b) {u u' : ℂ},
      (∀ t : I, (p t).1 = Function.update w j (AffineMap.lineMap u u' (t : ℝ))) →
      (∀ i l, i ≠ j → l ≠ j → (w i).re = (w l).re → i = l) →
      (∀ l, l ≠ j → (w l).re ≠ u.re ∧ (w l).re ≠ u'.re) →
      (Finset.univ.filter fun l => l ≠ j ∧
        (w l).re ∈ uIcc u.re u'.re).card ≤ N → HoldsAlong W p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b p u u' hp hw hu hN
  set K := Finset.univ.filter fun l => l ≠ j ∧ (w l).re ∈ uIcc u.re u'.re with hK
  have hval (t : I) : ((p t).1 j).re = (1 - (t : ℝ)) * u.re + t * u'.re := by
    simp [hp, AffineMap.lineMap_apply_module]
  have hoth (t : I) {l : Fin r} (hl : l ≠ j) : (p t).1 l = w l := by
    rw [hp, Function.update_of_ne hl]
  have hseg (t : I) : ((p t).1 j).re ∈ uIcc u.re u'.re := by
    rw [hval, uIcc, mem_Icc]
    obtain ⟨h₀, h₁⟩ := t.2
    constructor <;> rcases le_total u.re u'.re with h | h <;> simp [h] <;> nlinarith
  rcases Nat.lt_or_ge K.card 2 with hlt | hge
  · rcases Nat.lt_or_ge K.card 1 with h0 | h1
    · refine hcell p fun t i l h => lexKey_lt_lexKey.2 (.inl ?_)
      have hout {l : Fin r} (hl : l ≠ j) : (w l).re ∉ uIcc u.re u'.re := fun hm => by
        have : l ∈ K := by simp [hK, hl, hm]
        rw [Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0)] at this
        simp at this
      have side {l : Fin r} (hl : l ≠ j) : ((w l).re < ((p t).1 j).re ↔ (w l).re < (a.1 j).re) ∧
          (((p t).1 j).re < (w l).re ↔ (a.1 j).re < (w l).re) := by
        have h₁ := hseg t
        have h₂ := hseg 0
        rw [p.source] at h₂
        have h₃ := hout hl
        simp only [uIcc, mem_Icc, not_and_or, not_le] at h₁ h₂ h₃
        rcases h₃ with h₃ | h₃ <;> constructor <;> constructor <;> intro <;> linarith
      have hs : a.1 = Function.update w j u := by
        rw [← p.source, hp]
        simp
      rcases eq_or_ne i j with rfl | hi <;> rcases eq_or_ne l i with rfl | hl
      · exact absurd h (lt_irrefl _)
      · rw [hoth t hl, (side hl).2]
        rw [hs, Function.update_of_ne hl, Function.update_self] at h
        rw [hs, Function.update_self]
        exact (lexKey_lt_lexKey.1 h).resolve_right fun e => (hu l hl).1 e.1.symm
      · exact absurd h (lt_irrefl _)
      · rw [hoth t hi]
        rcases eq_or_ne l j with rfl | hlj
        · rw [(side hi).1]
          rw [hs, Function.update_of_ne hi, Function.update_self] at h
          rw [hs, Function.update_self]
          exact (lexKey_lt_lexKey.1 h).resolve_right fun e => (hu i hi).1 e.1
        · rw [hoth t hlj]
          rw [hs, Function.update_of_ne hi, Function.update_of_ne hlj] at h
          exact (lexKey_lt_lexKey.1 h).resolve_right fun e => hl (hw l i hlj hi e.1.symm)
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 hlt) h1)
      have hkK : k ≠ j ∧ (w k).re ∈ uIcc u.re u'.re := by
        have : k ∈ K := by rw [hk]; simp
        simpa [hK] using this
      have hout (l : Fin r) (hl : l ≠ j) (hlk : l ≠ k) : (w l).re ∉ uIcc u.re u'.re := fun hm =>
        hlk (by
          have : l ∈ K := by simp [hK, hl, hm]
          simpa [hk] using this)
      obtain ⟨hne, hne'⟩ := hu k hkK.1
      rcases le_total u.re u'.re with hle | hle
      · obtain ⟨h₁, h₂⟩ := uIcc_of_le hle ▸ hkK.2
        refine holdsAlong_segment_one hinv hcell hturn hkK.1 p hp hw hu (h₁.lt_of_ne' hne)
          (h₂.lt_of_ne hne') fun l hl hlk => ?_
        have := hout l hl hlk
        rw [uIcc_of_le hle, mem_Icc, not_and_or, not_le, not_le] at this
        exact this
      · obtain ⟨h₁, h₂⟩ := uIcc_of_ge hle ▸ hkK.2
        refine HoldsAlong.of_homotopic (q := p.symm.symm)
          (by rw [Path.symm_symm]) (HoldsAlong.symm hinv ?_)
        refine holdsAlong_segment_one hinv hcell hturn hkK.1 p.symm (u := u') (u' := u)
          (fun t => ?_) hw (fun l hl => (hu l hl).symm) (h₁.lt_of_ne' hne')
          (h₂.lt_of_ne hne) fun l hl hlk => ?_
        · simp only [Path.symm_apply, Function.comp_apply, hp, AffineMap.lineMap_apply_module,
            unitInterval.coe_symm_eq]
          congr 1
          simp only [sub_sub_cancel]
          exact add_comm _ _
        · have := hout l hl hlk
          rw [uIcc_of_ge hle, mem_Icc, not_and_or, not_le, not_le] at this
          exact this
  · obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    wlog hlt : (w l₁).re < (w l₂).re generalizing l₁ l₂
    · refine this l₂ hl₂ l₁ hl₁ hne.symm ((not_lt.1 hlt).lt_of_ne fun e => hne ?_)
      simp only [hK, Finset.mem_filter] at hl₁ hl₂
      exact hw _ _ hl₁.2.1 hl₂.2.1 e.symm
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ := (Ioo_infinite hlt).exists_notMem_finite
      (finite_range fun l => (w l).re)
    simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    have hxm : x ∈ uIcc u.re u'.re :=
      uIcc_subset_uIcc hl₁.2 hl₂.2 (Icc_subset_uIcc ⟨hx₁.le, hx₂.le⟩)
    have hd : u'.re - u.re ≠ 0 := fun e => by
      have e' : u'.re = u.re := by linarith
      rw [e', uIcc_self] at hl₁ hl₂
      exact hlt.ne (hl₁.2.trans hl₂.2.symm)
    have hmem : (x - u.re) / (u'.re - u.re) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hd with h | h
      · rw [uIcc_of_ge (by linarith), mem_Icc] at hxm
        exact ⟨div_nonneg_of_nonpos (by linarith) h.le, (div_le_one_of_neg h).2 (by linarith)⟩
      · rw [uIcc_of_le (by linarith), mem_Icc] at hxm
        exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩
    let t₀ : I := ⟨_, hmem⟩
    let c : ℂ := AffineMap.lineMap u u' (t₀ : ℝ)
    have hc : c.re = x := by
      simp only [c, t₀, AffineMap.lineMap_apply_module, add_re, real_smul, re_ofReal_mul]
      field_simp
      ring
    have hq₁ (t : I) : (p.subpath 0 t₀ t).1 =
        Function.update w j (AffineMap.lineMap u c (t : ℝ)) := by
      show (p (Set.Icc.convexComb 0 t₀ t)).1 = _
      rw [hp]
      congr 1
      simp [c, AffineMap.lineMap_apply_module, Set.Icc.convexComb]
      ring
    have hq₂ (t : I) : (p.subpath t₀ 1 t).1 =
        Function.update w j (AffineMap.lineMap c u' (t : ℝ)) := by
      show (p (Set.Icc.convexComb t₀ 1 t)).1 = _
      rw [hp]
      congr 1
      simp [c, AffineMap.lineMap_apply_module, Set.Icc.convexComb]
      ring
    have hu' (l : Fin r) (hl : l ≠ j) : (w l).re ≠ c.re := fun e => hx ⟨l, e.trans hc⟩
    have hcard {e : ℝ} (he : e ∈ uIcc u.re u'.re) :
        (Finset.univ.filter fun l => l ≠ j ∧ (w l).re ∈ uIcc e x).card < K.card := by
      refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hK] at hl ⊢
        exact ⟨hl.1, uIcc_subset_uIcc he hxm hl.2⟩
      · have e₁ := h (x := l₁) (by simp [hK, hl₁])
        have e₂ := h (x := l₂) (by simp [hK, hl₂])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e₁ e₂
        rcases le_total e x with hex | hex
        · rw [uIcc_of_le hex] at e₂
          exact absurd e₂.2.2 (not_le.2 hx₂)
        · rw [uIcc_of_ge hex] at e₁
          exact absurd e₁.2.1 (not_le.2 hx₁)
    have s₁ : HoldsAlong W (p.subpath 0 t₀) :=
      ih _ ((hcard left_mem_uIcc).trans_le hN) _ hq₁ hw (fun l hl => ⟨(hu l hl).1, hu' l hl⟩)
        (by rw [hc])
    have s₂ : HoldsAlong W (p.subpath t₀ 1) :=
      ih _ ((hcard right_mem_uIcc).trans_le hN) _ hq₂ hw (fun l hl => ⟨hu' l hl, (hu l hl).2⟩)
        (by rw [hc, uIcc_comm])
    have := HoldsAlong.of_homotopic
      ⟨(Path.Homotopy.subpathTransSubpath p 0 t₀ 1).symm⟩ (s₁.trans s₂)
    rw [Path.subpath_zero_one] at this
    exact this.pathCast p.source.symm p.target.symm


/-- A point of the plane sheared by `δ` times its height. -/
def tilt (δ : ℝ) (z : ℂ) : ℂ := z + ((δ * z.im : ℝ) : ℂ)

theorem tilt_im (δ : ℝ) (z : ℂ) : (tilt δ z).im = z.im := by simp [tilt]

theorem tilt_re (δ : ℝ) (z : ℂ) : (tilt δ z).re = z.re + δ * z.im := by simp [tilt]

theorem injective_tilt (δ : ℝ) : Function.Injective (tilt δ) := fun z z' h => by
  have him : z.im = z'.im := by rw [← tilt_im δ z, h, tilt_im]
  refine Complex.ext ?_ him
  simpa [tilt_re, him] using congrArg re h

theorem tilt_lineMap (δ : ℝ) (z z' : ℂ) (t : ℝ) :
    tilt δ (AffineMap.lineMap z z' t) = AffineMap.lineMap (tilt δ z) (tilt δ z') t := by
  apply Complex.ext <;> simp [AffineMap.lineMap_apply_module, tilt_re, tilt_im]; ring

/-- A tuple sheared. -/
def tiltTuple (δ : ℝ) (z : HalfPlaneTuple r) : HalfPlaneTuple r :=
  ⟨fun i => tilt δ (z.1 i), (injective_tilt δ).comp z.2.1, fun i => by rw [tilt_im]; exact z.2.2 i⟩

theorem continuous_tiltTuple : Continuous fun x : ℝ × HalfPlaneTuple r => tiltTuple x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous fun x : ℝ × HalfPlaneTuple r => x.2.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact h.add (continuous_ofReal.comp (continuous_fst.mul (continuous_im.comp h)))

theorem lexKey_tilt_lt {δ : ℝ} (hδ : 0 ≤ δ) {z z' : ℂ}
    (h : z.re ≠ z'.re → δ * |z.im - z'.im| < |z.re - z'.re|) (hlt : lexKey z < lexKey z') :
    lexKey (tilt δ z) < lexKey (tilt δ z') := by
  simp only [lexKey_lt_lexKey, tilt_re, tilt_im] at *
  rcases hlt with hlt | ⟨he, hi⟩
  · have := h hlt.ne
    rw [abs_of_neg (sub_neg.2 hlt)] at this
    left
    nlinarith [le_abs_self (z.im - z'.im)]
  · rcases hδ.eq_or_lt with e | e
    · exact .inr ⟨by simp [← e, he], hi⟩
    · exact .inl (by rw [he]; nlinarith)

theorem tilt_re_ne {δ : ℝ} (hδ : 0 < δ) {z z' : ℂ}
    (h : z.re ≠ z'.re → δ * |z.im - z'.im| < |z.re - z'.re|) (hne : z ≠ z') :
    (tilt δ z).re ≠ (tilt δ z').re := fun e => by
  rw [tilt_re, tilt_re] at e
  by_cases he : z.re = z'.re
  · exact hne (Complex.ext he (by rw [he] at e; nlinarith))
  · have := h he
    rw [show z.re - z'.re = δ * -(z.im - z'.im) by linarith, abs_mul, abs_neg,
      abs_of_pos hδ] at this
    exact lt_irrefl _ this

/-- The path from a tuple to the sheared one. -/
def tiltPath (δ : ℝ) (z : HalfPlaneTuple r) : Path z (tiltTuple δ z) where
  toFun s := tiltTuple (δ * s) z
  continuous_toFun := continuous_tiltTuple.comp
    ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
  source' := Subtype.ext (funext fun i => by simp [tiltTuple, tilt])
  target' := by simp

theorem keepsOrder_tiltPath {δ : ℝ} (hδ : 0 ≤ δ) (z : HalfPlaneTuple r)
    (h : ∀ i l, (z.1 i).re ≠ (z.1 l).re →
      δ * |(z.1 i).im - (z.1 l).im| < |(z.1 i).re - (z.1 l).re|) :
    KeepsOrder (tiltPath δ z) := fun s i l hil => by
  refine lexKey_tilt_lt (mul_nonneg hδ s.2.1) (fun hne => lt_of_le_of_lt ?_ (h i l hne)) hil
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ s.2.2) (abs_nonneg _)

include hinv hcell hturn in
/-- A straight motion of one point among fixed points. -/
theorem holdsAlong_segment {w : Fin r → ℂ} {j : Fin r} {a b : HalfPlaneTuple r} (p : Path a b)
    {u u' : ℂ} (hp : ∀ t : I, (p t).1 = Function.update w j (AffineMap.lineMap u u' (t : ℝ))) :
    HoldsAlong W p := by
  classical
  have ha : a.1 = Function.update w j u := by rw [← p.source, hp]; simp
  have hb : b.1 = Function.update w j u' := by rw [← p.target, hp]; simp
  obtain ⟨δ, h, hδ⟩ : ∃ δ : ℝ, (∀ c : ℂ × ℂ,
      c ∈ (Finset.univ.image w ∪ {u, u'}) ×ˢ (Finset.univ.image w ∪ {u, u'}) →
        c.1.re ≠ c.2.re → δ * |c.1.im - c.2.im| < |c.1.re - c.2.re|) ∧ 0 < δ := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ (Finset.univ.image w ∪ {u, u'}) ×ˢ
        (Finset.univ.image w ∪ {u, u'}),
          c.1.re ≠ c.2.re → δ * |c.1.im - c.2.im| < |c.1.re - c.2.re| := by
      refine (Finset.eventually_all _).2 fun c _ => ?_
      by_cases hc : c.1.re = c.2.re
      · exact Eventually.of_forall fun _ h => absurd hc h
      · have : Tendsto (fun δ : ℝ => δ * |c.1.im - c.2.im|) (𝓝[>] 0) (𝓝 0) := by
          have hcont : Continuous fun δ : ℝ => δ * |c.1.im - c.2.im| := by fun_prop
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (this.eventually (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hc)))).mono
          fun _ h _ => h
    exact (this.and eventually_mem_nhdsWithin).exists
  have hval (z : HalfPlaneTuple r) (v : ℂ) (hv : v = u ∨ v = u') (hz : z.1 = Function.update w j v)
      (i : Fin r) : z.1 i ∈ Finset.univ.image w ∪ {u, u'} := by
    rcases eq_or_ne i j with rfl | hi
    · rcases hv with rfl | rfl <;> simp [hz]
    · simp [hz, Function.update_of_ne hi]
  have hla : HoldsAlong W (tiltPath δ a) := hcell _ (keepsOrder_tiltPath hδ.le a fun i l => h
    (a.1 i, a.1 l) (Finset.mk_mem_product (hval a u (.inl rfl) ha i) (hval a u (.inl rfl) ha l)))
  have hlb : HoldsAlong W (tiltPath δ b) := hcell _ (keepsOrder_tiltPath hδ.le b fun i l => h
    (b.1 i, b.1 l) (Finset.mk_mem_product (hval b u' (.inr rfl) hb i) (hval b u' (.inr rfl) hb l)))
  let q : Path (tiltTuple δ a) (tiltTuple δ b) :=
    { toFun := fun t => tiltTuple δ (p t)
      continuous_toFun := continuous_tiltTuple.comp (continuous_const.prodMk p.continuous)
      source' := by simp
      target' := by simp }
  let H : C(I × I, HalfPlaneTuple r) := ⟨fun x => tiltTuple (δ * (x.2 : ℝ)) (p x.1),
    continuous_tiltTuple.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)).prodMk (p.continuous.comp continuous_fst))⟩
  have hsq := trans_homotopic_trans_of_square H p q (tiltPath δ a) (tiltPath δ b)
    (fun t => Subtype.ext (funext fun i => by simp [H, tiltTuple, tilt]))
    (fun t => by simp [H, q]) (fun s => by simp [H, tiltPath]) fun s => by simp [H, tiltPath]
  refine HoldsAlong.of_trans_homotopic hinv hsq hla hlb
    (holdsAlong_segment_of_generic hinv hcell hturn (fun i => tilt δ (w i)) j _ q
      (u := tilt δ u) (u' := tilt δ u') (fun t => ?_) (fun i l hi hl e => ?_) (fun l hl => ?_)
      le_rfl)
  · funext i
    show tilt δ ((p t).1 i) = _
    rw [hp]
    rcases eq_or_ne i j with rfl | hi
    · simp [tilt_lineMap]
    · simp [Function.update_of_ne hi]
  · by_contra hil
    refine tilt_re_ne hδ (h (w i, w l) (by simp)) (fun e' => hil ?_) e
    refine a.2.1 ?_
    rwa [ha, Function.update_of_ne hi, Function.update_of_ne hl]
  · refine ⟨tilt_re_ne hδ (h (w l, u) (by simp)) fun e => hl (a.2.1 ?_),
      tilt_re_ne hδ (h (w l, u') (by simp)) fun e => hl (b.2.1 ?_)⟩
    · rw [ha, Function.update_of_ne hl, Function.update_self, e]
    · rw [hb, Function.update_of_ne hl, Function.update_self, e]

include hinv hcell hturn in
/-- A motion of one point inside a convex set free of the fixed points. -/
theorem holdsAlong_move {w : Fin r → ℂ} {j : Fin r} {a b : HalfPlaneTuple r} (p : Path a b)
    {γ : I → ℂ} (hγ : Continuous γ) (hp : ∀ t, (p t).1 = Function.update w j (γ t)) {s : Set ℂ}
    (hs : Convex ℝ s) (hγs : ∀ t, γ t ∈ s) (him : ∀ z ∈ s, 0 < z.im)
    (hfree : ∀ z ∈ s, ∀ i, i ≠ j → w i ≠ z) : HoldsAlong W p := by
  have ha : a.1 = Function.update w j (γ 0) := by rw [← p.source, hp]
  let Φ : C(s, HalfPlaneTuple r) := ⟨fun z => ⟨Function.update w j z.1, fun i l h => by
      rcases eq_or_ne i j with rfl | hi <;> rcases eq_or_ne l i with rfl | hl
      · rfl
      · rw [Function.update_self, Function.update_of_ne hl] at h
        exact absurd h.symm (hfree _ z.2 l hl)
      · rfl
      · rw [Function.update_of_ne hi] at h
        rcases eq_or_ne l j with rfl | hlj
        · rw [Function.update_self] at h
          exact absurd h (hfree _ z.2 i hi)
        · rw [Function.update_of_ne hlj] at h
          refine a.2.1 ?_
          simp [ha, Function.update_of_ne hi, Function.update_of_ne hlj, h],
    fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simp [him _ z.2]
      · rw [Function.update_of_ne hi]
        simpa [ha, Function.update_of_ne hi] using a.2.2 i⟩,
    ((continuous_const (y := w)).update j continuous_subtype_val).subtype_mk _⟩
  have := hs.contractibleSpace ⟨_, hγs 0⟩
  let γ' : Path (⟨γ 0, hγs 0⟩ : s) ⟨γ 1, hγs 1⟩ :=
    ⟨⟨fun t => ⟨γ t, hγs t⟩, hγ.subtype_mk _⟩, rfl, rfl⟩
  let L : Path (⟨γ 0, hγs 0⟩ : s) ⟨γ 1, hγs 1⟩ :=
    { toFun := fun t => ⟨AffineMap.lineMap (γ 0) (γ 1) (t : ℝ),
        hs.lineMap_mem (hγs 0) (hγs 1) t.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      source' := by simp
      target' := by simp }
  have e₀ : a = Φ ⟨γ 0, hγs 0⟩ := Subtype.ext ha
  have e₁ : b = Φ ⟨γ 1, hγs 1⟩ := Subtype.ext (by rw [← p.target, hp]; rfl)
  have h := ((SimplyConnectedSpace.paths_homotopic γ' L).map Φ).pathCast e₀ e₁
  have hp' : p = (γ'.map Φ.continuous).cast e₀ e₁ := Path.ext (funext fun t => Subtype.ext (hp t))
  rw [hp']
  exact HoldsAlong.of_homotopic h (holdsAlong_segment hinv hcell hturn _ fun t => rfl)

end Property

end HalfPlaneTuple

end Canon

end
