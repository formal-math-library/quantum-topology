/-
A tube round two polygons, cut along a seam.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Loop
import Canon.Lemmas.Surface.PolygonSurface.Arcs

/-!
# A tube cut along a seam

A tube whose two ends run round the boundaries of two polygons of a presentation is a polygon once
cut along a seam: its sides are the sides of the two polygons and two copies of the seam.

## Main definitions

* `NormalSurfaces.TubeCut`: the tube with maps between the disc and the strip.
* `NormalSurfaces.TubeCut.origin`: the old side, or the copy of the seam, that a side is.

## Main results

* `NormalSurfaces.TubeCut.pt_of_inl`: a side lies over its origin.
* `NormalSurfaces.TubeCut.exists_side_of_raw_eq`: what lies over an open old side.
-/

open Set Metric Surface

namespace NormalSurfaces

/-- A run of times round a polygon, forwards or backwards from a corner, passes side by side. -/
theorem rim_run {n : ℕ} [NeZero n] (l : Fin n) (e : Bool) (k : Fin n) (τ : ℝ) :
    rim n ((l : ℕ) + n * turnParam e (((k : ℕ) + τ) / n)) =
      rim n (((l + if e then k.rev else k : Fin n) : ℕ) + turnParam e τ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Fin.val_add, rim_mod_add (NeZero.ne n)]
  cases e
  · simp only [turnParam, Bool.false_eq_true, if_false, mul_div_cancel₀ _ hn]
    push_cast
    ring_nf
  · simp only [turnParam, if_true, mul_sub, mul_one, mul_div_cancel₀ _ hn, Fin.val_rev]
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring_nf

/-- A run determines its time inside a side. -/
theorem eq_of_rim_run {n : ℕ} (hn : n ≠ 0) {l : ℝ} {e : Bool} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : rim n (l + n * turnParam e t) = rim n (l + n * turnParam e t')) : t = t' := by
  obtain ⟨m, hm⟩ := (rim_eq_rim_iff hn).1 h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hd : turnParam e t = turnParam e t' + m :=
    mul_left_cancel₀ hn' (by linear_combination hm)
  have h1 := (turnParam_mem_Icc (b := e)).2 ht
  have h2 := (turnParam_mem_Ioo (b := e)).2 ht'
  obtain rfl : m = 0 := by
    have hlo : (-1 : ℝ) < m := by linarith [h1.1, h2.2]
    have hhi : (m : ℝ) < 1 := by linarith [h1.2, h2.1]
    norm_cast at hlo hhi
    omega
  simpa [turnParam_self] using congrArg (turnParam e) hd

/-- The place of the `k`-th side of a run round a polygon from the corner `l`. -/
def runPlace {n : ℕ} (l : Fin n) (e : Bool) (k : Fin n) : Fin n :=
  l + if e then k.rev else k

/-- A run passes each side once. -/
theorem runPlace_bijective {n : ℕ} (l : Fin n) (e : Bool) :
    Function.Bijective (runPlace l e) := by
  have : NeZero n := ⟨(Fin.pos l).ne'⟩
  refine Finite.injective_iff_bijective.1 fun k k' h => ?_
  cases e
  · exact add_left_cancel h
  · exact Fin.rev_injective (add_left_cancel (a := l) h)

/-- The sides of the polygon of a tube: a run round one end, the seam, a run round the other end
and the seam again. -/
def tubeParts (a b : ℕ) : Fin (a + 1 + (b + 1)) ≃ (Fin a ⊕ Fin 1) ⊕ (Fin b ⊕ Fin 1) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)

/-- The number of a side of the polygon of a tube. -/
theorem val_tubeParts {a b : ℕ} (x : Fin (a + 1 + (b + 1))) :
    (x : ℝ) = Sum.elim (Sum.elim (fun k : Fin a => ((k : ℕ) : ℝ)) fun _ => (a : ℝ))
      (Sum.elim (fun k : Fin b => (a : ℝ) + 1 + (k : ℕ)) fun _ => (a : ℝ) + 1 + b)
      (tubeParts a b x) := by
  obtain ⟨y, rfl⟩ := (tubeParts a b).symm.surjective x
  rw [Equiv.apply_symm_apply]
  have h : ((tubeParts a b).symm y : ℕ) = Sum.elim (Sum.elim (fun k : Fin a => (k : ℕ)) fun _ => a)
      (Sum.elim (fun k : Fin b => a + 1 + (k : ℕ)) fun _ => a + 1 + b) y := by
    rcases y with (k | k) | (k | k)
    · rfl
    · exact (congrArg (a + ·) (Fin.val_eq_zero k)).trans (add_zero a)
    · rfl
    · exact congrArg (a + 1 + ·) ((congrArg (b + ·) (Fin.val_eq_zero k)).trans (add_zero b))
  rw [h]
  rcases y with (k | k) | (k | k) <;> simp

/-- A point of a run that is inside a side is on one side of the run, at a time inside it. -/
theorem exists_runPlace_of_rim {n : ℕ} (l : Fin n) (e : Bool) {t σ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) {x : Fin n}
    (h : rim n ((l : ℕ) + n * turnParam e t) = rim n (x + σ)) :
    ∃ k : Fin n, x = runPlace l e k ∧ t = ((k : ℕ) + turnParam e σ) / n := by
  have : NeZero n := ⟨(Fin.pos l).ne'⟩
  obtain ⟨k, rfl⟩ := (runPlace_bijective l e).2 x
  refine ⟨k, rfl, ?_⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := turnParam_mem_Ioo (b := e).2 hσ
  refine eq_of_rim_run (NeZero.ne n) ht ⟨div_pos (by linarith [hs.1,
    (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)]) hpos, (div_lt_one hpos).2 (by
      have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
      linarith [hs.2])⟩ (l := (l : ℕ)) (e := e) ?_
  rw [rim_run, turnParam_self]
  exact h

/-- A time of the `k`-th side of a run is a time of the run. -/
theorem runTime_mem {n : ℕ} (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((k : ℕ) + t) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) hn.le,
    (div_le_one hn).2 (by linarith [ht.2])⟩

variable {X : Type*} [TopologicalSpace X] {ι : Type} {U V : Set X}

/-- The polygons of the presentation with the tube: the others and the tube. -/
abbrev TubePolygon (i j : ι) : Type := {k // k ≠ i ∧ k ≠ j} ⊕ Unit

/-- Their numbers of sides. -/
def tubeSides (P : PolygonPresentation U ι) (i j : ι) : TubePolygon i j → ℕ :=
  Sum.elim (fun k => P.sides k.1) fun _ => P.sides i + 1 + (P.sides j + 1)

/-- A tube `F` whose ends run round two polygons of a presentation, with maps `f` and `g` between
the disc and the strip that put the sides of the polygon of the tube on the runs and the seam. -/
structure TubeCut (P : PolygonPresentation U ι) (i j : ι) (V : Set X) where
  /-- The tube. -/
  F : ℂ → X
  /-- The strip over the disc. -/
  f : ℂ → ℂ
  /-- The disc over the strip. -/
  g : ℂ → ℂ
  /-- The times of the run round the first polygon. -/
  v : ℝ → ℝ
  /-- The times of the run round the second polygon. -/
  w : ℝ → ℝ
  /-- The first corner of the run round the first polygon. -/
  li : Fin (P.sides i)
  /-- The first corner of the run round the second polygon. -/
  lj : Fin (P.sides j)
  /-- The direction of the run round the first polygon. -/
  ei : Bool
  /-- The direction of the run round the second polygon. -/
  ej : Bool
  /-- The polygons are two. -/
  ne : i ≠ j
  /-- The first times are continuous. -/
  hv : ContinuousOn v (Icc 0 1)
  /-- The first times start at zero. -/
  hv0 : v 0 = 0
  /-- The first times end at one. -/
  hv1 : v 1 = 1
  /-- The second times are continuous. -/
  hw : ContinuousOn w (Icc 0 1)
  /-- The second times start at zero. -/
  hw0 : w 0 = 0
  /-- The second times end at one. -/
  hw1 : w 1 = 1
  /-- The bottom runs round the first polygon. -/
  hbot : ∀ t ∈ Icc (0 : ℝ) 1, F ⟨v t, 0⟩ =
    P.map i (rim (P.sides i) ((li : ℕ) + P.sides i * turnParam ei t))
  /-- The top runs round the second polygon. -/
  htop : ∀ t ∈ Icc (0 : ℝ) 1, F ⟨w t, 3⟩ =
    P.map j (rim (P.sides j) ((lj : ℕ) + P.sides j * turnParam ej t))
  /-- The seam closes the tube. -/
  hseam : ∀ u ∈ Icc (0 : ℝ) 3, F ⟨1, u⟩ = F ⟨0, u⟩
  /-- Inside, the tube meets itself in the seam only and no other polygon. -/
  hmid : ∀ z ∈ tubeStrip, z.im ∈ Ioo (0 : ℝ) 3 →
    (∀ z' ∈ tubeStrip, F z' = F z → z'.im = z.im ∧
      (z'.re = z.re ∨ ((z.re = 0 ∨ z.re = 1) ∧ (z'.re = 0 ∨ z'.re = 1)))) ∧
    ∀ k, k ≠ i → k ≠ j → ∀ x ∈ closedBall (0 : ℂ) 1, (P.map k x : X) ≠ F z
  /-- The other polygons and the tube make up the set. -/
  hV : V = (⋃ (k) (_ : k ≠ i ∧ k ≠ j), (fun x => (P.map k x : X)) '' closedBall 0 1) ∪
    F '' tubeStrip
  /-- It maps into the strip. -/
  hfm : MapsTo f (closedBall 0 1) tubeStrip
  /-- The map back undoes it. -/
  hgf : ∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z
  /-- The circle goes to the border. -/
  hfr : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ frontier tubeStrip ↔ ‖z‖ = 1
  /-- The sides go to the runs and the seam. -/
  hft : ∀ t ∈ Icc (0 : ℝ) 1,
    f (rim (P.sides i + 1 + (P.sides j + 1)) (P.sides i * t)) = ⟨v t, 0⟩ ∧
    f (rim (P.sides i + 1 + (P.sides j + 1)) (P.sides i + t)) = ⟨1, 3 * t⟩ ∧
    f (rim (P.sides i + 1 + (P.sides j + 1)) (P.sides i + 1 + P.sides j * t)) =
      ⟨w (1 - t), 3⟩ ∧
    f (rim (P.sides i + 1 + (P.sides j + 1)) (P.sides i + 1 + P.sides j + t)) =
      ⟨0, 3 * (1 - t)⟩

namespace TubeCut

variable {P : PolygonPresentation U ι} {i j : ι} (T : TubeCut P i j V)

/-- The map of a polygon of the presentation with the tube. -/
def raw : TubePolygon i j → ℂ → X :=
  Sum.elim (fun k z => (P.map k.1 z : X)) fun _ z => T.F (T.f z)

/-- It maps into the set. -/
theorem raw_mem (c : TubePolygon i j) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    T.raw c z ∈ V := by
  refine (Set.ext_iff.1 T.hV _).2 ?_
  rcases c with k | u
  · exact Or.inl (mem_iUnion₂.2 ⟨k.1, k.2, z, hz, rfl⟩)
  · exact Or.inr ⟨T.f z, T.hfm hz, rfl⟩

open Classical in
/-- The map into the set. -/
noncomputable def map (c : TubePolygon i j) (z : ℂ) : V :=
  if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨_, T.raw_mem c hz⟩
  else ⟨_, T.raw_mem c (mem_closedBall_self zero_le_one)⟩

/-- On the disc it is the map. -/
theorem coe_map (c : TubePolygon i j) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (T.map c z : X) = T.raw c z := by
  simp only [map, dif_pos hz]

/-- The point of a side. -/
noncomputable def pt (m : Σ c, Fin (tubeSides P i j c)) (t : ℝ) : X :=
  T.raw m.1 (rim (tubeSides P i j m.1) (m.2 + t))

/-- The old side of a side, or the copy of the seam that it is. -/
def origin : (Σ c, Fin (tubeSides P i j c)) → P.Side ⊕ Bool
  | ⟨Sum.inl k, x⟩ => Sum.inl ⟨k.1, x⟩
  | ⟨Sum.inr _, x⟩ => Sum.elim
      (Sum.elim (fun k => Sum.inl ⟨i, runPlace T.li T.ei k⟩) fun _ => Sum.inr false)
      (Sum.elim (fun k => Sum.inl ⟨j, runPlace T.lj (!T.ej) k⟩) fun _ => Sum.inr true)
      (tubeParts (P.sides i) (P.sides j) x)

/-- Whether a side runs against its origin. -/
def turn : (Σ c, Fin (tubeSides P i j c)) → Bool
  | ⟨Sum.inl _, _⟩ => false
  | ⟨Sum.inr _, x⟩ => Sum.elim (Sum.elim (fun _ => T.ei) fun _ => false)
      (Sum.elim (fun _ => !T.ej) fun _ => true) (tubeParts (P.sides i) (P.sides j) x)

/-- Each old side and each copy of the seam is the origin of one side. -/
theorem origin_bijective : Function.Bijective T.origin := by
  have hij := T.ne
  set E := tubeParts (P.sides i) (P.sides j) with hE
  constructor
  · rintro ⟨k | u, x⟩ ⟨k' | u', x'⟩ h
    · simp only [origin, Sum.inl.injEq] at h
      obtain ⟨k, hk⟩ := k
      obtain ⟨k', hk'⟩ := k'
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact congrArg (Sigma.mk _) (eq_of_heq h)
    · rcases hx : E x' with (k' | k') | (k' | k') <;> simp only [origin, ← hE, hx, Sum.elim_inl,
        Sum.elim_inr, Sum.inl.injEq, reduceCtorEq] at h
      · exact absurd (congrArg Sigma.fst h) k.2.1
      · exact absurd (congrArg Sigma.fst h) k.2.2
    · rcases hx : E x with (k | k) | (k | k) <;> simp only [origin, ← hE, hx, Sum.elim_inl,
        Sum.elim_inr, Sum.inl.injEq, reduceCtorEq] at h
      · exact absurd (congrArg Sigma.fst h).symm k'.2.1
      · exact absurd (congrArg Sigma.fst h).symm k'.2.2
    · refine congrArg (Sigma.mk (Sum.inr u)) (E.injective ?_)
      rcases hx : E x with (k | k) | (k | k) <;> rcases hx' : E x' with (k' | k') | (k' | k') <;>
        simp only [origin, ← hE, hx, hx', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq] at h <;>
        try exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
      · exact congrArg _ (congrArg _
          ((runPlace_bijective T.li T.ei).1 (eq_of_heq (Sigma.mk.inj h).2)))
      · exact absurd (congrArg Sigma.fst h) hij
      · exact absurd (congrArg Sigma.fst h) hij.symm
      · exact congrArg _ (congrArg _
          ((runPlace_bijective T.lj (!T.ej)).1 (eq_of_heq (Sigma.mk.inj h).2)))
  · rintro (⟨k, x⟩ | c)
    · by_cases hki : k = i
      · subst hki
        obtain ⟨k', hk'⟩ := (runPlace_bijective T.li T.ei).2 x
        exact ⟨⟨Sum.inr (), E.symm (Sum.inl (Sum.inl k'))⟩, by simp [origin, E, hk']⟩
      · by_cases hkj : k = j
        · subst hkj
          obtain ⟨k', hk'⟩ := (runPlace_bijective T.lj (!T.ej)).2 x
          exact ⟨⟨Sum.inr (), E.symm (Sum.inr (Sum.inl k'))⟩, by simp [origin, E, hk']⟩
        · exact ⟨⟨Sum.inl ⟨k, hki, hkj⟩, x⟩, rfl⟩
    · cases c
      · exact ⟨⟨Sum.inr (), E.symm (Sum.inl (Sum.inr 0))⟩, by simp [origin, E]⟩
      · exact ⟨⟨Sum.inr (), E.symm (Sum.inr (Sum.inr 0))⟩, by simp [origin, E]⟩

/-- The side glued to a side. -/
noncomputable def partner (m : Σ c, Fin (tubeSides P i j c)) :
    Σ c, Fin (tubeSides P i j c) :=
  (Equiv.ofBijective _ T.origin_bijective).symm (Sum.map P.partner not (T.origin m))

/-- The origin of the side glued to a side. -/
theorem origin_partner (m : Σ c, Fin (tubeSides P i j c)) :
    T.origin (T.partner m) = Sum.map P.partner not (T.origin m) :=
  (Equiv.ofBijective _ T.origin_bijective).apply_symm_apply _

/-- A side with an old side as origin lies over it. -/
theorem pt_of_inl {m : Σ c, Fin (tubeSides P i j c)} {s : P.Side}
    (h : T.origin m = Sum.inl s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.pt m t = (P.point s (turnParam (T.turn m) t) : X) := by
  have : NeZero (P.sides i) := ⟨(Fin.pos T.li).ne'⟩
  have : NeZero (P.sides j) := ⟨(Fin.pos T.lj).ne'⟩
  have hA : (P.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hB : (P.sides j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  obtain ⟨k | u, x⟩ := m
  · obtain rfl := Sum.inl.inj h
    rfl
  · change Fin (P.sides i + 1 + (P.sides j + 1)) at x
    rcases hx : tubeParts (P.sides i) (P.sides j) x with (k | k) | (k | k) <;>
      simp only [origin, hx, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq] at h <;>
      subst h <;>
      simp only [pt, raw, tubeSides, turn, hx, Sum.elim_inl, Sum.elim_inr, val_tubeParts,
        PolygonPresentation.point, runPlace, ← rim_run]
    · have hk := runTime_mem k ht
      rw [show (k : ℕ) + t = (P.sides i) * (((k : ℕ) + t) / (P.sides i)) by field_simp,
        (T.hft _ hk).1, T.hbot _ hk]
      congr 4
      field_simp
    · have hk := runTime_mem k ht
      rw [show ((P.sides i) : ℝ) + 1 + (k : ℕ) + t =
          (P.sides i) + 1 + (P.sides j) * (((k : ℕ) + t) / (P.sides j)) by field_simp; ring,
        (T.hft _ hk).2.2.1, T.htop _ ⟨by linarith [hk.2], by linarith [hk.1]⟩]
      congr 4
      cases T.ej <;> simp [turnParam]

/-- A side with a copy of the seam as origin lies over it. -/
theorem pt_of_inr {m : Σ c, Fin (tubeSides P i j c)} {c : Bool}
    (h : T.origin m = Sum.inr c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m.1 = Sum.inr () ∧
      T.f (rim (P.sides i + 1 + (P.sides j + 1)) (m.2 + t)) =
        ⟨if c then 0 else 1, 3 * turnParam c t⟩ ∧
      T.pt m t = T.F ⟨if c then 0 else 1, 3 * turnParam c t⟩ := by
  obtain ⟨k | u, x⟩ := m
  · simp [origin] at h
  · change Fin (P.sides i + 1 + (P.sides j + 1)) at x
    rcases hx : tubeParts (P.sides i) (P.sides j) x with (k | k) | (k | k) <;>
      simp only [origin, hx, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq] at h <;>
      subst h <;>
      refine ⟨rfl, ?_⟩ <;>
      simp only [pt, raw, tubeSides, Sum.elim_inr, val_tubeParts, hx, Sum.elim_inl]
    · rw [(T.hft t ht).2.1]
      simp [turnParam]
    · rw [(T.hft t ht).2.2.2]
      simp [turnParam]

/-- A point of the strip is at the bottom, at the top or between. -/
theorem im_cases {p : ℂ} (hp : p ∈ tubeStrip) :
    (∃ t ∈ Icc (0 : ℝ) 1, p = ⟨T.v t, 0⟩) ∨ (∃ t ∈ Icc (0 : ℝ) 1, p = ⟨T.w t, 3⟩) ∨
      p.im ∈ Ioo (0 : ℝ) 3 := by
  rcases eq_or_lt_of_le hp.2.1 with h | h
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one T.hv
      (show p.re ∈ Icc (T.v 0) (T.v 1) by rw [T.hv0, T.hv1]; exact hp.1)
    exact Or.inl ⟨t, ht, Complex.ext e.symm h.symm⟩
  · rcases eq_or_lt_of_le hp.2.2 with h' | h'
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one T.hw
        (show p.re ∈ Icc (T.w 0) (T.w 1) by rw [T.hw0, T.hw1]; exact hp.1)
      exact Or.inr (Or.inl ⟨t, ht, Complex.ext e.symm h'⟩)
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- A side of one of the two polygons is on an end of the tube. -/
theorem exists_on_end (r : P.Side) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hr : r.1 = i ∨ r.1 = j) :
    ∃ p ∈ tubeStrip, (p.im = 0 ∨ p.im = 3) ∧ T.F p = (P.point r σ : X) := by
  obtain ⟨m, hm⟩ := T.origin_bijective.2 (Sum.inl r)
  have h := T.pt_of_inl hm
    (turnParam_mem_Icc.2 (Ioo_subset_Icc_self hσ) : turnParam (T.turn m) σ ∈ _)
  rw [turnParam_self] at h
  obtain ⟨k | u, x⟩ := m
  · obtain rfl := Sum.inl.inj hm
    exact (hr.elim k.2.1 k.2.2).elim
  change Fin (P.sides i + 1 + (P.sides j + 1)) at x
  refine ⟨_, T.hfm (rim_mem_closedBall _ _), ?_, h⟩
  rcases hx : tubeParts (P.sides i) (P.sides j) x with (k | k) | (k | k) <;>
    simp only [origin, hx, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at hm <;>
    simp only [val_tubeParts, hx, Sum.elim_inl, Sum.elim_inr, turn, tubeSides]
  · refine Or.inl ?_
    have hk := runTime_mem k
      (turnParam_mem_Icc.2 (Ioo_subset_Icc_self hσ) : turnParam T.ei σ ∈ _)
    have : (P.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
    rw [show (k : ℕ) + turnParam T.ei σ =
        (P.sides i) * (((k : ℕ) + turnParam T.ei σ) / (P.sides i)) by field_simp,
      (T.hft _ hk).1]
  · refine Or.inr ?_
    have hk := runTime_mem k
      (turnParam_mem_Icc.2 (Ioo_subset_Icc_self hσ) : turnParam (!T.ej) σ ∈ _)
    have : (P.sides j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
    rw [show ((P.sides i) : ℝ) + 1 + (k : ℕ) + turnParam (!T.ej) σ =
        (P.sides i) + 1 + (P.sides j) * (((k : ℕ) + turnParam (!T.ej) σ) / (P.sides j)) by
        field_simp; ring, (T.hft _ hk).2.2.1]

/-- Inside, the tube meets no open side. -/
theorem point_ne {p : ℂ} (hp : p ∈ tubeStrip) (hp' : p.im ∈ Ioo (0 : ℝ) 3) (r : P.Side)
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) : (P.point r σ : X) ≠ T.F p := fun e => by
  by_cases hr : r.1 = i ∨ r.1 = j
  · obtain ⟨q, hq, hq', e'⟩ := T.exists_on_end r hσ hr
    have := ((T.hmid p hp hp').1 q hq (e'.trans e)).1
    rcases hq' with h | h <;> linarith [hp'.1, hp'.2]
  · exact (T.hmid p hp hp').2 r.1 (not_or.1 hr).1 (not_or.1 hr).2 _ (rim_mem_closedBall _ _) e

/-- Every point over an open old side is on a side over it or over its partner. -/
theorem exists_side_of_raw_eq (r : P.Side) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (c : TubePolygon i j) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (e : T.raw c z = (P.point r σ : X)) : ∃ m r' σ', T.origin m = Sum.inl r' ∧
      ((r' = r ∧ σ' = σ) ∨ (r' = P.partner r ∧ σ' = turnParam (P.flipped r) σ)) ∧
      m.1 = c ∧ z = rim (tubeSides P i j c) (m.2 + turnParam (T.turn m) σ') := by
  rcases c with k | u
  · rcases P.side_inj r σ hσ k.1 z hz (Subtype.ext e) with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨k, hk⟩ := k
      obtain ⟨r₁, x⟩ := r
      obtain rfl : k = r₁ := h
      exact ⟨⟨Sum.inl ⟨k, hk⟩, x⟩, _, σ, rfl, Or.inl ⟨rfl, rfl⟩, rfl,
        by simpa [turn, turnParam, tubeSides] using h'⟩
    · obtain ⟨k, hk⟩ := k
      generalize hq : P.partner r = q at h h'
      obtain ⟨q₁, x⟩ := q
      obtain rfl : k = q₁ := h
      exact ⟨⟨Sum.inl ⟨k, hk⟩, x⟩, _, _, rfl, Or.inr ⟨rfl, rfl⟩, rfl,
        by simpa [turn, turnParam, tubeSides] using h'⟩
  -- the polygon of the tube
  have hfind : ∀ (n₀ : ι) (y : ℂ), y ∈ closedBall (0 : ℂ) 1 →
      (P.map n₀ y : X) = (P.point r σ : X) → ∃ (r' : P.Side) (σ' : ℝ), σ' ∈ Ioo (0 : ℝ) 1 ∧
        ((r' = r ∧ σ' = σ) ∨ (r' = P.partner r ∧ σ' = turnParam (P.flipped r) σ)) ∧
        ∃ x : Fin (P.sides n₀), r' = ⟨n₀, x⟩ ∧ y = rim (P.sides n₀) (x + σ') := by
    intro n₀ y hy e'
    rcases P.side_inj r σ hσ n₀ y hy (Subtype.ext e') with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact ⟨r, σ, hσ, Or.inl ⟨rfl, rfl⟩, r.2, rfl, h'⟩
    · exact ⟨_, _, turnParam_mem_Ioo.2 hσ, Or.inr ⟨rfl, rfl⟩, (P.partner r).2, rfl, h'⟩
  rcases T.im_cases (T.hfm hz) with ⟨t, ht, hpe⟩ | ⟨t, ht, hpe⟩ | hint
  · obtain ⟨r', σ', hσ', hor, x, rfl, hrim⟩ := hfind i _ (rim_mem_closedBall _ _)
      ((hpe ▸ T.hbot t ht).symm.trans e)
    obtain ⟨k, rfl, htk⟩ := exists_runPlace_of_rim T.li T.ei ht hσ' hrim
    refine ⟨⟨Sum.inr (), (tubeParts _ _).symm (Sum.inl (Sum.inl k))⟩, _, σ', ?_, hor, rfl, ?_⟩
    · simp only [origin, Equiv.apply_symm_apply, Sum.elim_inl]
    have : (P.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
    have hR : T.f (rim (P.sides i + 1 + (P.sides j + 1)) ((k : ℕ) + turnParam T.ei σ')) =
        T.f z := by
      rw [hpe, show (k : ℕ) + turnParam T.ei σ' = (P.sides i) * t by rw [htk]; field_simp,
        (T.hft t ht).1]
    have := congrArg T.g hR
    rw [T.hgf _ (rim_mem_closedBall _ _), T.hgf z hz] at this
    simp only [tubeSides, turn, val_tubeParts, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr]
    exact this.symm
  · obtain ⟨r', σ', hσ', hor, x, rfl, hrim⟩ := hfind j _ (rim_mem_closedBall _ _)
      ((hpe ▸ T.htop t ht).symm.trans e)
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [show turnParam T.ej t = turnParam (!T.ej) (1 - t) by cases T.ej <;> simp [turnParam]]
      at hrim
    obtain ⟨k, rfl, htk⟩ := exists_runPlace_of_rim T.lj (!T.ej) ht' hσ' hrim
    refine ⟨⟨Sum.inr (), (tubeParts _ _).symm (Sum.inr (Sum.inl k))⟩, _, σ', ?_, hor, rfl, ?_⟩
    · simp only [origin, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    have : (P.sides j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
    have hR : T.f (rim (P.sides i + 1 + (P.sides j + 1))
        (((P.sides i) : ℝ) + 1 + (k : ℕ) + turnParam (!T.ej) σ')) = T.f z := by
      rw [hpe, show ((P.sides i) : ℝ) + 1 + (k : ℕ) + turnParam (!T.ej) σ' =
          (P.sides i) + 1 + (P.sides j) * (1 - t) by rw [htk]; field_simp; ring,
        (T.hft _ ht').2.2.1]
      simp
    have := congrArg T.g hR
    rw [T.hgf _ (rim_mem_closedBall _ _), T.hgf z hz] at this
    simp only [tubeSides, turn, val_tubeParts, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr]
    exact this.symm
  · exact absurd e.symm (T.point_ne (T.hfm hz) hint r hσ)

end TubeCut

end NormalSurfaces
