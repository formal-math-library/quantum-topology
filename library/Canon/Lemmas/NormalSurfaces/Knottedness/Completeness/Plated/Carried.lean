/-
Patterns put together from patterns carried along maps of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Rim

/-!
# Patterns carried along maps of darts

A map of darts that keeps rims and numbers of points carries places and points, their cyclic order
and the arcs of heights. Patterns whose darts together are those of a complex, and that agree where
the gluing leads from one to another, make one pattern.

## Main definitions

* `PatternedComplex.IsPlaceOver`, `PatternedComplex.IsPointOver`: carried places and points.

## Main results

* `PatternedComplex.IsHeight.arcFun_isPointOver`: carried heights carry arcs.
* `PatternedComplex.exists_pattern_of_pieces`: the pattern of pieces.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

section Over

variable {X C : PatternedComplex} {a : Fin X.size → ℕ} {c : Fin C.size → ℕ}

/-- The place `y` has the number of `x` on the dart to which that of `x` is carried. -/
def IsPlaceOver (f : Fin X.size → Fin C.size) (x : Place a) (y : Place c) : Prop :=
  y.1 = f x.1 ∧ y.2.1 = x.2.1

/-- The point `q` has the number of `p` on the dart to which that of `p` is carried. -/
def IsPointOver (f : Fin X.size → Fin C.size) (p : Point a) (q : Point c) : Prop :=
  q.1 = f p.1 ∧ q.2.1 = p.2.1

/-- A map of darts of some rims that keeps the rims and the numbers of points. -/
structure IsCarrying (f : Fin X.size → Fin C.size) (dom : Fin X.size → Prop)
    (a : Fin X.size → ℕ) (c : Fin C.size → ℕ) : Prop where
  /-- The rims are whole. -/
  dom_next : ∀ x, dom x → dom (X.next x)
  /-- The rims are kept. -/
  map_next : ∀ x, dom x → f (X.next x) = C.next (f x)
  /-- Different darts go to different darts. -/
  injOn : ∀ x y, dom x → dom y → f x = f y → x = y
  /-- The numbers are kept. -/
  count_map : ∀ x, dom x → c (f x) = a x

variable {f : Fin X.size → Fin C.size} {dom : Fin X.size → Prop}

/-- The places before and after carried points are carried. -/
theorem IsPointOver.place_before {p : Point a} {q : Point c} (h : IsPointOver f p q) :
    IsPlaceOver f p.place q.place ∧ IsPlaceOver f p.before q.before :=
  ⟨⟨h.1, by simp only [Point.place, Fin.val_succ, h.2]⟩, h.1, h.2⟩

/-- Two places carried from one are one. -/
theorem IsPlaceOver.right_unique {x : Place a} {y y' : Place c} (h : IsPlaceOver f x y)
    (h' : IsPlaceOver f x y') : y = y' :=
  Place.ext_val (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- Two points carried from one are one. -/
theorem IsPointOver.right_unique {p : Point a} {q q' : Point c} (h : IsPointOver f p q)
    (h' : IsPointOver f p q') : q = q' :=
  Point.ext_val (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

namespace IsCarrying

variable (hf : IsCarrying f dom a c)
include hf

/-- The rim of a carried dart is carried. -/
theorem dom_of_sameRegion {x y : Fin X.size} (hx : dom x) (hxy : X.SameRegion x y) : dom y := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
  clear hxy
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hf.dom_next _ ih

/-- A region goes into one region. -/
theorem sameRegion {x y : Fin X.size} (hx : dom x) (hxy : X.SameRegion x y) :
    C.SameRegion (f x) (f y) := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
  clear hxy
  suffices dom ((X.next ^ n) x) ∧ C.SameRegion (f x) (f ((X.next ^ n) x)) from this.2
  induction n with
  | zero => exact ⟨hx, Perm.SameCycle.refl _ _⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    refine ⟨hf.dom_next _ ih.1, ?_⟩
    rw [hf.map_next _ ih.1]
    exact ih.2.apply_right

/-- Each place of a rim is carried. -/
theorem exists_place {x : Place a} (hx : dom x.1) : ∃ y : Place c, IsPlaceOver f x y :=
  ⟨⟨f x.1, ⟨x.2.1, by rw [hf.count_map _ hx]; exact x.2.2⟩⟩, rfl, rfl⟩

/-- Each point of a rim is carried. -/
theorem exists_point {p : Point a} (hp : dom p.1) : ∃ q : Point c, IsPointOver f p q :=
  ⟨⟨f p.1, ⟨p.2.1, by rw [hf.count_map _ hp]; exact p.2.2⟩⟩, rfl, rfl⟩

/-- A place is carried from one. -/
theorem left_unique {x x' : Place a} {y : Place c} (hx : dom x.1) (hx' : dom x'.1)
    (h : IsPlaceOver f x y) (h' : IsPlaceOver f x' y) : x = x' :=
  Place.ext_val (hf.injOn _ _ hx hx' (h.1.symm.trans h'.1)) (h.2.symm.trans h'.2)

/-- A point is carried from one. -/
theorem left_unique_point {p p' : Point a} {q : Point c} (hp : dom p.1) (hp' : dom p'.1)
    (h : IsPointOver f p q) (h' : IsPointOver f p' q) : p = p' :=
  Point.ext_val (hf.injOn _ _ hp hp' (h.1.symm.trans h'.1)) (h.2.symm.trans h'.2)

/-- The walk along a rim is carried. -/
theorem iterate_succPlace {x : Place a} {y : Place c} (hx : dom x.1) (h : IsPlaceOver f x y)
    (n : ℕ) : dom ((succPlace a)^[n] x).1 ∧
      IsPlaceOver f ((succPlace a)^[n] x) ((succPlace c)^[n] y) := by
  induction n with
  | zero => exact ⟨hx, h⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    generalize (succPlace a)^[n] x = u at ih
    generalize (succPlace c)^[n] y = v at ih
    obtain ⟨hu, h₁, h₂⟩ := ih
    have hcount : c v.1 = a u.1 := by rw [h₁, hf.count_map _ hu]
    by_cases hlt : u.2.1 < a u.1
    · rw [succPlace, dif_pos hlt, succPlace, dif_pos (show v.2.1 < c v.1 by omega)]
      exact ⟨hu, h₁, by simp only [h₂]⟩
    · rw [succPlace, dif_neg hlt, succPlace, dif_neg (show ¬ v.2.1 < c v.1 by omega)]
      exact ⟨hf.dom_next _ hu, by rw [hf.map_next _ hu, ← h₁], rfl⟩

/-- **The cyclic order is carried.** -/
theorem between_iff {x y z : Place a} {x' y' z' : Place c} (hx : dom x.1) (hy : dom y.1)
    (hz : dom z.1) (h₁ : IsPlaceOver f x x') (h₂ : IsPlaceOver f y y')
    (h₃ : IsPlaceOver f z z') : Between x' y' z' ↔ Between x y z := by
  have key := hf.iterate_succPlace hx h₁
  constructor
  · rintro ⟨k, hk, e, hne⟩
    refine ⟨k, hk, hf.left_unique (key k).1 hz (key k).2 (e ▸ h₃), fun j hj e' => hne j hj ?_⟩
    exact (key j).2.right_unique (e' ▸ h₂)
  · rintro ⟨k, hk, e, hne⟩
    refine ⟨k, hk, (key k).2.right_unique (e ▸ h₃), fun j hj e' => hne j hj ?_⟩
    exact hf.left_unique (key j).1 hy (key j).2 (e' ▸ h₂)

/-- A fall is carried. -/
theorem isFall {h : Place a → ℤ} {h' : Place c → ℤ}
    (hval : ∀ x y, dom x.1 → IsPlaceOver f x y → h' y = h x) {x : Place a} {y : Place c}
    (hx : dom x.1) (hxy : IsPlaceOver f x y) {l : ℤ} {p : Point a} {q : Point c}
    (hpq : IsPointOver f p q) (hfall : IsHeight.IsFall h x l p) : IsHeight.IsFall h' y l q := by
  obtain ⟨n, hn, habove, hle⟩ := hfall
  have key := hf.iterate_succPlace hx hxy
  have hp : dom p.1 := by
    have := (key n).1
    rwa [hn] at this
  obtain ⟨hplace, hbefore⟩ := hpq.place_before
  refine ⟨n, (key n).2.right_unique (hn ▸ hbefore), fun j hj => ?_, ?_⟩
  · rw [hval _ _ (key j).1 (key j).2]
    exact habove j hj
  · rw [hval _ _ (show dom p.place.1 from hp) hplace]
    exact hle

end IsCarrying

/-- **Carried heights carry arcs.** -/
theorem IsHeight.arcFun_isPointOver {h : Place a → ℤ} {h' : Place c → ℤ}
    (hf : IsCarrying f dom a c) (hh : IsHeight h) (hh' : IsHeight h')
    (hval : ∀ x y, dom x.1 → IsPlaceOver f x y → h' y = h x) {p : Point a} {q : Point c}
    (hp : dom p.1) (hpq : IsPointOver f p q) : IsPointOver f (hh.arcFun p) (hh'.arcFun q) := by
  obtain ⟨u, v, hpuv, hu, hfall, huv, hvu⟩ := hh.exists_arc p
  have hdu : dom u.1 := by
    rcases hpuv with rfl | rfl
    · exact hp
    · exact hf.dom_of_sameRegion hp (IsFall.sameRegion hfall).symm
  have hdv : dom v.1 := hf.dom_of_sameRegion hdu (IsFall.sameRegion hfall)
  obtain ⟨u', hu'⟩ := hf.exists_point hdu
  obtain ⟨v', hv'⟩ := hf.exists_point hdv
  obtain ⟨hplace, hbefore⟩ := hu'.place_before
  have hup : IsUp h' u' := by
    rw [IsUp, hval _ _ (show dom u.before.1 from hdu) hbefore,
      hval _ _ (show dom u.place.1 from hdu) hplace]
    exact hu
  have hfall' : IsFall h' u'.place (h' u'.before) v' := by
    rw [hval _ _ (show dom u.before.1 from hdu) hbefore]
    exact hf.isFall hval (show dom u.place.1 from hdu) hplace hv' hfall
  rcases hpuv with rfl | rfl
  · rw [huv, hpq.right_unique hu', hh'.arcFun_of_isUp hup hfall']
    exact hv'
  · rw [hvu, hpq.right_unique hv', hh'.arcFun_fall hfall']
    exact hu'

end Over

variable {C : PatternedComplex} {ι : Type*} {Y : ι → PatternedComplex}
  {f : ∀ i, Fin (Y i).size → Fin C.size} {dom : ∀ i, Fin (Y i).size → Prop}

/-- **Patterns of pieces make one pattern** when each dart is of one piece and the arcs agree
where the gluing leads from piece to piece. -/
theorem exists_pattern_of_pieces (Q : ∀ i, (Y i).Pattern) {count : Fin C.size → ℕ}
    (hf : ∀ i, IsCarrying (f i) (dom i) (Q i).count count)
    (hcover : ∀ d, ∃ i x, dom i x ∧ f i x = d)
    (happart : ∀ i j x y, dom i x → dom j y → f i x = f j y → i = j)
    (hflip : ∀ d, count (C.flip d) = count d) (hglue : ∀ d, count (C.glue d) = count d)
    (hcap : ∀ d, C.kind d = .cap → count d = 0)
    (harc : ∀ i j (p : Point (Q i).count) (p' : Point (Q j).count) (q q₁ : Point count),
      dom i p.1 → dom j p'.1 → IsPointOver (f i) p q →
      IsPointOver (f j) p' (reversePoint C.glue C.glue_glue hglue q) →
      IsPointOver (f i) ((Q i).arc p) q₁ →
      IsPointOver (f j) ((Q j).arc p') (reversePoint C.glue C.glue_glue hglue q₁)) :
    ∃ R : C.Pattern, R.count = count ∧ ∀ i (p : Point (Q i).count) (q : Point R.count),
      dom i p.1 → IsPointOver (f i) p q → IsPointOver (f i) ((Q i).arc p) (R.arc q) := by
  classical
  have hex : ∀ q : Point count, ∃ i, ∃ p : Point (Q i).count,
      dom i p.1 ∧ IsPointOver (f i) p q := fun q => by
    obtain ⟨i, x, hx, e⟩ := hcover q.1
    refine ⟨i, ⟨x, ⟨q.2.1, ?_⟩⟩, hx, e.symm, rfl⟩
    have h₁ := (hf i).count_map x hx
    rw [e] at h₁
    exact h₁ ▸ q.2.2
  have harcdom : ∀ {i} {p : Point (Q i).count}, dom i p.1 → dom i ((Q i).arc p).1 :=
    fun {i p} hp => (hf i).dom_of_sameRegion hp ((Q i).sameRegion_arc p)
  have hto : ∀ q : Point count, ∃ q' : Point count, ∀ i (p : Point (Q i).count), dom i p.1 →
      IsPointOver (f i) p q → IsPointOver (f i) ((Q i).arc p) q' := fun q => by
    obtain ⟨i, p, hp, hpq⟩ := hex q
    obtain ⟨q', hq'⟩ := (hf i).exists_point (harcdom hp)
    refine ⟨q', fun j p' hp' hpq' => ?_⟩
    obtain rfl := happart i j _ _ hp hp' (hpq.1.symm.trans hpq'.1)
    obtain rfl := (hf i).left_unique_point hp hp' hpq hpq'
    exact hq'
  choose A hA using hto
  have hAA : ∀ q, A (A q) = q := fun q => by
    obtain ⟨i, p, hp, hpq⟩ := hex q
    have h := hA _ i _ (harcdom hp) (hA q i p hp hpq)
    rw [(Q i).arc_arc] at h
    exact h.right_unique hpq
  refine ⟨{
    count := count
    count_flip := hflip
    count_glue := hglue
    count_eq_zero_of_cap := hcap
    arc := Involutive.toPerm A hAA
    arc_arc := hAA
    arc_ne := fun q e => ?_
    sameRegion_arc := fun q => ?_
    between_arc := fun q r hb => ?_
    arc_glue := fun q => ?_ }, rfl, fun i p q hp hpq => hA q i p hp hpq⟩
  · obtain ⟨i, p, hp, hpq⟩ := hex q
    have h := hA q i p hp hpq
    rw [show A q = q from e] at h
    exact (Q i).arc_ne p ((hf i).left_unique_point (harcdom hp) hp h hpq)
  · obtain ⟨i, p, hp, hpq⟩ := hex q
    change C.SameRegion q.1 (A q).1
    rw [(hA q i p hp hpq).1, hpq.1]
    exact (hf i).sameRegion hp ((Q i).sameRegion_arc p)
  · obtain ⟨i, p, hp, hpq⟩ := hex q
    have hreg : C.SameRegion q.1 r.1 := Between.sameRegion hb
    obtain ⟨k, hk, e, -⟩ := id hb
    obtain ⟨hpl, -⟩ := hpq.place_before
    obtain ⟨hdom, hover⟩ := (hf i).iterate_succPlace (show dom i p.place.1 from hp) hpl k
    rw [e] at hover
    set w := (succPlace (Q i).count)^[k] p.place
    have hw : 0 < w.2.1 := by
      have := hover.2
      simp only [Point.place, Fin.val_succ] at this
      omega
    let p' : Point (Q i).count := ⟨w.1, ⟨w.2.1 - 1, by have := w.2.2; omega⟩⟩
    have hp' : IsPointOver (f i) p' r := ⟨hover.1, by
      have := hover.2
      simp only [Point.place, Fin.val_succ] at this
      show r.2.1 = w.2.1 - 1
      omega⟩
    have hwp : p'.place = w := Place.ext_val rfl (by
      simp only [p', Point.place, Fin.val_succ]
      omega)
    rw [← hwp] at hdom
    change Between q.place (A q).place (A r).place
    change Between q.place (A q).place r.place at hb
    rw [(hf i).between_iff hp (harcdom hp) hdom hpl (hA q i p hp hpq).place_before.1
      hp'.place_before.1] at hb
    exact ((hf i).between_iff hp (harcdom hp) (harcdom hdom) hpl (hA q i p hp hpq).place_before.1
      (hA r i p' hdom hp').place_before.1).2 ((Q i).between_arc p p' hb)
  · obtain ⟨i, p, hp, hpq⟩ := hex q
    obtain ⟨j, p', hp', hpq'⟩ := hex (reversePoint C.glue C.glue_glue hglue q)
    change A (reversePoint C.glue C.glue_glue hglue q) =
      reversePoint C.glue C.glue_glue hglue (A q)
    exact (hA _ j p' hp' hpq').right_unique
      (harc i j p p' q (A q) hp hp' hpq hpq' (hA q i p hp hpq))

end NormalSurfaces.Knottedness.PatternedComplex
