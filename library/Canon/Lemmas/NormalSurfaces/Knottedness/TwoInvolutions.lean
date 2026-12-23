/-
The classes of two involutions, walked and counted.
-/
import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Max

/-!
# Classes of two involutions

The class of a point under two involutions `a`, `b` of a finite set is swept out by the powers of
`b ∘ a` at the point and at its image under `a`.  When a label tells the points of each class
apart, as many steps as there are labels suffice, and the classes in a closed set are as many as
the points that carry the least label of their class.

## Main definitions

* `Knottedness.walkList`: the points met in a given number of steps.
* `Knottedness.IsLeastInClass`: the point with the least label of its class.

## Main results

* `Knottedness.mem_walkList_iff`, `Knottedness.card_classes_eq_card_least`.
* `Knottedness.map_walkList`, `Knottedness.map_label_walkList_eq`: walks under maps and relations.
-/

namespace NormalSurfaces.Knottedness

open Function Finset StateCircles

variable {Φ β : Type*} (a b : Φ → Φ)

/-- The points met in `n` double steps from a point and from its image under the first map. -/
def walkList (n : ℕ) (x : Φ) : List Φ :=
  (List.range n).flatMap fun k => [(b ∘ a)^[k] x, (b ∘ a)^[k] (a x)]

/-- The label of the point is least in its class. -/
def IsLeastInClass [LE β] (π : Φ → β) (x : Φ) : Prop :=
  ∀ y, circleSetoid a b x y → π x ≤ π y

variable {a b}

/-- The double steps stay in the class. -/
theorem circleSetoid_iterate (k : ℕ) (x : Φ) : circleSetoid a b x ((b ∘ a)^[k] x) := by
  induction k with
  | zero => exact (circleSetoid a b).refl' x
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (circleSetoid a b).trans' ih <|
      (circleSetoid a b).trans' (circleSetoid_left a b _) (circleSetoid_right a b _)

/-- Between equal numbers of double steps the first involution is undone. -/
theorem iterate_apply_iterate (ha : Involutive a) (hb : Involutive b) (k : ℕ) (x : Φ) :
    (b ∘ a)^[k] (a ((b ∘ a)^[k] x)) = a x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply' (b ∘ a) k (a _), iterate_succ_apply (b ∘ a) k x, ih]
    simp [ha _, hb _]

/-- Maps that carry both involutions to others carry the walks to walks. -/
theorem map_walkList {Ψ : Type*} {a' b' : Ψ → Ψ} {f : Φ → Ψ} (hfa : ∀ y, f (a y) = a' (f y))
    (hfb : ∀ y, f (b y) = b' (f y)) (n : ℕ) (x : Φ) :
    (walkList a b n x).map f = walkList a' b' n (f x) := by
  have key : ∀ k z, f ((b ∘ a)^[k] z) = (b' ∘ a')^[k] (f z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [iterate_succ_apply, iterate_succ_apply, ih]; simp [hfa, hfb]
  simp [walkList, List.map_flatMap, key, hfa]

/-- Points joined by a relation that both involutions keep have walks with the same labels when
joined points have the same label. -/
theorem map_label_walkList_eq {R : Φ → Φ → Prop} (π : Φ → β)
    (ha : ∀ x y, R x y → R (a x) (a y)) (hb : ∀ x y, R x y → R (b x) (b y))
    (hπ : ∀ x y, R x y → π x = π y) (n : ℕ) {x y : Φ} (h : R x y) :
    (walkList a b n x).map π = (walkList a b n y).map π := by
  have key : ∀ k u v, R u v → R ((b ∘ a)^[k] u) ((b ∘ a)^[k] v) := by
    intro k
    induction k with
    | zero => exact fun u v huv => huv
    | succ k ih =>
      intro u v huv
      rw [iterate_succ_apply, iterate_succ_apply]
      exact ih _ _ (hb _ _ (ha _ _ huv))
  simp only [walkList, List.map_flatMap, List.map_cons, List.map_nil]
  refine congrArg (fun g : ℕ → List β => (List.range n).flatMap g) (funext fun k => ?_)
  rw [hπ _ _ (key k x y h), hπ _ _ (key k _ _ (ha x y h))]

variable [Finite Φ]

/-- Numbers of steps may be reduced by the period. -/
theorem exists_iterate_eq {f : Φ → Φ} (hf : Injective f) (z : Φ) (k : ℕ) :
    ∃ j < minimalPeriod f z, f^[j] z = f^[k] z :=
  ⟨k % minimalPeriod f z,
    Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts z)),
    iterate_mod_minimalPeriod_eq⟩

/-- A class is swept out by the double steps from a point and from its image. -/
theorem exists_iterate_of_circleSetoid (ha : Involutive a) (hb : Involutive b) {x y : Φ}
    (h : circleSetoid a b x y) :
    ∃ k, y = (b ∘ a)^[k] x ∨ y = (b ∘ a)^[k] (a x) := by
  have hinj : Injective (b ∘ a) := hb.injective.comp ha.injective
  let S : Φ → Prop := fun y => ∃ k, y = (b ∘ a)^[k] x ∨ y = (b ∘ a)^[k] (a x)
  have back : ∀ k z, ∃ r, a ((b ∘ a)^[k] z) = (b ∘ a)^[r] (a z) := by
    intro k z
    set w := a ((b ∘ a)^[k] z) with hw
    have hp := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts w)
    refine ⟨k * (minimalPeriod (b ∘ a) w - 1), ?_⟩
    rw [← iterate_apply_iterate ha hb k z, ← hw, ← iterate_add_apply]
    have e : k * (minimalPeriod (b ∘ a) w - 1) + k = minimalPeriod (b ∘ a) w * k := by
      obtain ⟨p, hp'⟩ := Nat.exists_eq_add_of_le hp
      rw [hp']
      simp
      ring
    rw [e]
    exact ((isPeriodicPt_minimalPeriod _ _).mul_const k).eq.symm
  have stepA : ∀ u, S u → S (a u) := by
    rintro u ⟨k, rfl | rfl⟩
    · obtain ⟨r, hr⟩ := back k x
      exact ⟨r, .inr hr⟩
    · obtain ⟨r, hr⟩ := back k (a x)
      exact ⟨r, .inl (by rw [hr, ha x])⟩
  have stepH : ∀ u, S u → S ((b ∘ a) u) := by
    rintro u ⟨k, rfl | rfl⟩
    · exact ⟨k + 1, .inl (iterate_succ_apply' _ _ _).symm⟩
    · exact ⟨k + 1, .inr (iterate_succ_apply' _ _ _).symm⟩
  have stepB : ∀ u, S u → S (b u) := fun u hu => by
    simpa [ha u] using stepH _ (stepA u hu)
  have key : ∀ u v, circleSetoid a b u v → (S u ↔ S v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨stepA u, fun hv => ha u ▸ stepA _ hv⟩
      · exact ⟨stepB u, fun hv => hb u ▸ stepB _ hv⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x y h).1 ⟨0, .inl rfl⟩

/-- **As many steps as labels reach the whole class** when the labels tell its points apart. -/
theorem mem_walkList_iff [Fintype β] (ha : Involutive a) (hb : Involutive b) (π : Φ → β) {x : Φ}
    (hinj : ∀ y z, circleSetoid a b x y → circleSetoid a b x z → π y = π z → y = z) {n : ℕ}
    (hn : Fintype.card β ≤ n) (y : Φ) : y ∈ walkList a b n x ↔ circleSetoid a b x y := by
  have hax : circleSetoid a b x (a x) := circleSetoid_left a b x
  simp only [walkList, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, -, rfl | rfl⟩
    · exact circleSetoid_iterate k x
    · exact (circleSetoid a b).trans' hax (circleSetoid_iterate k (a x))
  · intro h
    have bound : ∀ z, circleSetoid a b x z → minimalPeriod (b ∘ a) z ≤ n := by
      intro z hz
      refine le_trans ?_ hn
      rw [← Fintype.card_fin (minimalPeriod (b ∘ a) z)]
      refine Fintype.card_le_of_injective (fun j => π ((b ∘ a)^[(j : ℕ)] z)) fun i j hij => ?_
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2
        (hinj _ _ ((circleSetoid a b).trans' hz (circleSetoid_iterate _ z))
          ((circleSetoid a b).trans' hz (circleSetoid_iterate _ z)) hij))
    obtain ⟨k, rfl | rfl⟩ := exists_iterate_of_circleSetoid ha hb h
    · obtain ⟨j, hj, e⟩ := exists_iterate_eq (hb.injective.comp ha.injective) x k
      exact ⟨j, hj.trans_le (bound x ((circleSetoid a b).refl' x)), .inl e.symm⟩
    · obtain ⟨j, hj, e⟩ := exists_iterate_eq (hb.injective.comp ha.injective) (a x) k
      exact ⟨j, hj.trans_le (bound _ hax), .inr e.symm⟩

omit [Finite Φ] in
open scoped Classical in
/-- **The classes in a closed set are as many as its least labelled points.** -/
theorem card_classes_eq_card_least [LinearOrder β] (π : Φ → β) (s : Finset Φ)
    (hs : ∀ x ∈ s, ∀ y, circleSetoid a b x y → y ∈ s)
    (hinj : ∀ x ∈ s, ∀ y, circleSetoid a b x y → π x = π y → x = y) :
    Nat.card (Quotient ((circleSetoid a b).comap (Subtype.val : {x // x ∈ s} → Φ))) =
      (s.filter (IsLeastInClass a b π)).card := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun x => Quotient.mk _ (⟨x.1, (mem_filter.1 x.2).1⟩ : {x // x ∈ s})) ⟨?_, ?_⟩
  · intro x y h
    have hxy' := Quotient.exact h
    have hxy : circleSetoid a b x.1 y.1 := hxy'
    refine Subtype.ext (hinj _ (mem_filter.1 x.2).1 _ hxy (le_antisymm ?_ ?_))
    · exact (mem_filter.1 x.2).2 _ hxy
    · exact (mem_filter.1 y.2).2 _ ((circleSetoid a b).symm' hxy)
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
      obtain ⟨m, hm, hmin⟩ := exists_min_image (s.filter fun y => circleSetoid a b z.1 y) π
        ⟨z.1, mem_filter.2 ⟨z.2, (circleSetoid a b).refl' _⟩⟩
      obtain ⟨hms, hzm⟩ := mem_filter.1 hm
      refine ⟨⟨m, mem_filter.2 ⟨hms, fun y hy => hmin y (mem_filter.2
        ⟨hs m hms y hy, (circleSetoid a b).trans' hzm hy⟩)⟩⟩, Quotient.sound ?_⟩
      exact (circleSetoid a b).symm' hzm

end NormalSurfaces.Knottedness
