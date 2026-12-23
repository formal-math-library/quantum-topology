import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.AtAssoc
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Links

/-!
# Series on the circle acting at the components

Series of framed diagrams on the circle act at a component as an algebra: the unit acts
trivially and a product as the composite. So actions on all components multiply componentwise.

## Main results

* `Canon.FiniteType.CircleChordSeries.connectSumAt_mul`
* `Canon.FiniteType.CircleChordSeries.foldr_connectSumAt_mul`
-/

noncomputable section

namespace Canon.FiniteType

/-- Two connected sums at one component, the product written as a connected sum at the circle. -/
theorem FramedChordSpace.connectSumAt_connectSumAt {R : Type*} [CommRing R] {X : Skeleton}
    {i j k l m n : ℕ} (c : X.Component) (h₁ : i + j = m) (h₂ : m + k = n) (h₃ : i + l = n)
    (h₄ : j + k = l) (a : FramedChordSpace R X i) (b : FramedChordSpace R Skeleton.circle j)
    (b' : FramedChordSpace R Skeleton.circle k) :
    connectSumAt c h₂ (connectSumAt c h₁ a b) b' =
      connectSumAt c h₃ a (connectSumAt (X := Skeleton.circle) (.inl 0) h₄ b b') := by
  subst h₄
  rw [connectSumAt_circle, connectSumAt_assoc c h₁ h₂ h₃]

namespace CircleChordSeries

variable {R : Type*} [CommRing R] {X : Skeleton}

/-- The unit acts trivially. -/
theorem connectSumAt_one (c : X.Component) (Y : ∀ m, FramedChordSpace R X m) :
    connectSumAt c 1 Y = Y := by
  funext m
  rw [connectSumAt, Finset.sum_eq_single ⟨(m, 0), by simp⟩ (fun p _ hp => ?_)
    (fun h => absurd (Finset.mem_attach _ _) h)]
  · rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_pos rfl,
      show DirectSum.component R ℕ (CircleChordSpace R) 0 1 = FramedChordSpace.circleOne from
        DirectSum.component.lof_self R (M := CircleChordSpace R) 0 _]
    exact FramedChordSpace.connectSumAt_circleOne c _ _
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    have hb : b ≠ 0 := fun h => hp (Subtype.ext (Prod.ext
      (by have := Finset.mem_antidiagonal.1 hab; dsimp only at h this ⊢; omega) h))
    rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_neg hb, map_zero,
      map_zero]

/-- The action of a product is the composite of the actions. -/
theorem connectSumAt_mul (c : X.Component) (z w : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R X m) :
    connectSumAt c (z * w) Y = connectSumAt c w (connectSumAt c z Y) := by
  funext m
  simp only [connectSumAt, component_mul', map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.1.1.1 + x.2.1.1, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.1.1.1, x.2.1.1), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1, x.2.1.2 + x.1.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.2, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ -
    obtain rfl : p + q = b := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ -
    obtain rfl : p + q = a := Finset.mem_antidiagonal.1 h'
    rfl
  · obtain ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ := x
    have hb : p + q = b := by simpa using h'
    subst hb
    dsimp only
    exact (FramedChordSpace.connectSumAt_connectSumAt c _ _ _ _ _ _ _).symm

/-- Two rounds of actions are one round of the products. -/
theorem foldr_connectSumAt_mul {ι : Type*} (g : ι → X.Component) (hg : Function.Injective g)
    (z w : ι → CircleChordSeries R) {l : List ι} (hl : l.Nodup)
    (Y : ∀ m, FramedChordSpace R X m) :
    l.foldr (fun i => connectSumAt (g i) (w i)) (l.foldr (fun i => connectSumAt (g i) (z i)) Y) =
      l.foldr (fun i => connectSumAt (g i) (z i * w i)) Y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have hmove : ∀ l' : List ι, a ∉ l' → ∀ W,
        l'.foldr (fun i => connectSumAt (g i) (w i)) (connectSumAt (g a) (z a) W) =
          connectSumAt (g a) (z a) (l'.foldr (fun i => connectSumAt (g i) (w i)) W) := by
      intro l' hl' W
      induction l' with
      | nil => rfl
      | cons b l' ih' =>
        rw [List.mem_cons, not_or] at hl'
        rw [List.foldr_cons, List.foldr_cons, ih' hl'.2,
          connectSumAt_comm (hg.ne hl'.1) (z a) (w b)]
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, hmove l ha, ← connectSumAt_mul, ih hl]

/-- An action at one of the components joins the actions on all of them. -/
theorem connectSumAt_foldr {ι : Type*} [DecidableEq ι] (g : ι → X.Component)
    (hg : Function.Injective g) (a : ι) (x : CircleChordSeries R) (z : ι → CircleChordSeries R)
    {l : List ι} (hl : l.Nodup) (ha : a ∈ l) (Y : ∀ m, FramedChordSpace R X m) :
    connectSumAt (g a) x (l.foldr (fun i => connectSumAt (g i) (z i)) Y) =
      l.foldr (fun i => connectSumAt (g i) (if i = a then z i * x else z i)) Y := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    rw [List.foldr_cons, List.foldr_cons]
    rcases eq_or_ne b a with rfl | hne
    · rw [if_pos rfl, connectSumAt_mul]
      exact congrArg (fun W => connectSumAt (g b) x (connectSumAt (g b) (z b) W))
        (List.foldr_ext _ _ Y fun i hi W => by rw [if_neg (ne_of_mem_of_not_mem hi hb)])
    · rw [if_neg hne, connectSumAt_comm (hg.ne hne), ih hl ((List.mem_cons.1 ha).resolve_left
        hne.symm)]

end CircleChordSeries

end Canon.FiniteType
