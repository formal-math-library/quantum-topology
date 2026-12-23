import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ChainTimes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ComposedBoxes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CubeDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Lattice

/-!
# The prism on a cube functor and on a refinement

The prism on a functor on the `n`-cube is its pullback to the `(n + 1)`-cube along the projection
forgetting the first coordinate, with identity spans on the edges that change only that
coordinate. A refinement pulls back too: a chain is projected, and an element met twice keeps the
smaller of its two times.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

/-- Reading a box inside the unit box gives that box. -/
theorem Box.unit_comp {k : ℕ} (B : Box k) : (Box.unit k).comp B = B := by
  ext i <;> simp [Box.comp, Box.unit]

/-- The unit box read inside a box is that box. -/
theorem Box.comp_unit {k : ℕ} (B : Box k) : B.comp (Box.unit k) = B := by
  ext i <;> simp [Box.comp, Box.unit]

variable {n k : ℕ}

/-- Forgetting the first coordinate is monotone. -/
theorem tail_le_tail {u v : CubeVertex (n + 1)} (h : v ≤ u) : Fin.tail v ≤ Fin.tail u :=
  fun i => h i.succ

namespace BurnsideCubeFunctor

open DiagramHom in
/-- The prism on a cube functor. -/
def prism (F : BurnsideCubeFunctor n) : BurnsideCubeFunctor (n + 1) where
  obj w := F.obj (Fin.tail w)
  hom u w _ := DiagramHom F (Fin.tail u) (Fin.tail w)
  finite_obj _ := F.finite_obj _
  finite_hom _ _ _ := inferInstance
  src := DiagramHom.src
  tgt := DiagramHom.tgt
  comp huv hvw :=
    Equiv.ofBijective _ (bijective_compose (tail_le_tail huv.le) (tail_le_tail hvw.le))
  src_comp _ _ p := src_compose _ _ p.2
  tgt_comp _ _ p := tgt_compose _ _ p.2
  comp_assoc _ _ _ a b c hab hbc := compose_assoc c b a hab hbc

end BurnsideCubeFunctor

namespace SpatialRefinement

variable {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- Some chain from `u` to `w` contains all elements between them whose time is not `1`. -/
def IsSupported (u w : CubeVertex n) (T : CubeVertex n → I) : Prop :=
  ∃ (m : ℕ) (c : Fin m → CubeVertex n), IsChainBetween u c w ∧
    ∀ v, w < v → v < u → T v ≠ 1 → v ∈ range c

/-- The empty chain between two vertices. -/
theorem isChainBetween_elim0 {u w : CubeVertex n} (h : w < u) :
    IsChainBetween u (Fin.elim0 : Fin 0 → CubeVertex n) w :=
  ⟨h, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

open Classical in
/-- The boxes of the times `T` between two vertices. -/
def boxesAt {u w : CubeVertex n} (h : w < u) (T : CubeVertex n → I) :
    BoxSpace k (F.src : F.hom u w h → F.obj u) :=
  if hs : IsSupported u w T then r.boxes hs.choose_spec.choose_spec.1 (T ∘ hs.choose_spec.choose)
  else r.boxes (isChainBetween_elim0 h) Fin.elim0

/-- The boxes at given times are those of any chain containing all times other than one. -/
theorem boxesAt_eq {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w) (T : CubeVertex n → I)
    (h : ∀ v, w < v → v < u → T v ≠ 1 → v ∈ range c) :
    r.boxesAt hc.1 T = r.boxes hc (T ∘ c) := by
  have hs : IsSupported u w T := ⟨m, c, hc, h⟩
  rw [boxesAt, dif_pos hs]
  obtain ⟨hc', h'⟩ := hs.choose_spec.choose_spec
  exact BoxSpace.ext (funext fun a => r.boxes_eq_of_times hc' hc T
    (fun i hi => h _ (hc'.2.2.1 i) (hc'.2.1 i) hi) (fun i hi => h' _ (hc.2.2.1 i) (hc.2.1 i) hi) a)

/-- The boxes depend only on the times strictly between the ends. -/
theorem boxesAt_congr {u w : CubeVertex n} (h : w < u) {T T' : CubeVertex n → I}
    (hT : ∀ v, w < v → v < u → T v = T' v) : r.boxesAt h T = r.boxesAt h T' := by
  by_cases hs : IsSupported u w T
  · obtain ⟨m, c, hc, hsup⟩ := hs
    rw [r.boxesAt_eq hc T hsup, r.boxesAt_eq hc T' fun v h₁ h₂ h₃ =>
      hsup v h₁ h₂ (by rwa [hT v h₁ h₂]),
      show T ∘ c = T' ∘ c from funext fun i => hT _ (hc.2.2.1 i) (hc.2.1 i)]
  · rw [boxesAt, boxesAt, dif_neg hs, dif_neg]
    rintro ⟨m, c, hc, hsup⟩
    exact hs ⟨m, c, hc, fun v h₁ h₂ h₃ => hsup v h₁ h₂ (by rwa [← hT v h₁ h₂])⟩

/-- At a time zero the boxes are composites. -/
theorem boxesAt_zero {u z w : CubeVertex n} (huz : z < u) (hzw : w < z) {T : CubeVertex n → I}
    (hs : IsSupported u w T) (hz : T z = 0) (a : F.hom u z huz) (b : F.hom z w hzw)
    (hab : F.src b = F.tgt a) :
    (r.boxesAt (hzw.trans huz) T).box (F.comp huz hzw ⟨(b, a), hab⟩) =
      ((r.boxesAt huz T).box a).comp ((r.boxesAt hzw T).box b) := by
  obtain ⟨m, c, hc, hsup⟩ := hs
  obtain ⟨i, rfl⟩ := hsup z hzw huz (by rw [hz]; exact zero_ne_one)
  rw [r.boxesAt_eq hc T hsup,
    r.boxesAt_eq (hc.before i) T fun v h₁ h₂ h₃ => ?_,
    r.boxesAt_eq (hc.after i) T fun v h₁ h₂ h₃ => ?_]
  · exact r.boxes_zero hc i (T ∘ c) hz a b hab
  · obtain ⟨j, rfl⟩ := hsup v h₁ (h₂.trans huz) h₃
    have hji : (i : ℕ) < j := by
      by_contra hij
      rcases (not_lt.1 hij).lt_or_eq with hlt | heq
      · exact lt_asymm h₂ (hc.2.2.2 j i hlt)
      · exact h₂.ne (congrArg c (Fin.ext heq))
    exact ⟨⟨j - (i + 1), by omega⟩, congrArg c (Fin.ext (by simp only; omega))⟩
  · obtain ⟨j, rfl⟩ := hsup v (hzw.trans h₁) h₂ h₃
    have hji : (j : ℕ) < i := by
      by_contra hij
      rcases (not_lt.1 hij).lt_or_eq with hlt | heq
      · exact lt_asymm h₁ (hc.2.2.2 i j hlt)
      · exact h₁.ne (congrArg c (Fin.ext heq))
    exact ⟨⟨j, hji⟩, rfl⟩

open BurnsideCubeFunctor in
/-- The boxes of the times `T` on the labels of an identity or a non-identity morphism: an
identity has the whole unit box. -/
def labelBoxes (T : CubeVertex n → I) (u w : CubeVertex n) :
    BoxSpace k (DiagramHom.src : DiagramHom F u w → F.obj u) :=
  ⟨fun
    | .id _ _ => Box.unit k
    | .step h a => (r.boxesAt h T).box a,
  fun
    | .id _ _ => subset_rfl
    | .step h a => (r.boxesAt h T).subset_unit a,
  fun
    | .id _ _, .id _ _, hne, hs => absurd (by cases hs; rfl) hne
    | .id h _, .step h' _, _, _ => absurd h h'.ne
    | .step h _, .id h' _, _, _ => absurd h' h.ne
    | .step h a, .step _ a', hne, hs =>
      (r.boxesAt h T).disjoint a a' (fun e => hne (by rw [e])) hs⟩

/-- The labelled boxes depend only on the times strictly between the ends. -/
theorem labelBoxes_congr {u w : CubeVertex n} {T T' : CubeVertex n → I}
    (hT : ∀ v, w < v → v < u → T v = T' v) : r.labelBoxes T u w = r.labelBoxes T' u w := by
  refine BoxSpace.ext (funext fun p => ?_)
  cases p with
  | id h a => rfl
  | step h a => exact congrFun (congrArg BoxSpace.box (r.boxesAt_congr h hT)) a

open BurnsideCubeFunctor in
/-- At a time zero the labelled boxes are composites. -/
theorem labelBoxes_zero {u z w : CubeVertex n} {T : CubeVertex n → I}
    (hs : w < u → IsSupported u w T) (hz : w < z → z < u → T z = 0) (p : DiagramHom F u z)
    (q : DiagramHom F z w) (e : q.src = p.tgt) :
    (r.labelBoxes T u w).box (DiagramHom.compose q p e) =
      ((r.labelBoxes T u z).box p).comp ((r.labelBoxes T z w).box q) := by
  cases q with
  | id h b =>
    cases h
    exact (Box.comp_unit _).symm
  | step h b =>
    cases p with
    | id h' a =>
      cases h'
      exact (Box.unit_comp _).symm
    | step h' a => exact r.boxesAt_zero h' h (hs (h.trans h')) (hz h h') a b e

/-- The times of a chain in the prism, read on the projection. -/
def projTimes {m : ℕ} (c : Fin m → CubeVertex (n + 1)) (t : Fin m → I) (v : CubeVertex n) : I :=
  Finset.univ.inf fun i => if Fin.tail (c i) = v then t i else ⊤

/-- Projected times are continuous. -/
theorem continuous_projTimes {m : ℕ} (c : Fin m → CubeVertex (n + 1)) (v : CubeVertex n) :
    Continuous fun t => projTimes c t v := by
  refine Continuous.finset_inf_apply fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

/-- Projected times ignore elements of time one. -/
theorem projTimes_congr {m m' : ℕ} {c : Fin m → CubeVertex (n + 1)}
    {c' : Fin m' → CubeVertex (n + 1)} {t : Fin m → I} {t' : Fin m' → I} {v : CubeVertex n}
    (h : ∀ i, Fin.tail (c i) = v → t i = 1 ∨ ∃ j, c' j = c i ∧ t' j = t i)
    (h' : ∀ i, Fin.tail (c' i) = v → t' i = 1 ∨ ∃ j, c j = c' i ∧ t j = t' i) :
    projTimes c t v = projTimes c' t' v := by
  have key : ∀ {m m' : ℕ} {c : Fin m → CubeVertex (n + 1)} {c' : Fin m' → CubeVertex (n + 1)}
      {t : Fin m → I} {t' : Fin m' → I},
      (∀ i, Fin.tail (c' i) = v → t' i = 1 ∨ ∃ j, c j = c' i ∧ t j = t' i) →
        projTimes c t v ≤ projTimes c' t' v := by
    intro m m' c c' t t' h
    refine Finset.le_inf fun i _ => ?_
    split_ifs with hi
    · rcases h i hi with h1 | ⟨j, hj, htj⟩
      · rw [h1]; exact unitInterval.le_one'
      · refine (Finset.inf_le (Finset.mem_univ j)).trans ?_
        rw [if_pos (by rw [hj]; exact hi), htj]
    · exact le_top
  exact le_antisymm (key h') (key h)

/-- A vertex over which all times are one has projected time one. -/
theorem projTimes_eq_one {m : ℕ} {c : Fin m → CubeVertex (n + 1)} {t : Fin m → I}
    {v : CubeVertex n} (h : ∀ i, Fin.tail (c i) = v → t i = 1) : projTimes c t v = 1 :=
  le_antisymm unitInterval.le_one' (Finset.le_inf fun i _ => by
    split_ifs with hi
    · exact (h i hi).ge
    · exact le_top)

/-- The projection of a chain of the prism supports its projected times. -/
theorem exists_projected {u w : CubeVertex (n + 1)} {m : ℕ} {c : Fin m → CubeVertex (n + 1)}
    (hc : IsChainBetween u c w) (h : Fin.tail w < Fin.tail u) :
    ∃ (m' : ℕ) (c' : Fin m' → CubeVertex n), IsChainBetween (Fin.tail u) c' (Fin.tail w) ∧
      ∀ t v, Fin.tail w < v → v < Fin.tail u → projTimes c t v ≠ 1 → v ∈ range c' := by
  classical
  obtain ⟨m', c', hc', hrange⟩ := exists_isListIn
    (fun v => v < Fin.tail u ∧ Fin.tail w < v)
    ((Finset.univ.image fun i => Fin.tail (c i)).filter
      fun v => v < Fin.tail u ∧ Fin.tail w < v)
    (fun v hv => (Finset.mem_filter.1 hv).2) fun a ha b hb => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ha).1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact .inr (tail_le_tail (hc.2.2.2 i j hij).le)
      · exact .inl le_rfl
      · exact .inl (tail_le_tail (hc.2.2.2 j i hij).le)
  refine ⟨m', c', IsListIn.isChainBetween h hc', fun t v h₁ h₂ h₃ => ?_⟩
  rw [hrange, Finset.coe_filter]
  refine ⟨?_, h₂, h₁⟩
  by_contra hv
  exact h₃ (projTimes_eq_one fun i hi =>
    absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩) hv)

open BurnsideCubeFunctor in
/-- The prism on a refinement. -/
def prism : SpatialRefinement F.prism k where
  boxes {u w m c} hc := ⟨fun t => r.labelBoxes (projTimes c t) (Fin.tail u) (Fin.tail w),
    BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun p => by
      cases p with
      | id h a => exact continuous_const
      | step h a =>
        obtain ⟨m', c', hc', hsup⟩ := exists_projected hc h
        show Continuous fun t => (r.boxesAt h (projTimes c t)).box a
        simp only [fun t => r.boxesAt_eq hc' (projTimes c t) (hsup t)]
        exact (BoxSpace.continuous_box a).comp ((r.boxes hc').continuous.comp
          (continuous_pi fun i => continuous_projTimes c (c' i)))⟩
  boxes_one {u w m c} hc i t ht a := by
    show (r.labelBoxes _ _ _).box a = (r.labelBoxes _ _ _).box a
    rw [r.labelBoxes_congr fun v _ _ => projTimes_congr (c' := c ∘ i.succAbove)
      (t' := t ∘ i.succAbove) (fun j _ => ?_) fun j _ => .inr ⟨i.succAbove j, rfl, rfl⟩]
    rcases eq_or_ne j i with rfl | hj
    · exact .inl ht
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      exact .inr ⟨l, rfl, rfl⟩
  boxes_zero {u w m c} hc i t ht a b hab := by
    show (r.labelBoxes _ _ _).box (DiagramHom.compose b a hab) =
      ((r.labelBoxes _ _ _).box a).comp ((r.labelBoxes _ _ _).box b)
    refine (r.labelBoxes_zero (T := projTimes c t) (fun h => ?_) (fun _ _ => ?_) a b hab).trans ?_
    · obtain ⟨m', c', hc', hsup⟩ := exists_projected hc h
      exact ⟨m', c', hc', hsup t⟩
    · refine le_antisymm ?_ unitInterval.nonneg'
      refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
      rw [if_pos rfl, ht]
    · congr 1
      · refine congrFun (congrArg BoxSpace.box (r.labelBoxes_congr fun v h₁ _ => ?_)) a
        refine projTimes_congr (fun j hj => .inr ⟨⟨j, ?_⟩, rfl, rfl⟩)
          fun j _ => .inr ⟨_, rfl, rfl⟩
        by_contra hji
        rcases (not_lt.1 hji).lt_or_eq with hlt | heq
        · exact not_le_of_gt h₁ (hj ▸ tail_le_tail (hc.2.2.2 i j hlt).le)
        · exact h₁.ne (by rw [← hj, show j = i from Fin.ext heq.symm])
      · refine congrFun (congrArg BoxSpace.box (r.labelBoxes_congr fun v _ h₂ => ?_)) b
        refine projTimes_congr (fun j hj => .inr ⟨⟨j - (i + 1), ?_⟩, ?_, ?_⟩)
          fun j _ => .inr ⟨_, rfl, rfl⟩
        all_goals
          have hij : (i : ℕ) < j := by
            by_contra hij
            rcases (not_lt.1 hij).lt_or_eq with hlt | heq
            · exact not_le_of_gt h₂ (hj ▸ tail_le_tail (hc.2.2.2 j i hlt).le)
            · exact h₂.ne (by rw [← hj, show j = i from Fin.ext heq])
        · omega
        · exact congrArg c (Fin.ext (by simp only; omega))
        · exact congrArg t (Fin.ext (by simp only; omega))

end SpatialRefinement

end Canon.LinkHomology

end
