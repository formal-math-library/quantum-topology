/-
Centres, midpoints and corners of truncation triangles as points of the space.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Segment

/-!
# Dots of the truncation surface

The number of zero coordinates of a point of a truncation triangle is the same on glued sides, so
centres, midpoints and corners are told apart in the space.  Centres of different triangles
differ, a midpoint is shared exactly by the two glued sides, and corners that have one image give
one vertex of the cusp triangulation.

## Main results

* `SpineCalculus.eq_of_surfaceMap_centreDot_eq`, `SpineCalculus.eq_of_surfaceMap_midDot_eq`,
  `SpineCalculus.vertexAt_eq_of_surfaceMap_cornerDot_eq`: the dots are separated.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open Finset Equiv

namespace SpineCalculus

/-- The number of zero coordinates of a point. -/
def zeroCount (x : Fin 4 → ℝ) : ℕ := by
  classical exact #{d | x d = 0}

/-- Renumbering the coordinates keeps the number of zeros. -/
theorem zeroCount_comp_symm (x : Fin 4 → ℝ) (g : Perm (Fin 4)) :
    zeroCount (x ∘ g.symm) = zeroCount x := by
  classical
  unfold zeroCount
  exact card_bij' (fun d _ => g.symm d) (fun d _ => g d) (by simp) (by simp) (by simp) (by simp)

/-- A centre has no zero coordinate. -/
theorem zeroCount_centreDot (a : Fin 4) : zeroCount (centreDot a).1 = 0 := by
  classical
  simp only [zeroCount, card_eq_zero, centreDot]
  refine filter_false_of_mem fun d _ => ?_
  split_ifs <;> norm_num

/-- A midpoint has one zero coordinate. -/
theorem zeroCount_midDot {a b : Fin 4} (h : a ≠ b) : zeroCount (midDot a b).1 = 1 := by
  classical
  simp only [zeroCount, midDot]
  refine card_eq_one.2 ⟨b, ext fun d => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, if_neg h.symm]
  split_ifs with h1 h2 <;> simp_all

/-- A corner has two zero coordinates. -/
theorem zeroCount_cornerDot {a c : Fin 4} (h : a ≠ c) : zeroCount (cornerDot a c).1 = 2 := by
  classical
  simp only [zeroCount, cornerDot, if_neg h.symm]
  have he : ∀ d, ((if d = a then (2 : ℝ) / 3 else if d = c then 1 / 3 else 0) = 0) ↔
      (d ≠ a ∧ d ≠ c) := fun d => by
    split_ifs with h1 h2 <;> simp_all
  rw [show ({d | (if d = a then (2 : ℝ) / 3 else if d = c then 1 / 3 else 0) = 0} : Finset _) =
      ({a, c} : Finset (Fin 4))ᶜ from ext fun d => by
        simp only [mem_filter, mem_univ, true_and, he, mem_compl, mem_insert, mem_singleton,
          not_or], card_compl, card_pair h]
  rfl

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Points with one image have as many zero coordinates. -/
theorem zeroCount_eq_of_surfaceMap_eq {p q : SurfacePoint T}
    (h : surfaceMap T p = surfaceMap T q) : zeroCount p.2.1 = zeroCount q.2.1 :=
  eq_of_surfaceMap_eq (fun p => zeroCount p.2.1)
    (fun f a x y _ _ hy => by rw [hy, zeroCount_comp_symm]) h

/-- **Centres are separated.** -/
theorem eq_of_surfaceMap_centreDot_eq {z z' : T.Tet × Fin 4}
    (h : surfaceMap T ⟨z, centreDot z.2⟩ = surfaceMap T ⟨z', centreDot z'.2⟩) : z = z' := by
  classical
  let F : SurfacePoint T → Option (T.Tet × Fin 4) := fun p =>
    if ∀ d, p.2.1 d ≠ 0 then some p.1 else none
  have hF : ∀ z : T.Tet × Fin 4, F ⟨z, centreDot z.2⟩ = some z := fun z =>
    if_pos fun d => by
      simp only [centreDot]
      split_ifs <;> norm_num
  have := eq_of_surfaceMap_eq F (fun f a x y _ h0 hy => by
    simp only [F]
    rw [if_neg (fun hx => hx _ h0), if_neg fun hy' =>
      hy' (T.perm f (T.side (f, false)).2) (by simp [hy, h0])]) h
  rw [hF, hF] at this
  exact Option.some.inj this

/-- **A midpoint is shared only by glued sides.** -/
theorem eq_of_surfaceMap_midDot_eq {t t' : T.Tet} {a b a' b' : Fin 4} (hab : a ≠ b)
    (hab' : a' ≠ b')
    (h : surfaceMap T ⟨(t, a), midDot a b⟩ = surfaceMap T ⟨(t', a'), midDot a' b'⟩) :
    (t, a, b) = (t', a', b') ∨
      ((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b b) = (t', a', b') := by
  classical
  let across : T.Tet × Fin 4 × Fin 4 → T.Tet × Fin 4 × Fin 4 := fun w =>
    ((T.neighbourSide w.1 w.2.2).1, T.gluingPerm w.1 w.2.2 w.2.1, T.gluingPerm w.1 w.2.2 w.2.2)
  let F : SurfacePoint T → Option (Set (T.Tet × Fin 4 × Fin 4)) := fun p =>
    if zeroCount p.2.1 = 1 then
      some {w | ∃ i, p.2.1 i = 0 ∧ (w = (p.1.1, p.1.2, i) ∨ w = across (p.1.1, p.1.2, i))}
    else none
  have hF : ∀ (t : T.Tet) {a b : Fin 4}, a ≠ b →
      F ⟨(t, a), midDot a b⟩ = some {(t, a, b), across (t, a, b)} := by
    intro t a b hab
    simp only [F]
    rw [if_pos (zeroCount_midDot hab)]
    refine congrArg some (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, hw⟩
      obtain rfl : i = b := by
        simp only [midDot, if_neg hab.symm] at hi
        split_ifs at hi with h1 h2
        · norm_num at hi
        · exact h2
        · norm_num at hi
      exact hw
    · intro hw
      exact ⟨b, midDot_apply_apex hab.symm, hw⟩
  have hstep : ∀ (f : T.Face) (a : Fin 4) (x : trianglePoints a)
      (y : trianglePoints (T.perm f a)),
      a ≠ (T.side (f, false)).2 → x.1 (T.side (f, false)).2 = 0 →
        y.1 = x.1 ∘ (T.perm f).symm →
          F ⟨((T.side (f, false)).1, a), x⟩ = F ⟨((T.side (f, true)).1, T.perm f a), y⟩ := by
    intro f a x y _ h0 hy
    have hcount : zeroCount y.1 = zeroCount x.1 := by rw [hy, zeroCount_comp_symm]
    simp only [F, hcount]
    split_ifs with hc
    · have huniq : ∀ i, x.1 i = 0 → i = (T.side (f, false)).2 := fun i hi => by
        unfold zeroCount at hc
        exact card_le_one.1 hc.le i (by simp [hi]) _ (by simp [h0])
      have h1 : across ((T.side (f, false)).1, a, (T.side (f, false)).2) =
          ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) := by
        simp [across, neighbourSide_side_false, gluingPerm_side_false, T.perm_apex]
      have h2 : across ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) =
          ((T.side (f, false)).1, a, (T.side (f, false)).2) := by
        simp only [across]
        rw [neighbourSide_side_true, gluingPerm_side_true]
        simp [← T.perm_apex]
      refine congrArg some (Set.ext fun w => ⟨?_, ?_⟩)
      · rintro ⟨i, hi, hw⟩
        rw [huniq i hi, h1] at hw
        refine ⟨(T.side (f, true)).2, ?_, ?_⟩
        · rw [hy, Function.comp_apply, ← T.perm_apex, Equiv.symm_apply_apply]
          exact h0
        · rw [h2]
          exact hw.symm
      · rintro ⟨i, hi, hw⟩
        rw [hy, Function.comp_apply] at hi
        obtain rfl : i = (T.side (f, true)).2 := by
          rw [← T.perm_apex, ← huniq _ hi, Equiv.apply_symm_apply]
        rw [h2] at hw
        exact ⟨_, h0, by rw [h1]; exact hw.symm⟩
    · rfl
  have := eq_of_surfaceMap_eq F hstep h
  rw [hF t hab, hF t' hab', Option.some.injEq] at this
  have hmem : (t', a', b') ∈ ({(t, a, b), across (t, a, b)} : Set _) := this ▸ Or.inl rfl
  exact hmem.imp (fun e => e.symm) fun e => (e : (t', a', b') = across (t, a, b)).symm

/-- **Corners with one image give one vertex** of the cusp triangulation. -/
theorem vertexAt_eq_of_surfaceMap_cornerDot_eq {x y : T.Corner}
    (h : surfaceMap T ⟨(x.1.1, x.1.2.1), cornerDot x.1.2.1 x.1.2.2⟩ =
      surfaceMap T ⟨(y.1.1, y.1.2.1), cornerDot y.1.2.1 y.1.2.2⟩) :
    T.vertexAt x = T.vertexAt y := by
  let F : SurfacePoint T → Set T.CuspVertex := fun p =>
    {v | ∃ (c : Fin 4) (hc : p.1.2 ≠ c),
      p.2.1 c = 1 / 3 ∧ T.vertexAt ⟨(p.1.1, p.1.2, c), hc⟩ = v}
  have hF : ∀ z : T.Corner,
      F ⟨(z.1.1, z.1.2.1), cornerDot z.1.2.1 z.1.2.2⟩ = {T.vertexAt z} := by
    rintro ⟨⟨t, a, c⟩, hac⟩
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨d, hd, hv, rfl⟩
      obtain rfl : d = c := by
        simp only [cornerDot, if_neg (show c ≠ a from Ne.symm hac)] at hv
        split_ifs at hv with h1 h2
        · norm_num at hv
        · exact h2
        · norm_num at hv
      rfl
    · rintro rfl
      exact ⟨c, hac, by simp [cornerDot, Ne.symm hac], rfl⟩
  have hstep : ∀ (f : T.Face) (a : Fin 4) (p : trianglePoints a)
      (q : trianglePoints (T.perm f a)),
      a ≠ (T.side (f, false)).2 → p.1 (T.side (f, false)).2 = 0 →
        q.1 = p.1 ∘ (T.perm f).symm →
          F ⟨((T.side (f, false)).1, a), p⟩ = F ⟨((T.side (f, true)).1, T.perm f a), q⟩ := by
    intro f a p q ha h0 hq
    have hv : ∀ (c : Fin 4) (hac : a ≠ c), c ≠ (T.side (f, false)).2 →
        T.vertexAt ⟨((T.side (f, false)).1, a, c), hac⟩ =
          T.vertexAt ⟨((T.side (f, true)).1, T.perm f a, T.perm f c),
            (T.perm f).injective.ne hac⟩ :=
      fun c hac hc => Quot.sound ⟨f, rfl, ha, hc, rfl⟩
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨c, hac, hc, rfl⟩
      have hcne : c ≠ (T.side (f, false)).2 := fun e => by
        change p.1 c = _ at hc
        rw [e, h0] at hc
        norm_num at hc
      refine ⟨T.perm f c, (T.perm f).injective.ne hac, ?_, (hv c hac hcne).symm⟩
      simp only [hq, Function.comp_apply, Equiv.symm_apply_apply]
      exact hc
    · rintro ⟨c, hac, hc, rfl⟩
      obtain ⟨c, rfl⟩ := (T.perm f).surjective c
      have hac' : a ≠ c := fun e => hac (congrArg (T.perm f) e)
      change q.1 (T.perm f c) = _ at hc
      rw [hq, Function.comp_apply, Equiv.symm_apply_apply] at hc
      refine ⟨c, hac', hc, hv c hac' fun e => ?_⟩
      rw [e, h0] at hc
      norm_num at hc
  have := eq_of_surfaceMap_eq F hstep h
  rw [hF, hF] at this
  exact Set.singleton_eq_singleton_iff.1 this

end SpineCalculus

end
