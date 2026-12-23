/-
Lists at the corners of the cusp triangulations that fit along the glued sides.
-/
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts

/-!
# Fitting lists at corners

The crossings of a side read from one of its ends to the other, with the sense in which that end
is to the left, are the same seen from the two triangles at the side.  Lists at the corners with
this property are those of multicurves; with integer weights they give cycles, and the arcs of
non-zero weight are whole components.  The weights of one component fit.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {α : Type*}

/-- The crossings of the side between the corners `c` and `d` of the triangle at `a`, from the
corner `c` on. -/
def fromCorner (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c d : Fin 4) :
    List α :=
  L t a c ++ (L t a d).reverse.map flip

/-- Read from the other end, the crossings are reversed. -/
theorem fromCorner_swap {flip : α → α} (hflip : Function.Involutive flip)
    (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c d : Fin 4) :
    fromCorner flip L t a d c = (fromCorner flip L t a c d).reverse.map flip := by
  simp [fromCorner, List.map_reverse, hflip.comp_self]

/-- The lists give the same crossings on the two sides of every face. -/
def IsFitted (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) : Prop :=
  ∀ t b a c d, a ≠ b → c ≠ b → d ≠ b → a ≠ c → a ≠ d → c ≠ d →
    fromCorner flip L (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c)
      (T.gluingPerm t b d) = fromCorner flip L t a c d

variable (h : T.IsOrientedIdeal)

/-- A side of a wedge read from its third vertex. -/
theorem sideList_eq_fromCorner (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (s : T.Wedge) :
    (cuspDarts h).sideList flip (fun r => L r.1 (r.2.1 0) (r.2.1 1)) s =
      fromCorner flip L s.1 (s.2.1 0) (s.2.1 2) (s.2.1 3) := by
  simp [DartSurface.sideList, fromCorner, cuspDarts, turnWedge, Perm.mul_apply]

/-- The last two vertices of an ordering that begins with two given ones. -/
theorem last_two : ∀ (π : Perm (Fin 4)) (c d : Fin 4), c ≠ π 0 → c ≠ π 1 → d ≠ π 0 → d ≠ π 1 →
    c ≠ d → (π 2 = c ∧ π 3 = d) ∨ (π 2 = d ∧ π 3 = c) := by
  decide +kernel

/-- Fitting lists are those that fit on the dart surface of the cusps. -/
theorem isFitted_iff {flip : α → α} (hflip : Function.Involutive flip)
    (L : T.Tet → Fin 4 → Fin 4 → List α) :
    IsFitted flip L ↔ ∀ s : T.Wedge,
      (cuspDarts h).sideList flip (fun r => L r.1 (r.2.1 0) (r.2.1 1)) ((cuspDarts h).glue s) =
        ((cuspDarts h).sideList flip (fun r => L r.1 (r.2.1 0) (r.2.1 1)) s).reverse.map flip := by
  have hglue : ∀ s : T.Wedge, (cuspDarts h).sideList flip (fun r => L r.1 (r.2.1 0) (r.2.1 1))
      ((cuspDarts h).glue s) = fromCorner flip L (T.neighbourSide s.1 (s.2.1 1)).1
        (T.gluingPerm s.1 (s.2.1 1) (s.2.1 0)) (T.gluingPerm s.1 (s.2.1 1) (s.2.1 3))
        (T.gluingPerm s.1 (s.2.1 1) (s.2.1 2)) := fun s => by
    rw [sideList_eq_fromCorner]
    simp [cuspDarts, crossWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 2 = 3 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide]
  constructor
  · intro hL s
    rw [hglue, sideList_eq_fromCorner, ← fromCorner_swap hflip]
    exact hL _ _ _ _ _ (s.2.1.injective.ne (by decide)) (s.2.1.injective.ne (by decide))
      (s.2.1.injective.ne (by decide)) (s.2.1.injective.ne (by decide))
      (s.2.1.injective.ne (by decide)) (s.2.1.injective.ne (by decide))
  · intro hL t b a c d hab hcb hdb hac had hcd
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    have e := hL (t, ⟨π, hπ⟩)
    rw [hglue, sideList_eq_fromCorner] at e
    rcases last_two π c d hac.symm hcb had.symm hdb hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fromCorner_swap hflip, e]
      simp [List.map_reverse, hflip.comp_self]
    · rw [e, ← fromCorner_swap hflip]

include h in
/-- The arcs of a multicurve fit. -/
theorem NormalMulticurve.isFitted (γ : T.NormalMulticurve) : IsFitted not γ.arcs :=
  (isFitted_iff h Bool.not_not _).2 (γ.toCurves h).arcs_glue

/-- Fitting lists of directions are a multicurve. -/
def IsFitted.toMulticurve {L : T.Tet → Fin 4 → Fin 4 → List Bool} (hL : IsFitted not L)
    (hself : ∀ t a, L t a a = []) : T.NormalMulticurve where
  arcs := L
  arcs_self := hself
  arcs_ideal t a _ ha := absurd (h.1 t a) ha
  sign_perm := h.2
  glue f π _ hb := by
    have e := hL (T.side (f, false)).1 (π 1) (π 0) (π 3) (π 2) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    rw [hb, neighbourSide_side_false, gluingPerm_side_false, fromCorner_swap Bool.not_not L
      _ (π 0) (π 2) (π 3)] at e
    simpa [fromCorner, sideCrossings, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 2 = 3 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide] using e

/-- The lists of a function of wedges at the corners. -/
def cornerList (L : T.Wedge → List α) (t : T.Tet) (a c : Fin 4) : List α :=
  if hac : a ≠ c then L ((Equiv.ofBijective _ (Wedge.corner_bijective T)).symm ⟨(t, a, c), hac⟩)
  else []

/-- The list at the corner of a wedge. -/
theorem cornerList_wedge (L : T.Wedge → List α) (s : T.Wedge) :
    cornerList L s.1 (s.2.1 0) (s.2.1 1) = L s := by
  rw [cornerList, dif_pos (s.2.1.injective.ne (by decide))]
  exact congrArg L ((Equiv.ofBijective _ (Wedge.corner_bijective T)).symm_apply_apply s)

/-- The weight of an arc in weighted lists, zero where there is none. -/
def weightAt (W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)) (x : T.Tet × Fin 4 × Fin 4 × ℕ) : ℤ :=
  ((W x.1 x.2.1 x.2.2.1)[x.2.2.2]?).elim 0 Prod.snd

include h in
/-- Fitting weights give a cycle. -/
theorem IsFitted.sideFlux_mem_peripheralCycles {W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    (hW : IsFitted DartSurface.negItem W) :
    T.sideFlux (fun t a c => ((W t a c).map Prod.snd).sum) ∈ T.peripheralCycles := by
  classical
  set w := fun t a c => ((W t a c).map Prod.snd).sum with hw
  have hneg : ∀ l : List (Bool × ℤ), ((l.map DartSurface.negItem).map Prod.snd).sum =
      -(l.map Prod.snd).sum := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp [DartSurface.negItem]
      ring
  have hsum : ∀ t a c d, ((fromCorner DartSurface.negItem W t a c d).map Prod.snd).sum =
      w t a c - w t a d := fun t a c d => by
    rw [fromCorner, List.map_append, List.sum_append, List.map_reverse (f := DartSurface.negItem),
      List.map_reverse, List.sum_reverse, hneg, hw]
    ring
  refine ⟨fun t a => sum_eq_zero fun π hπ => ?_, sum_sideFlux _, fun f a ha => ?_,
    fun t a _ hn => absurd (h.1 t a) hn⟩
  · simp only [mem_filter, mem_univ, true_and] at hπ
    exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
  have hσ : Perm.sign (T.perm f * π * swap 2 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_mul, hπ, h.2 f, Perm.sign_swap (by decide)]; rfl
  have e := hW (T.side (f, false)).1 (π 1) (π 0) (π 2) (π 3) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide))
  rw [hb, neighbourSide_side_false, gluingPerm_side_false] at e
  have e' := congrArg (fun l => (l.map Prod.snd).sum) e
  simp only [hsum] at e'
  have hflux := sideFlux_eq w (T.side (f, true)).1 _ hσ
  simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
    show swap (2 : Fin 4) 3 3 = 2 by decide, hb, T.perm_apex] at hflux
  rw [hflux, ← hb, sideFlux_eq w _ _ hπ]
  linarith

/-- Along a component the weights of fitting weighted arcs vanish everywhere or nowhere. -/
theorem IsFitted.weightAt_eq_zero_iff {γ : T.NormalMulticurve}
    {W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)} (hW : IsFitted DartSurface.negItem W)
    (hfst : ∀ t a c, (W t a c).map Prod.fst = γ.arcs t a c) {x y : T.Tet × Fin 4 × Fin 4 × ℕ}
    (hxy : γ.SameComponent x y) : weightAt W x = 0 ↔ weightAt W y = 0 := by
  let z : Bool × ℤ → Bool := fun p => decide (p.2 = 0)
  have hz : z ∘ DartSurface.negItem = z := funext fun p => by simp [z, DartSurface.negItem]
  have hmap : ∀ t π, (γ.crossingArcs t π).map
      (fun p => decide (weightAt W (t, π 0, p) = 0)) =
        (fromCorner DartSurface.negItem W t (π 0) (π 2) (π 3)).map z := by
    intro t π
    have hlist : ∀ c, (List.range (γ.arcs t (π 0) c).length).map
        (fun i => decide (weightAt W (t, π 0, c, i) = 0)) = (W t (π 0) c).map z := fun c => by
      have hl : (W t (π 0) c).length = (γ.arcs t (π 0) c).length := by
        rw [← hfst, List.length_map]
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
      simp only [List.length_map] at h2
      simp [z, weightAt, List.getElem?_eq_getElem h2]
    rw [NormalMulticurve.crossingArcs, fromCorner, List.map_append, List.map_append]
    simp only [List.map_reverse, List.map_map, hz]
    exact congrArg₂ (· ++ ·) (hlist _) (congrArg List.reverse (hlist _))
  induction hxy with
  | rel x y hxy =>
    obtain ⟨t, v, p⟩ := x
    obtain ⟨t', v', q⟩ := y
    obtain ⟨f, π, -, hb, rfl, rfl, rfl, rfl, hmem⟩ := hxy
    simp only at hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    rw [List.getElem_zip, Prod.mk.injEq] at hget
    have e := hW (T.side (f, false)).1 (π 1) (π 0) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    rw [hb, neighbourSide_side_false, gluingPerm_side_false] at e
    have hl : (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * swap 2 3)).reverse.map
        (fun p => decide (weightAt W ((T.side (f, true)).1, T.perm f (π 0), p) = 0)) =
        (γ.crossingArcs (T.side (f, false)).1 π).map
          (fun p => decide (weightAt W ((T.side (f, false)).1, π 0, p) = 0)) := by
      have e2 := hmap (T.side (f, true)).1 (T.perm f * π * swap 2 3)
      simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 2 = 3 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide] at e2
      rw [List.map_reverse, e2, hmap, ← e, fromCorner, fromCorner]
      simp only [List.map_append, List.map_map, hz, List.map_reverse, List.reverse_append,
        List.reverse_reverse]
    simp only [List.length_zip, lt_inf_iff] at hj
    have := List.getElem_of_eq hl (i := j) (by simpa using hj.2)
    simp only [List.getElem_map, hget.1, hget.2, decide_eq_decide] at this
    exact this.symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open Classical in
include h in
/-- The weights of one component fit. -/
theorem NormalMulticurve.exists_componentList (γ : T.NormalMulticurve) {t₀ : T.Tet}
    {a₀ c₀ : Fin 4} {i₀ : ℕ} (hi : i₀ < (γ.arcs t₀ a₀ c₀).length) :
    ∃ W, IsFitted DartSurface.negItem W ∧ (∀ t a c, (W t a c).map Prod.fst = γ.arcs t a c) ∧
      (∀ t a c, ((W t a c).map Prod.snd).sum = γ.componentTurning (t₀, a₀, c₀, i₀) t a c) ∧
      ∀ t a c j, j < (γ.arcs t a c).length →
        (weightAt W (t, a, c, j) ≠ 0 ↔ γ.SameComponent (t₀, a₀, c₀, i₀) (t, a, c, j)) := by
  have hne : a₀ ≠ c₀ := by
    rintro rfl
    simp [γ.arcs_self] at hi
  obtain ⟨⟨t₁, π, hπ⟩, hs⟩ := (Wedge.corner_bijective T).2 ⟨(t₀, a₀, c₀), hne⟩
  simp only [Wedge.corner, Subtype.mk.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  set a : T.Wedge × ℕ := ((t₁, ⟨π, hπ⟩), i₀) with ha
  refine ⟨cornerList (DartSurface.weightedArcs (γ.toCurves h) a true),
    (isFitted_iff h (fun p => by simp [DartSurface.negItem]) _).2 ?_, ?_⟩
  · simpa only [cornerList_wedge] using DartSurface.weightedArcs_glue (γ.toCurves h) a true
  have hlist : ∀ t a' c, (cornerList (DartSurface.weightedArcs (γ.toCurves h) a true) t a' c) =
      (γ.arcs t a' c).mapIdx fun i b => (b,
        if γ.SameComponent (t₁, π 0, π 1, i₀) (t, a', c, i) then (if b then 1 else -1) else 0) := by
    intro t a' c
    by_cases hac : a' = c
    · subst hac
      simp [cornerList, γ.arcs_self]
    obtain ⟨⟨t', σ, hσ⟩, hs⟩ := (Wedge.corner_bijective T).2 ⟨(t, a', c), hac⟩
    simp only [Wedge.corner, Subtype.mk.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rw [cornerList_wedge (DartSurface.weightedArcs (γ.toCurves h) a true) (t', ⟨σ, hσ⟩)]
    refine List.ext_getElem (by simp [DartSurface.weightedArcs, toCurves]) fun i h1 h2 => ?_
    simp only [DartSurface.weightedArcs, toCurves, List.getElem_mapIdx, DartSurface.componentWeight,
      ha]
    exact Prod.ext rfl (if_congr (γ.sameComponent_iff h _ ((t', ⟨σ, hσ⟩), i)).symm rfl rfl)
  refine ⟨fun t a' c => ?_, fun t a' c => ?_, fun t a' c j hj => ?_⟩
  · rw [hlist]
    exact List.ext_getElem (by simp) (by simp)
  · rw [hlist, componentTurning, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp))
  · simp only [weightAt, hlist, List.getElem?_mapIdx, List.getElem?_eq_getElem hj, Option.map_some,
      Option.elim_some]
    split_ifs with h1 <;> cases (γ.arcs t a' c)[j] <;> simp [h1]

end TuraevViro.GluedTetrahedra

end
