/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses
import Canon.Lemmas.NormalSurfaces.Pattern.CurveSign
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.FlagContract
import Canon.Lemmas.NormalSurfaces.Pattern.Moves
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# Filling a gap keeps spheres

When the two ends of a gap lie on one curve of some tetrahedron, or in two components, filling the
gap carries a union of spheres to a union of spheres.  The two points at the ends are first sewn
to one another and then left out.

* `NormalSurfaces.State.IsRunFamily.isSpherical_fill`: runs with two ends.
* `NormalSurfaces.State.IsRunFamily.isContraction`: the surface after filling.
* `NormalSurfaces.State.IsGap.isRunFamily`, `IsGap.exists_sewing`: a gap is such a run.
* `NormalSurfaces.State.isSpherical_fillGap_of_isShort`: filling a short gap.
* `NormalSurfaces.State.isSpherical_of_step`: steps keep spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Relation Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- A point strictly between two others is no corner. -/
theorem StrictBetween.inner {p q r : Point N} (h : StrictBetween p q r) :
    ∀ c, q.1 c ≠ N + 1 := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  have := weight_add hab (p := q) fun c ha hb => (h0 c ha hb).2.1
  have := weight_add hab (p := r) fun c ha hb => (h0 c ha hb).2.2
  intro c hc
  by_cases ha : c = a
  · subst ha; omega
  by_cases hb : c = b
  · subst hb; omega
  have := (h0 c ha hb).2.1
  omega

/-- Along one edge the two directions turn in opposite ways round a face. -/
theorem exists_succ_iff_not {a x y : Fin 4} (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) :
    (∃ i, a.succAbove i = y ∧ a.succAbove (i + 1) = x) ↔
      ¬ ∃ i, a.succAbove i = x ∧ a.succAbove (i + 1) = y := by
  revert hxy hax hay
  fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

end Point

namespace State

variable {Q : State g N}

namespace Crossing

/-- The crossing goes along its edge from the corner `x` towards the corner `y`. -/
def Points (φ : Q.Crossing) (x y : Fin 4) : Prop :=
  x ≠ y ∧ (∀ c, c ≠ x → c ≠ y → φ.near.1 c = 0 ∧ φ.far.1 c = 0) ∧
    φ.far.1 x + 1 = φ.near.1 x ∧ φ.near.1 y + 1 = φ.far.1 y

/-- A crossing has one direction. -/
theorem Points.eq {φ : Q.Crossing} {x y x' y' : Fin 4} (h : φ.Points x y)
    (h' : φ.Points x' y') : x' = x ∧ y' = y := by
  obtain ⟨hxy, h0, hx, hy⟩ := h
  obtain ⟨hxy', h0', hx', hy'⟩ := h'
  have e : x' = x := by
    by_contra e
    by_cases e' : x' = y
    · subst e'; omega
    · have := h0 x' e e'
      omega
  refine ⟨e, ?_⟩
  by_contra e₂
  by_cases e' : y' = x
  · subst e'; omega
  · have := h0 y' e' e₂
    omega

/-- The face of a crossing is none of the corners of its direction. -/
theorem Points.face_ne {φ : Q.Crossing} {x y : Fin 4} (h : φ.Points x y) :
    φ.face ≠ x ∧ φ.face ≠ y := by
  have hn : φ.near.1 φ.face = 0 := φ.onFace_near
  have hf : φ.far.1 φ.face = 0 := φ.onFace_far
  obtain ⟨-, -, hx, hy⟩ := h
  constructor <;> intro e <;> rw [e] at hn hf <;> omega

/-- Crossings at one point of the surface go along glued edges the same way. -/
theorem endPair_eq_of_circle {φ ψ : Q.Crossing} (h : circleSetoid Q.sheetPerm Q.sidePerm φ ψ) :
    ∀ x y x' y', φ.Points x y → ψ.Points x' y' →
      g.endPair (φ.tetrahedron, x, y) = g.endPair (ψ.tetrahedron, x', y') := by
  induction h with
  | rel φ ψ h =>
    intro x y x' y' hφ hψ
    rcases h with rfl | rfl
    · have hp : φ.sheetFlip.Points (g.vertexMap (φ.tetrahedron, φ.face) x)
          (g.vertexMap (φ.tetrahedron, φ.face) y) := by
        obtain ⟨hxy, h0, hx, hy⟩ := hφ
        exact ⟨(g.vertexMap _).injective.ne hxy, fun c hcx hcy =>
          h0 _ (fun e => hcx (by simp [← e])) (fun e => hcy (by simp [← e])),
          by simpa [sheetFlip] using hx, by simpa [sheetFlip] using hy⟩
      obtain ⟨rfl, rfl⟩ := hp.eq hψ
      exact (g.endPair_map hφ.face_ne.1 hφ.face_ne.2).symm
    · obtain ⟨rfl, rfl⟩ := Points.eq (φ := φ.sideFlip) hφ hψ
      rfl
  | refl φ =>
    intro x y x' y' hφ hψ
    obtain ⟨rfl, rfl⟩ := hφ.eq hψ
    rfl
  | symm φ ψ _ ih => exact fun x y x' y' hφ hψ => (ih x' y' x y hψ hφ).symm
  | trans φ χ ψ _ _ ih ih' =>
    intro x y x' y' hφ hψ
    obtain ⟨u, v, huv, h0, hu, hv⟩ := χ.adj
    exact (ih x y u v hφ ⟨huv, h0, hu, hv⟩).trans (ih' u v x' y' ⟨huv, h0, hu, hv⟩ hψ)

/-- Crossings that differ only in their face are at one point. -/
theorem circle_of_eq {φ ψ : Q.Crossing} (ht : ψ.tetrahedron = φ.tetrahedron)
    (hn : ψ.near = φ.near) (hf : ψ.far = φ.far) :
    circleSetoid Q.sheetPerm Q.sidePerm φ ψ := by
  by_cases ha : ψ.face = φ.face
  · rw [Crossing.ext ht ha hn hf]
  · rw [eq_sideFlip ht hn hf ha]
    exact circleSetoid_right Q.sheetPerm Q.sidePerm φ

/-- A point glued to the far point of a crossing has a crossing of the same point of the surface,
moved by one bijection of the corners for every such crossing. -/
theorem exists_circle_of_glued {t : τ} {q : Point N} (hq : ∀ c, q.1 c ≠ N + 1) {z : τ × Point N}
    (hz : ReflTransGen (PointGlued g) (t, q) z) :
    ∃ σ : Perm (Fin 4), z.2 = q.map σ ∧
      (∀ w, q.Adj w → (w.map σ ∈ Q.pts z.1 ↔ w ∈ Q.pts t)) ∧
      ∀ φ : Q.Crossing, φ.tetrahedron = t → φ.far = q →
        ∃ ψ, circleSetoid Q.sheetPerm Q.sidePerm φ ψ ∧ ψ.tetrahedron = z.1 ∧ ψ.far = z.2 ∧
          ψ.near = φ.near.map σ := by
  induction hz with
  | refl => exact ⟨1, rfl, fun _ _ => Iff.rfl, fun φ ht hf => ⟨φ, Setoid.refl' _ φ, ht, hf, rfl⟩⟩
  | @tail z z' _ hstep ih =>
    obtain ⟨σ, hzq, hcol, hψ⟩ := ih
    obtain ⟨a, ha, rfl⟩ := hstep
    refine ⟨g.vertexMap (z.1, a) * σ, by rw [hzq]; rfl, fun w hw => ?_, fun φ ht hf => ?_⟩
    · have hwa : (w.map σ).OnFace a := Point.OnFace.of_adj (hzq ▸ ha) (hw.map σ) fun c => hq _
      exact (Q.mem_map (z.1, a) _ hwa).symm.trans (hcol w hw)
    obtain ⟨ψ, hc, hψt, hψf, hψn⟩ := hψ φ ht hf
    -- the crossing at this point in the face that is glued
    have hin : ∀ c, ψ.far.1 c ≠ N + 1 := fun c => by
      rw [hψf, hzq]
      exact hq _
    have hfa : ψ.far.OnFace a := hψf.symm ▸ ha
    let ψ' : Q.Crossing :=
      ⟨ψ.tetrahedron, a, ψ.near, ψ.far, hfa.of_adj ψ.adj.symm hin, hfa, ψ.adj, ψ.near_mem,
        ψ.far_notMem⟩
    refine ⟨ψ'.sheetFlip, Setoid.trans' _ hc (Setoid.trans' _
      (circle_of_eq (φ := ψ) (ψ := ψ') rfl rfl rfl)
      (circleSetoid_left Q.sheetPerm Q.sidePerm ψ' :)), ?_, ?_, ?_⟩
    · simp [sheetFlip, ψ', hψt]
    · simp [sheetFlip, ψ', hψt, hψf]
    · simp [sheetFlip, ψ', hψt, hψn, Point.map_mul]

end Crossing

variable {P : τ → Set (Point N)}

/-- A crossing is at a run when another one at its point is. -/
theorem IsRunFamily.far_mem_iff_of_circle (h : Q.IsRunFamily P) {φ ψ : Q.Crossing}
    (e : circleSetoid Q.sheetPerm Q.sidePerm φ ψ) :
    φ.far ∈ P φ.tetrahedron ↔ ψ.far ∈ P ψ.tetrahedron := by
  induction e with
  | rel φ ψ e =>
    rcases e with rfl | rfl
    · exact (IsRunFamily.sheetFlip_far_mem_iff h.glue φ).symm
    · exact Iff.rfl
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A crossing after filling, as a crossing of the state. -/
noncomputable def IsRunFamily.unfill (h : Q.IsRunFamily P)
    (ψ : (Q.fill P h.glue).Crossing) : Q.Crossing :=
  (h.fillCrossingEquiv.symm ψ).1

/-- The surface after filling is the sewn one without the flags at the runs. -/
theorem IsRunFamily.isContraction [Finite τ] (h : Q.IsRunFamily P) :
    FlagMove.IsContraction Q.endPerm h.sewPerm Q.sheetPerm h.unfill (Q.fill P h.glue).endPerm
      (Q.fill P h.glue).sidePerm (Q.fill P h.glue).sheetPerm := by
  classical
  set R := Q.fill P h.glue with hR
  let j := h.unfill
  have hj : Function.Injective j := fun a b e =>
    h.fillCrossingEquiv.symm.injective (Subtype.ext e)
  have hrange : ∀ u, u ∈ Set.range j ↔ u.far ∉ P u.tetrahedron := fun u =>
    ⟨fun ⟨ψ, e⟩ => e ▸ (h.fillCrossingEquiv.symm ψ).2,
      fun e => ⟨h.fillCrossingEquiv ⟨u, e⟩, by simp [j, unfill]⟩⟩
  have hside : ∀ x, j (R.sidePerm x) = h.sewPerm (j x) := fun x => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := h.fillCrossingEquiv.surjective x
    show j (h.fillCrossingEquiv ⟨u, hu⟩).sideFlip = _
    rw [h.sideFlip_fill]
    simp [j, unfill, h.sew_of_notMem hu]
  have hsheet : ∀ x, j (R.sheetPerm x) = Q.sheetPerm (j x) := fun x => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := h.fillCrossingEquiv.surjective x
    show j (h.fillCrossingEquiv ⟨u, hu⟩).sheetFlip = _
    rw [h.sheetFlip_fill]
    simp [j, unfill]
    rfl
  -- the end of a chain is the new end
  have hchain : ∀ x, FlagMove.ChainEnd Q.endPerm h.sewPerm j (j x) (j (R.endPerm x)) := by
    intro x
    obtain ⟨⟨u, hu⟩, rfl⟩ := h.fillCrossingEquiv.surjective x
    have hfix : ∀ w, FlagMove.chainStep h.sewPerm j w = w ↔ w ∈ Set.range j := fun w => by
      by_cases hw : w ∈ Set.range j
      · simp [FlagMove.chainStep, hw]
      · simp [FlagMove.chainStep, hw, h.sew_ne w]
    have hinv : ∀ w, FlagMove.chainStep h.sewPerm j (FlagMove.chainStep h.sewPerm j w) = w := by
      intro w
      by_cases hw : w ∈ Set.range j
      · simp [FlagMove.chainStep, hw]
      · have : h.sew w ∉ Set.range j := fun e => (hrange _).1 e
          ((h.sew_far_mem_iff w).2 (not_not.1 ((not_congr (hrange w)).1 hw)))
        simp [FlagMove.chainStep, hw, this, h.sew_sew]
    obtain ⟨v, hvne, hvfix, hv, -, -⟩ := exists_partner
      (τ := Function.Involutive.toPerm _ hinv) (s := u) Q.isFlagSurface.invol₀
      Q.isFlagSurface.ne₀ hinv ((hfix u).2 ((hrange u).2 hu))
    have hv' := (hrange v).1 ((hfix v).1 hvfix)
    have hgen : ∀ {a b}, circleSetoid Q.endPerm (FlagMove.chainStep h.sewPerm j) a b →
        EqvGen (fun α β : Q.Crossing =>
          β = α.endFlip ∨ (α.far ∈ P α.tetrahedron ∧ β = h.sew α)) a b := by
      intro a b e
      induction e with
      | rel a b e =>
        rcases e with rfl | rfl
        · exact EqvGen.rel _ _ (Or.inl rfl)
        by_cases ha : a ∈ Set.range j
        · rw [(hfix a).2 ha]
          exact EqvGen.refl a
        · refine EqvGen.rel _ _ (Or.inr ⟨not_not.1 ((not_congr (hrange a)).1 ha), ?_⟩)
          simp [FlagMove.chainStep, ha]
      | refl a => exact EqvGen.refl a
      | symm a b _ ih => exact EqvGen.symm _ _ ih
      | trans a b c _ _ ih ih' => exact EqvGen.trans _ _ _ ih ih'
    have hend := h.endFlip_fill (φ := ⟨u, hu⟩) (ψ := ⟨v, hv'⟩)
      (fun e => hvne (congrArg Subtype.val e)) (hgen hv)
    have e1 : j (h.fillCrossingEquiv ⟨u, hu⟩) = u := by simp [j, unfill]
    have e2 : j (R.endPerm (h.fillCrossingEquiv ⟨u, hu⟩)) = v := by
      show j (h.fillCrossingEquiv ⟨u, hu⟩).endFlip = v
      rw [hend]
      simp [j, unfill]
    rw [e1, e2]
    exact hv
  -- one of the two sides of every face
  let e := Finite.equivFin (τ × Fin 4)
  exact
    { surface := ⟨Q.isFlagSurface.invol₀, h.sew_sew, Q.isFlagSurface.invol₂, Q.isFlagSurface.ne₀,
        h.sew_ne, Q.isFlagSurface.ne₂, Q.isFlagSurface.comm, Q.isFlagSurface.ne₀₂⟩
      injective := hj
      map₁ := hside
      map₂ := hsheet
      ne₀ := R.isFlagSurface.ne₀
      chain := hchain
      comm := fun u hu => h.sew_sheetFlip (not_not.1 ((not_congr (hrange u)).1 hu))
      halves := by
        refine ⟨fun u => decide (e (u.tetrahedron, u.face) < e (g.partner (u.tetrahedron, u.face))),
          fun u => ?_, fun u => ?_, fun u hu => ?_⟩
        · show decide (e (u.endFlip.tetrahedron, u.endFlip.face) <
            e (g.partner (u.endFlip.tetrahedron, u.endFlip.face))) = _
          rw [u.isOtherEnd_endFlip.2.1, u.isOtherEnd_endFlip.2.2.1]
        · have hpp := g.partner_partner (u.tetrahedron, u.face)
          have hp : e (g.partner (u.tetrahedron, u.face)) ≠ e (u.tetrahedron, u.face) :=
            e.injective.ne (g.partner_ne _)
          show decide (e (g.partner (u.tetrahedron, u.face)) <
            e (g.partner (g.partner (u.tetrahedron, u.face)))) = _
          rw [hpp, ← decide_not]
          exact decide_eq_decide.2 ⟨fun h' => lt_asymm h', fun h' =>
            lt_of_le_of_ne (not_lt.1 h') hp⟩
        · obtain ⟨-, ht, hf, -⟩ := h.sew_spec (not_not.1 ((not_congr (hrange u)).1 hu))
          simp only [sewPerm_apply, ht, hf] }

/-- **Filling runs that are one point at either end keeps spheres**, when the ends lie on one
curve or in two components. -/
theorem IsRunFamily.isSpherical_fill [Finite τ] (h : Q.IsRunFamily P) (hs : Q.IsSpherical)
    {φ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron)
    (hends : ∀ χ : Q.Crossing, χ.far ∈ P χ.tetrahedron →
      circleSetoid Q.sheetPerm Q.sidePerm φ χ ∨ circleSetoid Q.sheetPerm Q.sidePerm (h.sew φ) χ)
    (hne : ¬ circleSetoid Q.sheetPerm Q.sidePerm φ (h.sew φ))
    (hgood : circleSetoid Q.endPerm Q.sidePerm φ (h.sew φ) ∧ φ.sign ≠ (h.sew φ).sign ∨
      ¬ Q.componentSetoid φ (h.sew φ)) :
    (Q.fill P h.glue).IsSpherical := by
  classical
  obtain ⟨-, hsph⟩ := FlagMove.isSpherical_replace Q.isFlagSurface
    ((Q.isSpherical_iff_defect).1 hs) (a := φ) (σ := h.sewPerm) h.sew_sew h.sew_ne
    (fun x => (h.sidePerm_ne_sewPerm_iff x).trans ⟨hends x, fun e => e.elim
      (fun e' => (h.far_mem_iff_of_circle e').1 hφ)
      fun e' => (h.far_mem_iff_of_circle e').1 ((h.sew_far_mem_iff φ).2 hφ)⟩)
    hne (fun x _ => h.sew_sideFlip x)
    (fun x hx => h.sew_sheetFlip ((h.sidePerm_ne_sewPerm_iff x).1 hx))
    (hgood.imp (fun e => ⟨e.1, Crossing.sign, Crossing.sign_endFlip, Crossing.sign_sideFlip,
      e.2⟩) id)
  exact (Q.fill P h.glue).isSpherical_iff_defect.2 (h.isContraction.isSpherical hsph)

namespace IsGap

variable {t : τ} {p r : Point N} (h : Q.IsGap t p r)
include h

/-- A gap is a run. -/
theorem isRunFamily : Q.IsRunFamily (gapPoints g t p r) where
  glue := isGlueInvariant_gapPoints t p r
  notMem _ _ hx := h.notMem_gapPoints hx
  inner s x hx := by
    simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨q, hq, hx⟩ := hx
    obtain ⟨σ, rfl, -⟩ := exists_map_of_mem_pointClass hq hx
    exact fun c => hq.inner _
  neighbour s x y hx hxy := ((Q.mem_fill_pts _).1 (h.mem_fillGap_of_adj hx hxy)).symm

omit h in
/-- The points between the ends are points of the gap. -/
theorem mem_gapPoints {y : Point N} (hy : Point.StrictBetween p y r) :
    y ∈ gapPoints g t p r t :=
  Set.mem_iUnion₂.2 ⟨y, hy, mem_pointClass_self (t, y)⟩

/-- A coloured neighbour of a point between the ends is an end. -/
theorem eq_or_eq_of_adj {y z : Point N} (hy : Point.StrictBetween p y r) (hyz : y.Adj z)
    (hz : z ∈ Q.pts t) : z = p ∨ z = r := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hy
  obtain ⟨hz0, hz1, hz2⟩ := hyz.onEdge hab h0 h1 h2
  by_cases ep : z.1 b = p.1 b
  · exact Or.inl (Point.eq_of_edge hab hz0 (fun c ha hb => (h0 c ha hb).1) ep)
  by_cases er : z.1 b = r.1 b
  · exact Or.inr (Point.eq_of_edge hab hz0 (fun c ha hb => (h0 c ha hb).2.2) er)
  exact absurd hz (h.notMem_of_between z ⟨a, b, hab,
    fun c ha hb => ⟨(h0 c ha hb).1, hz0 c ha hb, (h0 c ha hb).2.2⟩, by omega, by omega⟩)

omit h in
/-- A crossing from the first end goes along the edge towards the second. -/
theorem points_of_left {φ : Q.Crossing} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0) (hlt : p.1 b < r.1 b)
    (hn : φ.near = p) (hf : Point.StrictBetween p φ.far r) : φ.Points a b := by
  obtain ⟨a', b', hab', h0', h1, h2⟩ := hf
  have hb' : b' = b := by
    by_contra e
    by_cases e' : b' = a
    · subst e'
      have := Point.weight_add hab (p := p) fun c ha hb => (h0 c ha hb).1
      have := Point.weight_add hab (p := r) fun c ha hb => (h0 c ha hb).2
      omega
    · have := h0 b' e' e
      omega
  subst hb'
  have ha' : a' = a := by
    by_contra e
    have hp1 := Point.weight_add hab (p := p) fun c ha hb => (h0 c ha hb).1
    have := (h0' a (Ne.symm e) hab).1
    have := r.le_succ b'
    omega
  subst ha'
  have hy : φ.far.Adj p := hn ▸ φ.adj.symm
  obtain ⟨-, hw⟩ := Point.weight_of_adj hab (fun c ha hb => (h0' c ha hb).2.1)
    (Point.StrictBetween.inner ⟨a', b', hab, h0', h1, h2⟩) hy
  have := Point.weight_add hab (p := p) fun c ha hb => (h0 c ha hb).1
  have := Point.weight_add hab (p := φ.far) fun c ha hb => (h0' c ha hb).2.1
  refine ⟨hab, fun c ha hb => ⟨hn ▸ (h0 c ha hb).1, (h0' c ha hb).2.1⟩, ?_, ?_⟩ <;>
    rw [hn] <;> omega

/-- The crossing at the first end and the one that it is sewn to. -/
theorem exists_ends (s : Fin 4) (hs : p.OnFace s) (hs' : r.OnFace s) :
    ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ φ.face = s ∧ φ.near = p ∧
      Point.StrictBetween p φ.far r ∧ (h.isRunFamily.sew φ).tetrahedron = t ∧
      (h.isRunFamily.sew φ).near = r ∧ Point.StrictBetween p (h.isRunFamily.sew φ).far r ∧
      Q.dual.Conn t φ.far (h.isRunFamily.sew φ).far := by
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hq
  obtain ⟨x, hpx, hx0, hxb⟩ := Point.exists_adj_of_lt hab (fun c ha hb => (h0 c ha hb).1)
    (by have := q.le_succ b; omega)
  have hx : Point.StrictBetween p x r :=
    ⟨a, b, hab, fun c ha hb => ⟨(h0 c ha hb).1, hx0 c ha hb, (h0 c ha hb).2.2⟩,
      by omega, by omega⟩
  have hxs : x.OnFace s := by
    refine hx0 s (fun e => ?_) fun e => ?_
    · have := Point.weight_add hab (p := p) fun c ha hb => (h0 c ha hb).1
      have := r.le_succ b
      have hps : p.1 s = 0 := hs
      rw [e] at hps
      omega
    · have hrs : r.1 s = 0 := hs'
      rw [e] at hrs
      omega
  let φ : Q.Crossing := ⟨t, s, p, x, hs, hxs, hpx, h.left_mem, h.notMem_of_between x hx⟩
  have hφ : φ.far ∈ gapPoints g t p r φ.tetrahedron := mem_gapPoints hx
  obtain ⟨hne, ht, hf, he⟩ := h.isRunFamily.sew_spec hφ
  generalize h.isRunFamily.sew φ = ψ at hne ht hf he
  have ht' : ψ.tetrahedron = t := ht
  -- a chain in the gap stays between the ends, and on one component of the other side
  have stay : ∀ {u v}, EqvGen (AdjWithin (gapPoints g t p r t)) u v →
      (Point.StrictBetween p u r ↔ Point.StrictBetween p v r) ∧
        (Point.StrictBetween p u r → Q.dual.Conn t u v) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      have step : ∀ {u v}, v ∈ gapPoints g t p r t → u.Adj v → Point.StrictBetween p u r →
          Point.StrictBetween p v r := by
        rintro u v hv huv ⟨a, b, hab, h0, h1, h2⟩
        obtain ⟨hv0, hv1, hv2⟩ := huv.onEdge hab h0 h1 h2
        have hn := h.notMem_gapPoints hv
        refine ⟨a, b, hab, fun c ha hb => ⟨(h0 c ha hb).1, hv0 c ha hb, (h0 c ha hb).2.2⟩,
          lt_of_le_of_ne hv1 fun e => hn ?_, lt_of_le_of_ne hv2 fun e => hn ?_⟩
        · exact Point.eq_of_edge hab (fun c ha hb => (h0 c ha hb).1) hv0 e ▸ h.left_mem
        · exact Point.eq_of_edge hab hv0 (fun c ha hb => (h0 c ha hb).2.2) e ▸ h.right_mem
      refine ⟨⟨step e.2.1 e.2.2, step e.1 e.2.2.symm⟩, fun hu => ?_⟩
      have hcu := h.notMem_gapPoints e.1
      have hcv := h.notMem_gapPoints e.2.1
      obtain ⟨c, huc, hvc⟩ : ∃ c, u.OnFace c ∧ v.OnFace c := e.2.2.exists_onFace
      exact Q.dual.conn_of_rel (Q.dual.rel_adj (t, c) u v huc hvc e.2.2 hcu hcv)
    | refl u =>
      exact ⟨Iff.rfl, fun hu => Q.dual.conn_refl (h.notMem_of_between u hu)⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.2 hv)).symm⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu => (ih.2 hu).trans (ih'.2 (ih.1.1 hu))⟩
  have hy : Point.StrictBetween p ψ.far r := (stay he).1.1 hx
  refine ⟨φ, rfl, rfl, rfl, hx, ?_⟩
  have hsew : h.isRunFamily.sew φ = ψ := h.isRunFamily.sew_eq hφ hne ht hf he
  rw [hsew]
  refine ⟨ht', ?_, hy, (stay he).2 hx⟩
  refine (h.eq_or_eq_of_adj hy ψ.adj.symm (ht' ▸ ψ.near_mem)).resolve_left fun e => hne ?_
  have h₁ := points_of_left (φ := φ) hab (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩)
    (by omega) rfl hx
  have h₂ := points_of_left (φ := ψ) hab (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩)
    (by omega) e hy
  refine Crossing.ext ht hf e (Point.eq_of_edge hab (fun c ha hb => (h₂.2.1 c ha hb).2) hx0 ?_)
  have : p.1 b + 1 = x.1 b := h₁.2.2.2
  have : p.1 b + 1 = ψ.far.1 b := e ▸ h₂.2.2.2
  show ψ.far.1 b = x.1 b
  omega

/-- The two ends of a gap in a given face: their crossings are sewn to one another, are the only
points at the gap, are different points, and have different signs. -/
theorem exists_sewing (hrev : g.HasNoReversedEdge) (s : Fin 4) (hs : p.OnFace s)
    (hs' : r.OnFace s) :
    ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ φ.face = s ∧ φ.near = p ∧
      Point.StrictBetween p φ.far r ∧ (h.isRunFamily.sew φ).tetrahedron = t ∧
      (h.isRunFamily.sew φ).near = r ∧ Point.StrictBetween p (h.isRunFamily.sew φ).far r ∧
      Q.dual.Conn t φ.far (h.isRunFamily.sew φ).far ∧
      φ.far ∈ gapPoints g t p r φ.tetrahedron ∧
      (∀ χ : Q.Crossing, χ.far ∈ gapPoints g t p r χ.tetrahedron →
        circleSetoid Q.sheetPerm Q.sidePerm φ χ ∨
          circleSetoid Q.sheetPerm Q.sidePerm (h.isRunFamily.sew φ) χ) ∧
      ¬ circleSetoid Q.sheetPerm Q.sidePerm φ (h.isRunFamily.sew φ) ∧
      φ.sign ≠ (h.isRunFamily.sew φ).sign := by
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hq
  obtain ⟨φ, hφt, hφs, hφn, hφf, hψt, hψn, hψf, hconn⟩ := h.exists_ends s hs hs'
  have hrun := h.isRunFamily
  have hφP : φ.far ∈ gapPoints g t p r φ.tetrahedron := hφt ▸ mem_gapPoints hφf
  obtain ⟨-, -, hψface, -⟩ := hrun.sew_spec hφP
  -- the two directions
  have h0' : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0 :=
    fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩
  have hφp := points_of_left hab h0' (by omega) hφn hφf
  have hψp : (hrun.sew φ).Points b a := by
    refine points_of_left hab.symm (fun c hb ha => ((h0' c ha hb)).symm) ?_ hψn hψf.symm
    have := Point.weight_add hab (p := p) fun c ha hb => (h0' c ha hb).1
    have := Point.weight_add hab (p := r) fun c ha hb => (h0' c ha hb).2
    omega
  refine ⟨φ, hφt, hφs, hφn, hφf, hψt, hψn, hψf, hconn, hφP, fun χ hχ => ?_,
    fun e => hrev t a b hab ?_, ?_⟩
  · -- every crossing at the gap is at one of the ends
    simp only [gapPoints, Set.mem_iUnion, exists_prop] at hχ
    obtain ⟨y, hy, hχ⟩ := hχ
    have hz : ReflTransGen (PointGlued g) (t, y) (χ.tetrahedron, χ.far) := by
      have : ∀ u v, EqvGen (PointGlued (N := N) g) u v → ReflTransGen (PointGlued g) u v := by
        intro u v huv
        induction huv with
        | rel u v e => exact ReflTransGen.single e
        | refl => exact ReflTransGen.refl
        | symm _ _ _ ih => exact ReflTransGen.mono (fun _ _ e => pointGlued_symm e) _ _ ih.swap
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact this _ _ hχ
    obtain ⟨σ, hσ, hcol, hlift⟩ := Crossing.exists_circle_of_glued (Q := Q) hy.inner hz
    have hadj : y.Adj (χ.near.map σ⁻¹) := by
      have := χ.adj.symm.map σ⁻¹
      rwa [show χ.far.map σ⁻¹ = y by rw [show χ.far = y.map σ from hσ]; simp] at this
    have hzmem : χ.near.map σ⁻¹ ∈ Q.pts t :=
      (hcol _ hadj).1 (by simpa [← Point.map_mul] using χ.near_mem)
    obtain ⟨ψ, hψc, hψ1, hψ2⟩ : ∃ ψ : Q.Crossing, ψ.tetrahedron = t ∧ ψ.far = y ∧
        ψ.near = χ.near.map σ⁻¹ := by
      obtain ⟨c, hzc, hyc⟩ := hadj.symm.exists_onFace
      exact ⟨⟨t, c, _, y, hzc, hyc, hadj.symm, hzmem, h.notMem_of_between y hy⟩, rfl, rfl, rfl⟩
    obtain ⟨χ', hc, hc1, hc2, hc3⟩ := hlift ψ hψc hψ1
    have hχ' : circleSetoid Q.sheetPerm Q.sidePerm χ' χ :=
      Crossing.circle_of_eq hc1.symm (by rw [hc3, hψ2, ← Point.map_mul]; simp) hc2.symm
    have hψχ := Setoid.trans' _ hc hχ'
    rcases h.eq_or_eq_of_adj hy hadj hzmem with e | e
    · refine Or.inl (Setoid.trans' _ (Crossing.circle_of_eq (ψ := ψ) (hψc.trans hφt.symm)
        (hψ2.trans (e.trans hφn.symm)) ?_) hψχ)
      have hp := points_of_left hab h0' (by omega) (hψ2.trans e) (hψ1 ▸ hy)
      refine Point.eq_of_edge hab (fun c ha hb => (hp.2.1 c ha hb).2)
        (fun c ha hb => (hφp.2.1 c ha hb).2) ?_
      have := hp.2.2.2
      have := hφp.2.2.2
      rw [hψ2, e] at *
      rw [hφn] at *
      omega
    · refine Or.inr (Setoid.trans' _ (Crossing.circle_of_eq (ψ := ψ) (hψc.trans hψt.symm)
        (hψ2.trans (e.trans hψn.symm)) ?_) hψχ)
      have hp := points_of_left hab.symm (fun c hb ha => (h0' c ha hb).symm)
        (by
          have := Point.weight_add hab (p := p) fun c ha hb => (h0' c ha hb).1
          have := Point.weight_add hab (p := r) fun c ha hb => (h0' c ha hb).2
          omega) (hψ2.trans e) (hψ1 ▸ hy.symm)
      refine Point.eq_of_edge hab.symm (fun c ha hb => (hp.2.1 c ha hb).2)
        (fun c ha hb => (hψp.2.1 c ha hb).2) ?_
      have := hp.2.2.2
      have := hψp.2.2.2
      rw [hψ2, e] at *
      rw [hψn] at *
      omega
  · have := Crossing.endPair_eq_of_circle e a b b a hφp hψp
    rwa [hφt, hψt] at this
  · have e₁ := φ.isForward_iff hφp.1 hφp.2.1 hφp.2.2.1 hφp.2.2.2
    have e₂ := (hrun.sew φ).isForward_iff hψp.1 hψp.2.1 hψp.2.2.1 hψp.2.2.2
    rw [hψface, Point.exists_succ_iff_not hab hφp.face_ne.1 hφp.face_ne.2, ← e₁] at e₂
    simp only [Crossing.sign, hψface]
    by_cases hF : φ.IsForward
    · simp [hF, show ¬ (hrun.sew φ).IsForward from fun e => e₂.1 e hF]
    · simp [hF, e₂.2 hF]

/-- **Filling a gap keeps spheres** when its ends are joined in the tetrahedron or lie in two
components. -/
theorem isSpherical_fillGap [Finite τ] (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical)
    (hgood : Q.Conn t p r ∨ ∀ φ ψ : Q.Crossing, φ.tetrahedron = t → ψ.tetrahedron = t →
      φ.near = p → ψ.near = r → Point.StrictBetween p φ.far r → Point.StrictBetween p ψ.far r →
        ¬ Q.componentSetoid φ ψ) :
    (Q.fillGap t p r).IsSpherical := by
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, -, -⟩ := id hq
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b hab
  obtain ⟨φ, hφt, -, hφn, hφf, hψt, hψn, hψf, hconn, hφP, hends, hne, hsign⟩ :=
    h.exists_sewing hrev s (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  refine h.isRunFamily.isSpherical_fill hs hφP hends hne ?_
  rcases hgood with hc | hc
  · refine Or.inl ⟨sameCurve_iff.2 ⟨hψt.trans hφt.symm, ?_, hφt.symm ▸ hconn⟩, hsign⟩
    rw [hφt, hφn, hψn]
    exact hc
  · exact Or.inr (hc φ _ hφt hψt hφn hψn hφf hψf)

end IsGap

/-- **Filling a short gap keeps spheres.** -/
theorem isSpherical_fillGap_of_isShort [Finite τ] (hrev : g.HasNoReversedEdge) {t : τ}
    {p r : Point N} (hs : Q.IsSpherical) (h : Q.IsShort t p r) :
    (Q.fillGap t p r).IsSpherical :=
  h.1.isSpherical_fillGap hrev hs (Or.inl h.2)

/-- **Steps keep spheres.** -/
theorem isSpherical_of_step [Finite τ] (hrev : g.HasNoReversedEdge) {R : State g N}
    (hs : Q.IsSpherical) (h : Q.Step R) : R.IsSpherical := by
  rcases h with ⟨t, p, r, hsh, rfl⟩ | ⟨t, p, r, hsh, hR⟩
  · exact isSpherical_fillGap_of_isShort hrev hs hsh
  · rw [← R.isSpherical_dual_iff, hR]
    exact isSpherical_fillGap_of_isShort hrev (Q.isSpherical_dual_iff.2 hs) hsh

end State

end NormalSurfaces
