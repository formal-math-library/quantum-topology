/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Closure
import Canon.Lemmas.NormalSurfaces.Pattern.Flags

/-!
# The crossings of a filled state

Runs are uncoloured points inside edges whose neighbours are coloured or in the runs.  A crossing
at a run has one partner in its face, the crossing at the other end of its run.  After the runs
are filled the crossings are those away from them, and the other end of an arc is found by going
along old arcs and from one end of a run to the other.

* `NormalSurfaces.State.IsRunFamily`: the runs.
* `NormalSurfaces.State.IsRunFamily.sewPerm`: sewing the two ends of every run to one another, in
  place of changing the face at these crossings.
* `NormalSurfaces.State.IsRunFamily.fillCrossingEquiv`, `endFlip_fill`, `sideFlip_fill`,
  `sheetFlip_fill`: the surface after filling.

This file contains lemmas and auxiliary definitions only.
-/

open Relation Equiv

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- Neighbours that both lie in a set of points. -/
def AdjWithin (S : Set (Point N)) (x y : Point N) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x.Adj y

/-- A chain within a set ends in it when it starts in it. -/
theorem mem_iff_of_eqvGen_adjWithin {S : Set (Point N)} {x y : Point N}
    (h : EqvGen (AdjWithin S) x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | rel x y h => exact iff_of_true h.1 h.2.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace Point

/-- Two points that are neighbours of a point inside an edge lie on that edge, on either side of
it. -/
theorem weight_of_adj {p q : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hinner : ∀ c, p.1 c ≠ N + 1) (h : p.Adj q) :
    (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ (q.1 b = p.1 b + 1 ∨ q.1 b + 1 = p.1 b) := by
  have hsum := weight_add hab h0
  have hpa : p.1 a ≠ 0 := fun e => hinner b (by omega)
  have hpb : p.1 b ≠ 0 := fun e => hinner a (by omega)
  obtain ⟨x, y, hxy, h0', hx, hy⟩ := h
  have ha : a = x ∨ a = y := by
    by_contra e
    simp only [not_or] at e
    exact hpa (h0' a e.1 e.2).1
  have hb : b = x ∨ b = y := by
    by_contra e
    simp only [not_or] at e
    exact hpb (h0' b e.1 e.2).1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨fun c hc hd => (h0' c hc hd).2, Or.inl hy.symm⟩
  · exact ⟨fun c hc hd => (h0' c hd hc).2, Or.inr hx⟩
  · exact absurd rfl hab

/-- Points of one edge with successive weights are neighbours. -/
theorem adj_of_weight {p q : Point N} {a b : Fin 4} (hab : a ≠ b)
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0)
    (h : q.1 b = p.1 b + 1) : p.Adj q := by
  have := weight_add hab hp
  have := weight_add hab hq
  exact ⟨a, b, hab, fun c ha hb => ⟨hp c ha hb, hq c ha hb⟩, by omega, by omega⟩

end Point

namespace State

variable (Q : State g N)

/-- A family of runs: uncoloured points inside edges, respecting the gluing, with all neighbours
coloured or in the family. -/
structure IsRunFamily (P : τ → Set (Point N)) : Prop where
  /-- The family respects the gluing. -/
  glue : IsGlueInvariant g P
  /-- The points are not coloured. -/
  notMem : ∀ t p, p ∈ P t → p ∉ Q.pts t
  /-- The points are no corners. -/
  inner : ∀ t p, p ∈ P t → ∀ a, p.1 a ≠ N + 1
  /-- The neighbours are coloured or in the family. -/
  neighbour : ∀ t p q, p ∈ P t → p.Adj q → q ∈ P t ∨ q ∈ Q.pts t

variable {Q} {P : τ → Set (Point N)}

namespace IsRunFamily

variable (h : Q.IsRunFamily P)
include h

/-- A chain in the runs stays on the faces of its first point. -/
theorem onFace_of_eqvGen {t : τ} {a : Fin 4} {x y : Point N}
    (hxy : EqvGen (AdjWithin (P t)) x y) : x.OnFace a ↔ y.OnFace a := by
  induction hxy with
  | rel x y e =>
    exact ⟨fun hx => hx.of_adj e.2.2 (h.inner t x e.1),
      fun hy => hy.of_adj e.2.2.symm (h.inner t y e.2.1)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A crossing at a run has exactly one partner in its face: the other end of the run. -/
theorem existsUnique_sewn {φ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron) :
    ∃! ψ : Q.Crossing, ψ ≠ φ ∧ ψ.tetrahedron = φ.tetrahedron ∧ ψ.face = φ.face ∧
      EqvGen (AdjWithin (P φ.tetrahedron)) φ.far ψ.far := by
  classical
  obtain ⟨t, f, p, x, hpf, hxf, hpx, hpY, hxX⟩ := φ
  dsimp only at hφ ⊢
  obtain ⟨a, b, hab, h0, -, hstep⟩ := id hpx
  have hx0 : ∀ c, c ≠ a → c ≠ b → x.1 c = 0 := fun c ha hb => (h0 c ha hb).2
  have hp0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c ha hb => (h0 c ha hb).1
  -- the weights at `b` of the run after `x`
  obtain ⟨InRun, hInRun⟩ : ∃ R : ℕ → Prop, ∀ k, R k ↔ ∃ y : Point N,
      (∀ c, c ≠ a → c ≠ b → y.1 c = 0) ∧ y.1 b = k ∧ y ∈ P t := ⟨_, fun _ => Iff.rfl⟩
  have hout : ∃ k, x.1 b ≤ k ∧ ¬ InRun (k + 1) := by
    refine ⟨max (x.1 b) N, le_max_left _ _, fun e => ?_⟩
    obtain ⟨y, -, hyk, hyP⟩ := (hInRun _).1 e
    have := y.le_succ b
    exact h.inner t y hyP b (by omega)
  obtain ⟨k, ⟨hxk, hk⟩, hkmin⟩ : ∃ k, (x.1 b ≤ k ∧ ¬ InRun (k + 1)) ∧
      ∀ j, x.1 b ≤ j ∧ ¬ InRun (j + 1) → k ≤ j :=
    ⟨Nat.find hout, Nat.find_spec hout, fun j hj => Nat.find_min' hout hj⟩
  have hrun : ∀ j, x.1 b ≤ j → j ≤ k → InRun j := by
    intro j hj hjk
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact (hInRun _).2 ⟨x, hx0, rfl, hφ⟩
    · by_contra e
      have := hkmin (j - 1) ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
      omega
  have hchain : ∀ j, x.1 b ≤ j → j ≤ k → ∀ y : Point N, (∀ c, c ≠ a → c ≠ b → y.1 c = 0) →
      y.1 b = j → EqvGen (AdjWithin (P t)) x y := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _ y hy0 hy; rw [Point.eq_of_edge hab hy0 hx0 hy]; exact EqvGen.refl x
    | succ j hj ih =>
      intro hjk y hy0 hy
      obtain ⟨z, hz0, hz, hzP⟩ := (hInRun _).1 (hrun j hj (by omega))
      obtain ⟨y', hy0', hy', hyP⟩ := (hInRun _).1 (hrun (j + 1) (by omega) hjk)
      rw [Point.eq_of_edge hab hy0 hy0' (hy.trans hy'.symm)]
      exact EqvGen.trans _ _ _ (ih (by omega) z hz0 hz)
        (EqvGen.rel _ _ ⟨hzP, hyP, Point.adj_of_weight hab hz0 hy0' (by omega)⟩)
  -- the end of the run and the coloured point after it
  obtain ⟨y, hy0, hyk, hyP⟩ := (hInRun _).1 (hrun k hxk le_rfl)
  have hyb : k < N + 1 := lt_of_le_of_ne (hyk ▸ y.le_succ b) (hyk ▸ h.inner t y hyP b)
  obtain ⟨z, hz0, hzk⟩ := Point.exists_of_weight hab (show k + 1 ≤ N + 1 by omega)
  have hyz : z.Adj y := (Point.adj_of_weight hab hy0 hz0 (by omega)).symm
  have hzY : z ∈ Q.pts t := (h.neighbour t y z hyP hyz.symm).resolve_left
    fun e => hk ((hInRun _).2 ⟨z, hz0, hzk, e⟩)
  have hxy := hchain k hxk le_rfl y hy0 hyk
  have hyf : y.OnFace f := (h.onFace_of_eqvGen hxy).1 hxf
  refine ⟨⟨t, f, z, y, hyf.of_adj hyz.symm (h.inner t y hyP), hyf, hyz, hzY, h.notMem t y hyP⟩,
    ⟨fun e => ?_, rfl, rfl, hxy⟩, ?_⟩
  · have := congrArg (fun ψ : Q.Crossing => ψ.near.1 b) e
    simp only at this
    omega
  rintro ⟨t', f', q, w, hqf, hwf, hqw, hqY, hwX⟩ ⟨hne, ht, hf, hxw⟩
  dsimp only at ht hf hxw
  subst ht hf
  -- the run does not leave the interval
  have hstay : ∀ {u v : Point N}, EqvGen (AdjWithin (P t')) u v →
      (((∀ c, c ≠ a → c ≠ b → u.1 c = 0) ∧ x.1 b ≤ u.1 b ∧ u.1 b ≤ k) ↔
        ((∀ c, c ≠ a → c ≠ b → v.1 c = 0) ∧ x.1 b ≤ v.1 b ∧ v.1 b ≤ k)) := by
    intro u v e
    induction e with
    | rel u v e =>
      have step : ∀ {u v : Point N}, u ∈ P t' → v ∈ P t' → u.Adj v →
          ((∀ c, c ≠ a → c ≠ b → u.1 c = 0) ∧ x.1 b ≤ u.1 b ∧ u.1 b ≤ k) →
            (∀ c, c ≠ a → c ≠ b → v.1 c = 0) ∧ x.1 b ≤ v.1 b ∧ v.1 b ≤ k := by
        rintro u v hu hv huv ⟨hu0, hu1, hu2⟩
        obtain ⟨hv0, hv'⟩ := Point.weight_of_adj hab hu0 (h.inner t' u hu) huv
        have h1 : v.1 b ≠ k + 1 := fun e => hk ((hInRun _).2 ⟨v, hv0, e, hv⟩)
        have h2 : v.1 b + 1 ≠ x.1 b := fun e =>
          h.notMem t' v hv (Point.eq_of_edge hab hv0 hp0 (by omega) ▸ hpY)
        exact ⟨hv0, by omega, by omega⟩
      exact ⟨step e.1 e.2.1 e.2.2, step e.2.1 e.1 e.2.2.symm⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hw0, hw1, hw2⟩ := (hstay hxw).1 ⟨hx0, le_rfl, hxk⟩
  have hwP : w ∈ P t' := (mem_iff_of_eqvGen_adjWithin hxw).1 hφ
  obtain ⟨hq0, hq⟩ := Point.weight_of_adj hab hw0 (h.inner t' w hwP) hqw.symm
  have hqout : ¬ (x.1 b ≤ q.1 b ∧ q.1 b ≤ k) := by
    rintro ⟨e, e'⟩
    obtain ⟨u, hu0, hu, huP⟩ := (hInRun _).1 (hrun _ e e')
    exact h.notMem t' u huP (Point.eq_of_edge hab hu0 hq0 hu ▸ hqY)
  rcases hq with hq | hq
  · obtain rfl := Point.eq_of_edge hab hw0 hy0 (by omega)
    obtain rfl := Point.eq_of_edge hab hq0 hz0 (by omega)
    rfl
  · obtain rfl := Point.eq_of_edge hab hw0 hx0 (by omega)
    obtain rfl := Point.eq_of_edge hab hq0 hp0 (by omega)
    exact absurd rfl hne

open Classical in
/-- The other end of the run at a crossing at a run, and the other face at any other crossing. -/
noncomputable def sew (φ : Q.Crossing) : Q.Crossing :=
  if hφ : φ.far ∈ P φ.tetrahedron then (h.existsUnique_sewn hφ).exists.choose else φ.sideFlip

/-- Away from the runs only the face changes. -/
theorem sew_of_notMem {φ : Q.Crossing} (hφ : φ.far ∉ P φ.tetrahedron) :
    h.sew φ = φ.sideFlip :=
  dif_neg hφ

/-- At a run one reaches the other end of the run. -/
theorem sew_spec {φ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron) :
    h.sew φ ≠ φ ∧ (h.sew φ).tetrahedron = φ.tetrahedron ∧ (h.sew φ).face = φ.face ∧
      EqvGen (AdjWithin (P φ.tetrahedron)) φ.far (h.sew φ).far := by
  rw [sew, dif_pos hφ]
  exact (h.existsUnique_sewn hφ).exists.choose_spec

/-- The other end of the run is determined by its properties. -/
theorem sew_eq {φ ψ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron) (hne : ψ ≠ φ)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hf : ψ.face = φ.face)
    (hψ : EqvGen (AdjWithin (P φ.tetrahedron)) φ.far ψ.far) : h.sew φ = ψ :=
  (h.existsUnique_sewn hφ).unique (h.sew_spec hφ) ⟨hne, ht, hf, hψ⟩

/-- The other end of the run is at the run. -/
theorem sew_far_mem_iff (φ : Q.Crossing) :
    (h.sew φ).far ∈ P (h.sew φ).tetrahedron ↔ φ.far ∈ P φ.tetrahedron := by
  by_cases hφ : φ.far ∈ P φ.tetrahedron
  · obtain ⟨-, ht, -, e⟩ := h.sew_spec hφ
    rw [ht]
    exact (mem_iff_of_eqvGen_adjWithin e).symm
  · rw [h.sew_of_notMem hφ]
    rfl

/-- Sewing twice does nothing. -/
theorem sew_sew (φ : Q.Crossing) : h.sew (h.sew φ) = φ := by
  by_cases hφ : φ.far ∈ P φ.tetrahedron
  · obtain ⟨hne, ht, hf, e⟩ := h.sew_spec hφ
    exact h.sew_eq ((h.sew_far_mem_iff φ).2 hφ) hne.symm ht.symm hf.symm
      (ht.symm ▸ EqvGen.symm _ _ e)
  · rw [h.sew_of_notMem ((h.sew_far_mem_iff φ).not.2 hφ), h.sew_of_notMem hφ,
      Crossing.sideFlip_sideFlip]

/-- Sewing moves every crossing. -/
theorem sew_ne (φ : Q.Crossing) : h.sew φ ≠ φ := by
  by_cases hφ : φ.far ∈ P φ.tetrahedron
  · exact (h.sew_spec hφ).1
  · rw [h.sew_of_notMem hφ]
    exact fun e => φ.sideFlip_face_ne (congrArg Crossing.face e)

/-- Sewing commutes with changing the face. -/
theorem sew_sideFlip (φ : Q.Crossing) : h.sew φ.sideFlip = (h.sew φ).sideFlip := by
  by_cases hφ : φ.far ∈ P φ.tetrahedron
  · obtain ⟨hne, ht, hf, e⟩ := h.sew_spec hφ
    refine h.sew_eq hφ (fun e' => hne ?_) ht ?_ e
    · have := congrArg Crossing.sideFlip e'
      rwa [Crossing.sideFlip_sideFlip, Crossing.sideFlip_sideFlip] at this
    · -- both faces are the other one at the edge of the run
      obtain ⟨c, ⟨hcne, hnc, hfc⟩, huniq⟩ := Point.existsUnique_otherFace φ.onFace_near
        φ.onFace_far φ.adj
      have h1 : φ.sideFlip.face = c :=
        huniq _ ⟨φ.sideFlip_face_ne, φ.sideFlip.onFace_near, φ.sideFlip.onFace_far⟩
      obtain ⟨d, -, huniq'⟩ := Point.existsUnique_otherFace (h.sew φ).onFace_near
        (h.sew φ).onFace_far (h.sew φ).adj
      have hψc : (h.sew φ).far.OnFace c := (h.onFace_of_eqvGen e).1 hfc
      have h2 : c = d := huniq' c ⟨hf ▸ hcne, hψc.of_adj (h.sew φ).adj.symm
        (h.inner _ _ ((mem_iff_of_eqvGen_adjWithin e).1 hφ)), hψc⟩
      rw [h1, h2]
      exact huniq' _ ⟨(h.sew φ).sideFlip_face_ne, (h.sew φ).sideFlip.onFace_near,
        (h.sew φ).sideFlip.onFace_far⟩
  · rw [h.sew_of_notMem hφ]
    exact h.sew_of_notMem hφ

omit h in
/-- A crossing in the other tetrahedron is at a run when the crossing is. -/
theorem sheetFlip_far_mem_iff (hP : IsGlueInvariant g P) (φ : Q.Crossing) :
    φ.sheetFlip.far ∈ P φ.sheetFlip.tetrahedron ↔ φ.far ∈ P φ.tetrahedron :=
  (hP (φ.tetrahedron, φ.face) φ.far φ.onFace_far).symm

/-- At a run sewing commutes with changing the tetrahedron. -/
theorem sew_sheetFlip {φ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron) :
    h.sew φ.sheetFlip = (h.sew φ).sheetFlip ∧ h.sew φ ≠ φ.sheetFlip := by
  obtain ⟨hne, ht, hf, e⟩ := h.sew_spec hφ
  refine ⟨h.sew_eq ((sheetFlip_far_mem_iff h.glue φ).2 hφ) (fun e' => hne ?_) ?_ ?_ ?_,
    fun e' => φ.sheetFlip_face_ne ?_⟩
  · have := congrArg Crossing.sheetFlip e'
    rwa [Crossing.sheetFlip_sheetFlip, Crossing.sheetFlip_sheetFlip] at this
  · simp [Crossing.sheetFlip, ht, hf]
  · simp [Crossing.sheetFlip, ht, hf]
  · simp only [Crossing.sheetFlip, ht, hf]
    have move : ∀ {u v : Point N}, EqvGen (AdjWithin (P φ.tetrahedron)) u v → u.OnFace φ.face →
        EqvGen (AdjWithin (P (g.partner (φ.tetrahedron, φ.face)).1))
          (u.map (g.vertexMap (φ.tetrahedron, φ.face)))
          (v.map (g.vertexMap (φ.tetrahedron, φ.face))) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        intro hu
        exact EqvGen.rel _ _ ⟨(h.glue (φ.tetrahedron, φ.face) u hu).1 huv.1,
          (h.glue (φ.tetrahedron, φ.face) v (hu.of_adj huv.2.2 (h.inner _ u huv.1))).1 huv.2.1,
          huv.2.2.map _⟩
      | refl => exact fun _ => EqvGen.refl _
      | symm u v huv ih => exact fun hv => EqvGen.symm _ _ (ih ((h.onFace_of_eqvGen huv).2 hv))
      | trans u v w huv _ ih ih' =>
        exact fun hu => EqvGen.trans _ _ _ (ih hu) (ih' ((h.onFace_of_eqvGen huv).1 hu))
    exact move e φ.onFace_far
  · rw [← e', ht, hf]

/-- Sewing, as a permutation of the crossings. -/
noncomputable def sewPerm : Perm Q.Crossing :=
  Function.Involutive.toPerm _ h.sew_sew

/-- The values of the permutation. -/
@[simp]
theorem sewPerm_apply (φ : Q.Crossing) : h.sewPerm φ = h.sew φ :=
  rfl

/-- The changed sides are those at the runs. -/
theorem sidePerm_ne_sewPerm_iff (φ : Q.Crossing) :
    Q.sidePerm φ ≠ h.sewPerm φ ↔ φ.far ∈ P φ.tetrahedron := by
  constructor
  · intro e
    by_contra hφ
    exact e (h.sew_of_notMem hφ).symm
  · intro hφ e
    exact φ.sideFlip_face_ne ((congrArg Crossing.face e).trans (h.sew_spec hφ).2.2.1)

/-- The crossings away from the runs are the crossings of the filled state. -/
def fillCrossingEquiv :
    {φ : Q.Crossing // φ.far ∉ P φ.tetrahedron} ≃ (Q.fill P h.glue).Crossing where
  toFun φ :=
    { tetrahedron := φ.1.tetrahedron
      face := φ.1.face
      near := φ.1.near
      far := φ.1.far
      onFace_near := φ.1.onFace_near
      onFace_far := φ.1.onFace_far
      adj := φ.1.adj
      near_mem := (Q.mem_fill_pts h.glue).2 (Or.inl φ.1.near_mem)
      far_notMem := fun e => ((Q.mem_fill_pts h.glue).1 e).elim φ.1.far_notMem φ.2 }
  invFun ψ :=
    ⟨{ tetrahedron := ψ.tetrahedron
       face := ψ.face
       near := ψ.near
       far := ψ.far
       onFace_near := ψ.onFace_near
       onFace_far := ψ.onFace_far
       adj := ψ.adj
       near_mem := ((Q.mem_fill_pts h.glue).1 ψ.near_mem).resolve_right fun e =>
         ψ.far_notMem ((Q.mem_fill_pts h.glue).2 (h.neighbour _ _ _ e ψ.adj).symm)
       far_notMem := fun e => ψ.far_notMem ((Q.mem_fill_pts h.glue).2 (Or.inl e)) },
      fun e => ψ.far_notMem ((Q.mem_fill_pts h.glue).2 (Or.inr e))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The arcs after filling**: two crossings away from the runs that old arcs and runs join are
the two ends of one arc of the filled state. -/
theorem endFlip_fill {φ ψ : {φ : Q.Crossing // φ.far ∉ P φ.tetrahedron}} (hne : ψ ≠ φ)
    (hchain : EqvGen
      (fun α β : Q.Crossing => β = α.endFlip ∨ (α.far ∈ P α.tetrahedron ∧ β = h.sew α))
      φ.1 ψ.1) :
    (h.fillCrossingEquiv φ).endFlip = h.fillCrossingEquiv ψ := by
  have key : ∀ {α β : Q.Crossing}, EqvGen (fun α β : Q.Crossing =>
        β = α.endFlip ∨ (α.far ∈ P α.tetrahedron ∧ β = h.sew α)) α β →
      β.tetrahedron = α.tetrahedron ∧ β.face = α.face ∧
        (Q.fill P h.glue).rel (α.tetrahedron, α.face) α.near β.near ∧
          Q.dual.rel (α.tetrahedron, α.face) α.far β.far := by
    intro α β e
    induction e with
    | rel α β e =>
      rcases e with rfl | ⟨hα, rfl⟩
      · obtain ⟨-, ht, hf, hrel, hdual⟩ := α.isOtherEnd_endFlip
        exact ⟨ht, hf, (Q.le_fill h.glue).2 _ _ _ hrel, hdual⟩
      obtain ⟨-, ht, hf, e⟩ := h.sew_spec hα
      obtain ⟨t, f, p, x, hp, hx, hpx, hpY, hxX⟩ := α
      generalize h.sew _ = β at ht hf e ⊢
      obtain ⟨t', f', q, y, hq, hy, hqy, hqY, hyX⟩ := β
      dsimp only at ht hf e hα ⊢
      subst ht hf
      have run : ∀ {u v : Point N}, EqvGen (AdjWithin (P t')) u v → u ∈ P t' → u.OnFace f' →
          (Q.fill P h.glue).rel (t', f') u v ∧ Q.dual.rel (t', f') u v := by
        intro u v huv
        induction huv with
        | rel u v e =>
          intro hu huf
          have hvf := huf.of_adj e.2.2 (h.inner _ u hu)
          exact ⟨(Q.fill P h.glue).rel_adj _ u v huf hvf e.2.2
            ((Q.mem_fill_pts h.glue).2 (Or.inr hu)) ((Q.mem_fill_pts h.glue).2 (Or.inr e.2.1)),
            Q.dual.rel_adj _ u v huf hvf e.2.2 (h.notMem _ u hu) (h.notMem _ v e.2.1)⟩
        | refl u =>
          exact fun hu huf => ⟨(Q.fill P h.glue).rel_refl _ u huf
            ((Q.mem_fill_pts h.glue).2 (Or.inr hu)), Q.dual.rel_refl _ u huf (h.notMem _ u hu)⟩
        | symm u v huv ih =>
          intro hv hvf
          obtain ⟨e1, e2⟩ := ih ((mem_iff_of_eqvGen_adjWithin huv).2 hv)
            ((h.onFace_of_eqvGen huv).2 hvf)
          exact ⟨(Q.fill P h.glue).rel_symm _ _ _ e1, Q.dual.rel_symm _ _ _ e2⟩
        | trans u v w huv _ ih ih' =>
          intro hu huf
          obtain ⟨e1, e2⟩ := ih hu huf
          obtain ⟨e3, e4⟩ := ih' ((mem_iff_of_eqvGen_adjWithin huv).1 hu)
            ((h.onFace_of_eqvGen huv).1 huf)
          exact ⟨(Q.fill P h.glue).rel_trans _ _ _ _ e1 e3, Q.dual.rel_trans _ _ _ _ e2 e4⟩
      obtain ⟨e1, e2⟩ := run e hα hx
      refine ⟨rfl, rfl, ?_, e2⟩
      have hyP := (mem_iff_of_eqvGen_adjWithin e).1 hα
      exact (Q.fill P h.glue).rel_trans _ _ x _
        ((Q.fill P h.glue).rel_adj _ p x hp hx hpx ((Q.mem_fill_pts h.glue).2 (Or.inl hpY))
          ((Q.mem_fill_pts h.glue).2 (Or.inr hα)))
        ((Q.fill P h.glue).rel_trans _ _ y _ e1
          ((Q.fill P h.glue).rel_adj _ y q hy hq hqy.symm
            ((Q.mem_fill_pts h.glue).2 (Or.inr hyP)) ((Q.mem_fill_pts h.glue).2 (Or.inl hqY))))
    | refl α =>
      exact ⟨rfl, rfl, (Q.le_fill h.glue).2 _ _ _ (Q.rel_refl _ _ α.onFace_near α.near_mem),
        Q.dual.rel_refl _ _ α.onFace_far α.far_notMem⟩
    | symm α β _ ih =>
      obtain ⟨ht, hf, hr, hd⟩ := ih
      rw [ht, hf]
      exact ⟨rfl, rfl, (Q.fill P h.glue).rel_symm _ _ _ hr, Q.dual.rel_symm _ _ _ hd⟩
    | trans α β γ _ _ ih ih' =>
      obtain ⟨ht, hf, hr, hd⟩ := ih
      obtain ⟨ht', hf', hr', hd'⟩ := ih'
      rw [ht, hf] at hr' hd'
      exact ⟨ht'.trans ht, hf'.trans hf, (Q.fill P h.glue).rel_trans _ _ _ _ hr hr',
        Q.dual.rel_trans _ _ _ _ hd hd'⟩
  obtain ⟨ht, hf, hr, hd⟩ := key hchain
  refine Crossing.IsOtherEnd.endFlip_eq ⟨fun e => hne (h.fillCrossingEquiv.injective e), ht, hf,
    hr, ?_⟩
  change (Q.fill P h.glue).dual.rel _ φ.1.far ψ.1.far
  rw [dual_fill]
  exact ⟨hd, φ.2, ht ▸ ψ.2⟩

/-- Changing the face after filling. -/
theorem sideFlip_fill (φ : {φ : Q.Crossing // φ.far ∉ P φ.tetrahedron}) :
    (h.fillCrossingEquiv φ).sideFlip = h.fillCrossingEquiv ⟨φ.1.sideFlip, φ.2⟩ :=
  (Crossing.eq_sideFlip (φ := h.fillCrossingEquiv φ)
    (ψ := h.fillCrossingEquiv ⟨φ.1.sideFlip, φ.2⟩) rfl rfl rfl φ.1.sideFlip_face_ne).symm

/-- Changing the tetrahedron after filling. -/
theorem sheetFlip_fill (φ : {φ : Q.Crossing // φ.far ∉ P φ.tetrahedron}) :
    (h.fillCrossingEquiv φ).sheetFlip = h.fillCrossingEquiv
      ⟨φ.1.sheetFlip, fun e => φ.2 ((sheetFlip_far_mem_iff h.glue φ.1).1 e)⟩ :=
  rfl

end IsRunFamily

end State

end NormalSurfaces
