/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Lemmas.NormalSurfaces.Pattern.Birth
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# The state of the corners at given vertices

Colour the corners at the vertices of a set, each alone in its regions.  The surface of the state
is made of the links of these vertices.  So it is spherical when it is the link of one vertex, or of
two, and the links are spheres.

## Main definitions

* `NormalSurfaces.weightPoints`: the points with a given weight at a corner at one of the vertices.
* `NormalSurfaces.cornerState`: the state.

## Main results

* `NormalSurfaces.isSpherical_cornerState_pair`: the state of two vertices is spherical.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- The points with weight `k` at a corner at one of the vertices. -/
def weightPoints (g : TetrahedralGluing τ) (V : Set g.space) (k : ℕ) (t : τ) : Set (Point N) :=
  {p | ∃ c, p.1 c = k ∧ g.vertex t c ∈ V}

/-- The weight at a corner off a face is kept with its vertex across the face. -/
theorem isGlueInvariant_weightPoints (V : Set g.space) {k : ℕ} (hk : 0 < k) :
    IsGlueInvariant g (weightPoints (N := N) g V k) := fun f p hp => by
  constructor
  · rintro ⟨c, hc, hv⟩
    refine ⟨g.vertexMap f c, by rwa [Point.map_apply], ?_⟩
    rwa [vertex_vertexMap g fun e => (hc.symm ▸ hk.ne') (e ▸ hp)]
  · rintro ⟨d, hd, hv⟩
    obtain ⟨c, rfl⟩ := (g.vertexMap f).surjective d
    rw [Point.map_apply] at hd
    rw [vertex_vertexMap g fun e => (hd.symm ▸ hk.ne') (e ▸ hp)] at hv
    exact ⟨c, hd, hv⟩

/-- Corners at one vertex are copies of one another. -/
theorem corner_mem_pointClass {s t : τ} {c a : Fin 4} (h : g.vertex s c = g.vertex t a) :
    Point.corner N c ∈ pointClass g (t, Point.corner N a) s := by
  have hmap : ∀ (σ : Equiv.Perm (Fin 4)) d, (Point.corner N d).map σ = Point.corner N (σ d) :=
    fun σ d => Point.eq_corner (by simp [Point.corner])
  have key : ∀ x y : τ × Fin 4 × Fin 4, Relation.EqvGen g.PairGlued x y →
      Relation.EqvGen (PointGlued g) (x.1, Point.corner N x.2.1) (y.1, Point.corner N y.2.1) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨i, hi, -, rfl⟩ := h
      refine Relation.EqvGen.rel _ _ ⟨i, by simp [Point.OnFace, Point.corner, hi], ?_⟩
      rw [hmap]
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact key (t, a, a) (s, c, c) (Quot.eqvGen_exact 
    ((g.vertex_eq_vertex_iff (t, a) (s, c)).1 h.symm))

/-- With an inner point on every edge, corners are no neighbours. -/
theorem Point.Adj.notMem_weightPoints (hN : 0 < N) {V V' : Set g.space} {t : τ} {p q : Point N}
    (h : p.Adj q) (hp : p ∈ weightPoints g V (N + 1) t) :
    q ∉ weightPoints g V' (N + 1) t := by
  rintro ⟨d, hd, -⟩
  obtain ⟨c, hc, -⟩ := hp
  obtain ⟨a, b, hab, h0, ha, hb⟩ := h
  have hpab := Point.weight_add hab fun e h h' => (h0 e h h').1
  have hc' : c = a ∨ c = b := by
    by_contra hne
    rw [not_or] at hne
    have := (h0 c hne.1 hne.2).1
    omega
  have hd' : d = a ∨ d = b := by
    by_contra hne
    rw [not_or] at hne
    have := (h0 d hne.1 hne.2).2
    omega
  have := Point.weight_add hab fun e h h' => (h0 e h h').2
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega

/-- The state that colours the corners at the vertices of a set, each alone in its regions. -/
def cornerState (g : TetrahedralGluing τ) (hN : 0 < N) (V : Set g.space) : State g N where
  pts := weightPoints g V (N + 1)
  rel f p q := p = q ∧ p.OnFace f.2 ∧ p ∈ weightPoints g V (N + 1) f.1
  mem_map := isGlueInvariant_weightPoints V N.succ_pos
  rel_map f p q := by
    rintro ⟨rfl, hp, hV⟩
    exact ⟨rfl, g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp,
      (isGlueInvariant_weightPoints V N.succ_pos f p hp).1 hV⟩
  rel_mem f p q h := h.2
  rel_refl f p hp hV := ⟨rfl, hp, hV⟩
  rel_symm f p q := by
    rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  rel_trans f p q r := by
    rintro ⟨rfl, h⟩ ⟨rfl, -⟩
    exact ⟨rfl, h⟩
  rel_adj f p q hp hq ha hpV hqV := absurd hqV (ha.notMem_weightPoints hN hpV)
  noncrossing f p q r s := by
    rintro ⟨rfl, -⟩ - h
    exact absurd (sameSide_self _ _ _) h

variable (hN : 0 < N) {V : Set g.space}

/-- Coloured points joined in a tetrahedron are equal. -/
theorem eq_of_conn_cornerState {t : τ} {p q : Point N}
    (h : (cornerState g hN V).Conn t p q) : p = q := by
  have key : ∀ {x y : Point N},
      Relation.EqvGen (fun x y => ∃ a, (cornerState g hN V).rel (t, a) x y) x y → x = y := by
    intro x y e
    induction e with
    | rel x y e => exact e.elim fun _ e => e.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key h.2.2

/-- The state is closed. -/
theorem isClosed_cornerState : (cornerState g hN V).IsClosed := fun t p q r h hb => by
  obtain rfl := eq_of_conn_cornerState hN h
  obtain ⟨a, b, hab, h0, hle, hle'⟩ := hb
  rw [Point.eq_of_edge hab (fun c h h' => (h0 c h h').2.1) (fun c h h' => (h0 c h h').1)
    (le_antisymm hle' hle)]
  exact h.1

/-- The state is open. -/
theorem isOpen_cornerState : (cornerState g hN V).IsOpen := fun t p q r h hb => by
  rintro ⟨c, hc, hv⟩
  obtain ⟨a, b, hab, h0, hle, hle'⟩ := hb
  have hq := Point.weight_add hab fun d h h' => (h0 d h h').2.1
  have hp := Point.weight_add hab fun d h h' => (h0 d h h').1
  have hr := Point.weight_add hab fun d h h' => (h0 d h h').2.2
  rcases eq_or_ne c b with rfl | hcb
  · exact h.2.1 ⟨c, by omega, hv⟩
  rcases eq_or_ne c a with rfl | hca
  · exact h.1 ⟨c, by omega, hv⟩
  · have := (h0 c hca hcb).2.1
    omega

/-- A region of the other side holds all uncoloured points of the face. -/
theorem dual_rel_cornerState {f : τ × Fin 4} {r s : Point N} (hr : r.OnFace f.2)
    (hs : s.OnFace f.2) (hr' : r ∉ weightPoints g V (N + 1) f.1)
    (hs' : s ∉ weightPoints g V (N + 1) f.1) : (cornerState g hN V).dual.rel f r s :=
  ⟨hr, hs, hr', hs', fun _ _ e => e.1 ▸ sameSide_self _ _ _⟩

open scoped Classical in
/-- An edge has a switch next to each coloured end. -/
theorem switchCount_cornerState {t : τ} {p q : Fin 4} (hpq : p ≠ q) :
    (cornerState g hN V).switchCount t p q =
      (if g.vertex t p ∈ V then 1 else 0) + (if g.vertex t q ∈ V then 1 else 0) := by
  have hmem : ∀ {x : Point N}, x.OnEdge p q → (x ∈ (cornerState g hN V).pts t ↔
      (x.1 q = 0 ∧ g.vertex t p ∈ V) ∨ (x.1 q = N + 1 ∧ g.vertex t q ∈ V)) := fun {x} hx => by
    have hsum := hx.add_eq hpq
    constructor
    · rintro ⟨c, hc, hv⟩
      rcases eq_or_ne c q with rfl | hcq
      · exact Or.inr ⟨hc, hv⟩
      rcases eq_or_ne c p with rfl | hcp
      · exact Or.inl ⟨by omega, hv⟩
      · have := hx c hcp hcq
        omega
    · rintro (⟨h, hv⟩ | ⟨h, hv⟩)
      · exact ⟨p, by omega, hv⟩
      · exact ⟨q, h, hv⟩
  have hswitch : ∀ j ≤ N, (cornerState g hN V).IsSwitch t p q j ↔
      (j = 0 ∧ g.vertex t p ∈ V) ∨ (j = N ∧ g.vertex t q ∈ V) := fun j hj => by
    constructor
    · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
      rw [hmem hx, hmem hy, hxj, hyj] at hne
      by_contra hcon
      rw [not_or] at hcon
      apply hne
      constructor <;> rintro (⟨h, hv⟩ | ⟨h, hv⟩)
      · exact absurd ⟨h, hv⟩ hcon.1
      · omega
      · omega
      · exact absurd ⟨by omega, hv⟩ hcon.2
    · intro h
      obtain ⟨x, hx, hxj⟩ := Point.exists_onEdge (N := N) hpq (show j ≤ N + 1 by omega)
      obtain ⟨y, hy, hyj⟩ := Point.exists_onEdge (N := N) hpq (show j + 1 ≤ N + 1 by omega)
      refine ⟨x, y, hx, hy, hxj, hyj, fun e => ?_⟩
      rw [hmem hx, hmem hy, hxj, hyj] at e
      rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · rcases e.1 (Or.inl ⟨rfl, hv⟩) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      · rcases e.2 (Or.inr ⟨rfl, hv⟩) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [State.switchCount, State.switchesBefore, Nat.count_eq_card_filter_range]
  rw [show (Finset.range (N + 1)).filter ((cornerState g hN V).IsSwitch t p q) =
    (if g.vertex t p ∈ V then {0} else ∅) ∪ (if g.vertex t q ∈ V then {N} else ∅) from ?_,
    Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp [hN.ne]
  · ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hj, h⟩
      rcases (hswitch j (by omega)).1 h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> simp [hv]
    · intro h
      split_ifs at h with h1 h2 h2 <;>
        simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at h
      · rcases h with rfl | rfl
        · exact ⟨by omega, (hswitch _ (by omega)).2 (Or.inl ⟨rfl, h1⟩)⟩
        · exact ⟨by omega, (hswitch _ le_rfl).2 (Or.inr ⟨rfl, h2⟩)⟩
      · exact ⟨by omega, (hswitch _ (by omega)).2 (Or.inl ⟨h, h1⟩)⟩
      · exact ⟨by omega, (hswitch _ (by omega)).2 (Or.inr ⟨h, h2⟩)⟩

/-- The state of one vertex has the arcs of its link. -/
theorem hasArcs_cornerState_singleton (v : g.space) :
    (cornerState g hN {v}).HasArcs (g.linkCoordinates v) := fun ⟨t, a⟩ b => by
  classical
  rw [arcSum_linkCoordinates_eq g v, State.arcCount]
  rcases eq_or_ne a b with rfl | hab
  · simp
  obtain ⟨h₃, h₄, h₅⟩ := (by decide : ∀ a b : Fin 4, a ≠ b → b ≠ thirdCorner a b ∧
    b ≠ State.lastCorner a b ∧ thirdCorner a b ≠ State.lastCorner a b) a b hab
  rw [if_neg hab, switchCount_cornerState hN h₃, switchCount_cornerState hN h₄,
    switchCount_cornerState hN h₅]
  simp only [Set.mem_singleton_iff, hab, ne_eq, not_false_iff, true_and]
  split_ifs <;> omega

variable [Fintype τ]

/-- **The state of one vertex with a spherical link is spherical.** -/
theorem isSpherical_cornerState_singleton (hrev : g.HasNoReversedEdge) {t : τ} {a : Fin 4}
    (hχ : g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t a)) 2) :
    (cornerState g hN {g.vertex t a}).IsSpherical := by
  classical
  set x := g.linkCoordinates (g.vertex t a) with hx
  set Q := cornerState g hN {g.vertex t a}
  have hn : Q.HasNoReturn :=
    State.hasNoReturn_of_isClosed_of_isOpen (isClosed_cornerState hN) (isOpen_cornerState hN)
  have hA := hasArcs_cornerState_singleton (g := g) hN (g.vertex t a)
  have h4 : ∀ s k, 4 ≤ k.val → x (s, k) = 0 := fun s k hk => by
    simp [hx, linkCoordinates, hk.not_gt]
  have hc : IsCompatible x := fun s k l hk _ _ => Or.inl (h4 s k hk)
  have hoct : ∀ s k, 7 ≤ k.val → x (s, k) ≤ 1 := fun s k hk =>
    (h4 s k (le_trans (by norm_num) hk)).trans_le zero_le_one
  have hcon := isConnectedCoordinates_linkCoordinates g t a
  have hflags := hcon.isConnected hc hoct (State.HasArcs.matching hA)
  have hcomp : Q.numComponents ≤ 1 := by
    rw [State.HasArcs.numComponents_eq hA hn]
    have : Subsingleton (Quotient (FlagSurface.flagSetoid (TetrahedralGluing.endPerm x)
        (TetrahedralGluing.sidePerm x) (g.sheetPerm (State.HasArcs.matching hA)))) :=
      ⟨fun u w => Quotient.inductionOn₂ u w fun φ ψ => Quotient.sound (hflags φ ψ)⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  have hchi : Q.chi = 2 :=
    (State.HasArcs.hasEulerCharacteristic hA hn hc hoct hrev).unique g hχ
  have hle := Q.chi_le
  unfold State.IsSpherical
  omega

omit [Fintype τ] in
/-- The part at one vertex of the state of a set of vertices has the defect of that vertex. -/
theorem defect_cornerState_part {u : g.space} {W : Set (cornerState g hN V).Crossing}
    (hu : u ∈ V) (hW : ∀ φ, φ ∈ W ↔ φ.near ∈ weightPoints g {u} (N + 1) φ.tetrahedron)
    (h₀ : ∀ φ, (cornerState g hN V).endPerm φ ∈ W ↔ φ ∈ W)
    (h₁ : ∀ φ, (cornerState g hN V).sidePerm φ ∈ W ↔ φ ∈ W)
    (h₂ : ∀ φ, (cornerState g hN V).sheetPerm φ ∈ W ↔ φ ∈ W)
    (hs : (cornerState g hN {u}).IsSpherical) :
    FlagMove.defect ((cornerState g hN V).endPerm.subtypePerm h₀)
      ((cornerState g hN V).sidePerm.subtypePerm h₁)
      ((cornerState g hN V).sheetPerm.subtypePerm h₂) = 0 := by
  have hsub : ∀ {t : τ} {x : Point N}, x ∈ weightPoints g {u} (N + 1) t →
      x ∈ weightPoints g V (N + 1) t := fun ⟨c, hc, hv⟩ => ⟨c, hc, hv ▸ hu⟩
  let e : {φ // φ ∈ W} ≃ (cornerState g hN {u}).Crossing :=
    { toFun := fun φ => ⟨φ.1.tetrahedron, φ.1.face, φ.1.near, φ.1.far, φ.1.onFace_near,
        φ.1.onFace_far, φ.1.adj, (hW φ.1).1 φ.2, fun h => φ.1.far_notMem (hsub h)⟩
      invFun := fun φ => ⟨⟨φ.tetrahedron, φ.face, φ.near, φ.far, φ.onFace_near, φ.onFace_far,
        φ.adj, hsub φ.near_mem, φ.adj.notMem_weightPoints hN φ.near_mem⟩, (hW _).2 φ.near_mem⟩
      left_inv := fun φ => Subtype.ext rfl
      right_inv := fun φ => rfl }
  have hflip : ∀ φ, e ((cornerState g hN V).endPerm.subtypePerm h₀ φ) =
      (cornerState g hN {u}).endPerm (e φ) := fun φ => by
    obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.1.isOtherEnd_endFlip
    refine (State.Crossing.IsOtherEnd.endFlip_eq (φ := e φ) ⟨fun h => hne ?_, ht, ha,
      ⟨hrel.1, hrel.2.1, (hW φ.1).1 φ.2⟩, dual_rel_cornerState hN hdual.1 hdual.2.1
        (fun h => hdual.2.2.1 (hsub h)) (fun h => hdual.2.2.2.1 (hsub h))⟩).symm
    exact congrArg Subtype.val (e.injective h : (cornerState g hN V).endPerm.subtypePerm h₀ φ = φ)
  have hside : ∀ φ, e ((cornerState g hN V).sidePerm.subtypePerm h₁ φ) =
      (cornerState g hN {u}).sidePerm (e φ) := fun φ =>
    State.Crossing.eq_sideFlip (φ := e φ) rfl rfl rfl φ.1.sideFlip_face_ne
  rw [FlagMove.defect_congr e (s₂ := (cornerState g hN {u}).sheetPerm) hflip hside fun φ => rfl]
  exact (cornerState g hN {u}).isSpherical_iff_defect.1 hs

/-- **The state of two vertices with spherical links is spherical.** -/
theorem isSpherical_cornerState_pair (hrev : g.HasNoReversedEdge) {t : τ} {a b : Fin 4}
    (hne : g.vertex t a ≠ g.vertex t b)
    (hχ : ∀ c, g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t c)) 2) :
    (cornerState g hN {g.vertex t a, g.vertex t b}).IsSpherical := by
  classical
  set v := g.vertex t a
  set w := g.vertex t b
  set Q := cornerState g hN {v, w}
  set K : Set Q.Crossing := {φ | φ.near ∈ weightPoints g {v} (N + 1) φ.tetrahedron}
  have h₀ : ∀ φ, Q.endPerm φ ∈ K ↔ φ ∈ K := fun φ => by
    obtain ⟨-, ht, -, hrel, -⟩ := φ.isOtherEnd_endFlip
    change φ.endFlip.near ∈ weightPoints g {v} (N + 1) φ.endFlip.tetrahedron ↔ _
    rw [ht, ← hrel.1]
    rfl
  have h₁ : ∀ φ, Q.sidePerm φ ∈ K ↔ φ ∈ K := fun φ => Iff.rfl
  have h₂ : ∀ φ, Q.sheetPerm φ ∈ K ↔ φ ∈ K := fun φ =>
    (isGlueInvariant_weightPoints {v} N.succ_pos (φ.tetrahedron, φ.face) _ φ.onFace_near).symm
  rw [Q.isSpherical_iff_defect, FlagMove.IsSpherical, FlagMove.defect_eq_add h₀ h₁ h₂,
    defect_cornerState_part hN (u := v) (by simp) (fun φ => Iff.rfl) h₀ h₁ h₂
      (isSpherical_cornerState_singleton hN hrev (hχ a)),
    defect_cornerState_part hN (u := w) (by simp) (fun φ => ?_) _ _ _
      (isSpherical_cornerState_singleton hN hrev (hχ b))]
  · rfl
  obtain ⟨c, hc, hv⟩ := φ.near_mem
  constructor
  · intro hK
    refine ⟨c, hc, ?_⟩
    rcases hv with hv | hv
    · exact absurd ⟨c, hc, hv⟩ hK
    · exact hv
  · rintro ⟨d, hd, hd'⟩ ⟨e, he, he'⟩
    have hde : d = e := by
      have h₁ := Point.eq_corner hd
      rw [h₁] at he
      by_contra hde
      simp [Point.corner, Ne.symm hde] at he
    subst hde
    exact hne (he'.symm.trans hd')

end NormalSurfaces
