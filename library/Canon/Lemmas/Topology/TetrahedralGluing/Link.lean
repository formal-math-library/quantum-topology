/-
The link of a vertex met at most once by each tetrahedron.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.LoopEdges
import Canon.Lemmas.Topology.TriangleGluing.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The link of a simple vertex

A gluing of triangles is the link of a vertex through a choice, for each triangle, of a tetrahedron
and of a frame that puts the corner `3` at the vertex and the corners of the triangle on the other
three.  A material vertex that no tetrahedron meets twice has such a link, and the link is a sphere.
-/

open Equiv

namespace TetrahedralGluing

/-- The relabelling of four corners that fixes the last and moves the others by `p`. -/
def extendCorner (p : Perm (Fin 3)) : Perm (Fin 4) :=
  (finSuccEquivLast.trans p.optionCongr).trans finSuccEquivLast.symm

/-- The extension at the first three corners. -/
@[simp]
theorem extendCorner_castSucc (p : Perm (Fin 3)) (b : Fin 3) :
    extendCorner p b.castSucc = (p b).castSucc := by
  simp [extendCorner]

/-- The extension fixes the last corner. -/
@[simp]
theorem extendCorner_three (p : Perm (Fin 3)) : extendCorner p 3 = 3 := by
  revert p
  decide +kernel

/-- Extension respects composition. -/
theorem extendCorner_mul (p q : Perm (Fin 3)) :
    extendCorner (p * q) = extendCorner p * extendCorner q := by
  ext c
  obtain ⟨b, rfl⟩ | rfl := (em (c = 3)).symm.imp_left fun h => Fin.exists_castSucc_eq.2 h
  · simp
  · simp

/-- Extension respects inverses. -/
theorem extendCorner_inv (p : Perm (Fin 3)) : extendCorner p⁻¹ = (extendCorner p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← extendCorner_mul, inv_mul_cancel]
    decide +kernel)

/-- A relabelling that fixes the last corner extends one of the other three. -/
theorem exists_extendCorner_eq (p : Perm (Fin 4)) (h : p 3 = 3) : ∃ q, extendCorner q = p := by
  revert p
  decide +kernel

variable {σ α β : Type}

/-- The tetrahedra and frames present `L` as the link of `w`. -/
structure IsLinkMap (L : ClosedTriangleGluing α) (K : TetrahedralGluing σ) (w : K.EndPair)
    (tet : α → σ) (fr : α → Perm (Fin 4)) : Prop where
  /-- A tetrahedron gives one triangle. -/
  injective : Function.Injective tet
  /-- The framed corner `3` is at the vertex. -/
  apex : ∀ t, K.cornerClass (tet t, fr t 3) = w
  /-- Every corner at the vertex is framed so. -/
  only : ∀ s i, K.cornerClass (s, i) = w → ∃ t, tet t = s ∧ fr t 3 = i
  /-- A side is glued as the face through it and the vertex. -/
  partner : ∀ t (a : Fin 3), K.partner (tet t, fr t a.castSucc) =
    (tet (L.partner (t, a)).1, fr (L.partner (t, a)).1 (L.partner (t, a)).2.castSucc)
  /-- The ends of a side are glued as the corners of that face. -/
  map : ∀ t (a : Fin 3), K.vertexMap (tet t, fr t a.castSucc) * fr t =
    fr (L.partner (t, a)).1 * extendCorner (L.map (t, a))

namespace IsLinkMap

variable {L : ClosedTriangleGluing α} {K : TetrahedralGluing σ} {w : K.EndPair} {tet : α → σ}
  {fr : α → Perm (Fin 4)}

/-- The position from the vertex to a corner of a triangle. -/
def position (tet : α → σ) (fr : α → Perm (Fin 4)) (c : α × Fin 3) : σ × Fin 4 × Fin 4 :=
  (tet c.1, fr c.1 3, fr c.1 c.2.castSucc)

/-- A tetrahedron meets the vertex once. -/
theorem isSimpleVertex (h : IsLinkMap L K w tet fr) : K.IsSimpleVertex w := by
  intro s i j hi hj
  obtain ⟨t, ht, rfl⟩ := h.only s i hi
  obtain ⟨t', ht', rfl⟩ := h.only s j hj
  rw [h.injective (ht.trans ht'.symm)]

/-- The positions of a link start at the vertex. -/
theorem startsAt (h : IsLinkMap L K w tet fr) (c : α × Fin 3) :
    K.StartsAt w (position tet fr c) := by
  refine ⟨h.apex c.1, fun he => ?_⟩
  exact Fin.castSucc_ne_last c.2 ((fr c.1).injective (h.isSimpleVertex _ _ _ he (h.apex c.1)))

/-- The positions at glued corners are one oriented edge. -/
theorem endPair_position_map (h : IsLinkMap L K w tet fr) {t : α} {a b : Fin 3} (hab : a ≠ b) :
    K.endPair (position tet fr ((L.partner (t, a)).1, L.map (t, a) b)) =
      K.endPair (position tet fr (t, b)) := by
  have h1 := congrArg (fun p : Perm (Fin 4) => p 3) (h.map t a)
  have h2 := congrArg (fun p : Perm (Fin 4) => p b.castSucc) (h.map t a)
  simp only [Perm.mul_apply, extendCorner_three, extendCorner_castSucc] at h1 h2
  have := K.endPair_map (t := tet t) (a := fr t a.castSucc) (i := fr t 3) (j := fr t b.castSucc)
    ((fr t).injective.ne (Fin.castSucc_ne_last a))
    ((fr t).injective.ne ((Fin.castSucc_injective 3).ne hab))
  rw [h.partner, h1, h2] at this
  exact this

/-- The oriented edge at a vertex of the link. -/
def edge (h : IsLinkMap L K w tet fr) : L.Vertex → K.EndPair :=
  Quot.lift (fun c => K.endPair (position tet fr c)) fun c d ⟨a, ha, hd⟩ => by
    subst hd
    exact (h.endPair_position_map (t := c.1) ha).symm

/-- Every position at the vertex is that of a corner of the link. -/
theorem exists_position_eq (h : IsLinkMap L K w tet fr) {x : σ × Fin 4 × Fin 4}
    (hx : K.StartsAt w x) : ∃ c, position tet fr c = x := by
  obtain ⟨t, ht, hti⟩ := h.only x.1 x.2.1 hx.1
  obtain ⟨b, hb⟩ := (fr t).surjective x.2.2
  have hb3 : b ≠ 3 := by
    rintro rfl
    exact hx.2 (by rw [← hb, hti]; exact hx.1)
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hb3
  exact ⟨(t, b), by simp [position, ht, hti, hb]⟩

end IsLinkMap

/-- A material vertex that no tetrahedron meets twice has a link, and it is a sphere. -/
theorem exists_isLinkMap [Finite σ] {K : TetrahedralGluing σ} {w : K.EndPair}
    (hw : K.IsMaterial w) (hs : K.IsSimpleVertex w) :
    ∃ (α : Type) (L : ClosedTriangleGluing α) (tet : α → σ) (fr : α → Perm (Fin 4)),
      Finite α ∧ L.IsSphere ∧ IsLinkMap L K w tet fr := by
  classical
  let fr : K.CornerAt w → Perm (Fin 4) := fun c => swap 3 c.1.2
  let tet : K.CornerAt w → σ := fun c => c.1.1
  have hinj : Function.Injective tet := fun ⟨⟨s, i⟩, hi⟩ ⟨⟨s', i'⟩, hi'⟩ h => by
    obtain rfl : s = s' := h
    obtain rfl := hs s i i' hi hi'
    rfl
  have hne : ∀ (c : K.CornerAt w) (a : Fin 3), fr c a.castSucc ≠ c.1.2 := fun c a he =>
    Fin.castSucc_ne_last a ((fr c).injective (he.trans (swap_apply_left 3 c.1.2).symm))
  let next : K.CornerAt w → Fin 3 → K.CornerAt w := fun c a =>
    ⟨((K.partner (c.1.1, fr c a.castSucc)).1, K.vertexMap (c.1.1, fr c a.castSucc) c.1.2),
      (K.endPair_map (hne c a) (hne c a)).trans c.2⟩
  have hfix : ∀ c a,
      ((fr (next c a))⁻¹ * K.vertexMap (c.1.1, fr c a.castSucc) * fr c) 3 = 3 := fun c a => by
    simp only [Perm.mul_apply]
    rw [Perm.inv_eq_iff_eq, show fr c 3 = c.1.2 from swap_apply_left _ _]
    exact (swap_apply_left 3 (next c a).1.2).symm
  choose q hq using fun c a => exists_extendCorner_eq _ (hfix c a)
  have hqmap : ∀ c a, K.vertexMap (c.1.1, fr c a.castSucc) * fr c =
      fr (next c a) * extendCorner (q c a) := fun c a => by
    rw [hq]
    simp [mul_assoc]
  have hface : ∀ c a, K.partner (c.1.1, fr c a.castSucc) =
      (tet (next c a), fr (next c a) (q c a a).castSucc) := fun c a => by
    have := congrArg (fun p : Perm (Fin 4) => p a.castSucc) (hqmap c a)
    simp only [Perm.mul_apply, extendCorner_castSucc, K.vertexMap_self] at this
    exact Prod.ext rfl this
  have hback : ∀ c a, next (next c a) (q c a a) = c := fun c a => by
    apply Subtype.ext
    change ((K.partner (tet (next c a), fr (next c a) (q c a a).castSucc)).1,
      K.vertexMap (tet (next c a), fr (next c a) (q c a a).castSucc) (next c a).1.2) = c.1
    rw [← hface, K.partner_partner, K.vertexMap_partner]
    simp [next]
  have hqback : ∀ c a, q (next c a) (q c a a) = (q c a)⁻¹ := fun c a => by
    have e1 := hq (next c a) (q c a a)
    rw [hback, show ((next c a).1.1, fr (next c a) (q c a a).castSucc) =
      K.partner (c.1.1, fr c a.castSucc) from (hface c a).symm, K.vertexMap_partner] at e1
    have e2 := (extendCorner_inv (q c a)).trans (congrArg (·⁻¹) (hq c a))
    simp only [mul_inv_rev, inv_inv, mul_assoc] at e1 e2
    refine Equiv.ext fun b => Fin.castSucc_injective 3 ?_
    rw [← extendCorner_castSucc, ← extendCorner_castSucc, e1, e2]
  let L : ClosedTriangleGluing (K.CornerAt w) :=
    { partner := fun s => (next s.1 s.2, q s.1 s.2 s.2)
      map := fun s => q s.1 s.2
      partner_partner := fun s => by
        refine Prod.ext (hback s.1 s.2) ?_
        rw [hqback]
        exact (q s.1 s.2).symm_apply_apply s.2
      partner_ne := fun s he => by
        refine K.partner_ne (s.1.1.1, fr s.1 s.2.castSucc) ?_
        rw [hface, show next s.1 s.2 = s.1 from congrArg Prod.fst he,
          show q s.1 s.2 s.2 = s.2 from congrArg Prod.snd he]
      map_self := fun s => rfl
      map_partner := fun s => hqback s.1 s.2 }
  have hL : IsLinkMap L K w tet fr := by
    refine ⟨hinj, fun c => ?_, fun s i hi => ⟨⟨(s, i), hi⟩, rfl, swap_apply_left _ _⟩,
      fun c a => hface c a, fun c a => hqmap c a⟩
    rw [show fr c 3 = c.1.2 from swap_apply_left _ _]
    exact c.2
  refine ⟨_, L, tet, fr, inferInstance, ⟨?_, ?_⟩, hL⟩
  · have key : ∀ {u v}, Relation.EqvGen K.PairGlued u v → ∀ c c' : K.CornerAt w,
        u.1 = c.1.1 → u.2.1 = c.1.2 → v.1 = c'.1.1 → v.2.1 = c'.1.2 →
        K.endPair (u.1, u.2.1, u.2.1) = w → Relation.ReflTransGen L.Adjacent c c' := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨a, hi, -, rfl⟩ := h
        intro c c' h1 h2 h3 h4 _
        obtain ⟨b, hb⟩ := (fr c).surjective a
        have hb3 : b ≠ 3 := by
          rintro rfl
          exact hi (by rw [h2, ← hb]; exact swap_apply_left _ _)
        obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hb3
        refine .single ⟨b, Subtype.ext ?_⟩
        change ((K.partner (c.1.1, fr c b.castSucc)).1,
          K.vertexMap (c.1.1, fr c b.castSucc) c.1.2) = c'.1
        rw [hb, ← h1, ← h2]
        exact Prod.ext h3 h4
      | refl u =>
        intro c c' h1 h2 h3 h4 _
        rw [show c = c' from Subtype.ext (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))]
      | symm u v h ih =>
        intro c c' h1 h2 h3 h4 _
        have : Std.Symm L.Adjacent := ⟨fun _ _ h => h.symm⟩
        exact Std.Symm.symm (r := Relation.ReflTransGen L.Adjacent) _ _
          (ih c' c h3 h4 h1 h2 (by rw [h3, h4]; exact c'.2))
      | trans u v z h _ ih ih' =>
        intro c c' h1 h2 h3 h4 hu
        have hv : K.endPair (v.1, v.2.1, v.2.1) = w := by
          rw [← hu]
          exact congrArg K.tail (Quot.eqvGen_sound h).symm
        exact (ih c ⟨(v.1, v.2.1), hv⟩ h1 h2 rfl rfl hu).trans
          (ih' ⟨(v.1, v.2.1), hv⟩ c' rfl rfl h3 h4 hv)
    intro c c'
    exact key (u := (c.1.1, c.1.2, c.1.2)) (v := (c'.1.1, c'.1.2, c'.1.2))
      (Quot.eqvGen_exact (c.2.trans c'.2.symm)) c c' rfl rfl rfl rfl c.2
  · let g : σ × Fin 4 × Fin 4 → Option L.Vertex := fun x =>
      if h : K.cornerClass (x.1, x.2.1) = w ∧ x.2.1 ≠ x.2.2 then
        some (L.vertexAt (⟨(x.1, x.2.1), h.1⟩,
          ((swap 3 x.2.1 x.2.2).castLT (Nat.lt_of_le_of_ne
            (Nat.le_of_lt_succ (swap 3 x.2.1 x.2.2).isLt) fun e => h.2 (by
              have h3 : swap 3 x.2.1 x.2.2 = 3 := Fin.ext e
              rw [swap_apply_eq_iff, swap_apply_left] at h3
              exact h3.symm)))))
      else none
    have hg : ∀ c, g (IsLinkMap.position tet fr c) = some (L.vertexAt c) := fun c => by
      have hb : K.cornerClass (tet c.1, fr c.1 3) = w ∧ fr c.1 3 ≠ fr c.1 c.2.castSucc :=
        ⟨hL.apex c.1, (fr c.1).injective.ne (Fin.castSucc_ne_last c.2).symm⟩
      have e3 : fr c.1 3 = c.1.1.2 := swap_apply_left _ _
      simp only [g, IsLinkMap.position, dif_pos hb, Option.some.injEq]
      congr 1
      refine Prod.ext (Subtype.ext (Prod.ext rfl e3)) (Fin.castSucc_injective 3 ?_)
      rw [Fin.castSucc_castLT]
      simp [fr]
    have hgx : ∀ x, K.StartsAt w x → ∃ c, IsLinkMap.position tet fr c = x :=
      fun x hx => hL.exists_position_eq hx
    have respects : ∀ x y, K.PairGlued x y → g x = g y := by
      intro x y hxy
      have hiff : (K.cornerClass (x.1, x.2.1) = w ∧ x.2.1 ≠ x.2.2) ↔
          (K.cornerClass (y.1, y.2.1) = w ∧ y.2.1 ≠ y.2.2) := by
        have e := Quot.sound hxy
        refine and_congr ?_ (K.isVertexPair_iff_of_eq (x := x) (y := y) e).not
        rw [show K.cornerClass (x.1, x.2.1) = K.cornerClass (y.1, y.2.1) from
          congrArg K.tail e]
      by_cases hc : K.cornerClass (x.1, x.2.1) = w ∧ x.2.1 ≠ x.2.2
      · obtain ⟨c, rfl⟩ := hgx x ⟨hc.1, fun he => hc.2 (hs _ _ _ hc.1 he)⟩
        obtain ⟨d, rfl⟩ := hgx y ⟨(hiff.1 hc).1, fun he => (hiff.1 hc).2
          (hs _ _ _ (hiff.1 hc).1 he)⟩
        obtain ⟨a, hi, hj, hd⟩ := hxy
        obtain ⟨b, hb⟩ := (fr c.1).surjective a
        have hb3 : b ≠ 3 := fun e => hi (by rw [← hb, e]; rfl)
        obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hb3
        have hbc : b ≠ c.2 := fun e => hj (by rw [← hb, e]; rfl)
        rw [hg, hg]
        refine congrArg some ((Quot.sound ⟨b, hbc, ?_⟩ : L.vertexAt c = L.vertexAt d))
        have h1 := congrArg (fun p : Perm (Fin 4) => p c.2.castSucc) (hL.map c.1 b)
        simp only [Perm.mul_apply, extendCorner_castSucc] at h1
        simp only [IsLinkMap.position, ← hb, Prod.mk.injEq] at hd
        rw [hL.partner, h1] at hd
        have ht : (L.partner (c.1, b)).1 = d.1 := hinj hd.1
        refine Prod.ext ht (Fin.castSucc_injective 3 ((fr d.1).injective ?_))
        rw [← hd.2.2, ht]
      · simp only [g, dif_neg hc, dif_neg (hiff.not.1 hc)]
    let Φ : L.Vertex → K.EdgeFrom w := fun v => ⟨hL.edge v, by
      obtain ⟨c, rfl⟩ := L.exists_vertexAt v
      obtain ⟨h1, h2⟩ := hL.startsAt c
      refine ⟨h1, fun he => ?_⟩
      have := (K.isVertexPair_iff_of_eq (x := IsLinkMap.position tet fr c)
        (y := (tet c.1, fr c.1 3, fr c.1 3)) (he.trans (hL.apex c.1).symm)).2 rfl
      exact (hL.startsAt c).not_isVertexPair this⟩
    have hΦ : Function.Bijective Φ := by
      refine ⟨fun u v huv => ?_, fun ⟨e, he, hne'⟩ => ?_⟩
      · obtain ⟨c, rfl⟩ := L.exists_vertexAt u
        obtain ⟨d, rfl⟩ := L.exists_vertexAt v
        have h' : Quot.lift g respects (K.endPair (IsLinkMap.position tet fr c)) =
            Quot.lift g respects (K.endPair (IsLinkMap.position tet fr d)) :=
          congrArg (Quot.lift g respects) (congrArg Subtype.val huv)
        change g _ = g _ at h'
        rw [hg, hg] at h'
        exact Option.some.inj h'
      · obtain ⟨x, rfl⟩ := K.exists_endPair e
        have hx : K.StartsAt w x := ⟨he, fun h' => by
          have hij := hs x.1 x.2.1 x.2.2 he h'
          obtain ⟨t, i, j⟩ := x
          obtain rfl : i = j := hij
          exact hne' he⟩
        obtain ⟨c, rfl⟩ := hL.exists_position_eq hx
        exact ⟨L.vertexAt c, rfl⟩
    rw [Nat.card_eq_of_bijective Φ hΦ]
    exact hw.spherical

end TetrahedralGluing
