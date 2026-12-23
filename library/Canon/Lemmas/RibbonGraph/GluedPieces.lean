import Canon.RibbonGraph.Graph
import Canon.Skein.Category.Basic.Core

/-!
# A ribbon graph as the space glued from its bands and coupons

A record of attachments `Γ : RibbonGraphB` determines, and is determined by, a `RibbonGraph`,
which comes with the space obtained from one band `[0, 1] × [0, 1]` for each ribbon and one
square for each coupon by gluing the attached bases. The second coordinate of a band is the
transverse direction that frames its core.

## Main definitions

* `RibbonGraphB.equivRibbonGraph`: the two records of a ribbon graph correspond.

## Main results

* `RibbonGraphB.pieces_isFree_iff`, `RibbonGraphB.pieces_sign`: free bases and directions at
  coupons correspond.
* `RibbonGraphB.pieces_eq_of_pt_eq_base`: a free base is glued to nothing.
* `RibbonGraphB.pieces_eq_of_pt_eq_band`: the inside of a band is glued to nothing, so a band
  keeps its transverse direction.
* `RibbonGraphB.pieces_base_of_annular`, `RibbonGraphB.pieces_base_leg`: the two bases of an
  annulus are glued to each other, and an attached base to its place on the base of its coupon.
* `RibbonGraphB.slotPos_lt_slotPos`: the places along a base of a coupon follow the order of
  attachment.
* `RibbonGraphB.baseColour_eq_tensorList_pieces`: the objects carried by the bases of coupons
  agree.
-/

open CategoryTheory MonoidalCategory
open scoped unitInterval

universe v u

namespace RibbonGraphB

/-- The ribbon graph with a space of glued pieces that has the attachments of `Γ`: the `k`th
place on a base of a coupon holds the `k`th base of a ribbon listed there. -/
abbrev pieces (Γ : RibbonGraphB) : RibbonGraph where
  ribbons := Γ.ribbons
  coupons := Γ.coupons
  up := Γ.dir
  closed := Γ.annular
  arity c top := (Γ.legs c top).length
  slot := ⟨fun x => (Γ.legs x.1 x.2.1).get x.2.2, by
    rintro ⟨c, top, k⟩ ⟨c', top', k'⟩ h
    by_cases he : (c, top) = (c', top')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact congrArg (fun i => (⟨c, top, i⟩ : Σ c top, Fin (Γ.legs c top).length))
        (List.nodup_iff_injective_get.1 (Γ.legs_nodup c top) h)
    · refine (Γ.legs_disjoint c top c' top' he (List.get_mem _ k) ?_).elim
      rw [show (Γ.legs c top).get k = (Γ.legs c' top').get k' from h]
      exact List.get_mem _ k'⟩
  not_closed := by
    rintro ⟨c, top, k⟩
    by_contra h
    exact Γ.annular_not_leg _ _ c top (by simpa using h) (List.get_mem (Γ.legs c top) k)

/-- The attachments of a ribbon graph with a space of glued pieces, listed in order. -/
abbrev ofPieces (G : RibbonGraph) : RibbonGraphB where
  ribbons := G.ribbons
  coupons := G.coupons
  dir := G.up
  annular := G.closed
  legs c top := List.ofFn fun k => G.slot ⟨c, top, k⟩
  legs_nodup c top := by
    refine List.nodup_ofFn.2 fun k k' h => ?_
    have h1 := G.slot.injective h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1
  legs_disjoint c top c' top' h := by
    intro b hb hb'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb
    obtain ⟨k', hk'⟩ := List.mem_ofFn.1 hb'
    exact h (congrArg (fun x => (x.1, x.2.1)) (G.slot.injective hk')).symm
  annular_not_leg r e c top h hm := by
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 hm
    have h1 := G.not_closed ⟨c, top, k⟩
    rw [hk] at h1
    exact Bool.noConfusion (h.symm.trans h1)

/-- Listing the attachments in the glued pieces of a ribbon graph gives the graph back. -/
theorem ofPieces_pieces (Γ : RibbonGraphB) : ofPieces Γ.pieces = Γ := by
  obtain ⟨n, m, d, a, l, h1, h2, h3⟩ := Γ
  simp [ofPieces, pieces]

/-- Gluing pieces by the listed attachments of a glued ribbon graph gives that graph back. -/
theorem pieces_ofPieces (G : RibbonGraph) : (ofPieces G).pieces = G := by
  obtain ⟨n, m, up, cl, ar, sl, nc⟩ := G
  have key : ∀ (ar' : Fin m → Bool → ℕ) (sl' : (Σ c b, Fin (ar' c b)) ↪ Fin n × Bool)
      (nc' : ∀ s, cl (sl' s).1 = false) (h : ar' = ar),
      (∀ c b k, sl' ⟨c, b, k⟩ = sl ⟨c, b, Fin.cast (congrFun (congrFun h c) b) k⟩) →
      RibbonGraph.mk n m up cl ar' sl' nc' = RibbonGraph.mk n m up cl ar sl nc := by
    rintro ar' sl' nc' rfl hs
    have : sl' = sl := by
      ext1 ⟨c, b, k⟩
      exact hs c b k
    subst this
    rfl
  refine key _ _ _ (funext₂ fun c b => List.length_ofFn) fun c b k => ?_
  simp only [Function.Embedding.coeFn_mk, List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- The records of attachments and the ribbon graphs with glued pieces correspond. -/
def equivRibbonGraph : RibbonGraphB ≃ RibbonGraph where
  toFun := pieces
  invFun := ofPieces
  left_inv := ofPieces_pieces
  right_inv := pieces_ofPieces

variable (Γ : RibbonGraphB)

/-- The same bases of ribbons are free in the two records. -/
theorem pieces_isFree_iff (b : Fin Γ.ribbons × Bool) : Γ.pieces.IsFree b ↔ Γ.IsFree b := by
  refine and_congr_right fun _ => ⟨fun h c top hb => h ?_, fun h hb => ?_⟩
  · obtain ⟨k, hk⟩ := List.get_of_mem hb
    exact ⟨⟨c, top, k⟩, hk⟩
  · obtain ⟨⟨c, top, k⟩, rfl⟩ := hb
    exact h c top (List.get_mem _ k)

/-- The two records agree on whether a ribbon points upwards at a base of a coupon. -/
theorem pieces_sign (top : Bool) (b : Fin Γ.ribbons × Bool) :
    ((Γ.pieces.up b.1 == b.2) ^^ top) = Γ.upward b !top := by
  obtain ⟨r, e⟩ := b
  cases top <;> cases e <;> cases h : Γ.dir r <;> simp [upward, h]

/-- A point glued to a point of a free base is that point. -/
theorem pieces_eq_of_pt_eq_base {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) (s : I)
    {x : (Fin Γ.ribbons × I × I) ⊕ (Fin Γ.coupons × I × I)}
    (h : Γ.pieces.pt x = Γ.pieces.base b s) :
    x = .inl (b.1, if b.2 then 1 else 0, s) := by
  have hfix : ∀ y z, Γ.pieces.Glue y z →
      (y = .inl (b.1, if b.2 then 1 else 0, s) ↔ z = .inl (b.1, if b.2 then 1 else 0, s)) := by
    intro y z hyz
    cases hyz with
    | annulus r t hr =>
      constructor <;> intro he <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at he <;>
        exact absurd ((he.1 ▸ hr : Γ.annular b.1 = true).symm.trans hb.1) Bool.noConfusion
    | coupon c top k t =>
      refine iff_of_false (fun he => ?_) (fun he => by simp at he)
      simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨hr, hl, -⟩ := he
      have hmem : (Γ.legs c top).get k ∈ Γ.legs c top := List.get_mem _ k
      have he : ((Γ.legs c top).get k) = b := by
        refine Prod.ext hr ?_
        cases hk : ((Γ.legs c top).get k).2 <;> cases hb2 : b.2 <;> simp_all
      exact hb.2 c top (he ▸ hmem)
  have hgen : ∀ y z, Relation.EqvGen Γ.pieces.Glue y z →
      (y = .inl (b.1, if b.2 then 1 else 0, s) ↔ z = .inl (b.1, if b.2 then 1 else 0, s)) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz => exact hfix y z hyz
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hgen _ _ (Quot.eqvGen_exact h)).2 rfl

/-- A point of a band between its two bases is glued to no other point. -/
theorem pieces_eq_of_pt_eq_band (r : Fin Γ.ribbons) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (s : I)
    {x : (Fin Γ.ribbons × I × I) ⊕ (Fin Γ.coupons × I × I)}
    (h : Γ.pieces.pt x = Γ.pieces.pt (.inl (r, t, s))) : x = .inl (r, t, s) := by
  have hfix : ∀ y z, Γ.pieces.Glue y z → (y = .inl (r, t, s) ↔ z = .inl (r, t, s)) := by
    intro y z hyz
    cases hyz with
    | annulus r' s' _ =>
      refine iff_of_false (fun he => ?_) (fun he => ?_) <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      exacts [h0 he.2.1.symm, h1 he.2.1.symm]
    | coupon c top k s' =>
      refine iff_of_false (fun he => ?_) (fun he => by simp at he)
      simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      split_ifs at he with he'
      exacts [h1 he.2.1.symm, h0 he.2.1.symm]
  have hgen : ∀ y z, Relation.EqvGen Γ.pieces.Glue y z →
      (y = .inl (r, t, s) ↔ z = .inl (r, t, s)) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz => exact hfix y z hyz
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hgen _ _ (Quot.eqvGen_exact h)).2 rfl

/-- The two bases of an annulus are glued to each other, point by point and without a twist. -/
theorem pieces_base_of_annular (r : Fin Γ.ribbons) (h : Γ.annular r = true) (s : I) :
    Γ.pieces.base (r, false) s = Γ.pieces.base (r, true) s :=
  Quot.sound (by simpa using RibbonGraph.Glue.annulus (G := Γ.pieces) r s h)

/-- The `k`th base attached to a base of a coupon is glued onto the `k`th place of that base;
the transverse coordinate of the band runs with that of the coupon where the ribbon points
upwards and against it otherwise. -/
theorem pieces_base_leg (c : Fin Γ.coupons) (top : Bool) (k : Fin (Γ.legs c top).length) (s : I) :
    Γ.pieces.base ((Γ.legs c top).get k) s =
      Γ.pieces.pt (.inr (c, RibbonGraph.slotPos _ k
        (if Γ.upward ((Γ.legs c top).get k) !top then s else unitInterval.symm s),
          if top then 1 else 0)) := by
  rw [← pieces_sign]
  exact Quot.sound (RibbonGraph.Glue.coupon (G := Γ.pieces) c top k s)

/-- The places on a base of a coupon are disjoint intervals that follow the order of their
numbers. -/
theorem slotPos_lt_slotPos {n : ℕ} {k l : Fin n} (h : k < l) (s t : I) :
    RibbonGraph.slotPos n k s < RibbonGraph.slotPos n l t := by
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have hm : ∀ (j : Fin n) (u : I), (2 * (j : ℝ) + 1 + u) / (2 * n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j u
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    constructor
    · exact div_nonneg (by linarith [u.2.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]) hn.le
    · rw [div_le_one hn]
      linarith [u.2.2]
  have hkl : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show (k : ℕ) < l from h)
  rw [RibbonGraph.slotPos, RibbonGraph.slotPos, Set.projIcc_of_mem _ (hm k s),
    Set.projIcc_of_mem _ (hm l t), Subtype.mk_lt_mk]
  exact div_lt_div_of_pos_right (by linarith [s.2.2, t.2.1]) hn

/-- The object carried by a base of a coupon is the iterated product of the objects that the
glued pieces attach at its places: a colour for the sign `+`, its dual for the sign `-`. -/
theorem baseColour_eq_tensorList_pieces {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour col c top = tensorList (List.ofFn fun k : Fin (Γ.pieces.arity c top) =>
      if (Γ.pieces.up (Γ.pieces.slot ⟨c, top, k⟩).1 == (Γ.pieces.slot ⟨c, top, k⟩).2) ^^ top then
        col (Γ.pieces.slot ⟨c, top, k⟩).1
      else (col (Γ.pieces.slot ⟨c, top, k⟩).1)ᘁ) := by
  refine congrArg tensorList ?_
  refine List.ext_getElem (by simp [pieces]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, pieces_sign]
  simp [legColour]; rfl

end RibbonGraphB
