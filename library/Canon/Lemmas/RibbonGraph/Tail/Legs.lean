/-
The legs of a ribbon graph and their positions on the coupons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.Tail.Basic

/-!
# Legs of ribbon graphs and of ribbon diagrams

The places at which bases of ribbons are attached to coupons are the legs of a ribbon graph.
Every base of a ribbon is attached at one leg at most. In a diagram, a leg sits at a position of
the base of its coupon, and distinct legs of one base sit at distinct positions, in the order of
the list of attached bases.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Legs of a ribbon graph -/

theorem legEnd_mem (Γ : RibbonGraphB) (ℓ : Γ.Leg) : Γ.legEnd ℓ ∈ Γ.legs ℓ.coupon ℓ.top :=
  List.get_mem _ _

/-- A base of a ribbon is attached at one leg at most. -/
theorem legEnd_injective (Γ : RibbonGraphB) : Function.Injective Γ.legEnd := by
  rintro ⟨c, top, i⟩ ⟨c', top', i'⟩ h
  have hct : (c, top) = (c', top') := by
    by_contra hne
    exact Γ.legs_disjoint c top c' top' hne (Γ.legEnd_mem ⟨c, top, i⟩)
      (h ▸ Γ.legEnd_mem ⟨c', top', i'⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hct
  have : i = i' := (Γ.legs_nodup c top).get_inj_iff.1 h
  rw [this]

/-- Every base in the list of a base of a coupon is attached at a leg of that base. -/
theorem exists_legEnd_eq (Γ : RibbonGraphB) {b : Fin Γ.ribbons × Bool} {c : Fin Γ.coupons}
    {top : Bool} (h : b ∈ Γ.legs c top) : ∃ i, Γ.legEnd ⟨c, top, i⟩ = b :=
  List.mem_iff_get.1 h

theorem legOf_legEnd (Γ : RibbonGraphB) (ℓ : Γ.Leg) : Γ.legOf (Γ.legEnd ℓ) = some ℓ := by
  have h : ∃ ℓ', Γ.legEnd ℓ' = Γ.legEnd ℓ := ⟨ℓ, rfl⟩
  rw [legOf, dif_pos h]
  exact congrArg some (Γ.legEnd_injective (Classical.choose_spec h))

theorem legOf_eq_some_iff (Γ : RibbonGraphB) {b : Fin Γ.ribbons × Bool} {ℓ : Γ.Leg} :
    Γ.legOf b = some ℓ ↔ Γ.legEnd ℓ = b := by
  constructor
  · intro h
    unfold legOf at h
    split_ifs at h with hb
    have := Classical.choose_spec hb
    rwa [Option.some.inj h] at this
  · rintro rfl
    exact Γ.legOf_legEnd ℓ

theorem legOf_eq_none_iff (Γ : RibbonGraphB) {b : Fin Γ.ribbons × Bool} :
    Γ.legOf b = none ↔ ∀ c top, b ∉ Γ.legs c top := by
  constructor
  · intro h c top hb
    obtain ⟨i, hi⟩ := Γ.exists_legEnd_eq hb
    rw [← hi, Γ.legOf_legEnd] at h
    exact Option.some_ne_none _ h
  · intro h
    unfold legOf
    rw [dif_neg]
    rintro ⟨ℓ, rfl⟩
    exact h _ _ (Γ.legEnd_mem ℓ)

/-- The ribbon of a leg is not an annulus. -/
theorem annular_legEnd (Γ : RibbonGraphB) (ℓ : Γ.Leg) : Γ.annular (Γ.legEnd ℓ).1 = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  exact Γ.annular_not_leg _ _ _ _ h (Γ.legEnd_mem ℓ)

/-- A base of a ribbon that is not an annulus is free exactly if it is attached at no leg. -/
theorem isFree_iff_legOf (Γ : RibbonGraphB) {b : Fin Γ.ribbons × Bool}
    (hb : Γ.annular b.1 = false) : Γ.IsFree b ↔ Γ.legOf b = none := by
  rw [Γ.legOf_eq_none_iff]
  exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

/-- In the graph without coupons, the free bases are the bases of the ribbons that are not
annuli. -/
theorem cut_isFree_iff (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) :
    Γ.cut.IsFree b ↔ Γ.annular b.1 = false :=
  ⟨fun h => h.1, fun h => ⟨h, fun c => c.elim0⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B)

/-! ### Positions of the legs of a diagram -/

theorem legPos_sortedLT (c : Fin D.graph.coupons) (top : Bool) : (D.legPos c top).SortedLT :=
  (Classical.choose_spec (D.legs_attached c top)).1

theorem legPos_mem_Ioo (c : Fin D.graph.coupons) (top : Bool) {x : ℝ}
    (hx : x ∈ D.legPos c top) : x ∈ Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (D.legs_attached c top)).2.1 x hx

theorem forall₂_legPos (c : Fin D.graph.coupons) (top : Bool) :
    List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
      (D.graph.legs c top) (D.legPos c top) :=
  (Classical.choose_spec (D.legs_attached c top)).2.2

theorem length_legPos (c : Fin D.graph.coupons) (top : Bool) :
    (D.legPos c top).length = (D.graph.legs c top).length :=
  (D.forall₂_legPos c top).length_eq.symm

theorem legX_eq_get (ℓ : D.graph.Leg) :
    D.legX ℓ = (D.legPos ℓ.coupon ℓ.top).get ⟨ℓ.idx, (D.length_legPos _ _).symm ▸ ℓ.idx.2⟩ := by
  rw [legX, List.getD_eq_getElem]
  rfl

theorem legX_mem_legPos (ℓ : D.graph.Leg) : D.legX ℓ ∈ D.legPos ℓ.coupon ℓ.top := by
  rw [legX_eq_get]
  exact List.get_mem _ _

theorem legX_mem_Ioo (ℓ : D.graph.Leg) : D.legX ℓ ∈ Ioo (0 : ℝ) 1 :=
  D.legPos_mem_Ioo _ _ (D.legX_mem_legPos ℓ)

/-- The ribbon of a leg is attached to the base of its coupon at the position of the leg. -/
theorem isLegAt_leg (ℓ : D.graph.Leg) :
    IsLegAt (D.strand (D.graph.legEnd ℓ).1) (D.framing (D.graph.legEnd ℓ).1) (D.plaque ℓ.coupon)
      (D.graph.legEnd ℓ).2 ℓ.top (D.legX ℓ) := by
  have h := (List.forall₂_iff_get.1 (D.forall₂_legPos ℓ.coupon ℓ.top)).2 ℓ.idx ℓ.idx.2
    ((D.length_legPos _ _).symm ▸ ℓ.idx.2)
  rw [legX_eq_get]
  exact h

/-- The legs of one base of a coupon sit at increasing positions. -/
theorem legX_lt_legX {c : Fin D.graph.coupons} {top : Bool} {i j : Fin (D.graph.legs c top).length}
    (h : i < j) : D.legX ⟨c, top, i⟩ < D.legX ⟨c, top, j⟩ := by
  rw [legX_eq_get, legX_eq_get]
  exact (D.legPos_sortedLT c top).strictMono_get h

theorem legBase_mem_unitSquare (ℓ : D.graph.Leg) : D.legBase ℓ ∈ unitSquare := by
  have h := D.legX_mem_Ioo ℓ
  refine ⟨⟨h.1.le, h.2.le⟩, ?_⟩
  show level ℓ.top ∈ Icc (0 : ℝ) 1
  cases ℓ.top <;> simp [level]

/-- The ribbon of a leg ends at the point of the coupon where the leg is attached. -/
theorem strand_legEnd (ℓ : D.graph.Leg) :
    D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) = D.plaque ℓ.coupon (D.legBase ℓ) :=
  (D.isLegAt_leg ℓ).1

/-- A ribbon meets the square of a coupon only at the point where one of its bases is attached
at a leg of the coupon. -/
theorem exists_leg_of_strand_eq_plaque {r : Fin D.graph.ribbons} {c : Fin D.graph.coupons}
    {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : D.strand r s = D.plaque c q) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ D.graph.legEnd ℓ = (r, (D.graph.legEnd ℓ).2) ∧
      s = level (D.graph.legEnd ℓ).2 ∧ q = D.legBase ℓ := by
  obtain ⟨e, top, hmem, rfl, hq2⟩ := D.strand_plaque r c s q hs hq h
  obtain ⟨i, hi⟩ := D.graph.exists_legEnd_eq hmem
  refine ⟨⟨c, top, i⟩, rfl, by rw [hi], by rw [hi], ?_⟩
  have h1 := D.strand_legEnd ⟨c, top, i⟩
  rw [hi] at h1
  exact (D.plaque_injective c c q _ hq (D.legBase_mem_unitSquare ⟨c, top, i⟩) (h.symm.trans h1)).2

end Diagram

end RibbonGraphB

end
