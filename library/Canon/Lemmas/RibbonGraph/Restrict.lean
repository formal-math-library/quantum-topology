/-
A closed drawing restricted to the pieces in a part of space.
-/
import Canon.Lemmas.RibbonGraph.Tail.Legs

/-!
# A closed diagram restricted to some of its pieces

A set of space that contains every ribbon and every square of a closed diagram or misses it cuts
out a closed diagram: the ribbons and coupons in the set, numbered afresh.  A leg lies with its
coupon, so the attached bases stay attached.

## Main definitions

* `RibbonGraphB.Diagram.Separates`: the set contains or misses every piece.
* `RibbonGraphB.Diagram.restrict`: the diagram of the pieces in the set.

## Main results

* `RibbonGraphB.Diagram.figure_restrict`, `RibbonGraphB.Diagram.support_restrict`
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- A morphism between equal objects is the same arrow. -/
theorem arrowMk_eqToHom_comp {a a' b b' : C} (e : a' = a) (f : a ⟶ b) (e' : b = b') :
    Arrow.mk (eqToHom e ≫ f ≫ eqToHom e') = Arrow.mk f := by
  subst e
  subst e'
  simp

variable [MonoidalCategory C]

section Kept

variable (Γ : RibbonGraphB) (X : Finset (Fin Γ.ribbons))

/-- The ribbons outside a set, numbered. -/
def keptRibbon : Fin (Fintype.card {r // r ∉ X}) ≃ {r // r ∉ X} :=
  (Fintype.equivFin _).symm

/-- The base of the graph that is a base of a kept ribbon. -/
def keptBase (b : Fin (Fintype.card {r // r ∉ X}) × Bool) : Fin Γ.ribbons × Bool :=
  ((Γ.keptRibbon X b.1).1, b.2)

/-- Different bases of kept ribbons are different bases of the graph. -/
theorem keptBase_injective : Function.Injective (Γ.keptBase X) := fun _ _ h =>
  Prod.ext ((Γ.keptRibbon X).injective (Subtype.ext (congrArg Prod.fst h :)))
    (congrArg Prod.snd h :)

end Kept

section Restrict

variable (Γ : RibbonGraphB) (X : Finset (Fin Γ.ribbons)) (Z : Finset (Fin Γ.coupons))

/-- The coupons outside a set, numbered. -/
def keptCoupon : Fin (Fintype.card {c // c ∉ Z}) ≃ {c // c ∉ Z} :=
  (Fintype.equivFin _).symm

variable {Γ X Z}

/-- An attached base of a coupon outside `Z` is outside `X`. -/
theorem notMem_of_mem_legs_kept (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z)
    (c : Fin (Fintype.card {c // c ∉ Z})) {top : Bool} {b : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs (Γ.keptCoupon Z c) top) : b.1 ∉ X :=
  fun hX => (Γ.keptCoupon Z c).2 (h _ _ _ hb hX)

/-- The attached bases, renumbered. -/
def restrictLegs (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z)
    (c : Fin (Fintype.card {c // c ∉ Z})) (top : Bool) :
    List (Fin (Fintype.card {r // r ∉ X}) × Bool) :=
  (Γ.legs (Γ.keptCoupon Z c) top).pmap
    (fun b hb => ((Γ.keptRibbon X).symm ⟨b.1, hb⟩, b.2))
    fun _ hb => notMem_of_mem_legs_kept h c hb

/-- Renumbered back, the lists are those of the graph. -/
theorem map_restrictLegs (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z)
    (c : Fin (Fintype.card {c // c ∉ Z})) (top : Bool) :
    (restrictLegs h c top).map (Γ.keptBase X) = Γ.legs (Γ.keptCoupon Z c) top := by
  rw [restrictLegs, List.map_pmap]
  simp [keptBase]

/-- An attached base of the restricted graph is one of the graph. -/
theorem mem_restrictLegs (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z)
    {c : Fin (Fintype.card {c // c ∉ Z})} {top : Bool}
    {b : Fin (Fintype.card {r // r ∉ X}) × Bool} :
    b ∈ restrictLegs h c top ↔ Γ.keptBase X b ∈ Γ.legs (Γ.keptCoupon Z c) top := by
  rw [← map_restrictLegs h, List.mem_map_of_injective (Γ.keptBase_injective X)]

/-- The graph of the kept ribbons and coupons. -/
def restrict (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z) : RibbonGraphB where
  ribbons := Fintype.card {r // r ∉ X}
  coupons := Fintype.card {c // c ∉ Z}
  dir i := Γ.dir (Γ.keptRibbon X i)
  annular i := Γ.annular (Γ.keptRibbon X i)
  legs := restrictLegs h
  legs_nodup c top :=
    List.Nodup.of_map (Γ.keptBase X) <| (map_restrictLegs h c top).symm ▸ Γ.legs_nodup _ top
  legs_disjoint c top c' top' hne _ hb hb' :=
    Γ.legs_disjoint (Γ.keptCoupon Z c).1 top (Γ.keptCoupon Z c').1 top'
      (fun e => hne (Prod.ext ((Γ.keptCoupon Z).injective (Subtype.ext (congrArg Prod.fst e :)))
        (congrArg Prod.snd e :)))
      ((mem_restrictLegs h).1 hb) ((mem_restrictLegs h).1 hb')
  annular_not_leg _ e _ top hr hm :=
    Γ.annular_not_leg _ e _ top hr ((mem_restrictLegs h).1 hm)

variable [RightRigidCategory C]

/-- The objects at the bases of the kept coupons are unchanged. -/
theorem baseColour_restrict (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z)
    (col : Fin Γ.ribbons → C) (c : Fin (Fintype.card {c // c ∉ Z})) (top : Bool) :
    (restrict h).baseColour (fun i => col (Γ.keptRibbon X i)) c top =
      Γ.baseColour col (Γ.keptCoupon Z c) top := by
  unfold baseColour
  rw [← map_restrictLegs h c top, List.map_map]
  rfl

/-- The colouring of the kept pieces. -/
def Colouring.restrict (col : Γ.Colouring C)
    (h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z) :
    (RibbonGraphB.restrict h).Colouring C where
  ribbon i := col.ribbon (Γ.keptRibbon X i)
  coupon c := eqToHom (baseColour_restrict h col.ribbon c false) ≫
    col.coupon (Γ.keptCoupon Z c) ≫ eqToHom (baseColour_restrict h col.ribbon c true).symm

end Restrict

namespace Diagram

variable [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B} {K : Set (ℝ × ℝ × ℝ)}

/-- The set `K` contains or misses every ribbon and every square of `D`. -/
def Separates (D : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ K ↔ D.strand r 0 ∈ K) ∧
    ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ K ↔ D.plaque c (0, 0) ∈ K

open scoped Classical in
/-- The ribbons outside `K`. -/
def ribbonsOutside (D : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) : Finset (Fin D.graph.ribbons) :=
  Finset.univ.filter fun r => D.strand r 0 ∉ K

open scoped Classical in
/-- The coupons outside `K`. -/
def couponsOutside (D : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) : Finset (Fin D.graph.coupons) :=
  Finset.univ.filter fun c => D.plaque c (0, 0) ∉ K

/-- The ribbons that are not outside the set start in it. -/
theorem notMem_ribbonsOutside {r : Fin D.graph.ribbons} :
    r ∉ D.ribbonsOutside K ↔ D.strand r 0 ∈ K := by
  simp [ribbonsOutside]

/-- The coupons that are not outside the set have a corner in it. -/
theorem notMem_couponsOutside {c : Fin D.graph.coupons} :
    c ∉ D.couponsOutside K ↔ D.plaque c (0, 0) ∈ K := by
  simp [couponsOutside]

/-- A leg lies on the side of its coupon. -/
theorem Separates.leg_iff (hK : D.Separates K) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    D.strand b.1 0 ∈ K ↔ D.plaque c (0, 0) ∈ K := by
  obtain ⟨i, hi⟩ := D.graph.exists_legEnd_eq hb
  have h := D.strand_legEnd ⟨c, top, i⟩
  rw [hi] at h
  rw [← hK.1 b.1 (level b.2) (by cases b.2 <;> simp [level]), h]
  exact hK.2 c _ (D.legBase_mem_unitSquare _)

/-- A coupon attached to a ribbon outside the set is outside it. -/
theorem Separates.mem_couponsOutside (hK : D.Separates K) (c : Fin D.graph.coupons) (top : Bool)
    (b : Fin D.graph.ribbons × Bool) (hb : b ∈ D.graph.legs c top)
    (hX : b.1 ∈ D.ribbonsOutside K) : c ∈ D.couponsOutside K := by
  by_contra hc
  exact notMem_ribbonsOutside.2 ((hK.leg_iff hb).2 (notMem_couponsOutside.1 hc)) hX

/-- The restricted graph has no free base when the diagram has none. -/
theorem Separates.not_isFree_restrict (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b)
    (b : Fin (Fintype.card {r // r ∉ D.ribbonsOutside K}) × Bool) :
    ¬ (RibbonGraphB.restrict hK.mem_couponsOutside).IsFree b := by
  intro hb
  refine hfree (D.graph.keptBase (D.ribbonsOutside K) b) ⟨hb.1, fun c top hm => ?_⟩
  have hc : c ∉ D.couponsOutside K := notMem_couponsOutside.2
    ((hK.leg_iff hm).1 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) b.1).2))
  refine hb.2 ((D.graph.keptCoupon (D.couponsOutside K)).symm ⟨c, hc⟩) top
    ((mem_restrictLegs hK.mem_couponsOutside).2 ?_)
  show _ ∈ D.graph.legs ((D.graph.keptCoupon (D.couponsOutside K)) _).1 top
  rw [Equiv.apply_symm_apply]
  exact hm

/-- **The diagram of the pieces in `K`.** -/
def restrict (D : Diagram A B) (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := RibbonGraphB.restrict hK.mem_couponsOutside
  colouring := D.colouring.restrict hK.mem_couponsOutside
  strand i := D.strand (D.graph.keptRibbon (D.ribbonsOutside K) i)
  framing i := D.framing (D.graph.keptRibbon (D.ribbonsOutside K) i)
  plaque c := D.plaque (D.graph.keptCoupon (D.couponsOutside K) c)
  boundary_covered top a ha := by cases top <;> simp [Boundary.empty] at ha
  plaque_upward _ := D.plaque_upward _
  strand_contDiff _ := D.strand_contDiff _
  framing_contDiff _ := D.framing_contDiff _
  plaque_contDiff _ := D.plaque_contDiff _
  framing_independent _ := D.framing_independent _
  plaque_immersion _ := D.plaque_immersion _
  annular_periodic _ := D.annular_periodic _
  strand_injective i j s s' hs hs' h :=
    (D.strand_injective _ _ s s' hs hs' h).imp
      (fun e => (D.graph.keptRibbon (D.ribbonsOutside K)).injective (Subtype.ext e)) id
  plaque_injective c c' q q' hq hq' h :=
    (D.plaque_injective _ _ q q' hq hq' h).imp
      (fun e => (D.graph.keptCoupon (D.couponsOutside K)).injective (Subtype.ext e)) id
  strand_plaque i c s q hs hq h := by
    obtain ⟨e, top, hl, h'⟩ := D.strand_plaque _ _ s q hs hq h
    exact ⟨e, top, (mem_restrictLegs hK.mem_couponsOutside).2 hl, h'⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached (D.graph.keptCoupon (D.couponsOutside K) c) top
    refine ⟨xs, h1, h2, ?_⟩
    rw [← map_restrictLegs hK.mem_couponsOutside c top, List.forall₂_map_left_iff] at h3
    exact h3
  strand_mem_openCube _ s hs _ :=
    D.strand_mem_openCube _ s hs fun e he => absurd he (hfree _)
  plaque_mem_openCube _ := D.plaque_mem_openCube _
  free_end b hb := absurd hb (hK.not_isFree_restrict hfree b)

/-- **The points in `K`.** -/
theorem support_restrict (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b) :
    (D.restrict hK hfree).support = D.support ∩ K := by
  ext p
  constructor
  · rintro (hp | hp) <;> obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    · exact ⟨Or.inl (mem_iUnion.2 ⟨_, s, hs, rfl⟩),
        (hK.1 _ s hs).2 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) i).2)⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨_, s, hs, rfl⟩),
        (hK.2 _ s hs).2 (notMem_couponsOutside.1 (D.graph.keptCoupon (D.couponsOutside K) i).2)⟩
  · rintro ⟨hp | hp, hpK⟩ <;> obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    · have hr := notMem_ribbonsOutside.2 ((hK.1 r s hs).1 hpK)
      refine Or.inl (mem_iUnion.2
        ⟨(D.graph.keptRibbon (D.ribbonsOutside K)).symm ⟨r, hr⟩, s, hs, ?_⟩)
      show D.strand (D.graph.keptRibbon (D.ribbonsOutside K) _).1 s = _
      rw [Equiv.apply_symm_apply]
    · have hr := notMem_couponsOutside.2 ((hK.2 r s hs).1 hpK)
      refine Or.inr (mem_iUnion.2
        ⟨(D.graph.keptCoupon (D.couponsOutside K)).symm ⟨r, hr⟩, s, hs, ?_⟩)
      show D.plaque (D.graph.keptCoupon (D.couponsOutside K) _).1 s = _
      rw [Equiv.apply_symm_apply]

/-- **The figure in `K`.** -/
theorem figure_restrict (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b) :
    (D.restrict hK hfree).figure =
      ({z ∈ D.figure.1 | z.1 ∈ K}, {w ∈ D.figure.2 | ∀ q, w.1 q ∈ K}) := by
  have hcoupon : ∀ i, Arrow.mk ((D.restrict hK hfree).colouring.coupon i) =
      Arrow.mk (D.colouring.coupon (D.graph.keptCoupon (D.couponsOutside K) i)) := fun i =>
    arrowMk_eqToHom_comp _ _ _
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨_, s, hs, a, ha, b, hb, c, rfl⟩,
      (hK.1 _ s hs).2 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) i).2)⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hzK⟩
    have hm := notMem_ribbonsOutside.2 ((hK.1 r s hs).1 hzK)
    refine ⟨(D.graph.keptRibbon (D.ribbonsOutside K)).symm ⟨r, hm⟩, s, hs, a, ha, b, hb, c, ?_⟩
    have e : ((D.graph.keptRibbon (D.ribbonsOutside K)
        ((D.graph.keptRibbon (D.ribbonsOutside K)).symm ⟨r, hm⟩)).1) = r := by
      rw [Equiv.apply_symm_apply]
    show _ = (D.strand _ s, (a * outward (D.graph.dir _)) • deriv (D.strand _) s,
      b • D.framing _ s + c • deriv (D.strand _) s, D.colouring.ribbon _)
    rw [e]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(D.graph.keptCoupon (D.couponsOutside K) i).1, Prod.ext rfl (hcoupon i).symm⟩,
      fun q => (hK.2 _ _ q.2).2 (notMem_couponsOutside.1
        (D.graph.keptCoupon (D.couponsOutside K) i).2)⟩
  · rintro ⟨⟨c, rfl⟩, hwK⟩
    have hm : c ∉ D.couponsOutside K := notMem_couponsOutside.2
      (hwK ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)
    refine ⟨(D.graph.keptCoupon (D.couponsOutside K)).symm ⟨c, hm⟩,
      Prod.ext (funext fun q => ?_) ((hcoupon _).trans ?_)⟩
    · show D.plaque (D.graph.keptCoupon (D.couponsOutside K) _).1 q = D.plaque c q
      rw [Equiv.apply_symm_apply]
    · show Arrow.mk (D.colouring.coupon (D.graph.keptCoupon (D.couponsOutside K) _).1) =
        Arrow.mk (D.colouring.coupon c)
      rw [Equiv.apply_symm_apply]

end Diagram

end RibbonGraphB

end
