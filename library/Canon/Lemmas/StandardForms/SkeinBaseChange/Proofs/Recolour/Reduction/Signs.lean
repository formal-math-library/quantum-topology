/-
The signs and scalars of the pieces of cut ribbons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.LegMaps
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.SpliceDiagram
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeSystem

/-!
# Signs and scalars

The sign of an end of a ribbon says whether the ribbon points along the way from a top base to a
bottom base there. Data by pairs whose coupons have positive signs alone are coherent, and the
scalars of the top bases of the coupons multiply to a product over the ends of the ribbons.

## Main definitions

* `StandardForms.SkeinBaseChange.topSide`: whether an end of a ribbon is at a top base.
* `StandardForms.SkeinBaseChange.endSign`: the sign of an end.
* `StandardForms.SkeinBaseChange.cutSense`: the sense of the box at the middle of a ribbon.

## Main results

* `StandardForms.SkeinBaseChange.isCoherent_of_isAllUp`: coherence from the signs.
* `StandardForms.SkeinBaseChange.prod_legs_top`: a product over top bases.
* `StandardForms.SkeinBaseChange.legsMap_map`: maps at bases carried along renumberings.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

section Sense

variable (Γ : RibbonGraphB)

/-- Whether an end of a ribbon is at the top base of a coupon. -/
def topSide (r : Fin Γ.ribbons) (e : Bool) : Bool :=
  decide (∃ c, (r, e) ∈ Γ.legs c true)

/-- The sign of an end of a ribbon: whether the ribbon points upwards at that base; for an
annulus `true`. -/
def endSign (r : Fin Γ.ribbons) (e : Bool) : Bool :=
  if Γ.annular r then true else Γ.upward (r, e) (!topSide Γ r e)

/-- The sense of the box at the middle of a ribbon: away from the end at a top base when only
one is, and the direction of the ribbon otherwise. -/
def cutSense (r : Fin Γ.ribbons) : Bool :=
  if Γ.annular r = true ∨ topSide Γ r false = topSide Γ r true then Γ.dir r else topSide Γ r false

/-- The side of a base at a coupon. -/
theorem topSide_of_mem {r : Fin Γ.ribbons} {e top : Bool} {c : Fin Γ.coupons}
    (h : (r, e) ∈ Γ.legs c top) : topSide Γ r e = top := by
  cases top
  · refine decide_eq_false ?_
    rintro ⟨c', hc'⟩
    exact Γ.legs_disjoint c false c' true (by simp) h hc'
  · exact decide_eq_true ⟨c, h⟩

/-- The sign of a base at a coupon. -/
theorem endSign_of_mem {r : Fin Γ.ribbons} {e top : Bool} {c : Fin Γ.coupons}
    (h : (r, e) ∈ Γ.legs c top) : endSign Γ r e = Γ.upward (r, e) (!top) := by
  have ha : Γ.annular r = false :=
    Bool.eq_false_iff.2 fun ha => Γ.annular_not_leg r e c top ha h
  rw [endSign, ha, topSide_of_mem Γ h]
  rfl

/-- Both ends of an annulus have one sign. -/
theorem endSign_of_annular {r : Fin Γ.ribbons} (h : Γ.annular r = true) (e : Bool) :
    endSign Γ r e = true := by
  rw [endSign, if_pos h]

/-- The halves at the middle of a ribbon have the sign of the box, or two signs and the box
points up. -/
theorem endSign_cases (r : Fin Γ.ribbons) :
    (endSign Γ r (!cutSense Γ r) = (Γ.dir r == cutSense Γ r) ∧
        endSign Γ r (cutSense Γ r) = (Γ.dir r == cutSense Γ r)) ∨
      ((Γ.dir r == cutSense Γ r) = true ∧
        endSign Γ r (!cutSense Γ r) ≠ endSign Γ r (cutSense Γ r)) := by
  unfold endSign cutSense upward
  cases Γ.annular r <;> cases Γ.dir r <;> cases h0 : topSide Γ r false <;>
    cases h1 : topSide Γ r true <;> simp [h0, h1]

/-- The scalars at the middle and at the top bases of a ribbon that is no annulus multiply to a
square. -/
theorem middleScalar_mul_ite {k : Type*} [CommRing k] (r : Fin Γ.ribbons)
    (ha : Γ.annular r = false) (s : k) :
    middleScalar s (endSign Γ r (!cutSense Γ r)) (endSign Γ r (cutSense Γ r)) *
      ∏ e, (if topSide Γ r e then s else 1) = s * s := by
  rw [Fintype.prod_bool]
  unfold endSign cutSense upward middleScalar
  cases Γ.dir r <;> cases h0 : topSide Γ r false <;>
    cases h1 : topSide Γ r true <;> simp [ha, h0, h1]

/-- The scalar at the middle of an annulus. -/
theorem middleScalar_mul_ite_of_annular {k : Type*} [CommRing k] (r : Fin Γ.ribbons)
    (ha : Γ.annular r = true) (s : k) :
    middleScalar s (endSign Γ r (!cutSense Γ r)) (endSign Γ r (cutSense Γ r)) *
      ∏ e, (if topSide Γ r e then s else 1) = s := by
  have h : ∀ e, topSide Γ r e = false := fun e => decide_eq_false (by
    rintro ⟨c, hc⟩
    exact Γ.annular_not_leg r e c true ha hc)
  simp [middleScalar, endSign_of_annular Γ ha, h]

/-- A product over the top bases of all coupons is a product over the ends of the ribbons. -/
theorem prod_legs_top {M : Type*} [CommMonoid M] (g : Fin Γ.ribbons → M) :
    ∏ c, ((Γ.legs c true).map fun b => g b.1).prod =
      ∏ r, ∏ e, if topSide Γ r e then g r else 1 := by
  classical
  have h1 : ∀ c, ((Γ.legs c true).map fun b => g b.1).prod =
      ∏ b, if b ∈ Γ.legs c true then g b.1 else 1 := fun c => by
    rw [← List.prod_toFinset _ (Γ.legs_nodup c true), ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b
    simp
  rw [Finset.prod_congr rfl fun c _ => h1 c, Finset.prod_comm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun e _ => ?_
  by_cases h : ∃ c, (r, e) ∈ Γ.legs c true
  · obtain ⟨c, hc⟩ := h
    rw [topSide_of_mem Γ hc, if_pos rfl, Finset.prod_eq_single c]
    · rw [if_pos hc]
    · intro c' _ hne
      exact if_neg fun hc' => Γ.legs_disjoint c true c' true (by simp [Ne.symm hne]) hc hc'
    · intro h
      exact absurd (Finset.mem_univ c) h
  · rw [show topSide Γ r e = false from decide_eq_false h, if_neg Bool.false_ne_true]
    push Not at h
    exact Finset.prod_eq_one fun c _ => if_neg (h c)

end Sense

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The signs of a product of pairs. -/
theorem signs_tensorList : ∀ l : List (ColourPair C k),
    (tensorList l).signs = l.flatMap ColourPair.signs
  | [] => rfl
  | [P] => (List.flatMap_singleton ColourPair.signs P).symm
  | P :: Q :: l => by
    change P.signs ++ (tensorList (Q :: l)).signs = _
    rw [signs_tensorList (Q :: l)]
    rfl

/-- The scalar of a product of pairs. -/
theorem scalar_tensorList : ∀ l : List (ColourPair C k),
    (tensorList l).scalar = (l.map ColourPair.scalar).prod
  | [] => rfl
  | [P] => (mul_one _).symm
  | P :: Q :: l => by
    change P.scalar * (tensorList (Q :: l)).scalar = _
    rw [scalar_tensorList (Q :: l)]
    rfl

variable [RightRigidCategory C]

/-- The scalar of a pair at a base of a coupon. -/
theorem scalar_legColour (Γ : RibbonGraphB) (P : Fin Γ.ribbons → ColourPair C k) (below : Bool)
    (b : Fin Γ.ribbons × Bool) : (Γ.legColour P below b).scalar = (P b.1).scalar := by
  simp only [legColour]
  split <;> rfl

/-- The signs of a pair with one sign at a base of a coupon. -/
theorem signs_legColour (Γ : RibbonGraphB) (P : Fin Γ.ribbons → ColourPair C k) (below : Bool)
    {b : Fin Γ.ribbons × Bool} {σ : Bool} (h : (P b.1).signs = [σ]) :
    (Γ.legColour P below b).signs = [σ == Γ.upward b below] := by
  simp only [legColour]
  cases hu : Γ.upward b below
  · change ((P b.1).signs.map not).reverse = _
    rw [h]
    cases σ <;> rfl
  · simp [h]

/-- The scalar of a base of a coupon. -/
theorem scalar_baseColour (Γ : RibbonGraphB) (P : Fin Γ.ribbons → ColourPair C k)
    (c : Fin Γ.coupons) (top : Bool) :
    (Γ.baseColour P c top).scalar = ((Γ.legs c top).map fun b => (P b.1).scalar).prod := by
  rw [baseColour, scalar_tensorList, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ => scalar_legColour Γ P _ b)

/-- All signs at a base are positive when every leg points as its sign says, and conversely. -/
theorem forall_signs_baseColour_iff (Γ : RibbonGraphB) (P : Fin Γ.ribbons → ColourPair C k)
    (c : Fin Γ.coupons) (top : Bool) (σ : Fin Γ.ribbons → Bool)
    (hσ : ∀ r, (P r).signs = [σ r]) :
    (∀ x ∈ (Γ.baseColour P c top).signs, x = true) ↔
      ∀ b ∈ Γ.legs c top, σ b.1 = Γ.upward b (!top) := by
  simp only [baseColour, signs_tensorList, List.mem_flatMap, List.mem_map]
  constructor
  · intro h b hb
    exact beq_iff_eq.1 (h _ ⟨_, ⟨b, hb, rfl⟩, by
      rw [signs_legColour Γ P _ (hσ b.1)]; exact List.mem_singleton_self _⟩)
  · rintro h x ⟨_, ⟨b, hb, rfl⟩, hx⟩
    rw [signs_legColour Γ P _ (hσ b.1), List.mem_singleton] at hx
    rw [hx, h b hb, beq_self_eq_true]

/-- **Coherence from signs.** Closed data by pairs without annuli, with one sign on every ribbon
and positive signs alone at every coupon, are coherent. -/
theorem isCoherent_of_isAllUp {S : Shape (ColourPair C k)} (hcl : ∀ b, ¬S.graph.IsFree b)
    (han : ∀ r, S.graph.annular r = false) (hσ : ∀ r, ∃ σ, (S.colouring.ribbon r).signs = [σ])
    (hup : ∀ c, ColourPair.IsAllUp (Arrow.mk (S.colouring.coupon c))) : IsCoherent S := by
  choose σ hσ' using hσ
  have hleg : ∀ r e, ∃ c top, (r, e) ∈ S.graph.legs c top ∧ σ r = S.graph.upward (r, e) (!top) := by
    intro r e
    obtain ⟨c, top, h⟩ : ∃ c top, (r, e) ∈ S.graph.legs c top := by
      by_contra h
      push Not at h
      exact hcl (r, e) ⟨han r, h⟩
    refine ⟨c, top, h,
      (forall_signs_baseColour_iff S.graph S.colouring.ribbon c top σ hσ').1 ?_ (r, e) h⟩
    cases top
    exacts [(hup c).1, (hup c).2]
  intro r
  obtain ⟨c₀, t₀, h₀, e₀⟩ := hleg r false
  obtain ⟨c₁, t₁, h₁, e₁⟩ := hleg r true
  have ht : t₁ = !t₀ := by
    rw [e₀] at e₁
    revert e₁
    simp only [upward]
    cases t₀ <;> cases t₁ <;> cases S.graph.dir r <;> simp
  subst ht
  cases t₀
  · exact ⟨true, c₁, c₀, h₁, h₀⟩
  · exact ⟨false, c₀, c₁, h₀, h₁⟩

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- The colours at renumbered bases. -/
theorem legColour_map {Γ Γ' : RibbonGraphB} {φ : Fin Γ.ribbons × Bool → Fin Γ'.ribbons × Bool}
    {g : Fin Γ'.ribbons → Fin Γ.ribbons} (hg : ∀ b, g (φ b).1 = b.1)
    (hu : ∀ b below, Γ'.upward (φ b) below = Γ.upward b below) (X : Fin Γ.ribbons → C)
    (below : Bool) (b : Fin Γ.ribbons × Bool) :
    Γ'.legColour (fun i => X (g i)) below (φ b) = Γ.legColour X below b := by
  simp only [legColour, hu]
  exact congrArg (fun r => if Γ.upward b below = true then X r else (X r)ᘁ) (hg b)

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- The products of colours at renumbered bases. -/
theorem tensorList_legColour_map {Γ Γ' : RibbonGraphB}
    {φ : Fin Γ.ribbons × Bool → Fin Γ'.ribbons × Bool}
    {g : Fin Γ'.ribbons → Fin Γ.ribbons} (hg : ∀ b, g (φ b).1 = b.1)
    (hu : ∀ b below, Γ'.upward (φ b) below = Γ.upward b below) (X : Fin Γ.ribbons → C)
    (below : Bool) (l : List (Fin Γ.ribbons × Bool)) :
    tensorList ((l.map φ).map (Γ'.legColour (fun i => X (g i)) below)) =
      tensorList (l.map (Γ.legColour X below)) := by
  rw [List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b _ => legColour_map hg hu X below b)

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- The map at a renumbered base is the map at the base. -/
theorem legMap_of_eq {Γ Γ' : RibbonGraphB} {g : Fin Γ'.ribbons → Fin Γ.ribbons}
    {X Y : Fin Γ.ribbons → C} (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r) {below : Bool}
    {b : Fin Γ.ribbons × Bool} {b' : Fin Γ'.ribbons × Bool} (hg : g b'.1 = b.1)
    (hu : Γ'.upward b' below = Γ.upward b below)
    (hX : Γ'.legColour (fun i => X (g i)) below b' = Γ.legColour X below b)
    (hY : Γ.legColour Y below b = Γ'.legColour (fun i => Y (g i)) below b') :
    legMap Γ' (fun i => u (g i)) (fun i => v (g i)) below b' =
      eqToHom hX ≫ legMap Γ u v below b ≫ eqToHom hY := by
  obtain ⟨r, e⟩ := b
  simp only at hg
  subst hg
  unfold legMap
  by_cases h : Γ.upward (g b'.1, e) below = true
  · rw [dif_pos (hu.trans h), dif_pos h]
    simp only [Category.assoc]
    erw [eqToHom_trans, eqToHom_trans_assoc]
  · rw [dif_neg (by rwa [hu]), dif_neg h]
    simp only [Category.assoc]
    erw [eqToHom_trans, eqToHom_trans_assoc]

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- The maps at renumbered bases are the maps at the bases. -/
theorem legsMap_map {Γ Γ' : RibbonGraphB} {φ : Fin Γ.ribbons × Bool → Fin Γ'.ribbons × Bool}
    {g : Fin Γ'.ribbons → Fin Γ.ribbons} (hg : ∀ b, g (φ b).1 = b.1)
    (hu : ∀ b below, Γ'.upward (φ b) below = Γ.upward b below) {X Y : Fin Γ.ribbons → C}
    (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool),
      legsMap Γ' (fun i => u (g i)) (fun i => v (g i)) below (l.map φ) =
        eqToHom (tensorList_legColour_map hg hu X below l) ≫ legsMap Γ u v below l ≫
          eqToHom (tensorList_legColour_map hg hu Y below l).symm
  | [] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [b] => legMap_of_eq u v (hg b) (hu b below) _ _
  | b :: b' :: l => by
    have h₁ := legMap_of_eq u v (hg b) (hu b below) (legColour_map hg hu X below b)
      (legColour_map hg hu Y below b).symm
    have h₂ := legsMap_map hg hu u v below (b' :: l)
    change legMap Γ' _ _ below (φ b) ⊗ₘ legsMap Γ' _ _ below ((b' :: l).map φ) = _
    rw [h₁, h₂]
    exact eqToHom_tensorHom_eqToHom _ _ _ _ _ _

end StandardForms.SkeinBaseChange

end
