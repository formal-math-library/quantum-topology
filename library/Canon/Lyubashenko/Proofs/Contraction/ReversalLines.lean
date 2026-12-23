import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Lyubashenko.Proofs.Contraction.Events

/-!
# Lines with reversed ends

An end whose strand is reversed carries the dual colour.  The isomorphisms of the two lines of
ends carry the pullback along a slice to the pullback along the slice with reversed ends, and the
legs of the coend to the legs followed by an endomorphism of the coend.

## Main definitions

* `Lyubashenko.Contraction.revIso`: the isomorphism of the two lines.
* `Lyubashenko.Contraction.IsReversalFixed`: the element is fixed by the reversals of the legs.

## Main results

* `Lyubashenko.Contraction.pullW_revIso`, `Lyubashenko.Contraction.exists_isLift_rev`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The colour of a strand before it was reversed: the dual if the flag holds. -/
def origColour : C × Bool → C := colourBack Prod.fst Prod.snd

/-- An end before the reversal. -/
abbrev origEnd : TangleEnd (C × Bool) → TangleEnd C :=
  redirectEnd origColour fun _ => false

/-- An end after the reversal. -/
abbrev revEnd : TangleEnd (C × Bool) → TangleEnd C :=
  redirectEnd Prod.fst Prod.snd

/-- The object of an end is that of the end before the reversal. -/
abbrev origIso (a : TangleEnd (C × Bool)) :
    endObject origColour a ≅ endObject id (origEnd a) :=
  endBackIso (origColour a.1) false a.2

/-- The object of an end is isomorphic to that of the end after the reversal. -/
abbrev turnIso (a : TangleEnd (C × Bool)) :
    endObject origColour a ≅ endObject id (revEnd a) :=
  endBackIso a.1.1 a.1.2 a.2

/-- The two lines have isomorphic objects. -/
def revIso (R : List (TangleEnd (C × Bool))) :
    lineObj (R.map origEnd) ≅ lineObj (R.map revEnd) :=
  (lineTurn origIso R).symm ≪≫ lineTurn turnIso R

/-- Coupons between lines of doubly marked ends. -/
abbrev Box₂ (s t : List (TangleEnd (C × Bool))) : Type v :=
  endsObject origColour s ⟶ endsObject origColour t

/-- A coupon read before the reversal. -/
def origBox {s t : List (TangleEnd (C × Bool))} (f : Box₂ s t) :
    Box C (s.map origEnd) (t.map origEnd) :=
  (lineTurn origIso s).inv ≫ f ≫ (lineTurn origIso t).hom

/-- A coupon read after the reversal. -/
def revBox {s t : List (TangleEnd (C × Bool))} (f : Box₂ s t) :
    Box C (s.map revEnd) (t.map revEnd) :=
  (lineTurn turnIso s).inv ≫ f ≫ (lineTurn turnIso t).hom

variable [HasZeroMorphisms C]

/-- The isomorphisms of the lines carry a slice to the reversed slice. -/
theorem pullW_revIso (x : Slice (C × Bool) Box₂) (K K' : Val C)
    (h : (revIso x.tgt).hom ≫ K (x.tgt.map revEnd) = K' (x.tgt.map origEnd)) :
    (revIso x.src).hom ≫ pullW [x.mapEnds revEnd revBox] K (x.src.map revEnd) =
      pullW [x.mapEnds origEnd origBox] K' (x.src.map origEnd) := by
  have p : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
  have hN := p.mapEnds revEnd revBox (redirectEnd_flip _ _)
  have hO := p.mapEnds origEnd origBox (redirectEnd_flip _ _)
  have eN := evalPath_mapEnds (F := origColour) (F' := _root_.id) (ι := turnIso)
    (G := fun _ _ f => f) (G' := boxMap) (g := revBox)
    (fun s t f => by simp [revBox, boxMap])
    (matchesDualities_endBackIso Prod.fst Prod.snd) p hN
  have eO := evalPath_mapEnds (F := origColour) (F' := _root_.id) (ι := origIso)
    (G := fun _ _ f => f) (G' := boxMap) (g := origBox)
    (fun s t f => by simp [origBox, boxMap])
    (matchesDualities_endBackIso origColour fun _ => false) p hO
  rw [List.map_singleton] at hN hO
  rw [pullW_of_isPath hN, pullW_of_isPath hO, ← h]
  simp only [revIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  simp only [List.map_cons, List.map_nil] at eN eO
  rw [Iso.inv_comp_eq, reassoc_of% eN, reassoc_of% eO]
  simp

/-- A composite coupon is two coupons. -/
theorem pullW_coupon_comp (l r : List (TangleEnd C)) {s t u : List (TangleEnd C)}
    (f : lineObj s ⟶ lineObj t) (g : lineObj t ⟶ lineObj u) (K : Val C) :
    pullW [⟨l, .coupon (show Box C s u from f ≫ g), r⟩] K (l ++ (s ++ r)) =
      pullW [⟨l, .coupon (show Box C s t from f), r⟩, ⟨l, .coupon (show Box C t u from g), r⟩] K
        (l ++ (s ++ r)) := by
  simp [pre, Slice.src, Slice.tgt, Slice.eval, Generator.src, Generator.tgt, Generator.eval,
    boxMap, padEnds]

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)

/-- The element is fixed by the two endomorphisms of the coend by which the legs for the dual
colour differ from the reversed legs. -/
def IsReversalFixed (α : 𝟙_ C ⟶ F) : Prop :=
  ∃ γ γ' : F ⟶ F, α ≫ γ = α ∧ α ≫ γ' = α ∧
    (∀ X : C, (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ j X ≫ γ =
      (twist (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫ j (Xᘁ : C)) ∧
    ∀ X : C, (doubleDualBackIso X).hom ▷ (Xᘁ : C) ≫ (twist X).hom ▷ (Xᘁ : C) ≫
      (β_ X (Xᘁ : C)).hom ≫ j X ≫ γ' = j (Xᘁ : C)

variable {j}

/-- The coupon of the leg on a pair of marked ends, read before the reversal. -/
abbrev legPair (d : Bool) (X : C) (b : Bool) : List (TangleEnd (C × Bool)) :=
  [((X, b), d), ((X, b), !d)]

/-- An end of the coend on a marked line. -/
abbrev coendEnd (F : C) : TangleEnd (C × Bool) := ((F, false), true)

omit [HasZeroMorphisms C] in
/-- The legs of a reversed pair differ from those of the dual colour by an endomorphism. -/
theorem legBox_rev {α : 𝟙_ C ⟶ F} (hα : IsReversalFixed j α) (b : Bool) :
    ∀ d : Bool, ∃ γ : F ⟶ F, α ≫ γ = α ∧ ∀ X : C,
      ∃ (e : pairLine d (origColour (X, b)) (origColour (X, b)) = (legPair d X b).map origEnd)
        (e' : (legPair d X b).map revEnd = pairLine (b ^^ d) X X),
        (revIso (legPair d X b)).inv ≫ eqToHom (congrArg lineObj e.symm) ≫
            legBox j d (origColour (X, b)) ≫ (revIso [coendEnd F]).hom =
          eqToHom (congrArg lineObj e') ≫ legBox j (b ^^ d) X ≫ γ ▷ 𝟙_ C := by
  obtain ⟨γ, γ', hγ, hγ', h, h'⟩ := hα
  intro d
  cases b
  · refine ⟨𝟙 F, Category.comp_id _, fun X => ?_⟩
    have e : ∀ R : List (TangleEnd (C × Bool)),
        (lineTurn origIso R).inv ≫ (lineTurn origIso R).hom = 𝟙 _ :=
      fun R => (lineTurn origIso R).inv_hom_id
    cases d
    · refine ⟨rfl, rfl, (Iso.inv_comp_eq _).2 ?_⟩
      refine (congrArg (fun f => 𝟙 _ ≫ legBox j false X ≫ f) (e [coendEnd F])).trans ?_
      refine Eq.trans ?_ (congrArg (fun f => f ≫ 𝟙 _ ≫ legBox j false X ≫ 𝟙 F ▷ 𝟙_ C)
        (e (legPair false X false))).symm
      change 𝟙 _ ≫ legBox j false X ≫ 𝟙 (F ⊗ 𝟙_ C) = 𝟙 _ ≫ 𝟙 _ ≫ legBox j false X ≫ 𝟙 F ▷ 𝟙_ C
      simp
    · refine ⟨rfl, rfl, (Iso.inv_comp_eq _).2 ?_⟩
      refine (congrArg (fun f => 𝟙 _ ≫ legBox j true X ≫ f) (e [coendEnd F])).trans ?_
      refine Eq.trans ?_ (congrArg (fun f => f ≫ 𝟙 _ ≫ legBox j true X ≫ 𝟙 F ▷ 𝟙_ C)
        (e (legPair true X false))).symm
      change 𝟙 _ ≫ legBox j true X ≫ 𝟙 (F ⊗ 𝟙_ C) = 𝟙 _ ≫ 𝟙 _ ≫ legBox j true X ≫ 𝟙 F ▷ 𝟙_ C
      simp
  cases d
  · refine ⟨γ', hγ', fun X => ⟨rfl, rfl, (Iso.inv_comp_eq _).2 ?_⟩⟩
    change 𝟙 (((Xᘁ : C)ᘁ : C) ⊗ ((Xᘁ : C) ⊗ 𝟙_ C)) ≫
        (((Xᘁ : C)ᘁ : C) ◁ (ρ_ (Xᘁ : C)).hom ≫ j (Xᘁ : C) ≫ (ρ_ F).inv) ≫
          ((𝟙 F ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 F ⊗ₘ 𝟙 (𝟙_ C))) =
      ((𝟙 ((Xᘁ : C)ᘁ : C) ⊗ₘ (𝟙 (Xᘁ : C) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        ((doubleDualBackIso X).hom ⊗ₘ (𝟙 (Xᘁ : C) ⊗ₘ 𝟙 (𝟙_ C)))) ≫
          𝟙 (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C)) ≫ ((X ◁ (ρ_ (Xᘁ : C)).hom ≫ (twist X).hom ▷ (Xᘁ : C) ≫
            (β_ X (Xᘁ : C)).hom) ≫ j X ≫ (ρ_ F).inv) ≫ γ' ▷ 𝟙_ C
    rw [← h']
    monoidal
  · refine ⟨γ, hγ, fun X => ⟨rfl, rfl, (Iso.inv_comp_eq _).2 ?_⟩⟩
    change 𝟙 ((Xᘁ : C) ⊗ (((Xᘁ : C)ᘁ : C) ⊗ 𝟙_ C)) ≫
        (((Xᘁ : C) ◁ (ρ_ ((Xᘁ : C)ᘁ : C)).hom ≫ (twist (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫
          (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom) ≫ j (Xᘁ : C) ≫ (ρ_ F).inv) ≫
            ((𝟙 F ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 F ⊗ₘ 𝟙 (𝟙_ C))) =
      ((𝟙 (Xᘁ : C) ⊗ₘ (𝟙 ((Xᘁ : C)ᘁ : C) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        (𝟙 (Xᘁ : C) ⊗ₘ ((doubleDualBackIso X).hom ⊗ₘ 𝟙 (𝟙_ C)))) ≫
          𝟙 ((Xᘁ : C) ⊗ (X ⊗ 𝟙_ C)) ≫
            ((Xᘁ : C) ◁ (ρ_ X).hom ≫ j X ≫ (ρ_ F).inv) ≫ γ ▷ 𝟙_ C
    simp only [Category.assoc]
    rw [← reassoc_of% h]
    monoidal

omit [HasZeroMorphisms C] in
/-- Conjugated coupons are read as given. -/
theorem origBox_conj {s t : List (TangleEnd (C × Bool))}
    (f : lineObj (s.map origEnd) ⟶ lineObj (t.map origEnd)) :
    origBox ((lineTurn origIso s).hom ≫ f ≫ (lineTurn origIso t).inv : Box₂ s t) = f := by
  simp [origBox]

omit [HasZeroMorphisms C] in
/-- Conjugated coupons are carried along the isomorphisms of the lines. -/
theorem revBox_conj {s t : List (TangleEnd (C × Bool))}
    (f : lineObj (s.map origEnd) ⟶ lineObj (t.map origEnd)) :
    revBox ((lineTurn origIso s).hom ≫ f ≫ (lineTurn origIso t).inv : Box₂ s t) =
      (revIso s).inv ≫ f ≫ (revIso t).hom := by
  simp [revBox, revIso]

/-- A coupon is carried along the isomorphisms of the lines. -/
theorem pullW_revIso_coupon {s t : List (TangleEnd (C × Bool))}
    (l r : List (TangleEnd (C × Bool))) {sO sN tO tN : List (TangleEnd C)}
    (hs : sO = s.map origEnd) (hs' : s.map revEnd = sN) (ht : tO = t.map origEnd)
    (ht' : t.map revEnd = tN) (f : Box C sO tO) (fN : Box C sN tN)
    (hf : (revIso s).inv ≫ eqToHom (congrArg lineObj hs.symm) ≫ f ≫
        eqToHom (congrArg lineObj ht) ≫ (revIso t).hom =
      eqToHom (congrArg lineObj hs') ≫ fN ≫ eqToHom (congrArg lineObj ht'.symm))
    (K K' : Val C)
    (h : (revIso (l ++ (t ++ r))).hom ≫ K ((l ++ (t ++ r)).map revEnd) =
      K' ((l ++ (t ++ r)).map origEnd)) :
    (revIso (l ++ (s ++ r))).hom ≫
        pullW [⟨l.map revEnd, .coupon fN, r.map revEnd⟩] K ((l ++ (s ++ r)).map revEnd) =
      pullW [⟨l.map origEnd, .coupon f, r.map origEnd⟩] K' ((l ++ (s ++ r)).map origEnd) := by
  subst hs hs' ht ht'
  simp only [eqToHom_refl, Category.id_comp] at hf
  replace hf : (revIso s).inv ≫ f ≫ (revIso t).hom = fN := hf.trans (Category.comp_id _)
  subst hf
  have e := pullW_revIso
    ⟨l, .coupon ((lineTurn origIso s).hom ≫ f ≫ (lineTurn origIso t).inv : Box₂ s t), r⟩ K K' h
  simp only [Slice.mapEnds, Generator.mapEnds, origBox_conj, revBox_conj] at e
  exact e

/-- A factorisation through the legs gives one of the reversed family, and the element put in
gives the same. -/
theorem exists_isLift_rev {α : 𝟙_ C ⟶ F} (hα : IsReversalFixed j α) (b d : Bool)
    (l r : List (TangleEnd (C × Bool))) {KN KO H : Val C}
    (hH : IsLift j (l.map origEnd) (r.map origEnd) d KO H)
    (hK : ∀ X : C, (revIso (l ++ (legPair d X b ++ r))).hom ≫
      KN ((l ++ (legPair d X b ++ r)).map revEnd) = KO ((l ++ (legPair d X b ++ r)).map origEnd)) :
    ∃ HN, IsLift j (l.map revEnd) (r.map revEnd) (b ^^ d) KN HN ∧
      (revIso (l ++ r)).hom ≫ pullW [pointS (l.map revEnd) (r.map revEnd) α] HN
          ((l ++ r).map revEnd) =
        pullW [pointS (l.map origEnd) (r.map origEnd) α] H ((l ++ r).map origEnd) := by
  obtain ⟨γ, hγ, hleg⟩ := legBox_rev hα b d
  let T : List (TangleEnd (C × Bool)) := l ++ ([coendEnd F] ++ r)
  let H₀ : Val C := single (T.map revEnd) ((revIso T).inv ≫ H (T.map origEnd))
  have hT : (revIso T).hom ≫ H₀ (T.map revEnd) = H (T.map origEnd) := by
    simp [H₀, single_self]
  refine ⟨pullW [⟨l.map revEnd, .coupon (show Box C [(F, true)] [(F, true)] from γ ▷ 𝟙_ C),
    r.map revEnd⟩] H₀, fun X => ?_, ?_⟩
  · obtain ⟨e, e', hbox⟩ := hleg X
    have key := pullW_revIso_coupon (s := legPair d X b) (t := [coendEnd F]) l r e e'
      (tO := [(F, true)]) (tN := [(F, true)]) rfl rfl (legBox j d (origColour (X, b)))
      (legBox j (b ^^ d) X ≫ γ ▷ 𝟙_ C) (by
        refine Eq.trans ?_ (hbox.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
        exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))))
      H₀ H hT
    have hO : pullW [legS j (l.map origEnd) (r.map origEnd) d (origColour (X, b))] H
        ((l ++ (legPair d X b ++ r)).map origEnd) = KO ((l ++ (legPair d X b ++ r)).map origEnd) :=
      eq_of_line_eq (by rw [List.map_append, List.map_append, ← e]) (hH _)
    have hN := (key.trans hO).trans (hK X).symm
    rw [cancel_epi] at hN
    have hline : (l ++ (legPair d X b ++ r)).map revEnd =
        l.map revEnd ++ (pairLine (b ^^ d) X X ++ r.map revEnd) := by
      rw [List.map_append, List.map_append, e']
    rw [pullW_run]
    refine Eq.trans (pullW_coupon_comp (l.map revEnd) (r.map revEnd) (t := [(F, true)])
      (u := [(F, true)]) (legBox j (b ^^ d) X) (γ ▷ 𝟙_ C) H₀).symm ?_
    exact eq_of_line_eq hline.symm hN
  · have key := pullW_revIso_coupon (s := []) (t := [coendEnd F]) l r (sO := []) (sN := []) rfl rfl
      (tO := [(F, true)]) (tN := [(F, true)]) rfl rfl (α ≫ (ρ_ F).inv)
      ((α ≫ (ρ_ F).inv) ≫ γ ▷ 𝟙_ C) ?_ H₀ H hT
    · refine Eq.trans (congrArg (_ ≫ ·) ?_) (key.trans rfl)
      rw [pullW_run]
      have hc := pullW_coupon_comp (l.map revEnd) (r.map revEnd) (s := []) (t := [(F, true)])
        (u := [(F, true)]) (α ≫ (ρ_ F).inv) (γ ▷ 𝟙_ C) H₀
      have hline : (l ++ ([] ++ r)).map revEnd = l.map revEnd ++ ([] ++ r.map revEnd) :=
        List.map_append
      exact eq_of_line_eq hline hc.symm
    · change (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) ≫ (α ≫ (ρ_ F).inv) ≫ 𝟙 (F ⊗ 𝟙_ C) ≫
          ((𝟙 F ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 F ⊗ₘ 𝟙 (𝟙_ C))) =
        𝟙 (𝟙_ C) ≫ ((α ≫ (ρ_ F).inv) ≫ γ ▷ 𝟙_ C) ≫ 𝟙 (F ⊗ 𝟙_ C)
      simp [reassoc_of% hγ]

end Lyubashenko.Contraction
