import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCriterion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamWeight

/-!
# Discs among the regions of a coloured surface

A disc on a circle at the top of the upper surface is a disc of the stack, so turning the colour
of that circle multiplies the value by `i`. A surface between states whose true atoms are sides of
seams, each closing up with its interval and joined to nothing, has a true disc at each seam, of
degree two.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.seamedColour_update`,
  `ClarkMorrisonWalker.DisorientedSurface.seamedColour_update_lower`,
  `ClarkMorrisonWalker.DisorientedSurface.seamedColour_stack_update`;
* `ClarkMorrisonWalker.disc_mem_regions_stateSurface`;
* `ClarkMorrisonWalker.hasWeight_stateSurface_of_discs`,
  `ClarkMorrisonWalker.card_pairingSeam`.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan

variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
/-- A component of one colour without dots counts `i` to its degree in the first colour. -/
theorem dottedColourValue_singleton (κ : A → Bool) {p : ComponentData A} {a : A}
    (ha : a ∈ p.boundary) (hκ : ∀ x ∈ p.boundary, κ x = κ a) (hd : p.dots = 0) :
    dottedColourValue κ {p} = if κ a = true then Complex.I ^ p.degree else 1 := by
  simp only [dottedColourValue, Multiset.map_singleton, colourValue, Multiset.prod_singleton,
    Multiset.sum_singleton, hd, pow_zero, mul_one]
  refine (congrArg GaussianInt.toComplex ((componentColourValue_of_mem κ
    (p := dropDots p) ha).trans (if_pos hκ))).trans
      ((ClarkMorrisonWalker.toComplex_colourWeight _ _).trans ?_)
  simp [dropDots, hd]

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan ComponentData Sum

variable {S T U : DisorientedSmoothing}

section disc

variable [IsEmpty S.Mark] [IsEmpty U.Mark] (f : DisorientedSurface S T)
  {g : DisorientedSurface T U} {u : U.Circle}

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- An outer atom that is a piece by itself, and in no other, is a region of the stack. -/
theorem singleton_mem_stack {g : DisorientedSurface T U}
    {a : SurfaceAtom S U (f.StackedSeam g)} {d : ℤ} {X : Multiset (ComponentData (f.StackAtom g))}
    (hsplit : stackPieces f g = ⟨{outerAtom f g a}, d, 0⟩ ::ₘ X)
    (hX : ∀ q ∈ X, outerAtom f g a ∉ q.boundary) :
    (⟨{a}, d, 0⟩ : ComponentData _) ∈ (f.stack g).regions := by
  set p : ComponentData (f.StackAtom g) := ⟨{outerAtom f g a}, d, 0⟩
  have hmem : p ∈ amalgamate (stackPieces f g) := by
    rw [hsplit, show amalgamate (p ::ₘ X) = insertComponent p (amalgamate X) from
      Multiset.foldr_cons _ _ _ _, insertComponent]
    have : (amalgamate X).filter (Meets p) = 0 := Multiset.filter_eq_nil.2 fun Q hQ hm => by
      obtain ⟨z, hz, hzQ⟩ := meets_iff.1 hm
      obtain rfl := Finset.mem_singleton.1 hz
      obtain ⟨q, hq, hzq⟩ := exists_mem_amalgamate_iff.1 ⟨Q, hQ, hzQ⟩
      exact hX q hq hzq
    rw [this, Multiset.sum_zero, add_zero]
    exact Multiset.mem_cons_self _ _
  refine Multiset.mem_map.2 ⟨p, hmem, ComponentData.ext (Finset.ext fun z => ?_) rfl rfl⟩
  rw [mem_comap_boundary]
  refine ⟨fun h => Finset.mem_singleton.2 ?_, fun h => ?_⟩
  · have e := Finset.mem_singleton.1 h
    rcases a with a | a | ⟨a, b⟩ <;> rcases z with z | z | ⟨z, b'⟩ <;>
      simp [outerAtom] at e <;> first | (subst e; rfl) | (obtain ⟨rfl, rfl⟩ := e; rfl)
  · rw [Finset.mem_singleton.1 h]
    exact Finset.mem_singleton_self _

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- A disc of the upper surface on a circle at the top is a disc of the stack. -/
theorem disc_mem_stack (hu : (⟨{inr (inl u)}, 4, 0⟩ : ComponentData _) ∈ g.regions) :
    (⟨{inr (inl u)}, 4, 0⟩ : ComponentData _) ∈ (f.stack g).regions := by
  obtain ⟨G, hG⟩ := Multiset.exists_cons_of_mem hu
  refine singleton_mem_stack f (X := f.regions.map (ComponentData.map (lowerAtom f g)) +
    G.map (ComponentData.map (upperAtom f g))) ?_ fun q hq hmem => ?_
  · simp only [stackPieces, hG, Multiset.map_cons, Multiset.add_cons]
    exact congrArg (· ::ₘ _) (ComponentData.ext (Finset.image_singleton _ _) rfl rfl)
  change inr (inr (inl u)) ∈ q.boundary at hmem
  rcases Multiset.mem_add.1 hq with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h <;>
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hmem
  · rcases a with a | a | a <;> simp [lowerAtom] at e
  · rcases a with a | a | a <;> simp [upperAtom] at e
    subst e
    have h₁ := g.countP_eq_one (inr (inl a))
    rw [hG, Multiset.countP_cons, if_pos (Finset.mem_singleton_self _)] at h₁
    exact Multiset.countP_eq_zero.1 (Nat.add_right_cancel (h₁.trans (Nat.zero_add 1).symm)) R hR ha

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- A disc of the lower surface on a circle at the bottom is a disc of the stack. -/
theorem disc_mem_stack_lower {f : DisorientedSurface S T} {v : S.Circle}
    (hv : (⟨{inl v}, 4, 0⟩ : ComponentData _) ∈ f.regions) (g : DisorientedSurface T U) :
    (⟨{inl v}, 4, 0⟩ : ComponentData _) ∈ (f.stack g).regions := by
  obtain ⟨G, hG⟩ := Multiset.exists_cons_of_mem hv
  refine singleton_mem_stack f (X := G.map (ComponentData.map (lowerAtom f g)) +
    g.regions.map (ComponentData.map (upperAtom f g))) ?_ fun q hq hmem => ?_
  · simp only [stackPieces, hG, Multiset.map_cons, Multiset.cons_add]
    exact congrArg (· ::ₘ _) (ComponentData.ext (Finset.image_singleton _ _) rfl rfl)
  change inl v ∈ q.boundary at hmem
  rcases Multiset.mem_add.1 hq with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h <;>
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hmem
  · rcases a with a | a | a <;> simp [lowerAtom] at e
    subst e
    have h₁ := f.countP_eq_one (inl a)
    rw [hG, Multiset.countP_cons, if_pos (Finset.mem_singleton_self _)] at h₁
    exact Multiset.countP_eq_zero.1 (Nat.add_right_cancel (h₁.trans (Nat.zero_add 1).symm)) R hR ha
  · rcases a with a | a | a <;> simp [upperAtom] at e

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- Turning the colour of the circle of a disc at the top to the first multiplies by `i`. -/
theorem seamedColour_update {h : DisorientedSurface S U}
    (hu : (⟨{inr (inl u)}, 4, 0⟩ : ComponentData _) ∈ h.regions)
    (x : S.Circle → Bool) (y : U.Circle → Bool) :
    h.seamedColour x (Function.update y u true) =
      Complex.I * h.seamedColour x (Function.update y u false) := by
  obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hu
  have hnot : ∀ q ∈ F, inr (inl u) ∉ q.boundary := fun q hq ha => by
    have h₁ := h.countP_eq_one (inr (inl u))
    rw [hF, Multiset.countP_cons, if_pos (Finset.mem_singleton_self _)] at h₁
    exact Multiset.countP_eq_zero.1 (Nat.add_right_cancel (h₁.trans (Nat.zero_add 1).symm)) q hq ha
  rw [seamedColour, seamedColour, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_left_comm]
  refine congrArg (seamSign c * ·) ?_
  have hreg : h.seamRegions = {⟨{inr (inl u)}, 1, 0⟩} +
      F.map fun p => (⟨p.boundary, p.degree / 4, p.dots⟩ : ComponentData _) := by
    rw [seamRegions, hF, Multiset.map_cons, Multiset.singleton_add]
    rfl
  have hdisc : ∀ b, dottedColourValue (sideColour x (Function.update y u b) c)
      {(⟨{inr (inl u)}, 1, 0⟩ : ComponentData (SurfaceAtom S U (h.Seam)))} =
      if b then Complex.I else 1 := fun b =>
    (dottedColourValue_singleton _ (Finset.mem_singleton_self _)
      (fun z hz => congrArg _ (Finset.mem_singleton.1 hz)) rfl).trans
        ((congrArg (fun v : Bool => if v = true then Complex.I ^ (1 : ℤ) else 1)
          (show sideColour x (Function.update y u b) c (inr (inl u)) = b from dif_pos rfl)).trans
            (by cases b <;> simp))
  rw [hreg, dottedColourValue_add, dottedColourValue_add]
  refine (congrArg (· * _) ((hdisc true).trans (if_pos rfl))).trans (Eq.trans ?_
    (congrArg (fun v => Complex.I * (v * _))
      ((hdisc false).trans (if_neg Bool.false_ne_true))).symm)
  rw [one_mul]
  refine congrArg (Complex.I * ·) ?_
  simp only [dottedColourValue, colourValue, Multiset.map_map]
  refine congrArg (fun v => GaussianInt.toComplex v * _)
    (congrArg Multiset.prod (Multiset.map_congr rfl fun q hq => ?_))
  simp only [Function.comp_apply, componentColourValue, dropDots]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine propext (forall₂_congr fun a ha => ?_)
  rcases a with a | a | a <;> try rfl
  have : a ≠ u := fun e => hnot q hq (e ▸ ha)
  have e : ∀ v, sideColour x (Function.update y u v) c (inr (inl a)) = y a := fun v =>
    dif_neg this
  rw [e, e]

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- So at the top of a stack. -/
theorem seamedColour_stack_update (hu : (⟨{inr (inl u)}, 4, 0⟩ : ComponentData _) ∈ g.regions)
    (x : S.Circle → Bool) (y : U.Circle → Bool) :
    (f.stack g).seamedColour x (Function.update y u true) =
      Complex.I * (f.stack g).seamedColour x (Function.update y u false) :=
  seamedColour_update (disc_mem_stack f hu) x y

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
/-- And likewise for a disc at the bottom. -/
theorem seamedColour_update_lower {h : DisorientedSurface S U} {v : S.Circle}
    (hv : (⟨{inl v}, 4, 0⟩ : ComponentData _) ∈ h.regions)
    (x : S.Circle → Bool) (y : U.Circle → Bool) :
    h.seamedColour (Function.update x v true) y =
      Complex.I * h.seamedColour (Function.update x v false) y := by
  rw [← seamedColour_reverse h, ← seamedColour_reverse h]
  exact seamedColour_update (h := h.reverse) (Multiset.mem_map.2
    ⟨_, hv, ComponentData.ext (Finset.image_singleton _ _) rfl rfl⟩) y _

end disc

end Canon.ClarkMorrisonWalker.DisorientedSurface

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- A surface between states has a seam for each disoriented crossing of its ends. -/
theorem card_pairingSeam :
    Fintype.card (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) =
      Fintype.card {c // IsDisorientedAt D B c} + Fintype.card {c // IsDisorientedAt D' B' c} := by
  refine (Fintype.card_congr ?_).trans Fintype.card_sum
  exact
    { toFun := fun z => Sum.map Prod.fst Prod.fst z.1
      invFun := Sum.elim (fun c => ⟨inl (c, true), rfl⟩) fun c => ⟨inr (c, false), rfl⟩
      left_inv := by
        rintro ⟨⟨c, b⟩ | ⟨c, b⟩, h⟩
        · obtain rfl : b = true := h
          rfl
        · cases b
          · rfl
          · exact absurd h Bool.false_ne_true
      right_inv := by rintro (c | c) <;> rfl }

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate}
  {join : EndPoint D D' → EndPoint D D' → Prop}
  {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
  {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}

/-- **A true disc at each seam.** If the true atoms are sides of seams that close up with their
intervals and no joined point lies on a true cell, the true degree is twice the number of seams. -/
theorem hasWeight_stateSurface_of_discs (hcol : (stateSurface hm join).IsColouredBy cS cT)
    (hS : ∀ s, cS (inl s) = false) (hT : ∀ s, cT (inl s) = false)
    (hint : ∀ (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')),
      Sum.elim cS cT (Sum.map (fun m => inr (m, x.2)) (fun m => inr (m, x.2)) x.1) = true →
        sideAtom hm.seamOf (boundaryInterval _ _ x) = sideAtom hm.seamOf x)
    (hjoin : ∀ p q, join p q → ∀ a, (EndLiesOn B B' p a ∨ EndLiesOn B B' q a) →
      Sum.elim cS cT a = false) :
    (stateSurface hm join).HasWeight cS cT 1
      (2 * Fintype.card (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B'))) := by
  obtain ⟨c, hc, hcS, hcT⟩ := hcol
  refine ⟨c, hc, hcS, hcT, ?_, ?_⟩
  · rw [show (stateSurface hm join).closedSeams = ∅ from Finset.filter_eq_empty_iff.2 fun z _ hz =>
      hz z.1 ((hm.seamOf_eq_iff _ _).2 (.inl rfl)), Finset.prod_empty]
  set col := atomColour cS cT c
  have hcell : ∀ a, col (endAtom B B' hm.seamOf a) = Sum.elim cS cT a := by
    rintro ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, hcS m s, rfl, hcT m s]
  set link := fun u v => ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧ EndLiesOn B B' q b ∧
    endAtom B B' hm.seamOf a = u ∧ endAtom B B' hm.seamOf b = v
  -- nothing leads away from a true atom
  have hside : ∀ x : BoundarySide _ _, col (sideAtom hm.seamOf x) = true →
      sideAtom hm.seamOf (boundaryInterval _ _ x) = sideAtom hm.seamOf x := by
    rintro ⟨m | m, b⟩ hx
    exacts [hint _ ((hcS m b).symm.trans hx), hint _ ((hcT m b).symm.trans hx)]
  have hstep : ∀ u v, (IntervalStep hm.seamOf u v ∨ link u v) →
      col u = true ∨ col v = true → u = v := by
    rintro u v (⟨x, rfl, rfl⟩ | ⟨p, q, a, b, hpq, hp, hq, rfl, rfl⟩) h
    · rcases h with h | h
      · exact (hside x h).symm
      · have := hside _ h
        rw [boundaryInterval_boundaryInterval] at this
        exact this
    · rcases h with h | h
      · exact absurd ((hjoin p q hpq a (.inl hp)).symm.trans ((hcell a).symm.trans h))
          Bool.false_ne_true
      · exact absurd ((hjoin p q hpq b (.inr hq)).symm.trans ((hcell b).symm.trans h))
          Bool.false_ne_true
  have hgen : ∀ u v, Relation.EqvGen (fun u v => IntervalStep hm.seamOf u v ∨ link u v) u v →
      col u = true ∨ col v = true → u = v := by
    intro u v h
    induction h with
    | rel u v h => exact hstep u v h
    | refl u => exact fun _ => rfl
    | symm u v _ ih => exact fun h => (ih h.symm).symm
    | trans u v w _ _ ih₁ ih₂ =>
      rintro (h | h)
      · obtain rfl := ih₁ (.inl h)
        exact ih₂ (.inl h)
      · obtain rfl := ih₂ (.inr h)
        exact ih₁ (.inr h)
  have hpiece : ∀ u, col u = true → linkPiece hm.seamOf link u = {u} := fun u hu => by
    ext v
    refine ⟨fun h => Finset.mem_singleton.2 (hgen u v (Finset.mem_filter.1 h).2 (.inl hu)).symm,
      fun h => ?_⟩
    obtain rfl := Finset.mem_singleton.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩
  -- a true atom is a disc of degree two
  have hseam : ∀ u, col u = true → ∃ z, u = inr (inr (z, c z)) := by
    rintro (s | s | ⟨z, b⟩) hu
    · exact absurd ((hS s).symm.trans hu) Bool.false_ne_true
    · exact absurd ((hT s).symm.trans hu) Bool.false_ne_true
    · refine ⟨z, ?_⟩
      revert hu
      cases hz : c z <;> cases b <;> simp [col, atomColour, hz]
  set piece := linkPiece hm.seamOf link
  have hmem : ∀ (u v : SurfaceAtom _ _ _), col u = true → (piece v = piece u ↔ v = u) :=
    fun u v hu => ⟨fun h => by
      have : v ∈ piece v := Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩
      rw [h, hpiece u hu] at this
      exact Finset.mem_singleton.1 this, congrArg _⟩
  show trueDegree col ((Finset.univ.image piece).val.map _) = _
  rw [trueDegree]
  refine (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans ?_
  have hatom : ∀ z, col (inr (inr (z, c z))) = true := fun z => by
    show (bif c z then c z else !c z) = true
    cases c z <;> rfl
  let σ := fun z => piece (inr (inr (z, c z)))
  refine (Finset.sum_eq_multiset_sum _ _).symm.trans ((Finset.sum_subset
    (s₁ := Finset.univ.image σ) ?_ ?_).symm.trans ((Finset.sum_image ?_).trans
      ((Finset.sum_congr (g := fun _ => (2 : ℤ)) rfl fun z _ => ?_).trans ?_)))
  · intro K hK
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro K _ hK
    refine if_neg ?_
    rintro ⟨a, ha, hat⟩
    obtain ⟨z, rfl⟩ := hseam a hat
    exact hK (Finset.mem_image.2 ⟨z, Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩)
  · intro z _ z' _ h
    exact congrArg Prod.fst (inr_injective (inr_injective ((hmem _ _ (hatom z')).1 h)))
  rotate_left
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  set u : SurfaceAtom _ _ _ := inr (inr (z, c z))
  have hu : col u = true := hatom z
  refine (if_pos ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hu⟩).trans ?_
  have hne : ((z.1, c z) : BoundarySide _ _) ≠ (mate z.1, c z) := fun e => by
    have := hm.2 z.1
    rw [← show z.1 = mate z.1 from congrArg Prod.fst e, z.2] at this
    exact Bool.noConfusion this
  refine (congrArg₂ (fun m n : ℕ => 4 * (2 - (m : ℤ)) - (n : ℤ))
    (Finset.card_eq_one.2 ⟨boundaryCurve hm.seamOf u, Finset.ext fun K => ?_⟩)
    ((congrArg Finset.card (Finset.ext (s₂ := Finset.cons ((z.1, c z) : BoundarySide _ _)
      {(mate z.1, c z)} fun h => hne (Finset.mem_singleton.1 h)) fun ⟨m, b⟩ => ?_)).trans
        ((Finset.card_cons _).trans (congrArg (· + 1) (Finset.card_singleton _))))).trans
          (by norm_num)
  · rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 h
      rw [(hmem u v hu).1 (Finset.mem_filter.1 hv).2]
    · rintro rfl
      exact (@Finset.mem_image _ _ (_) _ _ _).2
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · constructor
    · intro h
      replace h := (Finset.mem_filter.1 h).2
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (inr_injective (inr_injective ((hmem u _ hu).1 h)))
      exact Finset.mem_cons.2 (((hm.seamOf_eq_iff _ _).1 h₁).imp (congrArg (·, c z))
        fun e => Finset.mem_singleton.2 (congrArg (·, c z) e))
    · intro h
      replace h := (Finset.mem_cons.1 h).imp id Finset.mem_singleton.1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg piece
        (congrArg (fun v => inr (inr v)) (Prod.ext ?_ ?_))⟩
      · exact (hm.seamOf_eq_iff _ _).2 (h.imp (congrArg Prod.fst) (congrArg Prod.fst))
      · exact h.elim (congrArg Prod.snd) (congrArg Prod.snd)

/-- A circle at the top with no joined point is a disc. -/
theorem disc_mem_regions_stateSurface {s : (disorientedSmoothing D' B').Circle}
    (hs : ∀ p q, join p q → ¬EndLiesOn B B' p (inr (inl s)) ∧ ¬EndLiesOn B B' q (inr (inl s))) :
    (⟨{inr (inl s)}, 4, 0⟩ : ComponentData (SurfaceAtom (disorientedSmoothing D B)
      (disorientedSmoothing D' B') (stateSurface hm join).Seam)) ∈
        (stateSurface hm join).regions := by
  set link := fun u v => ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧ EndLiesOn B B' q b ∧
    endAtom B B' hm.seamOf a = u ∧ endAtom B B' hm.seamOf b = v
  set u : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
    (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) := inr (inl s)
  have hcirc : ∀ a, endAtom B B' hm.seamOf a = u → a = inr (inl s) := by
    rintro ((_ | _) | (t | _)) e <;> simp [endAtom, u] at e
    exact congrArg (fun v => inr (inl v)) e
  have hgen : ∀ v w, Relation.EqvGen (fun v w => IntervalStep hm.seamOf v w ∨ link v w) v w →
      (v = u ↔ w = u) := by
    intro v w h
    induction h with
    | rel v w h =>
      refine iff_of_false ?_ ?_ <;>
        rcases h with ⟨x, rfl, rfl⟩ | ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩ <;> intro e
      all_goals first
        | exact Sum.inr_ne_inl (inr_injective e)
        | exact (hs p q hpq).1 (hcirc _ e ▸ ha)
        | exact (hs p q hpq).2 (hcirc _ e ▸ hb)
    | refl v => exact Iff.rfl
    | symm v w _ ih => exact ih.symm
    | trans v w z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  set piece := linkPiece hm.seamOf link
  have hmem : ∀ v, piece v = piece u ↔ v = u := fun v => ⟨fun h => by
    have : v ∈ piece u := h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩
    exact (hgen _ _ (Finset.mem_filter.1 this).2).1 rfl, congrArg _⟩
  refine Multiset.mem_map.2 ⟨piece u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    ComponentData.ext (Finset.ext fun v => ?_) ?_ rfl⟩
  · exact ⟨fun h => Finset.mem_singleton.2 ((hmem v).1 (Finset.mem_filter.1 h).2),
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem v).2 (Finset.mem_singleton.1 h)⟩⟩
  refine (congrArg₂ (fun m n : ℕ => 4 * (2 - (m : ℤ)) - (n : ℤ))
    (Finset.card_eq_one.2 ⟨boundaryCurve hm.seamOf u, Finset.ext fun K => ?_⟩)
    (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h =>
      Sum.inr_ne_inl (inr_injective ((hmem _).1 h))))).trans (by norm_num)
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 h
    rw [(hmem v).1 (Finset.mem_filter.1 hv).2]
  · rintro rfl
    exact (@Finset.mem_image _ _ (_) _ _ _).2
      ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩

end Canon.ClarkMorrisonWalker

end
