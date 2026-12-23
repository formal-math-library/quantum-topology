import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CrossingStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.KinkEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.VerticalRegions

/-!
# Surfaces that are vertical at a crossing commute with its saddle

Let the seams of two surfaces agree off a crossing and run straight up at it, where the ends of
the first are oriented and those of the second disoriented, and let their Euler characteristics
agree. Then following either by the saddle above is the saddle below followed by the other.

## Main results

* `Canon.ClarkMorrisonWalker.IsVerticalChange.stateHom_comp_edge`,
  `Canon.ClarkMorrisonWalker.IsVerticalChange.stateHom_comp_edge_symm`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum Relation DisorientedSurface CategoryTheory

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

theorem markKey_injective : Function.Injective (markKey (B := B) (B' := B')) := by
  rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩) (⟨⟨c', hc'⟩, t'⟩ | ⟨⟨c', hc'⟩, t'⟩) e <;>
    simp only [markKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at e
  all_goals
    obtain ⟨rfl, rfl⟩ := e
    rfl

/-- Weights with the same sum on each class give the same surface on points. -/
theorem IsPointSurface.of_classWeight_eq {E : Type} [Fintype E]
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
    {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w w' : E → ℤ}
    (h : IsPointSurface Y p q j w) (e : ∀ K, classWeight j w' K = classWeight j w K) :
    IsPointSurface Y p q j w' := by
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  refine ⟨h.seamOf_surjective, h.exists_lower, h.exists_upper, h.exists_end,
    fun u hu => (e _).trans (h.weight_eq_zero u hu), L, hL, ?_⟩
  rwa [show classWeight j w' = classWeight j w from funext e]

variable (D D') in
/-- A diagram is carried to itself on the points of both diagrams that are its own. -/
theorem isCarried_lowerEnd :
    IsCarried (D := D) (D' := D) (Equiv.refl _) (lowerEnd (D := D) (D' := D')) lowerEnd
      fun x => (inl (.inl x) : EndPoint D D') where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq e x := by cases e <;> simp [lowerEnd]
  upper_eq e x := by cases e <;> simp [lowerEnd]
  existsUnique_lower P := ⟨inl P, rfl, fun e he => by cases e <;> simp_all [lowerEnd]⟩
  existsUnique_upper P := ⟨inl P, rfl, fun e he => by cases e <;> simp_all [lowerEnd]⟩

variable (D D') in
/-- The same for the upper diagram. -/
theorem isCarried_upperEnd :
    IsCarried (D := D') (D' := D') (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd
      fun x => (inr (.inl x) : EndPoint D D') where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq e x := by cases e <;> simp [upperEnd]
  upper_eq e x := by cases e <;> simp [upperEnd]
  existsUnique_lower P := ⟨inr P, rfl, fun e he => by cases e <;> simp_all [upperEnd]⟩
  existsUnique_upper P := ⟨inr P, rfl, fun e he => by cases e <;> simp_all [upperEnd]⟩

variable {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
  {join : EndPoint D D' → EndPoint D D' → Prop} {B₀ B₁ : Finset (Fin D.numCrossings)}
  {B₀' B₁' : Finset (Fin D'.numCrossings)}
  {mate₀ : StateMark D B₀ ⊕ StateMark D' B₀' → StateMark D B₀ ⊕ StateMark D' B₀'}
  {mate₁ : StateMark D B₁ ⊕ StateMark D' B₁' → StateMark D B₁ ⊕ StateMark D' B₁'}

/-- The saddle at one crossing: no crossing of the lower end but it changes. -/
theorem carriedStrands_eq_of_mono {E : Type} {slot : Fin D.numCrossings × Fin 4 → E}
    (hmono : ∀ c, IsDisorientedAt D B₀ c → IsDisorientedAt D B₁ c) :
    carriedStrands slot (fun c => IsDisorientedAt D B₀ c ∧ IsDisorientedAt D B₁ c) =
        carriedStrands slot (IsDisorientedAt D B₀) ∧
      carriedStrands slot (fun c => IsDisorientedAt D B₁ c ∧ IsDisorientedAt D B₀ c) =
        carriedStrands slot (IsDisorientedAt D B₀) :=
  ⟨congrArg _ (funext fun c => propext ⟨And.left, fun h => ⟨h, hmono c h⟩⟩),
    congrArg _ (funext fun c => propext ⟨And.right, fun h => ⟨hmono c h, h⟩⟩)⟩

namespace IsVerticalChange

variable (h : IsVerticalChange x y join mate₀ mate₁)
include h

theorem regionPoints_sup_lower :
    carriedStrands (fun z => (inl (.inl z) : EndPoint D D')) (IsDisorientedAt D B₀) ≤
        regionPoints B₀ B₀' (seamJoin mate₀ join) ∧
      carriedStrands (fun z => (inl (.inl z) : EndPoint D D')) (IsDisorientedAt D B₀) ⊔
          regionPoints B₁ B₁' (seamJoin mate₁ join) =
        regionPoints B₀ B₀' (seamJoin mate₀ join) := by
  have hle : carriedStrands (fun z => (inl (.inl z) : EndPoint D D')) (IsDisorientedAt D B₀) ≤
      regionPoints B₀ B₀' (seamJoin mate₀ join) :=
    carriedStrands_le_iff.2 (regionPoints_le_iff.1 le_rfl).1
  refine ⟨hle, le_antisymm (sup_le hle h.regionPoints_le) ?_⟩
  rw [h.regionPoints_eq]
  refine sup_le le_sup_right fun u v huv => ?_
  induction huv with
  | rel u v huv =>
    obtain ⟨k, rfl, rfl⟩ := huv
    exact (le_sup_left : carriedStrands (fun z => (inl (.inl z) : EndPoint D D'))
      (IsDisorientedAt D B₀) ≤ _) ((carriedStrands_le_iff.1 le_rfl).2 (x, k) h.not_lower)
  | refl u => exact Setoid.refl' _ u
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'

theorem regionPoints_sup_upper :
    carriedStrands (fun z => (inr (.inl z) : EndPoint D D')) (IsDisorientedAt D' B₀') ≤
        regionPoints B₀ B₀' (seamJoin mate₀ join) ∧
      regionPoints B₁ B₁' (seamJoin mate₁ join) ⊔
          carriedStrands (fun z => (inr (.inl z) : EndPoint D D')) (IsDisorientedAt D' B₀') =
        regionPoints B₀ B₀' (seamJoin mate₀ join) := by
  have hle : carriedStrands (fun z => (inr (.inl z) : EndPoint D D')) (IsDisorientedAt D' B₀') ≤
      regionPoints B₀ B₀' (seamJoin mate₀ join) :=
    carriedStrands_le_iff.2 (regionPoints_le_iff.1 le_rfl).2.1
  refine ⟨hle, le_antisymm (sup_le h.regionPoints_le hle) ?_⟩
  rw [h.regionPoints_eq]
  refine sup_le le_sup_left fun u v huv => ?_
  induction huv with
  | rel u v huv =>
    obtain ⟨k, rfl, rfl⟩ := huv
    obtain ⟨-, -, -, -, -, -, hop, -⟩ := exists_orientedPairs h.isPositive_eq
    have hJ := (le_sup_left : regionPoints B₁ B₁' (seamJoin mate₁ join) ≤
      regionPoints B₁ B₁' (seamJoin mate₁ join) ⊔
        carriedStrands (fun z => (inr (.inl z) : EndPoint D D')) (IsDisorientedAt D' B₀'))
    have hk := (le_sup_right : carriedStrands (fun z => (inr (.inl z) : EndPoint D D'))
      (IsDisorientedAt D' B₀') ≤ regionPoints B₁ B₁' (seamJoin mate₁ join) ⊔ _)
      ((carriedStrands_le_iff.1 le_rfl).2 (y, k) h.not_upper)
    rw [hop] at hk
    exact Setoid.trans' _ (hJ (h.regionPoints_lower_upper k))
      (Setoid.trans' _ hk (Setoid.symm' _ (hJ (h.regionPoints_lower_upper _))))
  | refl u => exact Setoid.refl' _ u
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Both saddles have weight minus one at each slot of the crossing. -/
theorem classWeight_edge (K : Quotient (regionPoints B₀ B₀' (seamJoin mate₀ join))) :
    (classWeight _ (cylinderWeight (Equiv.refl _) (lowerEnd (D := D) (D' := D')) lowerEnd B₀ B₁)
        K =
      classWeight _ (cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₀' B₁')
        K) ∧
    cylinderWeight (Equiv.refl _) (lowerEnd (D := D) (D' := D')) lowerEnd B₁ B₀ =
      cylinderWeight (Equiv.refl _) (lowerEnd (D := D) (D' := D')) lowerEnd B₀ B₁ ∧
    cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₁' B₀' =
      cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₀' B₁' := by
  refine ⟨?_, funext fun e => ?_, funext fun e => ?_⟩
  · have hl : ∀ e, cylinderWeight (Equiv.refl _) (lowerEnd (D := D) (D' := D')) lowerEnd B₀ B₁ e =
        if ∃ k, e = inl (.inl (x, k)) then -1 else 0 := by
      rintro ((⟨c, k⟩ | i) | Q) <;> try simp [cylinderWeight, lowerEnd]
      by_cases e : c = x
      · simp [e, h.lower, h.not_lower]
      · simp [h.lower_iff c e, e]
    have hr : ∀ e, cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₀' B₁' e =
        if ∃ k, e = inr (.inl (y, k)) then -1 else 0 := by
      rintro (P | (⟨c, k⟩ | i)) <;> try simp [cylinderWeight, upperEnd]
      by_cases e : c = y
      · simp [e, h.upper, h.not_upper]
      · simp [h.upper_iff c e, e]
    have hjoin : ∀ k, regionPoints B₀ B₀' (seamJoin mate₀ join) (inl (.inl (x, k)))
        (inr (.inl (y, k))) := fun k => h.regionPoints_le (h.regionPoints_lower_upper k)
    simp only [classWeight, hl, hr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const]
    refine congrArg (· • (-1 : ℤ)) (Finset.card_bij'
      (fun e _ => Sum.elim (Sum.elim (fun z => inr (.inl (y, z.2))) fun i => inl (.inr i)) inr e)
      (fun e _ => Sum.elim inl (Sum.elim (fun z => inl (.inl (x, z.2))) fun i => inr (.inr i)) e)
      ?_ ?_ ?_ ?_)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨he, k, rfl⟩ := he
      exact ⟨(Quotient.sound (Setoid.symm' _ (hjoin k))).trans he, k, rfl⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨he, k, rfl⟩ := he
      exact ⟨(Quotient.sound (hjoin k)).trans he, k, rfl⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨-, k, rfl⟩ := he
      rfl
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨-, k, rfl⟩ := he
      rfl
  · rcases e with (z | i) | Q <;> simp only [cylinderWeight, lowerEnd, Sum.getLeft?_inl,
      Sum.getLeft?_inr, Equiv.refl_apply]
    exact if_congr iff_comm rfl rfl
  · rcases e with P | (z | i) <;> simp only [cylinderWeight, upperEnd, Sum.getRight?_inl,
      Sum.getRight?_inr, Equiv.refl_apply]
    exact if_congr iff_comm rfl rfl

end IsVerticalChange

section seams

variable {S T U : DisorientedSmoothing} {f : DisorientedSurface S T} {g : DisorientedSurface T U}

/-- Seams of a stack have ends if those through the middle do. -/
theorem surjective_stackedSeamOf_of_middle (hf : Surjective f.seamOf) (hg : Surjective g.seamOf)
    (h : ∀ n, ∃ o, stackedSeamAt f g (inl (inr n)) = stackedSeamOf f g o) :
    Surjective (stackedSeamOf f g) := by
  intro z
  induction z using Quot.ind with | mk z => ?_
  rcases z with z | z
  · obtain ⟨m | m, rfl⟩ := hf z
    · exact ⟨inl m, rfl⟩
    · obtain ⟨o, ho⟩ := h m
      exact ⟨o, ho.symm⟩
  · obtain ⟨m | m, rfl⟩ := hg z
    · obtain ⟨o, ho⟩ := h m
      exact ⟨o, ho.symm.trans (stackedSeamAt_otherCopy f g (inl (inr m))).symm⟩
    · exact ⟨inr m, rfl⟩

end seams

/-- Stacks whose seams pair the same marks at the ends have the same seams there. -/
theorem seamOf_iff_of_partners
    {B'' : Finset (Fin D'.numCrossings)} {C : Finset (Fin D.numCrossings)}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    {g : DisorientedSurface (disorientedSmoothing D' B') (disorientedSmoothing D' B'')}
    {f' : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D C)}
    {g' : DisorientedSurface (disorientedSmoothing D C) (disorientedSmoothing D' B'')}
    (K : StateMark D B ⊕ StateMark D' B'' → (Fin D.numCrossings ⊕ Fin D'.numCrossings) × Bool)
    (hK : ∀ o, K o ≠ markKey o)
    (hl : ∀ o, ∃ o', markKey o' = K o ∧ stackedSeamOf f g o = stackedSeamOf f g o')
    (hr : ∀ o, ∃ o', markKey o' = K o ∧ stackedSeamOf f' g' o = stackedSeamOf f' g' o')
    (o o₁ : StateMark D B ⊕ StateMark D' B'') :
    (f.stack g).seamOf o = (f.stack g).seamOf o₁ ↔
      (f'.stack g').seamOf o = (f'.stack g').seamOf o₁ := by
  refine seamOf_iff_of_mate (Y := f.stack g) (Y' := f'.stack g') (fun m => ?_) o o₁
  obtain ⟨a, ha, ea⟩ := hl m
  obtain ⟨b, hb, eb⟩ := hr m
  have na : a ≠ m := fun e => hK m (ha.symm.trans (congrArg markKey e))
  have nb : b ≠ m := fun e => hK m (hb.symm.trans (congrArg markKey e))
  have e₁ := ((((f.stack g).seamOf_eq_iff).1 ea.symm).resolve_left na).symm
  have e₂ := ((((f'.stack g').seamOf_eq_iff).1 eb.symm).resolve_left nb).symm
  exact e₁.trans ((markKey_injective (ha.trans hb.symm)).trans e₂.symm)

/-- Weights realise any numbers on classes. -/
theorem exists_classWeight_eq {E : Type} [Fintype E] (j : Setoid E) (d : Quotient j → ℤ) :
    ∃ w : E → ℤ, ∀ K, classWeight j w K = d K := by
  refine ⟨fun z => if z = (Quotient.mk j z).out then d (Quotient.mk j z) else 0, fun K => ?_⟩
  rw [classWeight, Finset.sum_eq_single K.out (fun z hz hne => ?_) fun hn => ?_]
  · simp only [Quotient.out_eq, if_true]
  · rw [Finset.mem_filter] at hz
    simp only [hz.2]
    exact if_neg hne
  · exact absurd (show K.out ∈ _ from Finset.mem_filter.2 ⟨Finset.mem_univ _, K.out_eq⟩) hn

/-- Degrees of a class add. -/
theorem classWeight_add {E : Type} [Fintype E] {j : Setoid E} (w w' : E → ℤ) (K : Quotient j) :
    classWeight j (w + w') K = classWeight j w K + classWeight j w' K :=
  Finset.sum_add_distrib

theorem markKey_mate_ne
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (o : StateMark D B ⊕ StateMark D' B') : markKey (mate o) ≠ markKey o := fun e => by
  have h' := h.2 o
  rw [markKey_injective e] at h'
  simp at h'

namespace IsVerticalChange

variable (h : IsVerticalChange x y join mate₀ mate₁)
include h

/-- Into the disoriented end, seen at the second surface. -/
def keyUp (o : StateMark D B₀ ⊕ StateMark D' B₁') :
    (Fin D.numCrossings ⊕ Fin D'.numCrossings) × Bool :=
  if (markKey o).1 = inr y then (inr y, !(markKey o).2)
  else markKey (mate₁ (Sum.map (fun m => (⟨m.1.1, h.mono_lower m.1.2⟩, m.2)) id o))

/-- Out of the disoriented end, seen at the second surface. -/
def keyDown (o : StateMark D B₁ ⊕ StateMark D' B₀') :
    (Fin D.numCrossings ⊕ Fin D'.numCrossings) × Bool :=
  if (markKey o).1 = inl x then (inl x, !(markKey o).2)
  else markKey (mate₁ (Sum.map id (fun m => (⟨m.1.1, h.mono_upper m.1.2⟩, m.2)) o))

theorem keyUp_ne (o) : h.keyUp o ≠ markKey o := by
  unfold keyUp
  split
  · intro e
    have := congrArg Prod.snd e
    simp at this
  · rcases o with m | m <;> exact fun e => markKey_mate_ne h.pairing₁ _ e

theorem keyDown_ne (o) : h.keyDown o ≠ markKey o := by
  unfold keyDown
  split
  · intro e
    have := congrArg Prod.snd e
    simp at this
  · rcases o with m | m <;> exact fun e => markKey_mate_ne h.pairing₁ _ e

theorem mate_vertical_symm (t : Bool) : mate₁ (inr (⟨y, h.upper⟩, t)) = inl (⟨x, h.lower⟩, t) :=
  (congrArg mate₁ (h.mate_vertical t)).symm.trans (h.pairing₁.1 _)

/-- A seam off the crossing stays off it. -/
theorem ne_of_mate_eq {c : StateMark D B₁ ⊕ StateMark D' B₁'}
    (hc : (markKey c).1 ≠ inl x ∧ (markKey c).1 ≠ inr y) :
    (markKey (mate₁ c)).1 ≠ inl x ∧ (markKey (mate₁ c)).1 ≠ inr y := by
  constructor <;> intro e <;> rcases hm : mate₁ c with ⟨⟨d, hd⟩, t⟩ | ⟨⟨d, hd⟩, t⟩ <;>
    rw [hm] at e <;> simp [markKey] at e <;> subst e
  · have := (h.pairing₁.1 c).symm.trans ((congrArg mate₁ hm).trans (h.mate_vertical t))
    exact hc.2 (by rw [this]; rfl)
  · have := (h.pairing₁.1 c).symm.trans ((congrArg mate₁ hm).trans (h.mate_vertical_symm t))
    exact hc.1 (by rw [this]; rfl)

theorem seams_up :
    ((∀ n, ∃ o, stackedSeamAt (stateSurface h.pairing₀ join)
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀' B₁') (samePoint D'))
          (inl (inr n)) = stackedSeamOf _ _ o) ∧
      ∀ o, ∃ o', markKey o' = h.keyUp o ∧ stackedSeamOf (stateSurface h.pairing₀ join)
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀' B₁') (samePoint D')) o =
          stackedSeamOf _ _ o') ∧
    (∀ n, ∃ o, stackedSeamAt
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀ B₁) (samePoint D))
        (stateSurface h.pairing₁ join) (inl (inr n)) = stackedSeamOf _ _ o) ∧
      ∀ o, ∃ o', markKey o' = h.keyUp o ∧ stackedSeamOf
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀ B₁) (samePoint D))
        (stateSurface h.pairing₁ join) o = stackedSeamOf _ _ o' := by
  set f := stateSurface h.pairing₀ join
  set g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀' B₁') (samePoint D')
  set f' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₀ B₁) (samePoint D)
  set g' := stateSurface h.pairing₁ join
  -- above the first surface every seam goes on up, below the second on down
  have up : ∀ (c : Fin D'.numCrossings) (hc : IsDisorientedAt D' B₀' c) (t : Bool),
      stackedSeamAt f g (inl (inr (⟨c, hc⟩, t))) =
        stackedSeamOf f g (inr (⟨c, h.mono_upper hc⟩, t)) := fun c hc t =>
    (stackedSeamAt_otherCopy f g _).symm.trans (stackedSeamAt_mate_upper ((mate_stateSurface _ _
      _).trans (crossingMate_inl_of_dis (σ := Equiv.refl _) hc (h.mono_upper hc) t)))
  have down : ∀ (c : Fin D.numCrossings) (hc : IsDisorientedAt D B₀ c) (t : Bool),
      stackedSeamOf f' g' (inl (⟨c, hc⟩, t)) =
        stackedSeamAt f' g' (inr (inl (⟨c, h.mono_lower hc⟩, t))) := fun c hc t =>
    (stackedSeamAt_mate_lower ((mate_stateSurface _ _ _).trans
      (crossingMate_inl_of_dis (σ := Equiv.refl _) hc (h.mono_lower hc) t))).trans
      (stackedSeamAt_otherCopy f' g' (inl (inr (⟨c, h.mono_lower hc⟩, t)))).symm
  have hf : ∀ (a : StateMark D B₀ ⊕ StateMark D' B₀'),
      stackedSeamAt f g (inl a) = stackedSeamAt f g (inl (mate₀ a)) := fun a =>
    stackedSeamAt_mate_lower (mate_stateSurface _ _ a)
  have hg : ∀ (a : StateMark D B₁ ⊕ StateMark D' B₁'),
      stackedSeamAt f' g' (inr a) = stackedSeamAt f' g' (inr (mate₁ a)) := fun a =>
    stackedSeamAt_mate_upper (mate_stateSurface _ _ a)
  refine ⟨⟨fun ⟨⟨c, hc⟩, t⟩ => ⟨_, up c hc t⟩, ?_⟩, ?_, ?_⟩
  · intro o
    have low : ∀ (a : StateMark D B₀ ⊕ StateMark D' B₀'),
        ∃ o', markKey o' = markKey (mate₀ a) ∧
          stackedSeamAt f g (inl a) = stackedSeamOf f g o' := by
      intro a
      rw [hf a]
      rcases mate₀ a with n | ⟨⟨c, hc⟩, t⟩
      exacts [⟨inl n, rfl, rfl⟩, ⟨_, rfl, up c hc t⟩]
    rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · obtain ⟨o', e, e'⟩ := low (inl (⟨c, hc⟩, t))
      refine ⟨o', ?_, e'⟩
      rw [keyUp, if_neg (by simp [markKey]), e]
      exact h.mate_eq _ _ rfl
    · by_cases e : c = y
      · subst e
        refine ⟨inr (⟨c, hc⟩, !t), by simp [keyUp, markKey], ?_⟩
        exact stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
          (crossingMate_inr_of_not (σ := Equiv.refl _) hc h.not_upper t))
      · obtain ⟨o', e₁, e₂⟩ := low (inr (⟨c, (h.upper_iff c e).2 hc⟩, t))
        refine ⟨o', ?_, (up c ((h.upper_iff c e).2 hc) t).symm.trans e₂⟩
        rw [keyUp, if_neg (by simp [markKey, e]), e₁]
        exact h.mate_eq _ _ rfl
  · rintro ⟨⟨c, hc⟩, t⟩
    by_cases e : c = x
    · subst e
      refine ⟨inr (⟨y, h.upper⟩, t), (stackedSeamAt_otherCopy f' g' _).symm.trans ?_⟩
      exact (hg _).trans (congrArg (fun z => stackedSeamAt f' g' (inr z)) (h.mate_vertical t))
    · exact ⟨_, ((down c ((h.lower_iff c e).2 hc) t).trans
        (stackedSeamAt_otherCopy f' g' (inl (inr (⟨c, hc⟩, t))))).symm⟩
  · intro o
    have high : ∀ (a : StateMark D B₁ ⊕ StateMark D' B₁'),
        (markKey a).1 ≠ inl x ∧ (markKey a).1 ≠ inr y → ∃ o', markKey o' = markKey (mate₁ a) ∧
          stackedSeamAt f' g' (inr a) = stackedSeamOf f' g' o' := by
      intro a ha
      have hne := h.ne_of_mate_eq ha
      rw [hg a]
      rcases hm : mate₁ a with ⟨⟨c, hc⟩, t⟩ | n
      · have e : c ≠ x := fun e => hne.1 (by rw [hm, ← e]; rfl)
        exact ⟨_, rfl, (down c ((h.lower_iff c e).2 hc) t).symm⟩
      · exact ⟨inr n, rfl, rfl⟩
    rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · have e : c ≠ x := fun e => h.not_lower (e ▸ hc)
      obtain ⟨o', e₁, e₂⟩ := high (inl (⟨c, h.mono_lower hc⟩, t)) ⟨by simp [markKey, e],
        by simp [markKey]⟩
      refine ⟨o', ?_, (down c hc t).trans e₂⟩
      rw [keyUp, if_neg (by simp [markKey]), e₁]
      rfl
    · by_cases e : c = y
      · subst e
        refine ⟨inr (⟨c, hc⟩, !t), by simp [keyUp, markKey], ?_⟩
        have cap : stackedSeamAt f' g' (inl (inr (⟨x, h.lower⟩, t))) =
            stackedSeamAt f' g' (inl (inr (⟨x, h.lower⟩, !t))) :=
          stackedSeamAt_mate_lower ((mate_stateSurface _ _ _).trans
            (crossingMate_inr_of_not (σ := Equiv.refl _) h.lower h.not_lower t))
        have toTop : ∀ t, stackedSeamAt f' g' (inr (inr (⟨c, hc⟩, t))) =
            stackedSeamAt f' g' (inl (inr (⟨x, h.lower⟩, t))) := fun t =>
          ((hg _).trans (congrArg (fun z => stackedSeamAt f' g' (inr z))
            (h.mate_vertical_symm t))).trans (stackedSeamAt_otherCopy f' g' (inl (inr _)))
        exact (toTop t).trans (cap.trans (toTop _).symm)
      · obtain ⟨o', e₁, e₂⟩ := high (inr (⟨c, hc⟩, t)) ⟨by simp [markKey],
          by simp [markKey, e]⟩
        refine ⟨o', ?_, e₂⟩
        rw [keyUp, if_neg (by simp [markKey, e]), e₁]
        rfl

theorem seams_down :
    ((∀ n, ∃ o, stackedSeamAt (stateSurface h.pairing₁ join)
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁' B₀') (samePoint D'))
          (inl (inr n)) = stackedSeamOf _ _ o) ∧
      ∀ o, ∃ o', markKey o' = h.keyDown o ∧ stackedSeamOf (stateSurface h.pairing₁ join)
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁' B₀') (samePoint D')) o =
          stackedSeamOf _ _ o') ∧
    (∀ n, ∃ o, stackedSeamAt
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁ B₀) (samePoint D))
        (stateSurface h.pairing₀ join) (inl (inr n)) = stackedSeamOf _ _ o) ∧
      ∀ o, ∃ o', markKey o' = h.keyDown o ∧ stackedSeamOf
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁ B₀) (samePoint D))
        (stateSurface h.pairing₀ join) o = stackedSeamOf _ _ o' := by
  set f := stateSurface h.pairing₁ join
  set g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁' B₀') (samePoint D')
  set f' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B₁ B₀) (samePoint D)
  set g' := stateSurface h.pairing₀ join
  have up : ∀ (c : Fin D'.numCrossings) (hc : IsDisorientedAt D' B₀' c) (t : Bool),
      stackedSeamAt f g (inl (inr (⟨c, h.mono_upper hc⟩, t))) =
        stackedSeamOf f g (inr (⟨c, hc⟩, t)) := fun c hc t =>
    (stackedSeamAt_otherCopy f g _).symm.trans (stackedSeamAt_mate_upper ((mate_stateSurface _ _
      _).trans (crossingMate_inl_of_dis (σ := Equiv.refl _) (h.mono_upper hc) hc t)))
  have down : ∀ (c : Fin D.numCrossings) (hc : IsDisorientedAt D B₀ c) (t : Bool),
      stackedSeamOf f' g' (inl (⟨c, h.mono_lower hc⟩, t)) =
        stackedSeamAt f' g' (inr (inl (⟨c, hc⟩, t))) := fun c hc t =>
    (stackedSeamAt_mate_lower ((mate_stateSurface _ _ _).trans
      (crossingMate_inl_of_dis (σ := Equiv.refl _) (h.mono_lower hc) hc t))).trans
      (stackedSeamAt_otherCopy f' g' (inl (inr (⟨c, hc⟩, t)))).symm
  have hf : ∀ (a : StateMark D B₁ ⊕ StateMark D' B₁'),
      stackedSeamAt f g (inl a) = stackedSeamAt f g (inl (mate₁ a)) := fun a =>
    stackedSeamAt_mate_lower (mate_stateSurface _ _ a)
  have hg : ∀ (a : StateMark D B₀ ⊕ StateMark D' B₀'),
      stackedSeamAt f' g' (inr a) = stackedSeamAt f' g' (inr (mate₀ a)) := fun a =>
    stackedSeamAt_mate_upper (mate_stateSurface _ _ a)
  refine ⟨⟨?_, ?_⟩, fun ⟨⟨c, hc⟩, t⟩ => ⟨inl (⟨c, h.mono_lower hc⟩, t),
    ((down c hc t).trans (stackedSeamAt_otherCopy f' g' (inl (inr (⟨c, hc⟩, t))))).symm⟩, ?_⟩
  · rintro ⟨⟨c, hc⟩, t⟩
    by_cases e : c = y
    · subst e
      exact ⟨inl (⟨x, h.lower⟩, t), (hf _).trans
        (congrArg (fun z => stackedSeamAt f g (inl z)) (h.mate_vertical_symm t))⟩
    · exact ⟨_, up c ((h.upper_iff c e).2 hc) t⟩
  · intro o
    have low : ∀ (a : StateMark D B₁ ⊕ StateMark D' B₁'),
        (markKey a).1 ≠ inl x ∧ (markKey a).1 ≠ inr y → ∃ o', markKey o' = markKey (mate₁ a) ∧
          stackedSeamAt f g (inl a) = stackedSeamOf f g o' := by
      intro a ha
      have hne := h.ne_of_mate_eq ha
      rw [hf a]
      rcases hm : mate₁ a with n | ⟨⟨c, hc⟩, t⟩
      · exact ⟨inl n, rfl, rfl⟩
      · have e : c ≠ y := fun e => hne.2 (by rw [hm, ← e]; rfl)
        exact ⟨_, rfl, up c ((h.upper_iff c e).2 hc) t⟩
    rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · by_cases e : c = x
      · subst e
        refine ⟨inl (⟨c, hc⟩, !t), by simp [keyDown, markKey], ?_⟩
        have cap : stackedSeamAt f g (inr (inl (⟨y, h.upper⟩, t))) =
            stackedSeamAt f g (inr (inl (⟨y, h.upper⟩, !t))) :=
          stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
            (crossingMate_inl_of_not (σ := Equiv.refl _) h.upper h.not_upper t))
        have toLow : ∀ t, stackedSeamAt f g (inl (inl (⟨c, hc⟩, t))) =
            stackedSeamAt f g (inr (inl (⟨y, h.upper⟩, t))) := fun t =>
          ((hf _).trans (congrArg (fun z => stackedSeamAt f g (inl z))
            (h.mate_vertical t))).trans (stackedSeamAt_otherCopy f g (inl (inr _))).symm
        exact (toLow t).trans (cap.trans (toLow _).symm)
      · obtain ⟨o', e₁, e₂⟩ := low (inl (⟨c, hc⟩, t)) ⟨by simp [markKey, e],
          by simp [markKey]⟩
        refine ⟨o', ?_, e₂⟩
        rw [keyDown, if_neg (by simp [markKey, e]), e₁]
        rfl
    · have e : c ≠ y := fun e => h.not_upper (e ▸ hc)
      obtain ⟨o', e₁, e₂⟩ := low (inr (⟨c, h.mono_upper hc⟩, t)) ⟨by simp [markKey],
        by simp [markKey, e]⟩
      refine ⟨o', ?_, (up c hc t).symm.trans e₂⟩
      rw [keyDown, if_neg (by simp [markKey]), e₁]
      rfl
  · intro o
    have high : ∀ (a : StateMark D B₀ ⊕ StateMark D' B₀'),
        ∃ o', markKey o' = markKey (mate₀ a) ∧
          stackedSeamAt f' g' (inr a) = stackedSeamOf f' g' o' := by
      intro a
      rw [hg a]
      rcases mate₀ a with ⟨⟨c, hc⟩, t⟩ | n
      exacts [⟨_, rfl, (down c hc t).symm⟩, ⟨inr n, rfl, rfl⟩]
    rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · by_cases e : c = x
      · subst e
        refine ⟨inl (⟨c, hc⟩, !t), by simp [keyDown, markKey], ?_⟩
        exact stackedSeamAt_mate_lower ((mate_stateSurface _ _ _).trans
          (crossingMate_inl_of_not (σ := Equiv.refl _) hc h.not_lower t))
      · obtain ⟨o', e₁, e₂⟩ := high (inl (⟨c, (h.lower_iff c e).2 hc⟩, t))
        refine ⟨o', ?_, (down c ((h.lower_iff c e).2 hc) t).trans e₂⟩
        rw [keyDown, if_neg (by simp [markKey, e]), e₁]
        exact h.mate_eq _ _ rfl
    · obtain ⟨o', e₁, e₂⟩ := high (inr (⟨c, hc⟩, t))
      refine ⟨o', ?_, e₂⟩
      rw [keyDown, if_neg (by simp [markKey]), e₁]
      exact h.mate_eq _ _ rfl

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The first surface followed by the saddle above is the saddle below followed by the second. -/
theorem stateHom_comp_edge
    (hchi : (stateSurface h.pairing₀ join).eulerChar = (stateSurface h.pairing₁ join).eulerChar) :
    stateHom R ω h.pairing₀ join ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B₀' B₁') (samePoint D') =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B₀ B₁) (samePoint D) ≫
        stateHom R ω h.pairing₁ join := by
  obtain ⟨w₀, hw₀⟩ := exists_classWeight_eq (regionPoints B₀ B₀' (seamJoin mate₀ join))
    (regionDegree (mate := mate₀) (seamJoin mate₀ join))
  obtain ⟨w₁, hw₁⟩ := exists_classWeight_eq (regionPoints B₁ B₁' (seamJoin mate₁ join))
    (regionDegree (mate := mate₁) (seamJoin mate₁ join))
  have hf := stateSurface_seamJoin h.pairing₀ (join := join) ▸
    isPointSurface_stateSurface_endPoint h.pairing₀ (seamJoin mate₀ join) regionPoints_seam hw₀
  have hg' := stateSurface_seamJoin h.pairing₁ (join := join) ▸
    isPointSurface_stateSurface_endPoint h.pairing₁ (seamJoin mate₁ join) regionPoints_seam hw₁
  have hg := (isCarried_upperEnd D D').isPointSurface B₀' B₁'
    (isCarried_upperEnd D D').samePoint_iff
  have hf' := (isCarried_lowerEnd D D').isPointSurface B₀ B₁
    (isCarried_lowerEnd D D').samePoint_iff
  obtain ⟨⟨hl, hl'⟩, hr, hr'⟩ := h.seams_up
  have hL := hf.stack hg (surjective_stackedSeamOf_of_middle hf.seamOf_surjective
    hg.seamOf_surjective hl) (fun e he => .inr ⟨he, fun _ =>
      eq_of_carriedStrands ((isCarried_upperEnd D D').ne_slot_of_upper_none he)⟩)
    fun e he => ⟨e, Setoid.refl' _ e, .inr he⟩
  have hR := hf'.stack hg' (surjective_stackedSeamOf_of_middle hf'.seamOf_surjective
    hg'.seamOf_surjective hr) (fun e he => .inl ⟨he, fun _ =>
      eq_of_carriedStrands ((isCarried_lowerEnd D D').ne_slot_of_lower_none he)⟩)
    fun e he => ⟨e, Setoid.refl' _ e, .inl he⟩
  simp only [Equiv.refl_apply,
    (carriedStrands_eq_of_mono fun _ => h.mono_upper).1, sup_eq_left.2 h.regionPoints_sup_upper.1]
    at hL
  simp only [Equiv.refl_apply, (carriedStrands_eq_of_mono fun _ => h.mono_lower).1,
    h.regionPoints_sup_lower.2] at hR
  replace hR := hR.of_classWeight_eq (w' := w₀ +
      cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₀' B₁') fun K => by
    rw [classWeight_add, classWeight_add, h.classWeight_eq hchi hw₀ hw₁ K,
      (h.classWeight_edge K).1, add_comm]
  refine Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).trans
    (Eq.trans ?_ (DisorientedLocalCob.ofSurface_comp _ _).symm))
  exact congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2 (hL.isHomeomorphic hR rfl rfl
      (seamOf_iff_of_partners h.keyUp h.keyUp_ne hl' hr')))

/-- The second surface followed by the saddle above is the saddle below followed by the first. -/
theorem stateHom_comp_edge_symm
    (hchi : (stateSurface h.pairing₀ join).eulerChar = (stateSurface h.pairing₁ join).eulerChar) :
    stateHom R ω h.pairing₁ join ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B₁' B₀') (samePoint D') =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B₁ B₀) (samePoint D) ≫
        stateHom R ω h.pairing₀ join := by
  obtain ⟨w₀, hw₀⟩ := exists_classWeight_eq (regionPoints B₀ B₀' (seamJoin mate₀ join))
    (regionDegree (mate := mate₀) (seamJoin mate₀ join))
  obtain ⟨w₁, hw₁⟩ := exists_classWeight_eq (regionPoints B₁ B₁' (seamJoin mate₁ join))
    (regionDegree (mate := mate₁) (seamJoin mate₁ join))
  have hg' := stateSurface_seamJoin h.pairing₀ (join := join) ▸
    isPointSurface_stateSurface_endPoint h.pairing₀ (seamJoin mate₀ join) regionPoints_seam hw₀
  have hf := stateSurface_seamJoin h.pairing₁ (join := join) ▸
    isPointSurface_stateSurface_endPoint h.pairing₁ (seamJoin mate₁ join) regionPoints_seam hw₁
  have hg := (isCarried_upperEnd D D').isPointSurface B₁' B₀'
    (isCarried_upperEnd D D').samePoint_iff
  have hf' := (isCarried_lowerEnd D D').isPointSurface B₁ B₀
    (isCarried_lowerEnd D D').samePoint_iff
  obtain ⟨⟨hl, hl'⟩, hr, hr'⟩ := h.seams_down
  have hL := hf.stack hg (surjective_stackedSeamOf_of_middle hf.seamOf_surjective
    hg.seamOf_surjective hl) (fun e he => .inr ⟨he, fun _ =>
      eq_of_carriedStrands ((isCarried_upperEnd D D').ne_slot_of_upper_none he)⟩)
    fun e he => ⟨e, Setoid.refl' _ e, .inr he⟩
  have hR := hf'.stack hg' (surjective_stackedSeamOf_of_middle hf'.seamOf_surjective
    hg'.seamOf_surjective hr) (fun e he => .inl ⟨he, fun _ =>
      eq_of_carriedStrands ((isCarried_lowerEnd D D').ne_slot_of_lower_none he)⟩)
    fun e he => ⟨e, Setoid.refl' _ e, .inl he⟩
  simp only [Equiv.refl_apply, (carriedStrands_eq_of_mono fun _ => h.mono_upper).2,
    h.regionPoints_sup_upper.2] at hL
  simp only [Equiv.refl_apply, (carriedStrands_eq_of_mono fun _ => h.mono_lower).2,
    sup_eq_right.2 h.regionPoints_sup_lower.1] at hR
  replace hR := hR.of_classWeight_eq (w' := w₁ +
      cylinderWeight (Equiv.refl _) (upperEnd (D := D) (D' := D')) upperEnd B₁' B₀') fun K => by
    obtain ⟨e₁, e₂, e₃⟩ := h.classWeight_edge K
    rw [classWeight_add, classWeight_add, h.classWeight_eq hchi hw₀ hw₁ K, e₂, e₃, e₁, add_comm]
  refine Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).trans
    (Eq.trans ?_ (DisorientedLocalCob.ofSurface_comp _ _).symm))
  exact congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2 (hL.isHomeomorphic hR rfl rfl
      (seamOf_iff_of_partners h.keyDown h.keyDown_ne hl' hr')))

end IsVerticalChange

end Canon.ClarkMorrisonWalker
