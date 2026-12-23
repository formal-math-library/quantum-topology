import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamWeight
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CrossingStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.VerticalEdges

/-!
# The weights of stacks of surfaces along crossings

A surface whose seams at the upper end join the two marks of each crossing keeps this when a
surface with seams along the crossings is put on it; the seams closed by this are then one for
each crossing that loses its marks. At canonical colours a saddle has true degree minus two.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.IsCapped`.

## Main results

* `ClarkMorrisonWalker.hasWeight_saddle_of_ne`, `ClarkMorrisonWalker.hasWeight_saddle`,
  `ClarkMorrisonWalker.spansFromBelow_stateSurface`;
* `ClarkMorrisonWalker.DisorientedSurface.HasWeight.stack_crossings`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface

variable {D D' D'' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {B'' : Finset (Fin D''.numCrossings)}

/-- Where the colours change, the slots two steps apart have different colours. -/
theorem colour_add_two_of_ne {k : PointColouring D}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {x : Fin D.numCrossings × Fin 4} (hne : k (inl (x.1, 0)) ≠ k (inl (x.1, 2))) :
    k (inl (x.1, x.2 + 2)) = !k (inl x) := by
  obtain ⟨c, r⟩ := x
  have h₀ := hk.smoothPartner (c, 0)
  have h₂ := hk.smoothPartner (c, 2)
  have hne' := hne.symm
  cases hp : D.isPositive c <;> fin_cases r <;>
    simp_all [UnorientedDiagram.smoothPartner, Bool.eq_not]

/-- At canonical colours the slots two steps apart have different colours. -/
theorem colour_add_two {k : PointColouring D}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (x : Fin D.numCrossings × Fin 4) : k (inl (x.1, x.2 + 2)) = !k (inl x) :=
  colour_add_two_of_ne hk.toIsColoured (hk.ne x.1)

namespace IsPointSurface

variable {k : PointColouring D} {k' : PointColouring D'} {E : Type} [Fintype E]
  {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w : E → ℤ}

/-- The true degree of a surface on common points is the weight of the true points. -/
theorem hasWeight (h : IsPointSurface Y p q j w)
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hne : ∀ c, IsDisorientedAt D B c → k (inl (c, 0)) ≠ k (inl (c, 2)))
    (hne' : ∀ c, IsDisorientedAt D' B' c → k' (inl (c, 0)) ≠ k' (inl (c, 2)))
    (γ : E → Bool) (hj : j ≤ Setoid.ker γ) (hp : ∀ e P, p e = some P → k P = γ e)
    (hq : ∀ e Q, q e = some Q → k' Q = γ e) :
    Y.HasWeight (stateColour k B) (stateColour k' B') 1
      (∑ e, if γ e = true then w e else 0) := by
  obtain ⟨c, hc, hcS, hcT⟩ := h.isColouredBy_of_cells
    (fun m => stateColour_mark_not_of_ne hk (hne _ m.1.2))
    (fun m => stateColour_mark_not_of_ne hk' (hne' _ m.1.2)) γ hj
    (fun e P _ he hc => (stateColour_eq hk hc).trans (hp e P he))
    fun e Q _ he hc => (stateColour_eq hk' hc).trans (hq e Q he)
  refine ⟨c, hc, hcS, hcT, ?_, ?_⟩
  · rw [show Y.closedSeams = ∅ from Finset.filter_eq_empty_iff.2 fun z _ hz =>
      (h.seamOf_surjective z).elim fun m hm => hz m hm, Finset.prod_empty]
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  let γ' : Quotient j → Bool := Quotient.lift γ fun _ _ e => hj e
  set col := atomColour (stateColour k B) (stateColour k' B') c
  have hatom : ∀ a, col a = γ' (L a) := fun a => by
    obtain ⟨e, he⟩ := h.exists_isAtomAt a
    rw [hL e a he]
    obtain ⟨z, x, hz, hx, rfl⟩ := he
    rcases z with P | P <;> rcases x with (x | ⟨m, b⟩) <;>
      try rcases x with x | x
    all_goals simp only [EndLiesOn] at hx
    all_goals first
      | exact hx.elim
      | exact (stateColour_eq hk hx).trans (hp e P hz)
      | exact (stateColour_eq hk' hx).trans (hq e P hz)
      | exact (hcS _ _).trans ((stateColour_eq hk hx).trans (hp e P hz))
      | exact (hcT _ _).trans ((stateColour_eq hk' hx).trans (hq e P hz))
  rw [trueDegree, hreg, labelComponents, Multiset.map_map]
  show ((Finset.univ.image L).val.map _).sum = _
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_fiberwise Finset.univ (Quotient.mk j)
    fun e => if γ e = true then w e else 0]
  refine Eq.trans (Finset.sum_congr rfl fun K hK => ?_) (Finset.sum_subset (Finset.subset_univ _)
    fun K _ hK => ?_)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
    have hiff : (∃ x ∈ (Finset.univ.filter fun x => L x = L a), col x = true) ↔
        γ' (L a) = true := by
      refine ⟨?_, fun ha => ⟨a, by simp, (hatom a).trans ha⟩⟩
      rintro ⟨x, hx, hxt⟩
      rw [← (Finset.mem_filter.1 hx).2, ← hatom]
      exact hxt
    simp only [Function.comp_apply, hiff]
    rw [classWeight, ← Finset.sum_filter, Finset.filter_filter]
    split_ifs with ht
    · refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
      exact ⟨fun he => ⟨he, (congrArg γ' he : γ e = γ' (L a)).trans ht⟩, And.left⟩
    · refine (Finset.sum_eq_zero fun e he => ?_).symm
      obtain ⟨-, he, het⟩ := Finset.mem_filter.1 he
      exact absurd ((congrArg γ' he : γ e = γ' (L a)).symm.trans het) ht
  · induction K using Quotient.ind with | _ e => ?_
    by_cases ht : γ e = true
    · refine (Finset.sum_congr rfl fun x hx => if_pos ?_).trans (h.weight_eq_zero e fun x hx => ?_)
      · exact (hj (Quotient.exact (Finset.mem_filter.1 hx).2)).trans ht
      by_contra hcon
      obtain ⟨a, ha⟩ := exists_isAtomAt_of_ne_none (Y := Y) (not_and_or.1 hcon)
      exact hK (Finset.mem_image.2
        ⟨a, Finset.mem_univ _, (hL x a ha).trans (Quotient.sound hx).symm⟩)
    · refine Finset.sum_eq_zero fun x hx => if_neg fun hxt => ht ?_
      exact (hj (Quotient.exact (Finset.mem_filter.1 hx).2)).symm.trans hxt

end IsPointSurface

/-- **A saddle at one crossing has true degree minus two** at colours that change at the
crossings disoriented at either end. -/
theorem hasWeight_saddle_of_ne {k : PointColouring D} {C : Finset (Fin D.numCrossings)}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hne : ∀ x, IsDisorientedAt D B x ∨ IsDisorientedAt D C x → k (inl (x, 0)) ≠ k (inl (x, 2)))
    {c : Fin D.numCrossings}
    (hdis : ∀ x, (IsDisorientedAt D B x ↔ IsDisorientedAt D C x) ↔ x ≠ c) :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)).HasWeight
      (stateColour k B) (stateColour k C) 1 (-2) := by
  have h := ((isCarried_self D).isPointSurface B C (isCarried_self D).samePoint_iff).hasWeight
    hk hk (fun x hx => hne x (.inl hx)) (fun x hx => hne x (.inr hx)) k ?_
      (fun e P he => congrArg k (Option.some.inj he).symm)
      (fun e P he => congrArg k (Option.some.inj he).symm)
  · convert h using 1
    have hfree : ∀ i, (if k (inr i) = true then cylinderWeight (Equiv.refl _) some some B C
        (inr i : MarkedPoint D.toUnorientedDiagram) else 0) = 0 := fun i =>
      ite_eq_right_iff.2 fun _ => rfl
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => hfree i, Finset.sum_const_zero,
      add_zero, Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun x _ hx => ?_) fun hn => absurd (Finset.mem_univ _) hn]
    · have hne' : k (inl (c, 0)) ≠ k (inl (c, 2)) := hne c <| by
        by_contra h
        push Not at h
        exact (hdis c).1 (iff_of_false h.1 h.2) rfl
      have h₁ := colour_add_two_of_ne hk (x := (c, 0)) hne'
      have h₂ := colour_add_two_of_ne hk (x := (c, 1)) hne' 
      simp only [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl] at h₁ h₂
      have hcc : ¬(IsDisorientedAt D B c ↔ IsDisorientedAt D C c) := fun e => (hdis c).1 e rfl
      have hw : ∀ r : Fin 4, cylinderWeight (Equiv.refl _) some some B C
          (inl (c, r) : MarkedPoint D.toUnorientedDiagram) = -1 := fun r => if_neg hcc
      simp only [Fin.sum_univ_four, hw, h₁, h₂]
      cases k (inl (c, 0)) <;> cases k (inl (c, 1)) <;> rfl
    · refine Finset.sum_eq_zero fun r _ => ite_eq_right_iff.2 fun _ => ?_
      exact if_pos ((hdis x).2 hx)
  · exact carriedStrands_le_iff.2 ⟨fun x => Setoid.ker_def.2 (hk.edge x).symm,
      fun x _ => Setoid.ker_def.2 (hk.smoothPartner x).symm⟩

/-- **A saddle at one crossing has true degree minus two** at canonical colours. -/
theorem hasWeight_saddle {k : PointColouring D} {C : Finset (Fin D.numCrossings)}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {c : Fin D.numCrossings}
    (hdis : ∀ x, (IsDisorientedAt D B x ↔ IsDisorientedAt D C x) ↔ x ≠ c) :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)).HasWeight
      (stateColour k B) (stateColour k C) 1 (-2) :=
  hasWeight_saddle_of_ne hk.toIsColoured (fun x _ => hk.ne x) hdis

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {join : EndPoint D D' → EndPoint D D' → Prop}

/-- Every seam of a surface between states has an end. -/
theorem surjective_seamOf_stateSurface
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate) :
    Surjective (stateSurface h join).seamOf := fun z =>
  ⟨z.1, (h.seamOf_eq_iff _ _).2 (.inl rfl)⟩

/-- A coloured surface between states of regions of degree zero has trivial weight. -/
theorem hasWeight_stateSurface_of_degree_eq_zero
    {h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate}
    {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
    {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
    (hcol : (stateSurface h join).IsColouredBy cS cT)
    (hdeg : ∀ R ∈ (stateSurface h join).regions, R.degree = 0) :
    (stateSurface h join).HasWeight cS cT 1 0 := by
  obtain ⟨c, h₁, h₂, h₃⟩ := hcol
  refine ⟨c, h₁, h₂, h₃, ?_, ?_⟩
  · rw [show (stateSurface h join).closedSeams = ∅ from Finset.filter_eq_empty_iff.2 fun z _ hz =>
      (surjective_seamOf_stateSurface h z).elim fun m hm => hz m hm, Finset.prod_empty]
  · refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 hx
    rw [hdeg R hR, ite_self]

/-- A surface between states is spanned from below if the circle of each upper point meets a
point that is joined to one below. -/
theorem spansFromBelow_stateSurface
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hslot : ∀ x, ∃ P y, join (inl P) (inr (inl y)) ∧
      Relation.EqvGen (fun u v => v = D'.edge u ∨ v = D'.smoothPartner B' u) x y)
    (hfree : ∀ i, ∃ P, join (inl P) (inr (inr i))) : (stateSurface h join).SpansFromBelow := by
  refine ⟨spans_stateSurface h, ?_⟩
  rintro b ⟨c, hc, ha, hb⟩
  have hat : ∀ x, atomLabel (fun _ => false) b c (endAtom B B' h.seamOf x) =
      Sum.elim (cellLabel fun _ => false) (cellLabel b) x := by
    rintro ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, ha m, rfl, hb m]
  have hregion : ∀ u v, (IntervalStep h.seamOf u v ∨ ∃ p q x y, join p q ∧ EndLiesOn B B' p x ∧
      EndLiesOn B B' q y ∧ endAtom B B' h.seamOf x = u ∧ endAtom B B' h.seamOf y = v) →
        atomLabel (fun _ => false) b c u = atomLabel (fun _ => false) b c v := by
    intro u v huv
    obtain ⟨P, hP, hu⟩ := exists_mem_region (stateSurface h join) u
    refine hc P hP u hu v ?_
    obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hu).2⟩
    refine Finset.ext fun w => ?_
    simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => .trans _ _ _ (.rel _ _ huv) hw,
      fun hw => .trans _ _ _ (.symm _ _ (.rel _ _ huv)) hw⟩
  let ℓ := fun P => cellLabel b (exists_liesOn B' P).choose
  have hcut : ∀ {P Q a a'}, cutSetoid D' (IsDisorientedAt D' B') P Q → LiesOn D' B' P a →
      LiesOn D' B' Q a' → cellLabel b a = cellLabel b a' := by
    intro P Q a a' hPQ ha ha'
    rcases eq_or_interval_of_cutSetoid hPQ ha ha' with rfl | ⟨y, rfl, rfl⟩
    · rfl
    · exact (hat (inr (inr y))).symm.trans ((hregion _ _ (.inl ⟨(inr y.1, y.2), rfl, rfl⟩)).trans
        (hat (inr (inr (stateInterval y)))))
  have hℓ : ∀ {P a}, LiesOn D' B' P a → ℓ P = cellLabel b a := fun ha =>
    hcut (Setoid.refl' _ _) (exists_liesOn B' _).choose_spec ha
  have hjoined : ∀ {P Q}, join (inl P) (inr Q) → ℓ Q = false := fun {P Q} hPQ => by
    obtain ⟨a, ha'⟩ := exists_liesOn B P
    obtain ⟨a', ha''⟩ := exists_liesOn B' Q
    rw [hℓ ha'']
    exact (hat (inr a')).symm.trans ((hregion _ _ (.inr ⟨inl P, inr Q, inl a, inr a', hPQ, ha',
      ha'', rfl, rfl⟩)).symm.trans ((hat (inl a)).trans rfl))
  have hstep : ∀ x, ℓ (inl (D'.edge x)) = ℓ (inl x) ∧
      ℓ (inl (D'.smoothPartner B' x)) = ℓ (inl x) := by
    refine fun x => ⟨(hcut (cutSetoid_edge x) (exists_liesOn B' _).choose_spec
      (exists_liesOn B' _).choose_spec).symm, ?_⟩
    by_cases hx : IsDisorientedAt D' B' x.1
    · obtain ⟨⟨m, s⟩, rfl⟩ := exists_markSlot hx
      rw [smoothPartner_markSlot, hℓ (liesOn_markSlot (m, s)), hℓ (liesOn_markSlot (m, !s))]
      rfl
    · have e : orientedPartner D' x = D'.smoothPartner B' x :=
        (markStop_eq_orientedPartner hx).symm.trans (if_neg hx)
      rw [← e]
      exact (hcut (cutSetoid_orientedPartner hx) (exists_liesOn B' _).choose_spec
        (exists_liesOn B' _).choose_spec).symm
  have hall : ∀ P, ℓ P = false := by
    rintro (x | i)
    · obtain ⟨P, y, hPy, hxy⟩ := hslot x
      refine Eq.trans ?_ (hjoined hPy)
      refine Setoid.ker_def.1 (Setoid.eqvGen_le (s := Setoid.ker fun z => ℓ (inl z)) ?_ hxy)
      rintro u v (rfl | rfl)
      exacts [(hstep u).1.symm, (hstep u).2.symm]
    · exact (hfree i).elim fun P hP => hjoined hP
  funext a
  rcases a with a | m
  · obtain ⟨P, hP⟩ := exists_point (inl a : _ ⊕ StateMark D' B' × Bool)
    exact (hℓ hP).symm.trans (hall P)
  · exact (hℓ (liesOn_markSlot (m, true))).symm.trans (hall _)

namespace DisorientedSurface

variable {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}

/-- The seams at the upper end join the two marks of each crossing. -/
def IsCapped (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    Prop :=
  ∀ m, f.mate (inr m) = inr (m.1, !m.2)

theorem IsCapped.seamOf_eq (h : f.IsCapped) (m : StateMark D' B') :
    f.seamOf (inr (m.1, !m.2)) = f.seamOf (inr m) :=
  f.seamOf_eq_iff.2 (.inr (h m).symm)

theorem IsCapped.fst_eq (h : f.IsCapped) {m m' : StateMark D' B'}
    (e : f.seamOf (inr m) = f.seamOf (inr m')) : m.1 = m'.1 := by
  rcases f.seamOf_eq_iff.1 e with e | e
  · exact congrArg Prod.fst (Sum.inr_injective e)
  · exact (congrArg Prod.fst (Sum.inr_injective (e.trans (h m'))) :)

variable [IsEmpty (StateMark D B)] {τ : Fin D'.numCrossings ≃ Fin D''.numCrossings}
  {join' : EndPoint D' D'' → EndPoint D' D'' → Prop}

/-- From a markless diagram seams along crossings are capped. -/
theorem isCapped_crossingMate {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {join : EndPoint D D' → EndPoint D D' → Prop} :
    (stateSurface (isSeamPairing_crossingMate σ B B') join).IsCapped := fun m => by
  refine (mate_stateSurface _ join _).trans ?_
  obtain ⟨⟨c', hc⟩, t⟩ := m
  obtain ⟨c, rfl⟩ := σ.surjective c'
  exact crossingMate_inr_of_not hc (fun h => isEmptyElim (α := StateMark D B) (⟨c, h⟩, t)) t

omit [IsEmpty (StateMark D B)] in
/-- A capped surface stays capped under seams along crossings. -/
theorem IsCapped.stack (hf : f.IsCapped) :
    (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).IsCapped := by
  intro m
  set g := stateSurface (isSeamPairing_crossingMate τ B' B'') join'
  refine ((((f.stack g).seamOf_eq_iff).1 (?_ : (f.stack g).seamOf (inr (m.1, !m.2)) =
    (f.stack g).seamOf (inr m))).resolve_left fun e => ?_).symm
  swap
  · exact Bool.not_ne_self m.2 (congrArg Prod.snd (Sum.inr_injective e))
  change stackedSeamAt f g (inr (inr (m.1, !m.2))) = stackedSeamAt f g (inr (inr m))
  obtain ⟨⟨d, hd⟩, t⟩ := m
  obtain ⟨c, rfl⟩ := τ.surjective d
  by_cases hc : IsDisorientedAt D' B' c
  · have hup : ∀ t, stackedSeamAt f g (inr (inr (⟨τ c, hd⟩, t))) =
        stackedSeamAt f g (inl (inr (⟨c, hc⟩, t))) := fun t =>
      (stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
        (crossingMate_inr_of_dis hd hc t))).trans (stackedSeamAt_otherCopy f g _).symm
    exact (hup _).trans ((congrArg (fun z => (Quot.mk _ (inl z) : f.StackedSeam g))
      (hf.seamOf_eq (⟨c, hc⟩, t))).trans (hup t).symm)
  · exact congrArg (fun z => (Quot.mk _ (inr z) : f.StackedSeam g))
      (g.seamOf_eq_iff.2 (.inr ((mate_stateSurface _ _ _).trans
        (crossingMate_inr_of_not hd hc t)).symm))

variable {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
  {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
  {cU : (disorientedSmoothing D'' B'').Circle ⊕ StateMark D'' B'' × Bool → Bool}
  {s t : ℂ} {d e : ℤ}

/-- **Seams along crossings on a capped surface** close one seam for each crossing that loses its
marks. -/
theorem HasWeight.stack_crossings (hcap : f.IsCapped) (hf : f.HasWeight cS cT s d)
    (hg : (stateSurface (isSeamPairing_crossingMate τ B' B'') join').HasWeight cT cU t e)
    (hsp : (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).Spans) :
    (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).HasWeight cS cU
      (s * t * ∏ r ∈ Finset.univ.filter (fun r : StateMark D' B' =>
        r.2 = true ∧ ¬IsDisorientedAt D'' B'' (τ r.1.1)), fringeSign (cT (inr (r, true))))
      (d + e) := by
  set g := stateSurface (isSeamPairing_crossingMate τ B' B'') join'
  have hg' : ∀ n m, g.seamOf (inl n) = g.seamOf (inl m) → n.1 = m.1 := fun n m h => by
    rcases g.seamOf_eq_iff.1 h with h | h
    · exact congrArg Prod.fst (Sum.inl_injective h)
    · obtain ⟨⟨c, hc⟩, b⟩ := m
      replace h := h.trans (mate_stateSurface _ _ _)
      by_cases hd : IsDisorientedAt D'' B'' (τ c)
      · exact absurd (h.trans (crossingMate_inl_of_dis hc hd b)) Sum.inl_ne_inr
      · exact (congrArg Prod.fst (Sum.inl_injective (h.trans (crossingMate_inl_of_not hc hd b))) :)
  -- the crossing of a middle mark is kept along its seam
  let Φ : {c // IsDisorientedAt D' B' c} → f.StackedSeam g → Prop := fun c =>
    Quot.lift (Sum.elim (fun z => ∃ b, f.seamOf (inr (c, b)) = z)
      fun z => ∃ b, g.seamOf (inl (c, b)) = z) (by
      rintro _ _ ⟨m, rfl, rfl⟩
      refine propext ⟨fun ⟨b, hb⟩ => ⟨m.2, ?_⟩, fun ⟨b, hb⟩ => ⟨m.2, ?_⟩⟩
      · obtain rfl : c = m.1 := hcap.fst_eq hb
        rfl
      · obtain rfl : c = m.1 := hg' _ _ hb
        rfl)
  have hΦ : ∀ r : StateMark D' B', Φ r.1 (stackedSeamAt f g (inl (inr r))) := fun r => ⟨r.2, rfl⟩
  refine hf.stack hg hsp _ (fun r hr o ho => ?_) (fun r hr r' hr' he => ?_) fun m => ?_
  · obtain ⟨-, -, hclosed⟩ := Finset.mem_filter.1 hr
    have := hΦ r
    rw [← ho] at this
    rcases o with o | o
    · exact isEmptyElim (α := StateMark D B) o
    · obtain ⟨b, hb⟩ := (this : ∃ b, g.seamOf (inl (r.1, b)) = g.seamOf (inr o))
      exact Sum.inr_ne_inl (((g.seamOf_eq_iff.1 hb.symm).resolve_left Sum.inr_ne_inl).trans
        ((mate_stateSurface _ _ _).trans (crossingMate_inl_of_not r.1.2 hclosed b)))
  · have h := hΦ r
    rw [he] at h
    obtain ⟨b, hb⟩ := (h : ∃ b, f.seamOf (inr (r.1, b)) = f.seamOf (inr r'))
    exact Prod.ext (hcap.fst_eq hb :) ((Finset.mem_filter.1 hr).2.1.trans
      (Finset.mem_filter.1 hr').2.1.symm)
  · by_cases hd : IsDisorientedAt D'' B'' (τ m.1.1)
    · exact .inl ⟨inr (⟨_, hd⟩, m.2), ((stackedSeamAt_otherCopy f g (inl (inr m))).symm.trans
        (stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
          (crossingMate_inl_of_dis m.1.2 hd m.2)))).symm⟩
    · refine .inr ⟨(m.1, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hd⟩, ?_⟩
      obtain ⟨c, _ | _⟩ := m
      · exact congrArg (fun z => (Quot.mk _ (inl z) : f.StackedSeam g)) (hcap.seamOf_eq (c, false))
      · rfl

/-- Any surface to a markless diagram on a capped surface with marks at one crossing closes the
seam there. -/
theorem HasWeight.stack_capped [IsEmpty (StateMark D'' B'')]
    {g : DisorientedSurface (disorientedSmoothing D' B') (disorientedSmoothing D'' B'')}
    (hcap : f.IsCapped) (hf : f.HasWeight cS cT s d) (hg : g.HasWeight cT cU t e)
    (hsp : (f.stack g).Spans) {c : Fin D'.numCrossings} (hc : IsDisorientedAt D' B' c)
    (huniq : ∀ x, IsDisorientedAt D' B' x → x = c) :
    (f.stack g).HasWeight cS cU
      (s * t * fringeSign (cT (inr ((⟨c, hc⟩, true), true)))) (d + e) := by
  have h := hf.stack hg hsp {(⟨c, hc⟩, true)}
    (fun r _ o => o.elim (isEmptyElim (α := StateMark D B)) (isEmptyElim (α := StateMark D'' B'')))
    (fun r hr r' hr' _ => (Finset.mem_singleton.1 hr).trans (Finset.mem_singleton.1 hr').symm)
    fun m => .inr ⟨_, Finset.mem_singleton_self _, ?_⟩
  · convert h using 2
    erw [Finset.prod_singleton]
    rfl
  · obtain ⟨⟨x, hx⟩, b⟩ := m
    obtain rfl := huniq x hx
    cases b
    · exact congrArg (fun z => (Quot.mk _ (inl z) : f.StackedSeam g))
        (hcap.seamOf_eq (⟨x, hc⟩, false))
    · rfl

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
