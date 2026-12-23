import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.LinkHomology.BarNatan.Connecting
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# Edges of the cube of a tangle code

The edge cobordisms have degree minus one, and those of a code without end points are the
cobordisms of the link diagram that it is.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan Cobordism

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}

/-- An edge of the cube is a cobordism of degree minus one. -/
theorem degree_stateSaddle (hD : D.IsPlanar) (h : B ⋖ B') :
    (stateSaddle hD h).degree = -1 := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  have hdots : ((stateSaddle hD h).components.map ComponentData.dots).sum = 0 :=
    Multiset.sum_eq_zero fun d hd => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
      exact isUndotted_stateSaddle hD h p hp
  rw [Cobordism.degree, hdots, Nat.cast_zero, mul_zero, sub_zero]
  show ((sweepComponents hD B (insert a B)).map ComponentData.degree).sum = -1
  rw [sweepComponents, Multiset.map_map]
  show ∑ P ∈ Finset.univ.image (atomPiece hD B (insert a B)), _ = _
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun P hP => card_changed_on_piece hD (insert a B \ B) <| by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hP
    exact ⟨z, hz⟩]
  rw [Finset.sum_neg_distrib, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise]
  · simp [Finset.insert_sdiff_cancel ha]
  · intro c _
    exact Finset.mem_image.2
      ⟨_, Finset.mem_univ _, atomPiece_stateAtom_target hD (inl (c, 0))⟩

section Closed

variable {C : UnorientedVirtualTangleDiagram 0} {B B' : Finset (Fin C.numCrossings)}

/-- The circle of a state of a code without end points through a slot, or a free circle. -/
def closedCircleOf (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings)) :
    (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles → (stateSmoothing hC B).Circle :=
  Sum.map (fun y => ⟨closureUnder C.edge (C.smoothPartner B) (inl y),
    mem_circleSet_iff.2 ⟨inl y, rfl, fun i => i.elim0⟩⟩) id

theorem closedCircleOf_surjective (hC : C.IsPlanar) :
    Function.Surjective (closedCircleOf hC B) := by
  rintro (⟨K, hK⟩ | k)
  · obtain ⟨x | i, rfl, -⟩ := mem_circleSet_iff.1 hK
    · exact ⟨inl x, rfl⟩
    · exact i.elim0
  · exact ⟨inr k, rfl⟩

/-- The relation of a state of a code without end points is that of the link diagram. -/
theorem stateSetoid_closed_iff {y z : Fin C.numCrossings × Fin 4} :
    C.toUnorientedDiagram.stateSetoid B y z ↔ C.stateSetoid B (inl y) (inl z) := by
  have hedge : ∀ x : Fin C.numCrossings × Fin 4,
      C.edge (inl x) = inl (C.toUnorientedDiagram.edge x) := fun x => by
    change C.edge (inl x) = inl (Equiv.sumEmpty _ (Fin 0) (C.edge (inl x)))
    cases C.edge (inl x) with
    | inl w => rfl
    | inr i => exact i.elim0
  have hsmooth : ∀ x : Fin C.numCrossings × Fin 4,
      C.smoothPartner B (inl x) = inl (C.toUnorientedDiagram.smoothPartner B x) := fun _ => rfl
  constructor
  · intro h
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      exacts [.rel _ _ (.inl (hedge u)), .rel _ _ (.inr (hsmooth u))]
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    have : C.stateSetoid B ≤ Setoid.comap (fun x : C.Place => x.elim id fun i => i.elim0)
        (C.toUnorientedDiagram.stateSetoid B) := by
      refine Setoid.eqvGen_le ?_
      rintro (x | i) v (rfl | rfl)
      · rw [hedge]; exact .rel _ _ (.inl rfl)
      · rw [hsmooth]; exact .rel _ _ (.inr rfl)
      all_goals exact i.elim0
    exact this h

theorem closedCircleOf_eq_iff (hC : C.IsPlanar)
    (z z' : (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles) :
    closedCircleOf hC B z = closedCircleOf hC B z' ↔
      C.toUnorientedDiagram.circleOf B z = C.toUnorientedDiagram.circleOf B z' := by
  rcases z with y | k <;> rcases z' with y' | k'
  · refine Iff.trans ?_
      (C.toUnorientedDiagram.circleThrough_eq_iff B (x := y) (y := y')).symm
    rw [stateSetoid_closed_iff]
    constructor
    · intro h
      refine (C.mem_stateClass_iff B).1 ?_
      have h' : closureUnder C.edge (C.smoothPartner B) (inl y) =
          closureUnder C.edge (C.smoothPartner B) (inl y') :=
        congrArg Subtype.val (inl_injective h)
      exact h' ▸ (C.mem_stateClass_iff B).2 (.refl _)
    · exact fun h => congrArg inl (Subtype.ext (closure_eq_of_stateSetoid h))
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨fun h => congrArg inr (inr_injective (α := _) h),
      fun h => congrArg inr (inr_injective (α := _) h)⟩

/-- The piece of a slot or a free circle between two states. -/
noncomputable def closedPiece (B B' : Finset (Fin C.numCrossings)) :
    (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles →
      Finset C.Place ⊕ Fin C.numFreeCircles :=
  Sum.map (fun y => C.sweepClass B B' {inl y}) id

/-- An edge of the cube of a code without end points is the saddle of the link diagram, the
circles of each state matched by the slots that they pass through. -/
theorem stateSaddle_closed (hC : C.IsPlanar) (h : B ⋖ B') :
    ∃ (e : C.toUnorientedDiagram.Circle B ≃ (stateSmoothing hC B).Circle)
      (e' : C.toUnorientedDiagram.Circle B' ≃ (stateSmoothing hC B').Circle),
      (∀ z, e (C.toUnorientedDiagram.circleOf B z) = closedCircleOf hC B z) ∧
      (∀ z, e' (C.toUnorientedDiagram.circleOf B' z) = closedCircleOf hC B' z) ∧
      (stateSaddle hC h).components =
        (C.toUnorientedDiagram.stateCobordism B B').components.map (ComponentData.map
          (atomMap (S := stateSmoothing hC B) (T := stateSmoothing hC B') e e' id)) := by
  set L := C.toUnorientedDiagram
  have hex : ∀ S, ∃ e : L.Circle S ≃ (stateSmoothing hC S).Circle,
      ∀ z, e (L.circleOf S z) = closedCircleOf hC S z := fun S => by
    let φ : L.Circle S → (stateSmoothing hC S).Circle := fun c =>
      closedCircleOf hC S (Function.surjInv (L.circleOf_surjective S) c)
    have hφ : ∀ z, φ (L.circleOf S z) = closedCircleOf hC S z := fun z =>
      (closedCircleOf_eq_iff hC _ _).2 (Function.surjInv_eq (L.circleOf_surjective S) _)
    refine ⟨Equiv.ofBijective φ ⟨fun c c' e => ?_, fun d => ?_⟩, hφ⟩
    · have := (closedCircleOf_eq_iff hC _ _).1 e
      exact ((Function.surjInv_eq (L.circleOf_surjective S) c).symm.trans this).trans
        (Function.surjInv_eq (L.circleOf_surjective S) c')
    · obtain ⟨z, rfl⟩ := closedCircleOf_surjective hC d
      exact ⟨_, hφ z⟩
  obtain ⟨e, he⟩ := hex B
  obtain ⟨e', he'⟩ := hex B'
  refine ⟨e, e', he, he', ?_⟩
  let f := L.circleOf B
  let g := L.circleOf B'
  let ψ := closedPiece B B'
  have hf : ∀ z, atomPiece hC B B' (inl (e (f z))) = ψ z := fun z => by
    rw [he]
    rcases z with y | k
    exacts [congrArg inl (sweepClass_closureUnder (.inl rfl) _), rfl]
  have hg : ∀ z, atomPiece hC B B' (inr (inl (e' (g z)))) = ψ z := fun z => by
    rw [he']
    rcases z with y | k
    exacts [congrArg inl (sweepClass_closureUnder (.inr rfl) _), rfl]
  have hψ : ∀ z z', ψ z = ψ z' ↔ (Setoid.ker f ⊔ Setoid.ker g) z z' := by
    intro z z'
    constructor
    · intro he₀
      rcases z with y | k <;> rcases z' with y' | k'
      · have hle : C.sweepSetoid B B' ≤ Setoid.comap
            (fun x : C.Place => x.elim inl fun i => i.elim0)
            (Setoid.ker f ⊔ Setoid.ker g) := by
          refine sup_le ?_ ?_ <;> rintro (u | i) (v | j) huv
          rotate_left 1
          · exact j.elim0
          · exact i.elim0
          · exact i.elim0
          rotate_left 1
          · exact j.elim0
          · exact i.elim0
          · exact i.elim0
          · exact (le_sup_left : Setoid.ker f ≤ _)
              ((L.circleThrough_eq_iff B).2 (stateSetoid_closed_iff.2 huv))
          · exact (le_sup_right : Setoid.ker g ≤ _)
              ((L.circleThrough_eq_iff B').2 (stateSetoid_closed_iff.2 huv))
        exact hle (sweepClass_singleton_eq_iff.1 (inl_injective (β := Fin C.numFreeCircles) he₀))
      · exact absurd he₀ inl_ne_inr
      · exact absurd he₀ inr_ne_inl
      · obtain rfl : k = k' := inr_injective (α := Finset C.Place) he₀
        exact Setoid.refl' _ _
    · intro hr
      have hle : Setoid.ker f ⊔ Setoid.ker g ≤ Setoid.ker ψ := by
        refine sup_le ?_ ?_ <;> intro u v huv <;> show ψ u = ψ v
        · rw [← hf, ← hf]; exact congrArg (atomPiece hC B B') (congrArg inl (congrArg e huv))
        · rw [← hg, ← hg]
          exact congrArg (atomPiece hC B B') (congrArg inr (congrArg inl (congrArg e' huv)))
      exact hle hr
  let m : Atom (L.stateSmoothing B) (L.stateSmoothing B') →
      Atom (stateSmoothing hC B) (stateSmoothing hC B') :=
    atomMap (S := stateSmoothing hC B) (T := stateSmoothing hC B') e e' id
  have hm : Function.Bijective m :=
    (Equiv.sumCongr e (Equiv.sumCongr e' (Equiv.refl _))).bijective
  symm
  show (Multiset.map _ _) = sweepComponents hC B B'
  refine eq_of_forall_mem (fun a => ?_) (countP_sweepComponents hC B B') ?_
    (fun p => nonempty_of_mem_sweepComponents hC) ?_
  · obtain ⟨a, rfl⟩ := hm.2 a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans ?_ ((L.stateCobordism B B').countP_eq_one a)
    classical
    refine Eq.trans (Multiset.countP_congr (p' := fun p => a ∈ p.boundary) rfl fun p _ => ?_)
      (by convert rfl)
    simp only [ComponentData.map_boundary, eq_iff_iff]
    exact ⟨fun h' => by
        obtain ⟨c, hc, e₀⟩ := Finset.mem_image.1 h'
        exact hm.1 e₀ ▸ hc,
      fun h' => Finset.mem_image_of_mem _ h'⟩
  all_goals
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    simp only [UnorientedDiagram.stateCobordism, connecting, Multiset.mem_map] at hq
    obtain ⟨c, -, rfl⟩ := hq
    induction c using Quotient.inductionOn with | _ z => ?_
  · refine Finset.Nonempty.image ⟨inl (f z), ?_⟩ _
    exact Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem _ (by simp))
  refine (mem_sweepComponents hC).2 ⟨inl (e (f z)), ?_⟩
  set q : ComponentData (Atom (L.stateSmoothing B) (L.stateSmoothing B')) :=
    ⟨classBoundary (S := L.stateSmoothing B) (T := L.stateSmoothing B') f g (Quotient.mk _ z),
      2 - (classBoundary (S := L.stateSmoothing B) (T := L.stateSmoothing B') f g
        (Quotient.mk _ z)).card, 0⟩
  set P : ComponentData (Atom (stateSmoothing hC B) (stateSmoothing hC B')) :=
    { boundary := {w | atomPiece hC B B' w = atomPiece hC B B' (inl (e (f z)))}
      degree := Sum.elim (fun K => -(({c ∈ B' \ B | inl (c, 0) ∈ K}).card : ℤ)) (fun _ => 0)
        (atomPiece hC B B' (inl (e (f z))))
      dots := 0 } with hPdef
  have hbd : (q.map m).boundary = P.boundary := by
    ext w
    obtain ⟨w, rfl⟩ := hm.2 w
    simp only [ComponentData.map_boundary, hm.1.mem_finset_image, P, Finset.mem_filter,
      Finset.mem_univ, true_and, hf, q, classBoundary]
    rcases w with c | c | i
    · obtain ⟨u, rfl⟩ := L.circleOf_surjective B c
      refine Iff.trans Finset.inl_mem_disjSum ?_
      rw [show atomPiece hC B B' (m (inl (f u))) = ψ u from hf u]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, hv, hvu⟩ => (hψ u z).2 ?_, fun h' => ⟨u, Quotient.sound ((hψ u z).1 h'), rfl⟩⟩
      exact Setoid.trans' _ ((le_sup_left : Setoid.ker f ≤ _) hvu.symm) (Quotient.exact hv)
    · obtain ⟨u, rfl⟩ := L.circleOf_surjective B' c
      refine Iff.trans Finset.inr_mem_disjSum (Iff.trans Finset.inl_mem_disjSum ?_)
      rw [show atomPiece hC B B' (m (inr (inl (g u)))) = ψ u from hg u]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, hv, hvu⟩ => (hψ u z).2 ?_, fun h' => ⟨u, Quotient.sound ((hψ u z).1 h'), rfl⟩⟩
      exact Setoid.trans' _ ((le_sup_right : Setoid.ker g ≤ _) hvu.symm) (Quotient.exact hv)
    · exact i.elim0
  refine ComponentData.ext hbd ?_ rfl
  have hP : P ∈ sweepComponents hC B B' := (mem_sweepComponents hC).2 ⟨inl (e (f z)), rfl⟩
  have hg0 := (hC.genus_zero_sweepComponents h hP).2
  have hw : ComponentData.walls P = ∅ := Subsingleton.elim _ _
  have hcard : (P.boundary.card : ℤ) = ComponentData.boundaryCircles P := by
    have h₁ := Finset.card_toLeft_add_card_toRight (u := P.boundary)
    have h₂ := Finset.card_toLeft_add_card_toRight (u := P.boundary.toRight)
    have h₃ : P.boundary.toRight.toRight.card = 0 := by
      rw [show P.boundary.toRight.toRight = ComponentData.walls P from rfl, hw, Finset.card_empty]
    rw [ComponentData.boundaryCircles, hw, Finset.image_empty, Finset.card_empty]
    omega
  have hq : q.boundary.card = P.boundary.card := by
    rw [← hbd, ComponentData.map_boundary, Finset.card_image_of_injective _ hm.1]
  rw [hw, Finset.card_empty] at hg0
  show 2 - (q.boundary.card : ℤ) = P.degree
  rw [hq]
  omega

end Closed

end Canon.UnorientedVirtualTangleDiagram
