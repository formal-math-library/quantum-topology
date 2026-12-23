import Canon.Other.Proofs.FiniteType.Jacobi.Stack
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# Stacking respects the relations between Jacobi diagrams

Stacking one diagram on another commutes with reversing vertices, with the IHX and STU moves and
with isomorphisms, and it is associative up to isomorphism, with the bare diagram as unit.
-/

namespace Canon.FiniteType

open JacobiDiagram

namespace JacobiDiagram

variable {m : ℕ} {C : Type*} (D D' : JacobiDiagram (Skeleton.strands m) C)

theorem mate_stack (e : D.Ends ⊕ D'.Ends) :
    (D.stack D').mate (D.stackEnd D' e) = D.stackEnd D' (Sum.map D.mate D'.mate e) :=
  mate_ofBijection ..

@[simp] theorem stack_numVertices :
    (D.stack D').numVertices = D.numVertices + D'.numVertices := rfl

@[simp] theorem stack_numLegs : (D.stack D').numLegs = D.numLegs + D'.numLegs := rfl

@[simp] theorem stack_numPoints (c : (Skeleton.strands m).Component) :
    (D.stack D').numPoints c = D'.numPoints c + D.numPoints c := rfl

@[simp] theorem mergePoints_numVertices {X : Skeleton} (E : JacobiDiagram X C) (x : X.Component)
    (p : ℕ) (hp : p + 1 < E.numPoints x) :
    (E.mergePoints x p hp).numVertices = E.numVertices + 1 := rfl

@[simp] theorem mergePoints_numLegs {X : Skeleton} (E : JacobiDiagram X C) (x : X.Component)
    (p : ℕ) (hp : p + 1 < E.numPoints x) : (E.mergePoints x p hp).numLegs = E.numLegs := rfl

@[simp] theorem mergePoints_numPoints {X : Skeleton} (E : JacobiDiagram X C) (x : X.Component)
    (p : ℕ) (hp : p + 1 < E.numPoints x) (y : X.Component) :
    (E.mergePoints x p hp).numPoints y = if y = x then E.numPoints y - 1 else E.numPoints y := rfl

/-- The identification of two ranges of numbers of the same length. -/
def castEquiv {k l : ℕ} (h : k = l) : Fin k ≃ Fin l :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem castEquiv_apply {k l : ℕ} (h : k = l) (i : Fin k) :
    castEquiv h i = Fin.cast h i := rfl

/-- Stacking does not create closed components. -/
theorem HasNoClosedComponent.stack {D D' : JacobiDiagram (Skeleton.strands m) C}
    (h : D.HasNoClosedComponent) (h' : D'.HasNoClosedComponent) :
    (D.stack D').HasNoClosedComponent := by
  have key : ∀ (E : JacobiDiagram (Skeleton.strands m) C) (φ : E.Ends → (D.stack D').Ends),
      (∀ a, (D.stack D').mate (φ a) = φ (E.mate a)) →
      (∀ w i j, (D.stack D').Reach (φ (vertexEnd w i)) (φ (vertexEnd w j))) →
      (∀ b, ∃ b', φ (.inr b) = .inr b') → ∀ a, E.ReachesBoundary a →
        (D.stack D').ReachesBoundary (φ a) := by
    intro E φ hm hv hb a ha
    refine ha.induction (P := fun a => (D.stack D').ReachesBoundary (φ a)) (fun b => ?_)
      (fun a ih => ?_) (fun w i j ih => ih.of_reach (hv w i j))
    · obtain ⟨b', hb'⟩ := hb b
      rw [hb']
      exact reachesBoundary_inr b'
    · exact ih.of_reach (Relation.ReflTransGen.single (Or.inl (hm a)))
  refine hasNoClosedComponent_iff.2 fun a => ?_
  obtain ⟨a | a, rfl⟩ := (D.stackEnd_bijective D').2 a
  · refine key D (fun a => D.stackEnd D' (.inl a)) (fun a => D.mate_stack D' (.inl a))
      (fun w i j => reach_vertexEnd _ i j) ?_ a (h.reachesBoundary a)
    rintro (⟨c, p⟩ | j) <;> exact ⟨_, rfl⟩
  · refine key D' (fun a => D.stackEnd D' (.inr a)) (fun a => D.mate_stack D' (.inr a))
      (fun w i j => reach_vertexEnd _ i j) ?_ a (h'.reachesBoundary a)
    rintro (⟨c, p⟩ | j) <;> exact ⟨_, rfl⟩

/-- The permutation of the ends of the stacked diagram given by permutations of the ends of the
two factors. -/
noncomputable def stackPerm (g : Equiv.Perm D.Ends) (g' : Equiv.Perm D'.Ends) :
    Equiv.Perm (D.stack D').Ends :=
  (Equiv.ofBijective _ (D.stackEnd_bijective D')).permCongr (Equiv.sumCongr g g')

theorem stackPerm_apply (g : Equiv.Perm D.Ends) (g' : Equiv.Perm D'.Ends) (e : D.Ends ⊕ D'.Ends) :
    D.stackPerm D' g g' (D.stackEnd D' e) = D.stackEnd D' (Sum.map g g' e) := by
  have : (Equiv.ofBijective _ (D.stackEnd_bijective D')).symm (D.stackEnd D' e) = e :=
    Equiv.ofBijective_symm_apply_apply _ (D.stackEnd_bijective D') e
  exact congrArg (fun x => D.stackEnd D' (Equiv.sumCongr g g' x)) this

theorem stack_rewire (g : Equiv.Perm D.Ends) (g' : Equiv.Perm D'.Ends) :
    (D.rewire g).stack (D'.rewire g') = (D.stack D').rewire (D.stackPerm D' g g') := by
  refine ext_of_mate rfl (funext fun a => ?_)
  obtain ⟨e, rfl⟩ := (D.stackEnd_bijective D').2 a
  have key : ∀ x : D.Ends ⊕ D'.Ends,
      (D.rewire g).stackEnd (D'.rewire g') x = D.stackEnd D' x := by
    rintro ((⟨w, k⟩ | ⟨c, p⟩ | j) | (⟨w, k⟩ | ⟨c, p⟩ | j)) <;> rfl
  have h1 := (D.rewire g).mate_stack (D'.rewire g') e
  refine (congrArg _ (key e)).symm.trans (h1.trans ((key _).trans ?_))
  have h2 : (D.stackPerm D' g g').symm (D.stackEnd D' e) =
      D.stackEnd D' (Sum.map g.symm g'.symm e) := by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [stackPerm_apply]
    rcases e with e | e <;> simp only [Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply] <;> rfl
  have h3 := congrArg (D.stackPerm D' g g')
    ((D.mate_stack D' (Sum.map g.symm g'.symm e)))
  rw [stackPerm_apply, ← h2] at h3
  refine Eq.trans ?_ h3.symm
  rcases e with e | e <;> rfl

theorem rewire_refl (E : JacobiDiagram (Skeleton.strands m) C) : E.rewire (Equiv.refl _) = E :=
  ext_of_mate rfl (funext fun _ => rfl)

theorem stackPerm_swap_left (a b : D.Ends) :
    D.stackPerm D' (Equiv.swap a b) (Equiv.refl _) =
      Equiv.swap (D.stackEnd D' (.inl a)) (D.stackEnd D' (.inl b)) := by
  apply Equiv.ext
  intro x
  obtain ⟨e, rfl⟩ := (D.stackEnd_bijective D').2 x
  refine (D.stackPerm_apply D' _ _ e).trans ?_
  have hf : Function.Injective fun y => D.stackEnd D' (.inl y) :=
    (D.stackEnd_bijective D').1.comp Sum.inl_injective
  rcases e with e | e
  · exact (hf.swap_apply a b e).symm
  · exact (Equiv.swap_apply_of_ne_of_ne ((D.stackEnd_bijective D').1.ne Sum.inr_ne_inl)
      ((D.stackEnd_bijective D').1.ne Sum.inr_ne_inl)).symm

theorem stackPerm_swap_right (a b : D'.Ends) :
    D.stackPerm D' (Equiv.refl _) (Equiv.swap a b) =
      Equiv.swap (D.stackEnd D' (.inr a)) (D.stackEnd D' (.inr b)) := by
  apply Equiv.ext
  intro x
  obtain ⟨e, rfl⟩ := (D.stackEnd_bijective D').2 x
  refine (D.stackPerm_apply D' _ _ e).trans ?_
  have hf : Function.Injective fun y => D.stackEnd D' (.inr y) :=
    (D.stackEnd_bijective D').1.comp Sum.inr_injective
  rcases e with e | e
  · exact (Equiv.swap_apply_of_ne_of_ne ((D.stackEnd_bijective D').1.ne Sum.inl_ne_inr)
      ((D.stackEnd_bijective D').1.ne Sum.inl_ne_inr)).symm
  · exact (hf.swap_apply a b e).symm

theorem stackPerm_mul (g h : Equiv.Perm D.Ends) (g' h' : Equiv.Perm D'.Ends) :
    D.stackPerm D' (g * h) (g' * h') = D.stackPerm D' g g' * D.stackPerm D' h h' := by
  apply Equiv.ext
  intro a
  obtain ⟨e, rfl⟩ := (D.stackEnd_bijective D').2 a
  refine (D.stackPerm_apply D' _ _ e).trans ?_
  show _ = D.stackPerm D' g g' (D.stackPerm D' h h' _)
  rw [stackPerm_apply, stackPerm_apply]
  rcases e with e | e <;> rfl

theorem flipVertex_stack_left (w : Fin D.numVertices) :
    (D.flipVertex w).stack D' = (D.stack D').flipVertex (w.castAdd _) := by
  have := D.stack_rewire D' (Equiv.swap (vertexEnd w 1) (vertexEnd w 2)) (Equiv.refl _)
  rw [rewire_refl, stackPerm_swap_left] at this
  exact this

theorem flipVertex_stack_right (w : Fin D'.numVertices) :
    D.stack (D'.flipVertex w) = (D.stack D').flipVertex (w.natAdd _) := by
  have := D.stack_rewire D' (Equiv.refl _) (Equiv.swap (vertexEnd w 1) (vertexEnd w 2))
  rw [rewire_refl, stackPerm_swap_right] at this
  exact this

theorem stackPerm_ihxCycle_left (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) :
    D.stackPerm D' (D.ihxCycle u i w j) (Equiv.refl _) =
      (D.stack D').ihxCycle (u.castAdd _) i (w.castAdd _) j := by
  rw [ihxCycle, show (Equiv.refl D'.Ends) = Equiv.refl _ * Equiv.refl _ from rfl, stackPerm_mul,
    stackPerm_swap_left, stackPerm_swap_left]
  rfl

theorem stackPerm_ihxCycle_right (u : Fin D'.numVertices) (i : Fin 3) (w : Fin D'.numVertices)
    (j : Fin 3) :
    D.stackPerm D' (Equiv.refl _) (D'.ihxCycle u i w j) =
      (D.stack D').ihxCycle (u.natAdd _) i (w.natAdd _) j := by
  rw [ihxCycle, show (Equiv.refl D.Ends) = Equiv.refl _ * Equiv.refl _ from rfl, stackPerm_mul,
    stackPerm_swap_right, stackPerm_swap_right]
  rfl

theorem swapPoints_stack_left (c : (Skeleton.strands m).Component) (p : ℕ)
    (hp : p + 1 < D.numPoints c) :
    (D.swapPoints c p hp).stack D' = (D.stack D').swapPoints c (D'.numPoints c + p)
      (show D'.numPoints c + p + 1 < D'.numPoints c + D.numPoints c by omega) := by
  have := D.stack_rewire D' (Equiv.swap (pointEnd c ⟨p, by omega⟩) (pointEnd c ⟨p + 1, hp⟩))
    (Equiv.refl _)
  rw [rewire_refl, stackPerm_swap_left] at this
  exact this

theorem swapPoints_stack_right (c : (Skeleton.strands m).Component) (p : ℕ)
    (hp : p + 1 < D'.numPoints c) :
    D.stack (D'.swapPoints c p hp) = (D.stack D').swapPoints c p
      (show p + 1 < D'.numPoints c + D.numPoints c by omega) := by
  have := D.stack_rewire D' (Equiv.refl _)
    (Equiv.swap (pointEnd c ⟨p, by omega⟩) (pointEnd c ⟨p + 1, hp⟩))
  rw [rewire_refl, stackPerm_swap_right] at this
  exact this

set_option backward.isDefEq.respectTransparency false in
/-- Stacking isomorphic diagrams gives isomorphic diagrams. -/
noncomputable def Iso.stack {D₁ D₂ D₁' D₂' : JacobiDiagram (Skeleton.strands m) C}
    (e : D₁.Iso D₁') (e' : D₂.Iso D₂') : (D₁.stack D₂).Iso (D₁'.stack D₂') where
  vertexEquiv := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e.vertexEquiv e'.vertexEquiv).trans finSumFinEquiv)
  rotation := Fin.append e.rotation e'.rotation
  numPoints_eq := funext fun c => congrArg₂ (· + ·) (congrFun e'.numPoints_eq c)
    (congrFun e.numPoints_eq c)
  pointPerm _ := 1
  isRenumbering := Skeleton.isRenumbering_one _
  legEquiv := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e.legEquiv e'.legEquiv).trans finSumFinEquiv)
  colour_comp j := by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · show Fin.append D₁'.colour D₂'.colour (finSumFinEquiv (Sum.map e.legEquiv e'.legEquiv
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))))) =
        Fin.append D₁.colour D₂.colour (finSumFinEquiv (Sum.inl j))
      rw [Equiv.symm_apply_apply]
      simpa using e.colour_comp j
    · show Fin.append D₁'.colour D₂'.colour (finSumFinEquiv (Sum.map e.legEquiv e'.legEquiv
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))))) =
        Fin.append D₁.colour D₂.colour (finSumFinEquiv (Sum.inr j))
      rw [Equiv.symm_apply_apply]
      simpa using e'.colour_comp j
  mate_comm a := by
    obtain ⟨x, rfl⟩ := (D₁.stackEnd_bijective D₂).2 a
    have hperm : ∀ (c : (Skeleton.strands m).Component) (p : Fin (D₁.numPoints c)),
        e.pointPerm c p = p := by
      rintro (⟨_, h⟩ | c) p
      · exact absurd h (Nat.not_lt_zero _)
      · rw [e.isRenumbering.2 c]; rfl
    have hperm' : ∀ (c : (Skeleton.strands m).Component) (p : Fin (D₂.numPoints c)),
        e'.pointPerm c p = p := by
      rintro (⟨_, h⟩ | c) p
      · exact absurd h (Nat.not_lt_zero _)
      · rw [e'.isRenumbering.2 c]; rfl
    have key : ∀ x : D₁.Ends ⊕ D₂.Ends,
        relabelEnd (finSumFinEquiv.symm.trans
            ((Equiv.sumCongr e.vertexEquiv e'.vertexEquiv).trans finSumFinEquiv))
          (Fin.append e.rotation e'.rotation)
          (show (D₁.stack D₂).numPoints = (D₁'.stack D₂').numPoints from
            funext fun c => congrArg₂ (· + ·) (congrFun e'.numPoints_eq c)
              (congrFun e.numPoints_eq c))
          (fun c => (1 : Equiv.Perm (Fin ((D₁.stack D₂).numPoints c))))
          (finSumFinEquiv.symm.trans
            ((Equiv.sumCongr e.legEquiv e'.legEquiv).trans finSumFinEquiv))
          (D₁.stackEnd D₂ x) =
        D₁'.stackEnd D₂' (Sum.map
          (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun c => e.pointPerm c) e.legEquiv)
          (relabelEnd e'.vertexEquiv e'.rotation e'.numPoints_eq (fun c => e'.pointPerm c)
            e'.legEquiv) x) := by
      intro x
      apply endVal_injective
      rcases x with (⟨w, k⟩ | ⟨c, p⟩ | j) | (⟨w, k⟩ | ⟨c, p⟩ | j) <;>
        simp [stackEnd, relabelEnd, endVal, hperm, hperm', congrFun e'.numPoints_eq]
    refine ((congrArg _ (D₁.mate_stack D₂ x)).trans (key _)).trans ?_
    refine Eq.trans ?_ (congrArg _ (key x)).symm
    refine Eq.trans (congrArg _ ?_) (D₁'.mate_stack D₂' _).symm
    rcases x with x | x
    · exact congrArg Sum.inl (e.mate_comm x)
    · exact congrArg Sum.inr (e'.mate_comm x)

set_option backward.isDefEq.respectTransparency false in
/-- Merging two neighbouring vertices of the upper factor commutes with stacking. -/
noncomputable def mergePointsStackLeft (c : (Skeleton.strands m).Component) (p : ℕ)
    (hp : p + 1 < D.numPoints c) :
    ((D.mergePoints c p hp).stack D').Iso ((D.stack D').mergePoints c (D'.numPoints c + p)
      (show D'.numPoints c + p + 1 < D'.numPoints c + D.numPoints c by omega)) :=
  Iso.ofParam
    ({ toFun := fun w => ⟨if (w : ℕ) < D.numVertices then w
          else if (w : ℕ) = D.numVertices then D.numVertices + D'.numVertices else w - 1, by
        have hw : (w : ℕ) < D.numVertices + 1 + D'.numVertices := w.2
        show _ < D.numVertices + D'.numVertices + 1
        split_ifs <;> omega⟩
       invFun := fun w => ⟨if (w : ℕ) < D.numVertices then w
          else if (w : ℕ) = D.numVertices + D'.numVertices then D.numVertices else w + 1, by
        have hw : (w : ℕ) < D.numVertices + D'.numVertices + 1 := w.2
        show _ < D.numVertices + 1 + D'.numVertices
        split_ifs <;> omega⟩
       left_inv := fun w => Fin.ext (by
        have hw : (w : ℕ) < D.numVertices + 1 + D'.numVertices := w.2
        dsimp only
        grind)
       right_inv := fun w => Fin.ext (by
        have hw : (w : ℕ) < D.numVertices + D'.numVertices + 1 := w.2
        dsimp only
        grind) } :
      Fin ((D.mergePoints c p hp).stack D').numVertices ≃
        Fin ((D.stack D').mergePoints c (D'.numPoints c + p)
          (show D'.numPoints c + p + 1 < D'.numPoints c + D.numPoints c by omega)).numVertices)
    (funext fun y => by
      show D'.numPoints y + (if y = c then _ else _) =
        if y = c then D'.numPoints y + D.numPoints y - 1 else D'.numPoints y + D.numPoints y
      split_ifs with h
      · subst h; omega
      · rfl)
    (Equiv.refl _) (fun _ => rfl)
    (Sum.map (Sum.map D.mate Fin.rev) D'.mate)
    ((D.mergePoints c p hp).stackEnd D' ∘ Sum.map (D.mergeEnd c p hp) id)
    (((D.mergePoints c p hp).stackEnd_bijective D').2.comp
      (Function.Surjective.sumMap (D.mergeEnd_bijective c p hp).2 Function.surjective_id))
    (fun e => (D.stack D').mergeEnd c (D'.numPoints c + p)
      (show D'.numPoints c + p + 1 < D'.numPoints c + D.numPoints c by omega)
      (match e with
        | .inl (.inl a) => .inl (D.stackEnd D' (.inl a))
        | .inl (.inr i) => .inr i
        | .inr b => .inl (D.stackEnd D' (.inr b))))
    (fun e => by
      refine (((D.mergePoints c p hp).mate_stack D' _)).trans (congrArg _ ?_)
      rcases e with e | e
      · exact congrArg Sum.inl (D.mate_mergePoints c p hp e)
      · rfl)
    (fun e => by
      refine ((D.stack D').mate_mergePoints c _ _ _).trans (congrArg _ ?_)
      rcases e with (e | e) | e
      · exact congrArg Sum.inl (D.mate_stack D' (.inl e))
      · rfl
      · exact congrArg Sum.inl (D.mate_stack D' (.inr e)))
    (fun e => by
      apply endVal_injective
      rcases e with ((⟨w, k⟩ | ⟨y, q⟩ | j) | i) | (⟨w, k⟩ | ⟨y, q⟩ | j)
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · rcases eq_or_ne y c with rfl | hy
        · rcases lt_trichotomy (q : ℕ) p with h | h | h
          · simp [relabelEnd, endVal, mergeEnd, stackEnd, h.ne, show ¬ (q : ℕ) = p + 1 by omega,
              show ¬ p + 1 < (q : ℕ) by omega,
              show D'.numPoints y + (q : ℕ) ≠ D'.numPoints y + p + 1 by omega,
              show ¬ D'.numPoints y + p + 1 < D'.numPoints y + (q : ℕ) by omega]
          · simp [relabelEnd, endVal, mergeEnd, stackEnd, h]
          · rcases eq_or_ne (q : ℕ) (p + 1) with h' | h'
            · simp [relabelEnd, endVal, mergeEnd, stackEnd, h', Nat.add_assoc]
            · simp [relabelEnd, endVal, mergeEnd, stackEnd, h.ne', h',
                  show p + 1 < (q : ℕ) by omega,
                show D'.numPoints y + (q : ℕ) ≠ D'.numPoints y + p + 1 by omega,
                show D'.numPoints y + p + 1 < D'.numPoints y + (q : ℕ) by omega]
              omega
        · simp [relabelEnd, endVal, mergeEnd, stackEnd, hy]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · fin_cases i <;> simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd,
          show ¬ D.numVertices + 1 + (w : ℕ) < D.numVertices by omega,
          show D.numVertices + 1 + (w : ℕ) ≠ D.numVertices by omega]
      · rcases eq_or_ne y c with rfl | hy
        · simp [relabelEnd, endVal, mergeEnd, stackEnd,
            show (q : ℕ) ≠ D'.numPoints y + p by omega,
            show (q : ℕ) ≠ D'.numPoints y + p + 1 by omega,
            show ¬ D'.numPoints y + p + 1 < (q : ℕ) by omega]
        · simp [relabelEnd, endVal, mergeEnd, stackEnd, hy]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd])

set_option backward.isDefEq.respectTransparency false in
/-- Merging two neighbouring vertices of the lower factor commutes with stacking. -/
noncomputable def mergePointsStackRight (c : (Skeleton.strands m).Component) (p : ℕ)
    (hp : p + 1 < D'.numPoints c) :
    (D.stack (D'.mergePoints c p hp)).Iso ((D.stack D').mergePoints c p
      (show p + 1 < D'.numPoints c + D.numPoints c by omega)) :=
  Iso.ofParam (castEquiv (Nat.add_assoc _ _ _).symm)
    (funext fun y => by
      show (if y = c then _ else _) + D.numPoints y =
        if y = c then D'.numPoints y + D.numPoints y - 1 else D'.numPoints y + D.numPoints y
      split_ifs with h
      · subst h; omega
      · rfl)
    (Equiv.refl _) (fun _ => rfl)
    (Sum.map D.mate (Sum.map D'.mate Fin.rev))
    (D.stackEnd (D'.mergePoints c p hp) ∘ Sum.map id (D'.mergeEnd c p hp))
    ((D.stackEnd_bijective _).2.comp
      (Function.Surjective.sumMap Function.surjective_id (D'.mergeEnd_bijective c p hp).2))
    (fun e => (D.stack D').mergeEnd c p
      (show p + 1 < D'.numPoints c + D.numPoints c by omega)
      (match e with
        | .inl a => .inl (D.stackEnd D' (.inl a))
        | .inr (.inl b) => .inl (D.stackEnd D' (.inr b))
        | .inr (.inr i) => .inr i))
    (fun e => by
      refine ((D.mate_stack (D'.mergePoints c p hp) _)).trans (congrArg _ ?_)
      rcases e with e | e
      · rfl
      · exact congrArg Sum.inr (D'.mate_mergePoints c p hp e))
    (fun e => by
      refine ((D.stack D').mate_mergePoints c _ _ _).trans (congrArg _ ?_)
      rcases e with e | e | e
      · exact congrArg Sum.inl (D.mate_stack D' (.inl e))
      · exact congrArg Sum.inl (D.mate_stack D' (.inr e))
      · rfl)
    (fun e => by
      apply endVal_injective
      rcases e with (⟨w, k⟩ | ⟨y, q⟩ | j) | (⟨w, k⟩ | ⟨y, q⟩ | j) | i
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · rcases eq_or_ne y c with rfl | hy
        · simp [relabelEnd, endVal, mergeEnd, stackEnd,
            show D'.numPoints y + (q : ℕ) ≠ p by omega,
            show D'.numPoints y + (q : ℕ) ≠ p + 1 by omega,
            show p + 1 < D'.numPoints y + (q : ℕ) by omega]
          omega
        · simp [relabelEnd, endVal, mergeEnd, stackEnd, hy]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · rcases eq_or_ne y c with rfl | hy
        · rcases eq_or_ne (q : ℕ) p with h | h
          · simp [relabelEnd, endVal, mergeEnd, stackEnd, h]
          · rcases eq_or_ne (q : ℕ) (p + 1) with h' | h'
            · simp [relabelEnd, endVal, mergeEnd, stackEnd, h']
            · simp [relabelEnd, endVal, mergeEnd, stackEnd, h, h']
        · simp [relabelEnd, endVal, mergeEnd, stackEnd, hy]
      · simp [relabelEnd, endVal, mergeEnd, stackEnd]
      · fin_cases i <;> simp [relabelEnd, endVal, mergeEnd, stackEnd])

set_option backward.isDefEq.respectTransparency false in
/-- Stacking is associative up to isomorphism. -/
noncomputable def stackAssoc (D₁ D₂ D₃ : JacobiDiagram (Skeleton.strands m) C) :
    ((D₁.stack D₂).stack D₃).Iso (D₁.stack (D₂.stack D₃)) :=
  Iso.ofParam (castEquiv (Nat.add_assoc _ _ _))
    (funext fun _ => (Nat.add_assoc _ _ _).symm)
    (castEquiv (Nat.add_assoc _ _ _))
    (fun j => congrFun (Fin.append_assoc D₁.colour D₂.colour D₃.colour).symm j)
    (Sum.map D₁.mate (Sum.map D₂.mate D₃.mate))
    ((D₁.stack D₂).stackEnd D₃ ∘ Sum.map (D₁.stackEnd D₂) id ∘ (Equiv.sumAssoc _ _ _).symm)
    (((D₁.stack D₂).stackEnd_bijective D₃).2.comp ((Function.Surjective.sumMap
      (D₁.stackEnd_bijective D₂).2 Function.surjective_id).comp (Equiv.surjective _)))
    (D₁.stackEnd (D₂.stack D₃) ∘ Sum.map id (D₂.stackEnd D₃))
    (fun e => by
      refine ((D₁.stack D₂).mate_stack D₃ _).trans (congrArg _ ?_)
      rcases e with e | e | e
      · exact congrArg Sum.inl (D₁.mate_stack D₂ (.inl e))
      · exact congrArg Sum.inl (D₁.mate_stack D₂ (.inr e))
      · rfl)
    (fun e => by
      refine (D₁.mate_stack (D₂.stack D₃) _).trans (congrArg _ ?_)
      rcases e with e | e | e
      · rfl
      · exact congrArg Sum.inr (D₂.mate_stack D₃ (.inl e))
      · exact congrArg Sum.inr (D₂.mate_stack D₃ (.inr e)))
    (fun e => by
      apply endVal_injective
      rcases e with (⟨w, k⟩ | ⟨y, q⟩ | j) | (⟨w, k⟩ | ⟨y, q⟩ | j) | (⟨w, k⟩ | ⟨y, q⟩ | j) <;>
        simp [relabelEnd, endVal, stackEnd, Nat.add_assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The bare diagram is a unit on the left. -/
noncomputable def bareStack : ((bare m C).stack D).Iso D :=
  Iso.ofParam (castEquiv (Nat.zero_add _))
    (funext fun _ => Nat.add_zero _) (castEquiv (Nat.zero_add _))
    (fun j => (congrFun (Fin.elim0_append D.colour) j).symm)
    D.mate (fun a => (bare m C).stackEnd D (.inr a))
    (fun x => by
      obtain ⟨(⟨w, _⟩ | ⟨_, p⟩ | j) | a, rfl⟩ := ((bare m C).stackEnd_bijective D).2 x
      · exact w.elim0
      · exact p.elim0
      · exact j.elim0
      · exact ⟨a, rfl⟩)
    id (fun a => (bare m C).mate_stack D (.inr a)) (fun _ => rfl)
    (fun e => by
      apply endVal_injective
      rcases e with ⟨w, k⟩ | ⟨y, q⟩ | j <;> simp [relabelEnd, endVal, stackEnd, bare])

set_option backward.isDefEq.respectTransparency false in
/-- The bare diagram is a unit on the right. -/
noncomputable def stackBare : (D.stack (bare m C)).Iso D :=
  Iso.ofParam (Equiv.refl _)
    (funext fun _ => Nat.zero_add _) (Equiv.refl _)
    (fun j => (congrFun (Fin.append_elim0 D.colour) j).symm)
    D.mate (fun a => D.stackEnd (bare m C) (.inl a))
    (fun x => by
      obtain ⟨a | (⟨w, _⟩ | ⟨_, p⟩ | j), rfl⟩ := (D.stackEnd_bijective (bare m C)).2 x
      · exact ⟨a, rfl⟩
      · exact w.elim0
      · exact p.elim0
      · exact j.elim0)
    id (fun a => D.mate_stack (bare m C) (.inl a)) (fun _ => rfl)
    (fun e => by
      apply endVal_injective
      rcases e with ⟨w, k⟩ | ⟨y, q⟩ | j <;> simp [relabelEnd, endVal, stackEnd, bare])

set_option backward.isDefEq.respectTransparency false in
/-- Without strands the stacking is commutative up to isomorphism. -/
noncomputable def stackComm (D D' : JacobiDiagram (Skeleton.strands 0) C) :
    (D.stack D').Iso (D'.stack D) :=
  Iso.ofParam finAddFlip (funext fun _ => Nat.add_comm _ _) finAddFlip
    (fun j => by
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
      · simp [JacobiDiagram.stack, ofBijection]
      · simp [JacobiDiagram.stack, ofBijection])
    (Sum.map D.mate D'.mate) (D.stackEnd D') (D.stackEnd_bijective D').2
    (D'.stackEnd D ∘ Sum.swap)
    (D.mate_stack D')
    (fun e => by
      refine (D'.mate_stack D _).trans (congrArg _ ?_)
      rcases e with e | e <;> rfl)
    (fun e => by
      apply endVal_injective
      rcases e with (⟨w, k⟩ | ⟨⟨c, h⟩ | ⟨c, h⟩, q⟩ | j) | (⟨w, k⟩ | ⟨⟨c, h⟩ | ⟨c, h⟩, q⟩ | j)
      all_goals first
        | exact absurd h (Nat.not_lt_zero _)
        | simp [relabelEnd, endVal, stackEnd])

end JacobiDiagram

end Canon.FiniteType
