import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CurlSaddle
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# The birth of a circle beside nothing

Its surface is a disc, and its entries form a chain map, both complexes having no differential.
-/

namespace Canon.ClarkMorrisonWalker.CapBirth

open CategoryTheory LinkDiagram LinkHomology Sum Relation

/-- The disc of the birth beside nothing has Euler characteristic one. -/
theorem eulerChar_birth :
    (stateSurface (isSeamPairing_crossingMate (D := circles 0) (D' := (circles 0).addCircle)
      (Equiv.refl _) ∅ (Finset.image (Equiv.refl _) ∅))
      (MovieStep.birthJoin (circles 0))).eulerChar = 1 := by
  classical
  let B' : Finset (Fin (circles 0).addCircle.numCrossings) :=
    (∅ : Finset (Fin 0)).image (Equiv.refl (Fin 0))
  have H := isSeamPairing_crossingMate (D := circles 0) (D' := (circles 0).addCircle)
    (Equiv.refl _) ∅ B'
  let S := disorientedSmoothing (circles 0) ∅
  let U := disorientedSmoothing (circles 0).addCircle B'
  have hS : IsEmpty S.Circle := ⟨fun c => by
    rcases c with ⟨s, hs⟩ | i
    · simp [unmarkedCircles] at hs
      obtain ⟨⟨x, -⟩, -⟩ := hs
      exact (x : Fin 0).elim0
    · exact (i : Fin 0).elim0⟩
  have hSm : IsEmpty S.Mark := ⟨fun m => (m.1.1 : Fin 0).elim0⟩
  have hUm : IsEmpty U.Mark := ⟨fun m => (m.1.1 : Fin 0).elim0⟩
  have hUc : ∀ c : U.Circle, c = inr (0 : Fin 1) := by
    rintro (⟨s, hs⟩ | i)
    · simp [unmarkedCircles] at hs
      obtain ⟨x, -⟩ := hs.1
      exact (x : Fin 0).elim0
    · exact congrArg inr (Fin.eq_zero (i : Fin 1))
  have hm : IsEmpty (S.Mark ⊕ U.Mark) := inferInstance
  have hz : IsEmpty (PairingSeam S U) := ⟨fun z => isEmptyElim z.1⟩
  have h1 : Fintype.card U.Circle = 1 := Fintype.card_eq_one_iff.2 ⟨_, hUc⟩
  have key := CurlSaddle.eulerChar_of_fibres H (fun u v => ∃ p q a b,
      MovieStep.birthJoin (circles 0) p q ∧ EndLiesOn ∅ B' p a ∧ EndLiesOn ∅ B' q b ∧
        endAtom ∅ B' H.seamOf a = u ∧ endAtom ∅ B' H.seamOf b = v)
    (fun _ => ()) (fun _ _ ⟨x, _, _⟩ => isEmptyElim x.1) (fun _ _ _ => rfl)
    (fun _ => ⟨inr (inl (inr (0 : Fin 1))), rfl⟩) (fun a b _ => ?_)
  · have hA : Fintype.card (SurfaceAtom S U (PairingSeam S U)) = 1 := by
      simp [SurfaceAtom, Fintype.card_sum, h1, Fintype.card_eq_zero]
    have hM : Fintype.card (S.Mark ⊕ U.Mark) = 0 := Fintype.card_eq_zero
    rw [Fintype.card_unit, hA, hM] at key
    exact mul_left_cancel₀ two_ne_zero (key.trans (by norm_num))
  · rcases a with a | a | ⟨z, -⟩
    · exact isEmptyElim (α := S.Circle) a
    · rcases b with b | b | ⟨z, -⟩
      · exact isEmptyElim (α := S.Circle) b
      · rw [hUc a, hUc b]
        exact .refl _
      · exact isEmptyElim (α := PairingSeam S U) z
    · exact isEmptyElim (α := PairingSeam S U) z

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The saddles of a diagram without crossings vanish. -/
theorem bracketHom_eq_zero (D : LinkDiagram) [IsEmpty (Fin D.numCrossings)] (r : ℤ) :
    bracketHom R ω D r = 0 := by
  funext B C
  exact if_neg fun h => by
    have h1 : (C : StateLayer D (r + 1)).1.card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
    omega

/-- The entries of the birth beside nothing form a chain map. -/
noncomputable def birthMap (h : IsSquareZero R ω (circles 0))
    (h' : IsSquareZero R ω (circles 0).addCircle) :
    disorientedComplex (circles 0) h ⟶ disorientedComplex (circles 0).addCircle h' :=
  haveI : IsEmpty (Fin (circles 0).numCrossings) := ⟨fun c => (c : Fin 0).elim0⟩
  haveI : IsEmpty (Fin (circles 0).addCircle.numCrossings) := ⟨fun c => (c : Fin 0).elim0⟩
  { f := fun r (B : StateLayer (circles 0) r) (B' : StateLayer (circles 0).addCircle r) =>
      MovieStep.sameStateEntry R ω (D := circles 0) (D' := (circles 0).addCircle)
        rfl (MovieStep.birthJoin _) B.1 B'.1
    comm' := fun r r' hr => by
      obtain rfl : r + 1 = r' := hr
      rw [show (disorientedComplex (circles 0) h).d r (r + 1) = bracketHom R ω (circles 0) r from
          CochainComplex.of_d _ _ _,
        show (disorientedComplex (circles 0).addCircle h').d r (r + 1) =
          bracketHom R ω (circles 0).addCircle r from CochainComplex.of_d _ _ _,
        bracketHom_eq_zero, bracketHom_eq_zero]
      exact Limits.comp_zero.trans Limits.zero_comp.symm }

variable {R ω}

/-- The entries of the birth beside nothing are a map of that step. -/
theorem birthMap_isStepMap {h : IsSquareZero R ω (circles 0)}
    {h' : IsSquareZero R ω (circles 0).addCircle} :
    (MovieStep.birth (circles 0)).IsDisorientedStepMap (h := h) (h' := h') (birthMap R ω h h') := by
  intro B B'
  have hB : B = ∅ := Finset.eq_empty_of_forall_notMem fun c => (c : Fin 0).elim0
  have hB' : B' = ∅ := Finset.eq_empty_of_forall_notMem fun c => (c : Fin 0).elim0
  subst hB hB'
  exact (dif_pos rfl).trans rfl

/-- The map of a birth has quantum degree one. -/
theorem birthMap_isHomogeneous {h : IsSquareZero R ω (circles 0)}
    {h' : IsSquareZero R ω (circles 0).addCircle} : IsHomogeneous (birthMap R ω h h') 1 := by
  intro r B B'
  obtain ⟨B, hB⟩ := B
  obtain ⟨B', hB'⟩ := B'
  obtain rfl : B = ∅ := Finset.eq_empty_of_forall_notMem fun c => (c : Fin 0).elim0
  obtain rfl : B' = ∅ := Finset.eq_empty_of_forall_notMem fun c => (c : Fin 0).elim0
  show MovieStep.sameStateEntry R ω (D := circles 0) (D' := (circles 0).addCircle) rfl
    (MovieStep.birthJoin _) ∅ ∅ ∈ _
  unfold MovieStep.sameStateEntry
  rw [if_pos (by decide)]
  show _ ∈ UndottedDisorientedCob.ofEulerChar R ω
    (1 + stateShift (circles 0) ∅ - stateShift (circles 0).addCircle ∅) _ _
  rw [show (1 : ℤ) + stateShift (circles 0) ∅ - stateShift (circles 0).addCircle ∅ = 1 from by
    unfold stateShift; decide]
  exact Submodule.subset_span ⟨_, _, eulerChar_birth, rfl⟩

/-- The maps of a movie of one step are the maps of the step. -/
theorem movieMap_single {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
    {hD : IsSquareZero R ω D} {hD' : IsSquareZero R ω D'}
    {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    (step : MovieStep D D') (lt : a < b) (hs : T.IsSliceAt b L')
    (hsw : step.IsSweptOut T a b V V') {φ : disorientedComplex D hD ⟶ disorientedComplex D' hD'} :
    ((Movie.nil V).cons step lt hs hsw).IsDisorientedMovieMap R ω hD hD' φ ↔
      step.IsDisorientedStepMap (h := hD) (h' := hD') φ := by
  simp only [Movie.IsDisorientedMovieMap]
  constructor
  · rintro ⟨_, _, χ, rfl, hχ, rfl⟩
    rw [Category.id_comp]
    exact hχ
  · exact fun hφ => ⟨hD, 𝟙 _, φ, rfl, hφ, (Category.id_comp _).symm⟩

end Canon.ClarkMorrisonWalker.CapBirth
