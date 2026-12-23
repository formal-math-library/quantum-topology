/-
Wehrli's formal bracket of a link diagram is the constant complex of its code.
-/
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.StatementNotions.Mutation.CodeComplex
import Canon.Lemmas.StatementNotions.Mutation.Delooping
import Canon.Lemmas.StatementNotions.Mutation.EmptyComplex

/-!
# The bracket of a link diagram in Wehrli's category

Splitting the loops off turns every saddle into its Khovanov matrix over `𝔽₂`, so the formal
bracket of a diagram without ends is isomorphic to the complex of empty smoothings of the based
Khovanov complex of its code.  Hence equal dimensions of Khovanov homology over `𝔽₂` give
homotopy equivalent brackets.

## Main results

* `KhovanovB.Wehrli.nonempty_bracketIso`: the isomorphism.
* `KhovanovB.Wehrli.nonempty_homotopyEquiv_formalBracket`: brackets of diagrams whose homologies
  have the same dimensions.
-/

open CategoryTheory BarNatan GradedModule GradedMatrix

noncomputable section

namespace KhovanovB.Wehrli

open Diagram

variable (X : OrientedTangleDiagram [])

/-- The generators of the split bracket: a state and a state of its smoothing. -/
abbrev Generator : Type := Σ e : X.State, Finset (X.smoothing e).Loop

/-- The place and the degree of a generator. -/
def generatorGrading (p : Generator X) : ℤ × ℤ :=
  ((cubeHeight p.1 : ℤ) - X.numNegative,
    (X.smoothing p.1).stateDegree p.2 + cubeHeight p.1 + X.numPositive - 2 * X.numNegative)

/-- The matrix of a saddle over `𝔽₂` between two generators. -/
def generatorMatrix : Matrix (Generator X) (Generator X) (ZMod 2) :=
  Matrix.of fun p q => if IsCubeEdge p.1 q.1 then
    ((X.cubeCob p.1 q.1).khovanovEntry p.2 q.2 : ZMod 2) else 0

/-- The generators are the enhanced states of the code, with the same degrees and the same
matrix. -/
theorem exists_generatorEquiv :
    ∃ β : Generator X ≃ EnhancedState X.toCode.1,
      (∀ p, codeGrading X.toCode.1 X.toCode.2 (β p) = generatorGrading X p) ∧
      ∀ p q, codeMatrix X.toCode.1 (β p) (β q) = generatorMatrix X p q := by
  obtain ⟨L, hdeg, hedge⟩ := X.exists_labelEquiv
  refine ⟨(Equiv.sigmaCongrRight fun s : X.State => (L s).symm).trans
    (EnhancedState.equivSigma X.toCode.1).symm, fun ⟨s, P⟩ => ?_, fun ⟨s, P⟩ ⟨u, Q⟩ => ?_⟩
  · have h := hdeg s ((L s).symm P)
    rw [Equiv.apply_symm_apply] at h
    have hn : ((Finset.univ.filter fun c : Fin (OrientedTangleDiagram.toPD X).numCrossings =>
        (OrientedTangleDiagram.toPD X).sign (OrientedTangleDiagram.toOrientation X) c = -1).card) =
          X.numNegative := X.numNegative_toPD
    have hp : ((Finset.univ.filter fun c : Fin (OrientedTangleDiagram.toPD X).numCrossings =>
        (OrientedTangleDiagram.toPD X).sign (OrientedTangleDiagram.toOrientation X) c = 1).card) =
          X.numPositive := X.numPositive_toPD
    refine Prod.ext ?_ ?_
    · exact congrArg (fun m : ℕ => (cubeHeight s : ℤ) - (m : ℤ)) hn
    · exact congrArg₂ (fun a b : ℤ => a - 2 * b)
        (congrArg₂ (fun a b : ℤ => a + b) h.symm (congrArg Nat.cast hp)) (congrArg Nat.cast hn)
  · change ((incidence (OrientedTangleDiagram.toPD X) ⟨s, (L s).symm P⟩ ⟨u, (L u).symm Q⟩ : ℤ) :
      ZMod 2) = _
    simp only [generatorMatrix, Matrix.of_apply]
    by_cases he : IsCubeEdge s u
    · obtain ⟨c, hc, rfl⟩ := he.exists_update
      rw [if_pos he, incidence, cubeIncidence]
      refine (congrArg Int.cast (Finset.sum_eq_single c
        (fun c' _ hc' => mul_eq_zero_of_right _ (if_neg fun hh => ?_))
        fun h => absurd (Finset.mem_univ _) h)).trans ?_
      rotate_left
      · have key : ∀ (n : ℕ) (x : ℤ), (((-1) ^ n * x : ℤ) : ZMod 2) = x := fun n x => by
          simp [ZMod.neg_eq_self_mod_two]
        exact (congrArg Int.cast (congrArg₂ (fun a b : ℤ => a * b) rfl
          ((hedge s c hc ((L s).symm P) ((L _).symm Q)).trans
            (congrArg₂ (fun P Q => (X.cubeCob s (Function.update s c true)).khovanovEntry P Q)
              ((L s).apply_symm_apply P) ((L _).apply_symm_apply Q))))).trans (key _ _)
      · have h1 := congrFun hh.2.1 c'
        have h2 : s c' = false := hh.1
        exact Bool.false_ne_true (h2.symm.trans ((Function.update_of_ne hc' _ _).symm.trans
          (h1.trans (Function.update_self _ _ _))))
    · rw [if_neg he, incidence, cubeIncidence]
      refine (congrArg Int.cast (Finset.sum_eq_zero fun c _ =>
        mul_eq_zero_of_right _ (if_neg fun hh => he ?_))).trans Int.cast_zero
      have h2 : u = Function.update s c true := hh.2.1
      rw [h2]
      exact isCubeEdge_update hh.1

/-- The matrix of the generators is homogeneous. -/
theorem isHomogeneous_generatorMatrix :
    IsHomogeneous (trivialGrading (ZMod 2)) (generatorGrading X) (generatorGrading X) 1
      (generatorMatrix X) := by
  obtain ⟨β, hgr, hM⟩ := exists_generatorEquiv X
  refine isHomogeneous_trivialGrading_iff.2 fun p q hne => ?_
  rw [← hM] at hne
  rw [← hgr, ← hgr]
  exact isHomogeneous_trivialGrading_iff.1 (isHomogeneous_codeMatrix _) _ _ hne

/-- The matrix of the generators squares to zero. -/
theorem generatorMatrix_mul_self : generatorMatrix X * generatorMatrix X = 0 := by
  obtain ⟨β, -, hM⟩ := exists_generatorEquiv X
  have h : generatorMatrix X = (codeMatrix X.toCode.1).submatrix β β :=
    Matrix.ext fun p q => (hM p q).symm
  rw [h, Matrix.submatrix_mul_equiv, codeMatrix_mul_self]
  rfl

/-- The based complex of the generators is that of the code. -/
theorem isHomotopyEquivalent_generatorMatrix :
    IsHomotopyEquivalent (trivialGrading (ZMod 2)) (codeGrading X.toCode.1 X.toCode.2)
      (codeMatrix X.toCode.1) (generatorGrading X) (generatorMatrix X) := by
  obtain ⟨β, hgr, hM⟩ := exists_generatorEquiv X
  exact .of_reindex β (fun _ => 1) (fun _ => mem_trivialGrading_zero _)
    (fun _ => mem_trivialGrading_zero _) hgr fun p q => by simp [hM]

/-! ### The isomorphism -/

/-- The projection of the smoothing of the state `e` to a generator. -/
def stateDown (e : X.State) (p : Generator X) :
    CobEll.of (X.smoothing e) ⟶ CobEll.of (Smoothing.circles 0) :=
  if h : p.1 = e then h ▸ splitDown (X.smoothing p.1) p.2 else 0

/-- The inclusion of a generator into the smoothing of the state `e`. -/
def stateUp (e : X.State) (p : Generator X) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (X.smoothing e) :=
  if h : p.1 = e then h ▸ splitUp (X.smoothing p.1) p.2 else 0

/-- The matrix of a saddle over `𝔽₂`. -/
theorem evalMatrix_edgeMor (e e' : X.State) :
    evalMatrix rootVar _ _ (edgeMor X e e') =
      (Matrix.of fun P Q => generatorMatrix X ⟨e, P⟩ ⟨e', Q⟩).map
        (algebraMap (ZMod 2) RootRing) := by
  refine Matrix.ext fun P Q => ?_
  rw [Matrix.map_apply, Matrix.of_apply]
  simp only [generatorMatrix, edgeMor, Matrix.of_apply]
  split_ifs with h
  · rw [evalMatrix_homMk, Matrix.of_apply, dotEntry_ofCobordism, map_intCast]
  · rw [evalMatrix_zero, map_zero]
    rfl

variable {r : ℤ}

/-- The generators of one state in place `r` are all its states. -/
theorem sum_generators {M : Type*} [AddCommMonoid M] {e : X.State}
    (he : (cubeHeight e : ℤ) = r + X.numNegative) (f : Generator X → M)
    (hf : ∀ p, p.1 ≠ e → f p = 0) :
    ∑ p : {p : Generator X // (generatorGrading X p).1 = r}, f p.1 = ∑ P, f ⟨e, P⟩ := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p => (generatorGrading X p).1 = r) (by simp) f,
    Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single e
      (fun e' _ hne => Finset.sum_eq_zero fun P _ => by rw [hf ⟨e', P⟩ hne]; exact ite_self _)
      fun h => absurd (Finset.mem_univ _) h]
  refine Finset.sum_congr rfl fun P _ => if_pos ?_
  change (cubeHeight e : ℤ) - X.numNegative = r
  omega

/-- The shift of the projection at a generator is its degree. -/
theorem stateDown_mem_homogeneous {e : X.State} (he : (cubeHeight e : ℤ) = r + X.numNegative)
    (p : Generator X) :
    stateDown X e p ∈ CobEll.homogeneous (X.smoothing e) (Smoothing.circles 0)
      (r + X.numPositive - X.numNegative - (generatorGrading X p).2) := by
  unfold stateDown
  split_ifs with h
  · obtain ⟨e', P⟩ := p
    obtain rfl : e' = e := h
    rw [show r + X.numPositive - X.numNegative - (generatorGrading X ⟨e', P⟩).2 =
      -(X.smoothing e').stateDegree P by simp only [generatorGrading]; omega]
    exact splitDown_mem_homogeneous P
  · exact zero_mem _

/-- The shift of the inclusion at a generator is its degree. -/
theorem stateUp_mem_homogeneous {e : X.State} (he : (cubeHeight e : ℤ) = r + X.numNegative)
    (p : Generator X) :
    stateUp X e p ∈ CobEll.homogeneous (Smoothing.circles 0) (X.smoothing e)
      ((generatorGrading X p).2 - (r + X.numPositive - X.numNegative)) := by
  unfold stateUp
  split_ifs with h
  · obtain ⟨e', P⟩ := p
    obtain rfl : e' = e := h
    rw [show (generatorGrading X ⟨e', P⟩).2 - (r + X.numPositive - X.numNegative) =
      (X.smoothing e').stateDegree P by simp only [generatorGrading]; omega]
    exact splitUp_mem_homogeneous P
  · exact zero_mem _

/-- The generators of a state give back the identity of its smoothing. -/
theorem sum_stateDown_comp_stateUp {e : X.State} (he : (cubeHeight e : ℤ) = r + X.numNegative)
    (e' : X.State) :
    ∑ p : {p : Generator X // (generatorGrading X p).1 = r},
      stateDown X e p.1 ≫ stateUp X e' p.1 =
        if h : e = e' then eqToHom (congrArg (fun e => CobEll.of (X.smoothing e)) h) else 0 := by
  rw [sum_generators X he (fun p => stateDown X e p ≫ stateUp X e' p) fun p hp => by
    simp [stateDown, hp]]
  by_cases h : e = e'
  · subst h
    simpa [stateDown, stateUp] using sum_splitDown_comp_splitUp (O := X.smoothing e)
  · simp [stateUp, h]

/-- The inclusions and the projections of the generators are orthogonal. -/
theorem sum_stateUp_comp_stateDown {p : Generator X} (hp : (generatorGrading X p).1 = r)
    (q : Generator X) :
    ∑ e : {e : X.State // (cubeHeight e : ℤ) = r + X.numNegative},
      stateUp X e.1 p ≫ stateDown X e.1 q =
        (if p = q then (1 : ZMod 2) else 0) • 𝟙 (CobEll.of (Smoothing.circles 0)) := by
  obtain ⟨s, P⟩ := p
  have hs : (cubeHeight s : ℤ) = r + X.numNegative := by
    simp only [generatorGrading] at hp
    omega
  rw [Finset.sum_eq_single ⟨s, hs⟩ (fun e _ hne => ?_) fun h => absurd (Finset.mem_univ _) h]
  · obtain ⟨t, Q⟩ := q
    by_cases hst : t = s
    · subst hst
      simpa [stateUp, stateDown] using splitUp_comp_splitDown (O := X.smoothing t) P Q
    · have hne : (⟨s, P⟩ : Generator X) ≠ ⟨t, Q⟩ := fun h => hst (congrArg Sigma.fst h).symm
      simp [stateDown, hst, hne]
  · have : s ≠ e.1 := fun h => hne (Subtype.ext h.symm)
    simp [stateUp, this]

/-- A saddle in the splittings. -/
theorem sum_stateDown_smul {e : X.State} (he : (cubeHeight e : ℤ) = r + X.numNegative)
    (q : Generator X) :
    ∑ p : {p : Generator X // (generatorGrading X p).1 = r},
        stateDown X e p.1 ≫ (generatorMatrix X p.1 q • 𝟙 (CobEll.of (Smoothing.circles 0))) =
      edgeMor X e q.1 ≫ splitDown (X.smoothing q.1) q.2 := by
  rw [sum_generators X he (fun p => stateDown X e p ≫ (generatorMatrix X p q • 𝟙 _)) fun p hp => by
    simp [stateDown, hp]]
  conv_rhs => rw [← Category.id_comp (edgeMor X e q.1), ← sum_splitDown_comp_splitUp,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Category.assoc, Category.assoc,
    splitUp_comp_comp_splitDown _ _ (evalMatrix_edgeMor X e q.1) P q.2]
  simp [stateDown]

/-- **The formal bracket is the constant complex of the code.** -/
theorem nonempty_bracketIso :
    Nonempty (formalBracket X ≅ emptyComplex (generatorGrading X) (generatorMatrix X)
      (isHomogeneous_generatorMatrix X) (generatorMatrix_mul_self X)) := by
  let down : ∀ i, (formalBracket X).X i ⟶ emptyObj (generatorGrading X) i := fun i e p =>
    ⟨stateDown X e.1 p.1, stateDown_mem_homogeneous X e.2 p.1⟩
  let up : ∀ i, emptyObj (generatorGrading X) i ⟶ (formalBracket X).X i := fun i p e =>
    ⟨stateUp X e.1 p.1, stateUp_mem_homogeneous X e.2 p.1⟩
  have h1 : ∀ i, down i ≫ up i = 𝟙 _ := fun i => by
    funext e e'
    refine Subtype.ext ((ShiftedEll.val_sum _ _).trans ?_)
    refine (sum_stateDown_comp_stateUp X e.2 e'.1).trans ?_
    by_cases h : e = e'
    · subst h
      rw [Mat_.id_apply_self, dif_pos rfl]
      rfl
    · rw [Mat_.id_apply_of_ne _ _ _ h, dif_neg fun h' => h (Subtype.ext h')]
      rfl
  have h2 : ∀ i, up i ≫ down i = 𝟙 _ := fun i => by
    funext p q
    refine Subtype.ext ((ShiftedEll.val_sum _ _).trans ?_)
    refine (sum_stateUp_comp_stateDown X p.2 q.1).trans ?_
    by_cases h : p = q
    · subst h
      rw [Mat_.id_apply_self, if_pos rfl, one_smul]
      rfl
    · rw [Mat_.id_apply_of_ne _ _ _ h, if_neg fun h' => h (Subtype.ext h'), zero_smul]
      rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => ⟨down i, up i, h1 i, h2 i⟩) ?_⟩
  rintro i j rfl
  change down i ≫ emptyBlock (isHomogeneous_generatorMatrix X) i (i + 1) =
    (formalBracket X).d i (i + 1) ≫ down (i + 1)
  simp only [formalBracket]
  erw [CochainComplex.of_d]
  funext e q
  refine Subtype.ext ((ShiftedEll.val_sum _ _).trans ?_)
  refine Eq.trans (sum_stateDown_smul X e.2 q.1) ?_
  refine Eq.trans ?_ (ShiftedEll.val_sum _ _).symm
  have hq : (cubeHeight q.1.1 : ℤ) = i + 1 + X.numNegative := by
    have := q.2
    simp only [generatorGrading] at this
    omega
  refine Eq.trans ?_ (Finset.sum_eq_single (M := CobEll.of (X.smoothing e.1) ⟶
    CobEll.of (Smoothing.circles 0)) ⟨q.1.1, hq⟩ (fun e' _ hne => ?_)
    fun h => absurd (Finset.mem_univ _) h).symm
  · change edgeMor X e.1 q.1.1 ≫ splitDown (X.smoothing q.1.1) q.1.2 =
      edgeMor X e.1 q.1.1 ≫ stateDown X q.1.1 q.1
    rw [stateDown, dif_pos rfl]
  · change edgeMor X e.1 e'.1 ≫ stateDown X e'.1 q.1 = 0
    rw [stateDown, dif_neg fun h => hne (Subtype.ext h.symm), Limits.comp_zero]

/-- **Equal dimensions of Khovanov homology give homotopy equivalent brackets.** -/
theorem nonempty_homotopyEquiv_formalBracket (X X' : OrientedTangleDiagram [])
    (h : ∀ i j, Module.finrank (ZMod 2) (homology (ZMod 2) X.toCode.1 X.toCode.2 i j) =
      Module.finrank (ZMod 2) (homology (ZMod 2) X'.toCode.1 X'.toCode.2 i j)) :
    Nonempty (HomotopyEquiv (formalBracket X) (formalBracket X')) := by
  obtain ⟨e⟩ := nonempty_bracketIso X
  obtain ⟨e'⟩ := nonempty_bracketIso X'
  obtain ⟨f⟩ := nonempty_homotopyEquiv_emptyComplex (hM := isHomogeneous_generatorMatrix X)
    (hsq := generatorMatrix_mul_self X) (hM' := isHomogeneous_generatorMatrix X')
    (hsq' := generatorMatrix_mul_self X')
    (((isHomotopyEquivalent_generatorMatrix X).symm.trans
      (isHomotopyEquivalent_of_finrank_homology_eq _ _ h)).trans
        (isHomotopyEquivalent_generatorMatrix X'))
  exact ⟨(HomotopyEquiv.ofIso e).trans (f.trans (HomotopyEquiv.ofIso e'.symm))⟩

end KhovanovB.Wehrli
