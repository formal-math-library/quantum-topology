/-
Khovanov's field theory on the circles of the closed projector on two strands.
-/
import Canon.Models.FurtherTheory.ColouredCircle.Trace

/-!
# The field theory on the closed projector on two strands

In the quantum degree `2 k + 2` the circles of the degrees `-(k + 1)` and `-(k + 2)` each have one
state, the disk and the dotted disk, and the dot carries the first to the second.
-/

open CategoryTheory Limits BarNatan BarNatan.TwoStrand Diagram Diagram.PD

noncomputable section

namespace FurtherTheory.ColouredCircle

variable (R : Type) [CommRing R]

/-- The states of a degree are a basis of this part of the field theory. -/
def stateBasis (q : ℤ) (O : Smoothing 0) (m : ℤ) :
    Module.Basis (O.StatesOfDegree (q - m)) R
      (ShiftedDotted.emptyShifted R q ⟶ ShiftedDotted.of R O m) :=
  ShiftedDotted.closedHomBasis R q (ShiftedDotted.of R O m)

/-- The elements of the basis are dotted disks. -/
theorem stateBasis_hom (q : ℤ) (O : Smoothing 0) (m : ℤ) (T : O.StatesOfDegree (q - m)) :
    (stateBasis R q O m T).hom =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) O T.1) := by
  have h : ((Cob3Dotl.homogeneousBasis R (Smoothing.circles 0) O (q - m) T :
      Cob3Dotl.homogeneous R (Smoothing.circles 0) O (q - m)) :
        Cob3Dotl.of R (Smoothing.circles 0) ⟶ Cob3Dotl.of R O) =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) O T.1) := by
    rw [Cob3Dotl.homogeneousBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Module.Basis.span_apply]
    exact dottedDisksBasis_apply R _ _ T.1
  exact h

/-- Circles with one state `T₀` in a degree have this part of rank one. -/
def stateEquiv (O : Smoothing 0) (m q : ℤ) (T₀ : Finset O.Loop)
    (h : ∀ T : Finset O.Loop, O.stateDegree T = q - m ↔ T = T₀) :
    (ShiftedDotted.emptyShifted R q ⟶ ShiftedDotted.of R O m) ≃ₗ[R] R :=
  letI : Unique (O.StatesOfDegree (q - m)) :=
    ⟨⟨⟨T₀, (h T₀).2 rfl⟩⟩, fun T => Subtype.ext ((h T.1).1 T.2)⟩
  (stateBasis R q O m).equivFun ≪≫ₗ LinearEquiv.funUnique (O.StatesOfDegree (q - m)) R R

/-- The generator is the state `T₀`. -/
theorem stateEquiv_symm_one_hom (O : Smoothing 0) (m q : ℤ) (T₀ : Finset O.Loop)
    (h : ∀ T : Finset O.Loop, O.stateDegree T = q - m ↔ T = T₀) :
    ((stateEquiv R O m q T₀ h).symm 1).hom =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) O T₀) := by
  have e : (stateEquiv R O m q T₀ h).symm 1 = stateBasis R q O m ⟨T₀, (h T₀).2 rfl⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = (stateBasis R q O m).equivFun _ (⟨T₀, (h T₀).2 rfl⟩ : O.StatesOfDegree (q - m))
    rw [Module.Basis.equivFun_self]
    exact (if_pos rfl).symm
  rw [e, stateBasis_hom]

/-- The closed turnback is one circle. -/
theorem card_closed_turn : Fintype.card (closed turn).Loop = 1 := by decide +kernel

/-- The closed strands are two circles. -/
theorem card_closed_strands : Fintype.card (closed strands).Loop = 2 := by decide +kernel

/-- A set of circles of the closed turnback is empty or everything. -/
theorem eq_empty_or_univ (T : Finset (closed turn).Loop) : T = ∅ ∨ T = Finset.univ := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr ((Finset.card_eq_iff_eq_univ T).1
      (le_antisymm (Finset.card_le_univ T) (card_closed_turn.le.trans h.card_pos)))

/-- The disk has the degree `1` and the dotted disk the degree `-1`. -/
theorem stateDegree_turn :
    (closed turn).stateDegree ∅ = 1 ∧ (closed turn).stateDegree Finset.univ = -1 := by
  simp [Smoothing.stateDegree, card_closed_turn]

/-- The part of the disk. -/
def diskPart (k : ℕ) {q : ℤ} (hq : q = 2 * k + 2) :
    (ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1)) ≃ₗ[R] R :=
  stateEquiv R (closed turn) (2 * k + 1) q ∅ fun T => by
    constructor
    · intro h
      rcases eq_empty_or_univ T with h' | h'
      · exact h'
      · rw [h', stateDegree_turn.2] at h
        omega
    · rintro rfl
      rw [stateDegree_turn.1]
      omega

/-- The part of the dotted disk. -/
def dottedPart (k : ℕ) {q : ℤ} (hq : q = 2 * k) :
    (ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1)) ≃ₗ[R] R :=
  stateEquiv R (closed turn) (2 * k + 1) q Finset.univ fun T => by
    constructor
    · intro h
      rcases eq_empty_or_univ T with h' | h'
      · rw [h', stateDegree_turn.1] at h
        omega
      · exact h'
    · rintro rfl
      rw [stateDegree_turn.2]
      omega

/-- The other parts vanish. -/
theorem subsingleton_loopObj (k : ℕ) {q : ℤ} (h₁ : q ≠ 2 * k + 2) (h₂ : q ≠ 2 * k) :
    Subsingleton (ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1)) := by
  refine subsingleton_tqftPart_obj q (loopObj R (k + 1)) fun T hT => ?_
  have hT' : (closed turn).stateDegree T = q - (2 * k + 1) := hT
  rcases eq_empty_or_univ T with h | h
  · rw [h, stateDegree_turn.1] at hT'
    omega
  · rw [h, stateDegree_turn.2] at hT'
    omega

/-- States followed by the dot and by the merging, without shifts. -/
theorem disks_comp :
    Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) (closed turn) ∅) ≫
        Cob3Dotl.homMk R (closedCob dotUpper) =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) (closed turn) Finset.univ) ∧
    Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) (closed strands) ∅) ≫
        Cob3Dotl.homMk R (closedCob saddle) =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) (closed turn) ∅) ∧
    ∀ l, Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) (closed strands) {l}) ≫
        Cob3Dotl.homMk R (closedCob saddle) =
      Cob3Dotl.homMk R
        (DottedCobordism.dotDisks (Smoothing.circles 0) (closed turn) Finset.univ) := by
  have h : ∀ l, (DottedCobordism.dotDisks (Smoothing.circles 0) (closed strands) {l}).comp
      (closedCob saddle) =
        DottedCobordism.dotDisks (Smoothing.circles 0) (closed turn) Finset.univ := by
    decide +kernel
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [Cob3Dotl.homMk_comp]
    exact congrArg (Cob3Dotl.homMk R) (by decide +kernel)
  · rw [Cob3Dotl.homMk_comp]
    exact congrArg (Cob3Dotl.homMk R) (by decide +kernel)
  · rw [Cob3Dotl.homMk_comp, h l]

/-- **The dot carries the disk to the dotted disk.** -/
theorem dottedPart_comp_loopDot (k : ℕ) {q : ℤ} (hq : q = 2 * k + 2)
    (hq' : q = 2 * ((k + 1 : ℕ) : ℤ)) (f : ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1)) :
    dottedPart R (k + 1) hq' (f ≫ loopDot R k) = diskPart R k hq f := by
  obtain ⟨r, rfl⟩ := (diskPart R k hq).symm.surjective f
  have h1 : (diskPart R k hq).symm 1 ≫ loopDot R k = (dottedPart R (k + 1) hq').symm 1 := by
    refine WideSubcategory.hom_ext _ ?_
    exact (congrArg (· ≫ Cob3Dotl.homMk R (closedCob dotUpper))
      (stateEquiv_symm_one_hom R _ _ _ _ _)).trans ((disks_comp R).1.trans
        (stateEquiv_symm_one_hom R _ _ _ _ _).symm)
  have h2 : (diskPart R k hq).symm r = r • (diskPart R k hq).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [LinearEquiv.apply_symm_apply, h2, Linear.smul_comp, h1, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The merging carries the two disks to the disk. -/
theorem exists_bothPart :
    ∃ e : (ShiftedDotted.emptyShifted R 2 ⟶ loopObj R 0) ≃ₗ[R] R,
      ∀ f, diskPart R 0 (q := 2) (by norm_num) (f ≫ loopMerge R) = e f := by
  let e : (ShiftedDotted.emptyShifted R 2 ⟶ loopObj R 0) ≃ₗ[R] R :=
    stateEquiv R (closed strands) 0 2 ∅ fun T => by
      rw [Smoothing.stateDegree, card_closed_strands, ← Finset.card_eq_zero]
      omega
  refine ⟨e, fun f => ?_⟩
  obtain ⟨r, rfl⟩ := e.symm.surjective f
  have h1 : e.symm 1 ≫ loopMerge R = (diskPart R 0 (q := 2) (by norm_num)).symm 1 := by
    refine WideSubcategory.hom_ext _ ?_
    exact (congrArg (· ≫ Cob3Dotl.homMk R (closedCob saddle))
      (stateEquiv_symm_one_hom R _ _ _ _ _)).trans ((disks_comp R).2.1.trans
        (stateEquiv_symm_one_hom R _ _ _ _ _).symm)
  have h2 : e.symm r = r • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [LinearEquiv.apply_symm_apply, h2, Linear.smul_comp, h1, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The two disks with one dot. -/
abbrev DottedState : Type := (closed strands).StatesOfDegree (0 - 0)

/-- There are two of them. -/
theorem card_dottedState : Fintype.card DottedState = 2 := by decide +kernel

/-- The merging carries each disk with one dot to the dotted disk. -/
theorem dottedPart_comp_loopMerge (f : ShiftedDotted.emptyShifted R 0 ⟶ loopObj R 0) :
    dottedPart R 0 (q := 0) (by norm_num) (f ≫ loopMerge R) =
      ∑ T : DottedState, (stateBasis R 0 (closed strands) 0).repr f T := by
  have hb : ∀ T : DottedState, stateBasis R 0 (closed strands) 0 T ≫ loopMerge R =
      (dottedPart R 0 (q := 0) (by norm_num)).symm 1 := fun T => by
    obtain ⟨l, hl⟩ : ∃ l, T.1 = {l} := Finset.card_eq_one.1 (by
      have := T.2
      rw [Smoothing.stateDegree, card_closed_strands] at this
      omega)
    have h : (stateBasis R 0 (closed strands) 0 T).hom = Cob3Dotl.homMk R
        (DottedCobordism.dotDisks (Smoothing.circles 0) (closed strands) {l}) :=
      (stateBasis_hom R _ _ _ T).trans (by rw [hl])
    exact WideSubcategory.hom_ext _ ((congrArg (· ≫ Cob3Dotl.homMk R (closedCob saddle)) h).trans
      (((disks_comp R).2.2 l).trans (stateEquiv_symm_one_hom R _ _ _ _ _).symm))
  have hf : f ≫ loopMerge R = ∑ T : DottedState, (stateBasis R 0 (closed strands) 0).repr f T •
      (dottedPart R 0 (q := 0) (by norm_num)).symm 1 := by
    refine (congrArg (· ≫ loopMerge R)
      ((stateBasis R 0 (closed strands) 0).sum_repr f).symm).trans ?_
    refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun T _ => ?_)
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (hb T))
  rw [hf, map_sum]
  exact Finset.sum_congr rfl fun T _ => by
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end FurtherTheory.ColouredCircle
