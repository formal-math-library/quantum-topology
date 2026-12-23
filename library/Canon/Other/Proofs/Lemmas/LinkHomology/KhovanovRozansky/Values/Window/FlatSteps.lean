import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SaddleReturn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatKinds

/-!
# What the class inside of a map shows

A map relative to the outside commutes up to homotopy with multiplication by marks exactly when
its class inside slides the dots, and a composite there and back that is multiplication by a
polynomial up to homotopy gives that dot. So between crossingless tangles of one arc with circles
a map that slides the dots and returns to a multiple of `π_{n-1}` or to the identity, and a birth
or a death, are of the flat kind.

## Main results

* `InnerTangle.dot_comp_totalClass`, `InnerTangle.totalClass_comp_symm`;
* `TotalClasses.isFlatClass_of_reversible`, `TotalClasses.isFlatClass_of_birth`,
  `TotalClasses.isFlatClass_of_death`.
-/

noncomputable section

open CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace InnerTangle

open Marking

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b n : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
  {p p' h : ZMod 2} {q q' d : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} {P : ν.Ring} {P' : ν'.Ring}

/-- A map linear over the outside followed or preceded by a multiplication is linear over it. -/
lemma isOutsideLinear_scale (hf : L.IsOutsideLinear p h f) (Q : L.marking.Ring)
    (Q' : L.marking'.Ring) :
    L.IsOutsideLinear p h (LinkMarking.scale L.marking' Q' ∘ₗ f) ∧
      L.IsOutsideLinear p h (f ∘ₗ LinkMarking.scale L.marking Q) := by
  have hle : ∀ {α β : Type} (σ : α ≃. β), σ ≤ σ.trans (σ.symm.trans σ.symm.symm) ∧
      σ ≤ (σ.trans σ.symm).trans σ := fun σ => ⟨fun a b hb => (PEquiv.mem_trans _ _ _ _).2
      ⟨b, hb, (PEquiv.mem_trans _ _ _ _).2 ⟨a, (PEquiv.mem_iff_mem _).2 hb, hb⟩⟩,
    fun a b hb => (PEquiv.mem_trans _ _ _ _).2
      ⟨a, (PEquiv.mem_trans _ _ _ _).2 ⟨b, hb, (PEquiv.mem_iff_mem _).2 hb⟩, hb⟩⟩
  constructor
  · have t := DiagramMatching.IsOutsideLinear.comp (L := L) (L' := L.symm.source) rfl
      (L.symm.isOutsideLinear_source_scale Q') hf
    rw [add_zero, add_zero] at t
    exact t.restrict (σ := L.crossings) (hσ := (hle L.crossings).1) (hslot := L.slot_eq)
      (harc := L.arc_eq) (hle L.marks).1 (hle L.arcs).1
  · have t := DiagramMatching.IsOutsideLinear.comp (L := L.source) (L' := L) rfl hf
      (L.isOutsideLinear_source_scale Q)
    rw [zero_add, zero_add] at t
    exact t.restrict (σ := L.crossings) (hσ := (hle L.crossings).2) (hslot := L.slot_eq)
      (harc := L.arc_eq) (hle L.marks).2 (hle L.arcs).2

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
/-- The component inside of the defect of sliding, and its parity and degree. -/
lemma exists_component_slide (hf : L.IsChainMap n p q f) (hP : HasTotalDegree P d)
    (hP' : HasTotalDegree P' d) :
    ∃ hD : L.IsOutsideLinear p 0 (LinkMarking.scale L.marking' (I.target.eval P') ∘ₗ f -
        f ∘ₗ LinkMarking.scale L.marking (I.source.eval P)),
      I.component hD 0 =
        ν'.scaleBy P' ∘ₗ I.component hf.1 0 - I.component hf.1 0 ∘ₗ ν.scaleBy P ∧
      ν.IsTotalMorphism ν' n p (q + d)
        (ν'.scaleBy P' ∘ₗ I.component hf.1 0 - I.component hf.1 0 ∘ₗ ν.scaleBy P) := by
  obtain ⟨l₁, l₂⟩ := isOutsideLinear_scale hf.1 (I.source.eval P) (I.target.eval P')
  have hD : L.IsOutsideLinear p 0 (LinkMarking.scale L.marking' (I.target.eval P') ∘ₗ f -
      f ∘ₗ LinkMarking.scale L.marking (I.source.eval P)) :=
    Eq.mp (congrArg _ (by module)) (l₁.add (l₂.smul (-1)))
  refine ⟨hD, LinearMap.ext fun w => ?_, ?_⟩
  · show I.target.coefficient 0 (I.target.eval P' • f (I.source.extend w) -
      f (I.source.eval P • I.source.extend w)) = _
    rw [map_sub, I.target.coefficient_eval_smul 0 P'
      (I.isSupported_apply hf.1 (by simpa using I.source.isSupported_smul_extend 1 w)),
      ← I.source.extend_smul]
    simp [component_apply]
  · have h₁ := (ν'.isTotalMorphism_scaleBy hP').comp (I.isTotalMorphism_component hf)
    have h₂ := (I.isTotalMorphism_component hf).comp (ν.isTotalMorphism_scaleBy (n := n) hP)
    rw [add_zero] at h₁
    rw [zero_add, add_comm d q] at h₂
    refine ⟨?_, by rw [LinearMap.comp_sub, LinearMap.sub_comp, h₁.2, h₂.2, smul_sub]⟩
    convert h₁.1.add (h₂.1.smul (-1)) using 1
    module

/-- **Where a map commutes with multiplications up to homotopy, its class slides the dots.** -/
theorem dot_comp_totalClass (hf : L.IsChainMap n p q f) (hP : HasTotalDegree P d)
    (hP' : HasTotalDegree P' d)
    (hnull : L.IsNullHomotopic n p (q + d) (LinkMarking.scale L.marking' (I.target.eval P') ∘ₗ f -
      f ∘ₗ LinkMarking.scale L.marking (I.source.eval P))) :
    TotalClasses.dot (⟨T, ν⟩ : TotalClasses b n) P ≫ I.totalClass hf =
      I.totalClass hf ≫ TotalClasses.dot (⟨T', ν'⟩ : TotalClasses b n) P' := by
  obtain ⟨hD, e, hm⟩ := I.exists_component_slide hf hP hP'
  have hn := isStateNull_component (I := I) (n := n) (q := q + d) hnull hD 0
  simp only [map_zero, Nat.cast_zero, mul_zero, sub_zero] at hn
  rw [eq_comm, ← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨p, q + d, hm, (e ▸ hn).isTotalNull⟩)

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
/-- The component inside of the defect of a composite there and back, and its degree. -/
lemma exists_component_comp_symm (hf : L.IsChainMap n p q f) (hg : L.symm.IsChainMap n p' q' g)
    (hp : p + p' = 0) (hpure : I.source.IsPure I.target f) (hP : HasTotalDegree P (q + q')) :
    ∃ hD : L.source.IsOutsideLinear 0 0 (g ∘ₗ f - LinkMarking.scale L.marking (I.source.eval P)),
      I.self.component hD 0 =
        I.symm.component hg.1 0 ∘ₗ I.component hf.1 0 - ν.scaleBy P ∧
      ν.IsTotalMorphism ν n 0 (q + q')
        (I.symm.component hg.1 0 ∘ₗ I.component hf.1 0 - ν.scaleBy P) := by
  have l₁ : L.source.IsOutsideLinear 0 0 (g ∘ₗ f) := by
    have t := DiagramMatching.IsOutsideLinear.comp (L := L) (L' := L.symm) rfl hg.1 hf.1
    rwa [hp, add_zero] at t
  have hD : L.source.IsOutsideLinear 0 0
      (g ∘ₗ f - LinkMarking.scale L.marking (I.source.eval P)) :=
    Eq.mp (congrArg _ (show g ∘ₗ f + (-1 : ℚ) • LinkMarking.scale L.marking (I.source.eval P) =
        g ∘ₗ f - LinkMarking.scale L.marking (I.source.eval P) by module))
      (l₁.add ((L.isOutsideLinear_source_scale (I.source.eval P)).smul (-1)))
  refine ⟨hD, LinearMap.ext fun w => ?_, ?_⟩
  · obtain ⟨w', hw'⟩ := hpure w
    show I.source.coefficient 0 (g (f (I.source.extend w)) -
      I.source.eval P • I.source.extend w) = _
    rw [map_sub, ← I.source.extend_smul, I.source.coefficient_zero_extend]
    have hc : I.component hf.1 0 w = w' := by
      rw [component_apply, hw', I.target.coefficient_zero_extend]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, scaleBy_apply, hc]
    rw [hw']
    rfl
  · have h₁ := (I.symm.isTotalMorphism_component hg).comp (I.isTotalMorphism_component hf)
    rw [hp] at h₁
    have h₂ := ν.isTotalMorphism_scaleBy (n := n) hP
    refine ⟨by simpa [sub_eq_add_neg] using h₁.1.add (h₂.1.smul (-1)), ?_⟩
    rw [LinearMap.comp_sub, LinearMap.sub_comp, h₁.2, h₂.2, smul_sub]

omit [IsEmpty (Fin T'.numCrossings)] in
/-- **A composite there and back that is a multiplication gives that dot.** -/
theorem totalClass_comp_symm (hf : L.IsChainMap n p q f) (hg : L.symm.IsChainMap n p' q' g)
    (hp : p + p' = 0) (hpure : I.source.IsPure I.target f) (hP : HasTotalDegree P (q + q'))
    (hnull : L.source.IsNullHomotopic n 0 (q + q')
      (g ∘ₗ f - LinkMarking.scale L.marking (I.source.eval P))) :
    I.totalClass hf ≫ I.symm.totalClass hg = TotalClasses.dot (⟨T, ν⟩ : TotalClasses b n) P := by
  obtain ⟨hD, e, hm⟩ := I.exists_component_comp_symm hf hg hp hpure hP
  have hn := isStateNull_component (I := I.self) (n := n) (q := q + q') hnull hD 0
  simp only [map_zero, Nat.cast_zero, mul_zero, sub_zero] at hn
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨0, q + q', hm, (e ▸ hn).isTotalNull⟩)

end InnerTangle

namespace TotalClasses

attribute [local instance] ModuleActions.linearOpposite

open Marking

variable {b n : ℕ} {T T' : VirtualTangleDiagram b} [IsEmpty (Fin T.numCrossings)]
  [IsEmpty (Fin T'.numCrossings)] {h : ofCode n T ⟶ ofCode n T'}
  {g : ofCode n T' ⟶ ofCode n T} {hn : 1 ≤ n}

/-- A map of parity `j ≤ 1` and degree `(n - 1) j` that slides the dots towards its side and with
a map back makes multiplications of diagonal a multiple of `t^((n - 1) j)` is of the flat kind. -/
theorem isFlatClass_of_reversible {side : Bool} (hone : numArcs T.isInward = 1)
    (hin : T'.isInward = T.isInward) {j : ℕ} (hj : j ≤ 1)
    (hh : IsHomogeneousClass (j : ZMod 2) (((n : ℤ) - 1) * j) h)
    (hg : IsHomogeneousClass (j : ZMod 2) (((n : ℤ) - 1) * j) g) {a a' : ℚ} (ha : a ≠ 0)
    (ha' : a' ≠ 0) {P : (minimal T).Ring} {P' : (minimal T').Ring}
    (hP : (minimal T).diagonal P = Polynomial.C a * Polynomial.X ^ ((n - 1) * j))
    (hP' : (minimal T').diagonal P' = Polynomial.C a' * Polynomial.X ^ ((n - 1) * j))
    (hhg : h ≫ g = dot (ofCode n T) P) (hgh : g ≫ h = dot (ofCode n T') P')
    (hdot : if side then DotsGoToDots h else DotsComeFromDots h) :
    IsFlatClass hn side (((n : ℤ) - 1) * j) h := by
  refine ⟨inferInstance, inferInstance, hone, hin, fun T₀ _ h₀ h₀' y => ?_⟩
  have hone₀ : numArcs T₀.isInward = 1 := by rw [h₀.isInward_eq, hone]
  cases side
  · simp only [Bool.false_eq_true, if_false] at hdot ⊢
    obtain ⟨i, hi, e⟩ := exists_raisesExponent_op (y := y) h₀ h₀' hn hone₀ hj hh hg ha ha' hP hP'
      hhg hgh hdot
    exact ⟨i, e, hi⟩
  · simp only [if_true] at hdot ⊢
    obtain ⟨i, hi, e⟩ := exists_raisesExponent (y := y) h₀ h₀' hn hone₀ hj hh hg ha ha' hP hP'
      hhg hgh hdot
    exact ⟨i, e, hi⟩

/-- A birth, which slides the dots forwards and has a left inverse, is of the flat kind where
there are no deaths. -/
theorem isFlatClass_of_birth (hone : numArcs T.isInward = 1) (hin : T'.isInward = T.isInward)
    (hk : T'.numFreeCircles = T.numFreeCircles + 1)
    (hh : IsHomogeneousClass 1 (1 - (n : ℤ)) h) (hdot : DotsGoToDots h) (hg : h ≫ g = 𝟙 _) :
    IsFlatClass hn true (1 - n) h := by
  refine ⟨inferInstance, inferInstance, hone, hin, fun T₀ _ h₀ h₀' y => ⟨0, ?_, ?_⟩⟩
  · simp only [if_true, hk]
    push_cast
    ring
  · exact raisesExponent_of_bottom h₀ h₀' hn hh (by rw [hk, Nat.cast_succ])
      (by rw [hk]; push_cast; ring) hdot (P := 1) (e := 0) hn (by simp)
      (hg.trans (map_one (dot (ofCode n T))).symm)

/-- A death, which slides the dots backwards and has a right inverse, is of the flat kind where
there are no births. -/
theorem isFlatClass_of_death (hone : numArcs T.isInward = 1) (hin : T'.isInward = T.isInward)
    (hk : T.numFreeCircles = T'.numFreeCircles + 1)
    (hh : IsHomogeneousClass 1 (1 - (n : ℤ)) h) (hdot : DotsComeFromDots h) (hg : g ≫ h = 𝟙 _) :
    IsFlatClass hn false (1 - n) h := by
  refine ⟨inferInstance, inferInstance, hone, hin, fun T₀ _ h₀ h₀' y => ⟨0, ?_, ?_⟩⟩
  · simp only [Bool.false_eq_true, if_false, hk]
    push_cast
    ring
  · exact raisesExponent_op_of_bottom h₀ h₀' hn hh (by rw [hk, Nat.cast_succ, add_comm])
      (by rw [hk]; push_cast; ring) hdot (P := 1) (e := 0) hn (by simp)
      (hg.trans (map_one (dot (ofCode n T'))).symm)

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
