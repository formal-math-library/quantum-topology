import Canon.Other.Proofs.FiniteType.Wheeling.DiagrammaticOperator

/-!
# Legs and degree of glued diagrams

Glueing all legs of `W` to a diagram removes as many legs and adds the degrees, less that number.
The leg filtration of the space of open diagrams is lowered accordingly by diagrammatic operators.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

variable {X : Skeleton} {C C' : Type*} (W : JacobiDiagram (Skeleton.circles 0) C')
  (D : JacobiDiagram X C) (s : Fin W.numLegs ↪ Fin D.numLegs)

theorem card_freeLegs : (freeLegs W D s).card = D.numLegs - W.numLegs := by
  have h : freeLegs W D s = (Finset.univ.map s)ᶜ := by
    ext b
    simp [freeLegs]
  rw [h, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

include s in
theorem numLegs_le : W.numLegs ≤ D.numLegs := by
  simpa using Fintype.card_le_of_embedding s

theorem numLegs_glueLegs : (glueLegs W D s).numLegs = D.numLegs - W.numLegs :=
  card_freeLegs W D s

/-- The degree of a glued diagram. -/
theorem degree_glueLegs : (glueLegs W D s).degree + W.numLegs = W.degree + D.degree := by
  have h₁ := (glueLegs W D s).two_mul_degree
  have h₂ := W.two_mul_degree
  have h₃ := D.two_mul_degree
  have h₄ : ∑ x, W.numPoints x = 0 :=
    Finset.sum_eq_zero fun x _ ↦ x.elim (fun i ↦ i.elim0) fun i ↦ i.elim0
  have h₅ := numLegs_le W D s
  have h₆ := numLegs_glueLegs W D s
  simp only [glueLegs] at h₁ h₆
  simp only [glueLegs]
  omega

end JacobiDiagram

open JacobiDiagram

noncomputable section

variable (R : Type*) [CommRing R] (C : Type*)

/-- The span of the open diagrams with fewer than `l` legs. -/
def legsBelow (l : ℕ) : Submodule R (OpenJacobiSpace R C) :=
  Submodule.span R
    {v | ∃ (D : JacobiDiagram (Skeleton.circles 0) C) (h : D.HasNoClosedComponent),
      D.numLegs < l ∧ JacobiModule.mk D h = v}

variable {R C}

theorem legsBelow_zero : legsBelow R C 0 = ⊥ := by
  simp [legsBelow]

theorem legsBelow_mono {l m : ℕ} (h : l ≤ m) : legsBelow R C l ≤ legsBelow R C m :=
  Submodule.span_mono fun _ ⟨D, hD, hl, hv⟩ ↦ ⟨D, hD, hl.trans_le h, hv⟩

theorem mk_mem_legsBelow {D : JacobiDiagram (Skeleton.circles 0) C} (h : D.HasNoClosedComponent)
    {l : ℕ} (hl : D.numLegs < l) :
    (JacobiModule.mk D h : OpenJacobiSpace R C) ∈ legsBelow R C l :=
  Submodule.subset_span ⟨D, h, hl, rfl⟩

theorem exists_mem_legsBelow (v : OpenJacobiSpace R C) : ∃ l, v ∈ legsBelow R C l := by
  have htop : (⊤ : Submodule R (OpenJacobiSpace R C)) ≤ ⨆ l, legsBelow R C l := by
    intro v hv
    clear hv
    obtain ⟨r, rfl⟩ : ∃ r, JacobiModule.ofCombination r = v := Submodule.mkQ_surjective _ v
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single D c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      exact Submodule.smul_mem _ _ <| Submodule.mem_iSup_of_mem (D.1.numLegs + 1)
        (mk_mem_legsBelow D.2 (Nat.lt_succ_self _))
  have hdir : Directed (· ≤ ·) (legsBelow R C) :=
    (monotone_nat_of_le_succ fun l ↦ legsBelow_mono (Nat.le_succ l)).directed_le
  exact (Submodule.mem_iSup_of_directed _ hdir).1 (htop (Submodule.mem_top (x := v)))

variable [DecidableEq C] {C' : Type*} (W : JacobiDiagram (Skeleton.circles 0) C') (y : C)

/-- A diagrammatic operator lowers the leg filtration by the number of legs of its diagram. -/
theorem gluingSum_mem_legsBelow {D : JacobiDiagram (Skeleton.circles 0) C} {l : ℕ}
    (hl : D.numLegs < l) : gluingSum R W y D ∈ legsBelow R C (l - W.numLegs) := by
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  by_cases h : IsGluingWithLegs W D s.1
  · rw [gluingTerm_of h]
    refine mk_mem_legsBelow h.2 ?_
    have h₁ := numLegs_glueLegs W D s.1
    have h₂ := numLegs_le W D s.1
    omega
  · rw [gluingTerm_of_not h]
    exact Submodule.zero_mem _

/-- A diagrammatic operator kills the diagrams with fewer legs. -/
theorem diagrammaticOperator_eq_zero {D : JacobiDiagram (Skeleton.circles 0) C}
    (h : D.HasNoClosedComponent) (hl : D.numLegs < W.numLegs) :
    diagrammaticOperator R W y (JacobiModule.mk D h) = 0 := by
  rw [diagrammaticOperator_mk, gluingSum]
  refine Finset.sum_eq_zero fun s _ ↦ absurd (numLegs_le W D s.1) (not_le.2 hl)

theorem diagrammaticOperator_mem_legsBelow {v : OpenJacobiSpace R C} {l : ℕ}
    (hv : v ∈ legsBelow R C l) :
    diagrammaticOperator R W y v ∈ legsBelow R C (l - W.numLegs) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, hl, rfl⟩ := hv
    rw [diagrammaticOperator_mk]
    exact gluingSum_mem_legsBelow W y hl
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end

end Canon.FiniteType
