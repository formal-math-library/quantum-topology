import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep

noncomputable section

namespace BraidGroupRepConsequences

open QuantumSlTwo SlTwoBraidRep BraidWordCoordinates

theorem heq_of_of_eq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    {A₁ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁}
    {A₂ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂}
    (h : ∀ x, (DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c) c₁ (A₁ x) :
      ColoredTensor m) = DirectSum.of _ c₂ (A₂ x)) : A₁ ≍ A₂ := by
  subst hc
  exact heq_of_eq (LinearMap.ext fun x => DirectSum.of_injective c₁ (h x))

theorem coloring (m : ℕ) (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool)) :
    braidWordColoring c w = c ∘ ⇑(BraidGroup.toPerm m (SlTwoBraidRep.wordBraid w))⁻¹ :=
  BraidWordColoring.coloring m c w

theorem matrixCoord_eq_of_wordBraid_eq {m : ℕ} (R : ColoredBraidRep m) (c : Fin m → ℕ)
    {w₁ w₂ : List (Fin (m - 1) × Bool)} (h : wordBraid w₁ = wordBraid w₂) :
    matrixCoord (RatFunc ℚ) (braidWordRep c w₁) = matrixCoord (RatFunc ℚ) (braidWordRep c w₂) := by
  have hcol : braidWordColoring c w₁ = braidWordColoring c w₂ := by
    rw [coloring m c w₁, coloring m c w₂, h]
  refine matrixCoord_congr_heq hcol (heq_of_of_eq hcol fun x => ?_)
  rw [← R.map_wordBraid, ← R.map_wordBraid, h]

theorem wellDefined_of_braidGroupRep : BraidGroupRepStatement → WellDefinedStatement :=
  fun hR m c _ _ h => (hR m).elim fun R => matrixCoord_eq_of_wordBraid_eq R c h

theorem component_comp_lof_heq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁) :
    (DirectSum.component (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c₂ ∘ₗ
      DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c₁ ∘ₗ A) ≍ A := by
  subst hc
  refine heq_of_eq (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.component.lof_self]

def op {m : ℕ} (R : ColoredBraidRep m) (β : BraidGroup m) (c : Fin m → ℕ) :
    TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ]
      TensorRep (RatFunc ℚ) (c ∘ ⇑(BraidGroup.toPerm m β)⁻¹) :=
  DirectSum.component (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c)
      (c ∘ ⇑(BraidGroup.toPerm m β)⁻¹) ∘ₗ (R.toHom β).toLinearMap ∘ₗ
    DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c

theorem op_wordBraid {m : ℕ} (R : ColoredBraidRep m) (c : Fin m → ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    op R (wordBraid w) c =
      DirectSum.component (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c)
          (c ∘ ⇑(BraidGroup.toPerm m (wordBraid w))⁻¹) ∘ₗ
        DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c)
          (braidWordColoring c w) ∘ₗ braidWordRep c w := by
  refine LinearMap.ext fun x => ?_
  simp only [op, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    R.map_wordBraid]

def toBraidColoringRep {m : ℕ} (R : ColoredBraidRep m) : BraidColoringRep m where
  op := op R
  matrixCoord_wordBraid c w := by
    rw [op_wordBraid]
    exact matrixCoord_congr_heq (coloring m c w).symm
      (component_comp_lof_heq (coloring m c w) _)

theorem braidColoringRep_of_braidGroupRep :
    BraidGroupRepStatement → BraidColoringRepStatement :=
  fun hR m => (hR m).map toBraidColoringRep

end BraidGroupRepConsequences


noncomputable section

namespace BraidGroupRepUnique

open QuantumSlTwo SlTwoBraidRep

theorem unique : BraidGroupRepUniqueStatement := by
  intro m R R'
  refine MonoidHom.ext fun β => LinearEquiv.ext fun y => ?_
  obtain ⟨w, rfl⟩ := BraidWordColoring.wordBraid_surjective m β
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of c x => rw [R.map_wordBraid, R'.map_wordBraid]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end BraidGroupRepUnique


noncomputable section

namespace ColoredBraidMend

open QuantumSlTwo SlTwoBraidRep ColoredBraidLift

def BraidGroupRepOfGeneratorBraidRelStatement : Prop :=
  GeneratorBraidRelStatement → BraidGroupRepStatement

def WellDefinedOfGeneratorBraidRelStatement : Prop :=
  GeneratorBraidRelStatement → WellDefinedStatement

def BraidColoringRepOfGeneratorBraidRelStatement : Prop :=
  GeneratorBraidRelStatement → BraidColoringRepStatement

theorem braidGroupRepOfGeneratorBraidRel : BraidGroupRepOfGeneratorBraidRelStatement :=
  braidGroupRep_of_generatorBraidRel

theorem wellDefinedOfGeneratorBraidRel : WellDefinedOfGeneratorBraidRelStatement := fun hB =>
  BraidGroupRepConsequences.wellDefined_of_braidGroupRep (braidGroupRep_of_generatorBraidRel hB)

theorem braidColoringRepOfGeneratorBraidRel : BraidColoringRepOfGeneratorBraidRelStatement :=
  fun hB => BraidGroupRepConsequences.braidColoringRep_of_braidGroupRep
    (braidGroupRep_of_generatorBraidRel hB)

theorem braidGroupRepOfGeneratorBraidRelStatement_iff :
    BraidGroupRepOfGeneratorBraidRelStatement ↔
      (GeneratorBraidRelStatement → BraidGroupRepStatement) :=
  Iff.rfl

theorem wellDefinedOfGeneratorBraidRelStatement_iff :
    WellDefinedOfGeneratorBraidRelStatement ↔ (GeneratorBraidRelStatement → WellDefinedStatement) :=
  Iff.rfl

theorem braidColoringRepOfGeneratorBraidRelStatement_iff :
    BraidColoringRepOfGeneratorBraidRelStatement ↔
      (GeneratorBraidRelStatement → BraidColoringRepStatement) :=
  Iff.rfl

theorem coloredBraidRepTwo_sigma_ne_one :
    coloredBraidRepTwo.toHom (BraidGroup.sigma (0 : Fin 1)) ≠ 1 := by
  intro h
  let c : Fin 2 → ℕ := ![1, 2]
  let x : TensorRep (RatFunc ℚ) c := tensorBasis _ c fun j => ⟨0, by fin_cases j <;> simp [c]⟩
  have hx : x ≠ 0 := (tensorBasis _ c).ne_zero _
  have key := coloredBraidRepTwo.map_wordBraid c [((0 : Fin 1), true)] x
  have hw : wordBraid (m := 2) [((0 : Fin 1), true)] = BraidGroup.sigma 0 := by
    simp [wordBraid]
  rw [hw, h] at key
  have hcol : braidWordColoring c [((0 : Fin 1), true)] ≠ c := by
    intro hc
    have := congrFun hc 0
    simp [braidWordColoring, strandSwap, c] at this
  have hc := congrArg (fun z : ColoredTensor 2 => z c) key
  simp only [LinearEquiv.coe_one, id, DirectSum.of_eq_same] at hc
  rw [DirectSum.of_eq_of_ne _ _ _ hcol.symm] at hc
  exact hx hc

def braidColoringRepTwo : BraidColoringRep 2 :=
  BraidGroupRepConsequences.toBraidColoringRep coloredBraidRepTwo

end ColoredBraidMend


noncomputable section

namespace WordAction

open QuantumSlTwo SlTwoBraidRep BraidWordCoordinates

theorem eq_zero_of_not_pos {m : ℕ} {c : Fin m → ℕ} (hc : ¬ ∀ j, 0 < c j)
    (x : TensorRep (RatFunc ℚ) c) : x = 0 := by
  have : IsEmpty (∀ j, Fin (c j)) := by
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    exact ⟨fun f => absurd (f j).isLt (by omega)⟩
  exact (tensorBasis (RatFunc ℚ) c).repr.injective (Subsingleton.elim _ _)

theorem of_eq_of_heq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    {A₁ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁}
    {A₂ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂} (h : A₁ ≍ A₂)
    (x : TensorRep (RatFunc ℚ) c) :
    (DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c) c₁ (A₁ x) : ColoredTensor m) =
      DirectSum.of _ c₂ (A₂ x) := by
  subst hc
  rw [eq_of_heq h]

theorem of_braidWordRep_eq_of_matrixCoord {m : ℕ} {w₁ w₂ : List (Fin (m - 1) × Bool)}
    (h : ∀ c : Fin m → ℕ, matrixCoord (RatFunc ℚ) (braidWordRep c w₁) =
      matrixCoord (RatFunc ℚ) (braidWordRep c w₂))
    (c : Fin m → ℕ) (x : TensorRep (RatFunc ℚ) c) :
    (DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c) (braidWordColoring c w₁)
        (braidWordRep c w₁ x) : ColoredTensor m) =
      DirectSum.of _ (braidWordColoring c w₂) (braidWordRep c w₂ x) := by
  by_cases hc : ∀ j, 0 < c j
  · have hcol := BraidWordCoord.coloringOfCoord m w₁ w₂ c hc (h c)
    exact of_eq_of_heq hcol (heq_of_matrixCoord hcol (h c)) x
  · rw [eq_zero_of_not_pos hc x, map_zero, map_zero, map_zero, map_zero]

theorem of_farComm {m : ℕ} (i j : Fin (m - 1)) (hij : (i : ℕ) + 2 ≤ j) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    (DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c)
        (braidWordColoring c [(i, true), (j, true)])
        (braidWordRep c [(i, true), (j, true)] x) : ColoredTensor m) =
      DirectSum.of _ (braidWordColoring c [(j, true), (i, true)])
        (braidWordRep c [(j, true), (i, true)] x) :=
  of_braidWordRep_eq_of_matrixCoord (fun c => GeneratorFarComm.farComm m c i j hij) c x

end WordAction
