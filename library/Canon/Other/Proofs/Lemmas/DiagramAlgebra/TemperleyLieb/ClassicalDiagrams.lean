import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalStrands

/-!
# Operators of crossingless matchings at `A = -1`

At loop value `-2` the complex combinations of the operators of crossingless matchings are closed
under products and shifts and contain the cup and the cap. A matching with an arc between
neighbouring top points begins with a shifted cup.

## Main definitions

* `Canon.diagramSpan`: the combinations.
-/

noncomputable section

namespace Canon

open Finset Matrix PlanarMatching CategoryTheory

variable {K : Type*} [CommRing K] [Algebra ℂ K]

/-- The operator of a matching at `A = -1`. -/
def diagramOperator {n m : ℕ} (D : PlanarMatching n m) : StrandOperator K :=
  leadingOperator (weightMatrix (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) K) x y)
    (fun x y => -skewForm x y) D)

variable (K) in
/-- The complex combinations of the operators of matchings. -/
def diagramSpan (n m : ℕ) : Submodule ℂ (StrandOperator K) :=
  Submodule.span ℂ (Set.range (diagramOperator (n := n) (m := m)))

theorem diagramOperator_mem {n m : ℕ} (D : PlanarMatching n m) :
    diagramOperator D ∈ diagramSpan K n m :=
  Submodule.subset_span ⟨D, rfl⟩

theorem loopValue_skewForm : PlanarMatching.loopValue
    (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) K) x y) (fun x y => -skewForm x y) =
      algebraMap ℂ K (-2) := by
  simp [PlanarMatching.loopValue, Fin.sum_univ_two, skewForm, map_ofNat]
  norm_num

theorem diagramOperator_mul {n m k : ℕ} (E : PlanarMatching m k) (D : PlanarMatching n m) :
    diagramOperator E * diagramOperator (K := K) D =
      (-2 : ℂ) ^ loopCount D E • diagramOperator (D.comp E) := by
  rw [diagramOperator, diagramOperator, ← leadingOperator_mul,
    weightMatrix_comp (isSnakePair_skewForm K), map_smul, loopValue_skewForm, ← map_pow,
    algebraMap_smul]
  rfl

theorem mul_mem_diagramSpan {n m k : ℕ} {X Y : StrandOperator K} (hX : X ∈ diagramSpan K m k)
    (hY : Y ∈ diagramSpan K n m) : X * Y ∈ diagramSpan K n k := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      rw [diagramOperator_mul]
      exact Submodule.smul_mem _ _ (diagramOperator_mem _)
    | zero => simp
    | add y z _ _ hy hz => exact mul_add (diagramOperator E) y z ▸ Submodule.add_mem _ hy hz
    | smul c y _ hy => exact mul_smul_comm c (diagramOperator E) y ▸ Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz => exact add_mul x z Y ▸ Submodule.add_mem _ hx hz
  | smul c x _ hx => exact smul_mul_assoc c x Y ▸ Submodule.smul_mem _ c hx

/-- Juxtaposed matchings act by the product of their operators. -/
theorem diagramOperator_tensor {n m n' m' : ℕ} (D : PlanarMatching n m)
    (E : PlanarMatching n' m') : diagramOperator (K := K) (D.tensor E) =
      diagramOperator D * (classicalStrands K).sh n (diagramOperator E) := by
  have h := TL.strandMap_tensorHom (isSnakePair_skewForm K)
    (TL.diagram _ D) (TL.diagram _ E)
  rw [TL.tensorHom_eq, TL.tensorHomBilin_diagram, TL.strandMap_diagram, TL.strandMap_diagram,
    TL.strandMap_diagram, ← classicalStrands_sh] at h
  exact h

omit [Algebra ℂ K] in
theorem diagramOperator_id (n : ℕ) : diagramOperator (K := K) (PlanarMatching.id n) = 1 := by
  rw [diagramOperator, weightMatrix_id, leadingOperator_one]

theorem one_mem_diagramSpan (n : ℕ) : (1 : StrandOperator K) ∈ diagramSpan K n n :=
  diagramOperator_id (K := K) n ▸ diagramOperator_mem _

theorem sh_mem_diagramSpan {n m : ℕ} {X : StrandOperator K} (hX : X ∈ diagramSpan K n m)
    (i : ℕ) : (classicalStrands K).sh i X ∈ diagramSpan K (i + n) (i + m) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    have h := diagramOperator_tensor (K := K) (PlanarMatching.id i) D
    rw [diagramOperator_id, one_mul] at h
    exact h ▸ diagramOperator_mem _
  | zero => simp
  | add x z _ _ hx hz => exact map_add ((classicalStrands K).sh i) x z ▸ Submodule.add_mem _ hx hz
  | smul c x _ hx => exact map_smul ((classicalStrands K).sh i) c x ▸ Submodule.smul_mem _ c hx

theorem stable_mem_diagramSpan {n m : ℕ} {X : StrandOperator K} (hX : X ∈ diagramSpan K n m)
    (r : ℕ) : X ∈ diagramSpan K (n + r) (m + r) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    have h := diagramOperator_tensor (K := K) D (PlanarMatching.id r)
    rw [diagramOperator_id, map_one, mul_one] at h
    exact h ▸ diagramOperator_mem _
  | zero => simp
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

theorem cup_mem_diagramSpan : (classicalStrands K).cup ∈ diagramSpan K 0 2 :=
  diagramOperator_mem (nestedCup 1)

theorem cap_mem_diagramSpan : (classicalStrands K).cap ∈ diagramSpan K 2 0 :=
  diagramOperator_mem (nestedCap 1)

/-- The operator of a cup between strands. -/
theorem diagramOperator_cupAt {n : ℕ} (i : Fin (n + 1)) : diagramOperator (K := K) (cupAt i) =
    (classicalStrands K).sh i (classicalStrands K).cup := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  rw [classicalStrands_sh_apply]
  show _ = leadingOperator _ _ _
  rw [IsSnakePair.leadingOperator_cup_apply, diagramOperator, leadingOperator_apply,
    cupAt, weightMatrix_reflect]
  simp only [transpose_apply, capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  refine congrArg₂ (· * ·) ?_ (congrArg φ (funext fun k => ?_))
  · simp [leadingLetters, trailingLetters]
  · simp only [prependLetters, trailingLetters, leadingLetters, skipEquiv_inr]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A matching with an arc between the neighbouring top points `a` and `a + 1` begins with a cup
there. -/
theorem exists_diagramOperator_eq_sh_cup_mul {n : ℕ} (D : PlanarMatching 0 (n + 2))
    (a : Fin (n + 1)) (h : D.partner (.inr a.castSucc) = .inr a.succ) :
    ∃ D' : PlanarMatching 0 n, diagramOperator (K := K) D =
      (classicalStrands K).sh a (classicalStrands K).cup * diagramOperator D' := by
  obtain ⟨D', hD'⟩ := D.reflect.exists_eq_insertCap a (by simp [h])
  refine ⟨D'.reflect, ?_⟩
  obtain ⟨hc, hl⟩ := capAt_comp a D'
  rw [← diagramOperator_cupAt, diagramOperator_mul, cupAt, loopCount_reflect, hl, pow_zero,
    one_smul, ← reflect_comp, hc, ← hD', reflect_reflect]

end Canon

end
