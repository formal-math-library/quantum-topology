/-
The matrix of the half turn of the last two boxes.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSteps

/-!
# The last half turn on the steps

The paths from `σ` to `ν` are coordinates of the four-pointed sphere with two boxes between
them, and on two steps of a comb the half turn of the last two boxes is the matrix of its half
turn.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_quadForm`, `FarTopology.ConformalBlocks.quadForm_turn`:
  the paths are coordinates and the half turn is its matrix in them.
* `FarTopology.ConformalBlocks.boxStep_boxStep_boxTurn`: the last half turn on two steps.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {β : Λ} {I : ℕ → Type}
  {edge : ∀ m, I m → I (m + 1) → Prop} {out : ∀ m, I m → Λ} {V : BordismB.ModularFunctor Λ}
  {c : BlockMap 2 2} {G : BlockGlueing 2 2 c}

/-- A functional of a tensor with a line. -/
theorem eq_zero_of_lid_rTensor {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] {φ : A →ₗ[ℂ] ℂ} (hφ : Function.Bijective φ) {z : A ⊗[ℂ] B}
    (h : TensorProduct.lid ℂ B (φ.rTensor B z) = 0) : z = 0 := by
  obtain ⟨a, ha⟩ := hφ.2 1
  have key : ∀ w : A ⊗[ℂ] B, w = a ⊗ₜ TensorProduct.lid ℂ B (φ.rTensor B w) := fun w => by
    induction w with
    | zero => simp
    | tmul x y =>
      conv_lhs => rw [show x = φ x • a from hφ.1 (by simp [ha])]
      simp [TensorProduct.smul_tmul]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [← hu, ← hv]
  rw [key z, h, TensorProduct.tmul_zero]

/-- Off the paths the coordinate vanishes. -/
theorem quadForm_eq_zero (hG : IsBlockNumbered G) {m : ℕ} {σ : I m} {ρ : I (m + 1)}
    {ν : I (m + 2)} (h : ¬(edge m σ ρ ∧ edge (m + 1) ρ ν)) :
    quadForm β edge out V hG m σ ρ ν = 0 := by
  classical
  by_cases h₁ : edge m σ ρ
  · have h0 : pantsForm β edge out V (m + 1) ρ ν = 0 := if_neg fun h₂ => h ⟨h₁, h₂⟩
    exact LinearMap.ext fun v => LinearMap.congr_fun h0 _
  · have h0 : pantsForm β edge out V m σ ρ = 0 := if_neg h₁
    refine LinearMap.ext fun v => ?_
    show pantsForm β edge out V (m + 1) ρ ν
      (TensorProduct.lid ℂ _ ((pantsForm β edge out V m σ ρ).rTensor _ _)) = 0
    rw [h0, LinearMap.rTensor_zero]
    exact map_zero _

/-- **The paths are coordinates of the four-pointed sphere.** -/
theorem eq_zero_of_quadForm (hV : HasBoxPaths β edge out V) (hG : IsBlockNumbered G) {m : ℕ}
    {σ : I m} {ν : I (m + 2)}
    {v : V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν))}
    (hv : ∀ ρ, edge m σ ρ → edge (m + 1) ρ ν → quadForm β edge out V hG m σ ρ ν v = 0) :
    v = 0 := by
  refine eq_zero_of_components _ _
    (fun μ => isPairLabelling_middle hG (LabelSet.dual (out m σ)) μ (out (m + 2) ν))
    (fun μ => standardLabeled_label ![LabelSet.dual (out m σ), β, μ] (2 : Fin 3)) fun μ => ?_
  by_cases hμ : ∃ ρ, edge m σ ρ ∧ μ = out (m + 1) ρ
  · obtain ⟨ρ, h₁, rfl⟩ := hμ
    by_cases h₂ : edge (m + 1) ρ ν
    · refine eq_zero_of_lid_rTensor (hV.bijective_pantsForm h₁) ?_
      exact (hV.bijective_pantsForm h₂).1 ((hv ρ h₁ h₂).trans (map_zero _).symm)
    · exact tensor_eq_zero_of_right
        (hV.pants_ne (m + 1) ρ _ fun ν' h' e => by
          cases hV.injective _ e
          exact h₂ h') _
  · push Not at hμ
    exact tensor_eq_zero_of_left (hV.pants_ne m σ μ hμ) _

open Classical in
/-- The vector of a path has this one coordinate. -/
theorem quadForm_quadVector (hV : HasBoxPaths β edge out V) (hG : IsBlockNumbered G) {m : ℕ}
    {σ : I m} {ρ : I (m + 1)} {ν : I (m + 2)} (h₁ : edge m σ ρ) (h₂ : edge (m + 1) ρ ν)
    (ρ' : I (m + 1)) :
    quadForm β edge out V hG m σ ρ' ν (quadVector β edge out V hG m σ ρ ν) =
      if ρ' = ρ then 1 else 0 := by
  suffices h : ∃ v, ∀ ρ', quadForm β edge out V hG m σ ρ' ν v = if ρ' = ρ then 1 else 0 from
    Classical.epsilon_spec h ρ'
  obtain ⟨a, ha⟩ := (hV.bijective_pantsForm h₁).2 1
  obtain ⟨b, hb⟩ := (hV.bijective_pantsForm h₂).2 1
  have hh : ∀ μ, IsPairLabelling (A := boxPants β (LabelSet.dual (out m σ)) μ)
      (B := boxPants β (LabelSet.dual μ) (out (m + 2) ν))
      (Z := boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν))
      (a := standardNumbering 3 (Fin.last 2)) (b := standardNumbering 3 0) G :=
    fun μ => isPairLabelling_middle hG _ μ _
  refine ⟨pairEmbedding V (hh (out (m + 1) ρ)) (a ⊗ₜ b), fun ρ' => ?_⟩
  show pantsForm β edge out V (m + 1) ρ' ν (TensorProduct.lid ℂ _
    ((pantsForm β edge out V m σ ρ').rTensor _ (pairComponent V (hh (out (m + 1) ρ'))
      (pairEmbedding V (hh (out (m + 1) ρ)) (a ⊗ₜ b))))) = _
  by_cases he : ρ' = ρ
  · subst he
    rw [if_pos rfl]
    refine (congrArg (fun w => pantsForm β edge out V (m + 1) ρ' ν (TensorProduct.lid ℂ _
      ((pantsForm β edge out V m σ ρ').rTensor _ w)))
      (pairComponent_pairEmbedding (hh (out (m + 1) ρ')) (a ⊗ₜ b))).trans ?_
    simp [ha, hb]
  · have h0 : pairComponent V (hh (out (m + 1) ρ'))
        (pairEmbedding V (hh (out (m + 1) ρ)) (a ⊗ₜ b)) = 0 :=
      pairComponent_pairEmbedding_family _ _ hh
        (fun μ => standardLabeled_label ![LabelSet.dual (out m σ), β, μ] (2 : Fin 3))
        (fun e => he (hV.injective _ e)) _
    rw [if_neg he, h0, map_zero]
    exact (congrArg _ (map_zero _)).trans (map_zero _)

variable [∀ m, Fintype (I m)]

open Classical in
/-- A vector of the four-pointed sphere on the vectors of the paths. -/
theorem eq_sum_quadVector (hV : HasBoxPaths β edge out V) (hG : IsBlockNumbered G) {m : ℕ}
    {σ : I m} {ν : I (m + 2)}
    (v : V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν))) :
    v = ∑ ρ, quadForm β edge out V hG m σ ρ ν v • quadVector β edge out V hG m σ ρ ν := by
  refine sub_eq_zero.1 (eq_zero_of_quadForm hV hG fun ρ h₁ h₂ => ?_)
  rw [map_sub, map_sum, Finset.sum_eq_single ρ (fun ρ' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ ρ) h), map_smul, quadForm_quadVector hV hG h₁ h₂,
    if_pos rfl, smul_eq_mul, mul_one, sub_self]
  by_cases h : edge m σ ρ' ∧ edge (m + 1) ρ' ν
  · rw [map_smul, quadForm_quadVector hV hG h.1 h.2, if_neg hne.symm, smul_zero]
  · rw [quadForm_eq_zero hG h, LinearMap.zero_apply, zero_smul, map_zero]

/-- **The half turn of the four-pointed sphere is the matrix of the block.** -/
theorem quadForm_turn (hV : HasBoxPaths β edge out V) (hG : IsBlockNumbered G) {m : ℕ}
    {σ : I m} (ρ' : I (m + 1)) {ν : I (m + 2)}
    (v : V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν))) :
    quadForm β edge out V hG m σ ρ' ν
        (V.map (boxQuadTurnHom β (LabelSet.dual (out m σ)) (out (m + 2) ν)) v) =
      ∑ ρ, boxBlock β edge out V hG m σ ρ' ρ ν * quadForm β edge out V hG m σ ρ ν v := by
  classical
  conv_lhs => rw [eq_sum_quadVector hV hG v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm, boxBlock]
  by_cases h : edge m σ ρ ∧ edge (m + 1) ρ ν
  · rw [if_pos h]
  · rw [if_neg h, quadForm_eq_zero hG h, LinearMap.zero_apply, mul_zero, zero_mul]

omit [∀ m, Fintype (I m)] in
/-- A block has no entries off the paths. -/
theorem boxBlock_eq_zero (hG : IsBlockNumbered G) {m : ℕ} {σ : I m} {ρ' ρ : I (m + 1)}
    {ν : I (m + 2)} (h : ¬(edge m σ ρ ∧ edge (m + 1) ρ ν) ∨ ¬(edge m σ ρ' ∧ edge (m + 1) ρ' ν)) :
    boxBlock β edge out V hG m σ ρ' ρ ν = 0 := by
  classical
  rw [boxBlock]
  split_ifs with h'
  · rcases h with h | h
    · exact absurd h' h
    · rw [quadForm_eq_zero hG h]
      exact LinearMap.zero_apply _
  · rfl

/-- Two contractions in a row are one contraction. -/
theorem contract_contract {A B Y Y' X : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup X]
    [Module ℂ X] (f : B →ₗ[ℂ] A ⊗[ℂ] Y) (g : X →ₗ[ℂ] Y ⊗[ℂ] Y') (φ : Y →ₗ[ℂ] ℂ)
    (φ' : Y' →ₗ[ℂ] ℂ) {u : B ⊗[ℂ] Y'} {w : A ⊗[ℂ] X}
    (h : TensorProduct.assoc ℂ A Y Y' (f.rTensor Y' u) = g.lTensor A w) :
    contract φ (f (contract φ' u)) =
      contract (φ' ∘ₗ (TensorProduct.lid ℂ Y').toLinearMap ∘ₗ φ.rTensor Y' ∘ₗ g) w := by
  have key : ∀ u : B ⊗[ℂ] Y', contract φ (f (contract φ' u)) =
      contract (φ' ∘ₗ (TensorProduct.lid ℂ Y').toLinearMap ∘ₗ φ.rTensor Y')
        (TensorProduct.assoc ℂ A Y Y' (f.rTensor Y' u)) := fun u => by
    induction u with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | tmul b y' =>
      rw [contract_tmul, map_smul, map_smul, LinearMap.rTensor_tmul]
      generalize f b = t
      induction t with
      | zero => simp
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
      | tmul a y => simp [contract_tmul, smul_smul, mul_comm]
  rw [key u, h]
  clear h
  induction w with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | tmul a x => simp [contract_tmul]

/-- **The half turn of the last two boxes on two steps** is the matrix of the block, if the two
steps come from one double glueing with the four-pointed sphere. -/
theorem boxStep_boxStep_boxTurn (hV : HasBoxPaths β edge out V) {m : ℕ} {c₁ : BlockMap m 2}
    {G₁ : BlockGlueing m 2 c₁} (h₁ : IsBlockNumbered G₁) {c₂ : BlockMap (m + 1) 2}
    {G₂ : BlockGlueing (m + 1) 2 c₂} (h₂ : IsBlockNumbered G₂) {cQ : BlockMap m 3}
    {Q : BlockGlueing m 3 cQ} (hQ : IsBlockNumbered Q) (hR : LiftsRight Q)
    (hG : IsBlockNumbered G)
    (hassoc : ∀ (x x' z : Λ) (v : V.obj (boxComb β (m + 2) z)),
      TensorProduct.assoc ℂ _ _ _ ((pairComponent V (isPairLabelling_step h₁ x x')).rTensor _
        (pairComponent V (isPairLabelling_step h₂ x' z) v)) =
      (pairComponent V (isPairLabelling_middle hG (LabelSet.dual x) x' z)).lTensor _
        (pairComponent V (isPairLabelling_quad hQ x z) v))
    (σ : I m) (ρ' : I (m + 1)) (ν : I (m + 2))
    (x : V.obj (boxComb β (m + 2) (out (m + 2) ν))) :
    boxStep β edge out V h₁ σ ρ' (boxStep β edge out V h₂ ρ' ν
        (boxTurn β V (m + 2) m (out (m + 2) ν) x)) =
      ∑ ρ, boxBlock β edge out V hG m σ ρ' ρ ν •
        boxStep β edge out V h₁ σ ρ (boxStep β edge out V h₂ ρ ν x) := by
  have step : ∀ ρ (y : V.obj (boxComb β (m + 2) (out (m + 2) ν))),
      boxStep β edge out V h₁ σ ρ (boxStep β edge out V h₂ ρ ν y) =
        contract (quadForm β edge out V hG m σ ρ ν)
          (pairComponent V (isPairLabelling_quad hQ (out m σ) (out (m + 2) ν)) y) := fun ρ y =>
    contract_contract _ _ _ _ (hassoc (out m σ) (out (m + 1) ρ) (out (m + 2) ν) y)
  rw [boxTurn, dif_pos (show m + 1 < m + 2 by omega)]
  show boxStep β edge out V h₁ σ ρ' (boxStep β edge out V h₂ ρ' ν (V.map (boxTurnHom β _ _) x)) = _
  rw [step, pairComponent_natural (isPairLabelling_quad hQ (out m σ) (out (m + 2) ν))
    (isPairLabelling_quad hQ (out m σ) (out (m + 2) ν)) (𝟙 _)
    (boxQuadTurnHom β (LabelSet.dual (out m σ)) (out (m + 2) ν))
    (boxTurnHom β (show m + 1 < m + 2 by omega) (out (m + 2) ν)) rfl (hR 0 (by omega)) x,
    V.map_id]
  simp only [step]
  generalize pairComponent V (isPairLabelling_quad hQ (out m σ) (out (m + 2) ν)) x = w
  induction w with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [map_add, smul_add]
  | tmul a y =>
    rw [TensorProduct.map_tmul, contract_tmul]
    refine (congrArg (· • _) (quadForm_turn hV hG ρ' y)).trans ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [contract_tmul, smul_smul]
    rfl

end FarTopology.ConformalBlocks
