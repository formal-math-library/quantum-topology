import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Models.DiagramSpectrumLoopModels

open CategoryTheory OnePoint MatrixGroupSpectrum

noncomputable section

namespace SymmetricSphereFree

/-- Precomposition with a permutation of coordinates, a homeomorphism of `ℝⁿ`. -/
def permHomeo {n : ℕ} (α : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun v := v ∘ α
  invFun v := v ∘ α.symm
  left_inv v := funext fun i => congrArg v (α.apply_symm_apply i)
  right_inv v := funext fun i => congrArg v (α.symm_apply_apply i)
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

/-- An element of `Σₙ` acts continuously on `Sⁿ = (ℝⁿ)⁺`. -/
theorem continuous_map_mulVec {n : ℕ} (A : permGroup n) :
    Continuous (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec) := by
  obtain ⟨α, hα⟩ := LoopModels.exists_eq_permMatrix A.2
  have e : (A : Matrix (Fin n) (Fin n) ℝ).mulVec = permHomeo α := by
    funext v
    rw [hα, Matrix.permMatrix_mulVec]
    rfl
  rw [e]
  exact (Homeomorph.onePointCongr (permHomeo α)).continuous

/-- The index map of the block sum `α ⊕ β` of permutations, with `Fin.append`. -/
theorem append_comp_permSum {n m k : ℕ} (h : n + m = k) (α : Equiv.Perm (Fin n))
    (β : Equiv.Perm (Fin m)) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    (Fin.append x v ∘ Fin.cast h.symm) ∘ LoopModels.permSum h α β =
      Fin.append (x ∘ α) (v ∘ β) ∘ Fin.cast h.symm := by
  funext i
  simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast,
    LoopModels.permSum_val]
  split_ifs with h1 h2 h2
  · exact congrArg x (Fin.ext rfl)
  · exact absurd (α ⟨i, h1⟩).2 h2
  · omega
  · exact congrArg v (Fin.ext (by simp only; omega))

/-- The symmetric sphere spectrum `Sⁿ = (ℝⁿ)⁺` (`D = Σ`): `Σₙ` permutes coordinates,
`σ(x, z) = (x, z)`. -/
def symSphere : MatrixGroupSpectrum.{0} ℝ permGroup where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  «σ» := LoopModels.cat
  act_one n x := by
    induction x using OnePoint.rec <;>
      simp only [OneMemClass.coe_one, OnePoint.map_infty, OnePoint.map_some, Matrix.one_mulVec]
  act_mul n A B x := by
    induction x using OnePoint.rec <;>
      simp only [Submonoid.coe_mul, OnePoint.map_infty, OnePoint.map_some, Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := continuous_prod_of_discrete_left.2 fun A => continuous_map_mulVec A
  continuous_σ := LoopModels.continuous_cat
  σ_base _ _ _ _ v := by cases v <;> rfl
  σ_infty _ _ _ _ x := by cases x <;> rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      simp [Fin.append_right_nil]
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      simp [Fin.append_assoc]
  σ_equivariant n m k h A B C hC x v := by
    obtain ⟨α, hα⟩ := LoopModels.exists_eq_permMatrix A.2
    obtain ⟨β, hβ⟩ := LoopModels.exists_eq_permMatrix B.2
    have hC' : (C : Matrix (Fin k) (Fin k) ℝ) = (LoopModels.permSum h α β).permMatrix ℝ := by
      rw [hC, ← LoopModels.blockMatrix_permMatrix, ← hα, ← hβ]
    rcases x with _ | x <;> rcases v with _ | v
    · rfl
    · rfl
    · rfl
    · change OnePoint.some _ = OnePoint.some _
      refine congrArg OnePoint.some ?_
      rw [hC', hα, hβ, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec,
        Matrix.permMatrix_mulVec, append_comp_permSum]

/-- An element of `Σ_q` is the block sum `1 ⊕ A` of `Σ₀ × Σ_q` along `0 + q = q`. -/
theorem blockMatrix_zero_left {q : ℕ} (A : permGroup q) :
    (A : Matrix (Fin q) (Fin q) ℝ) = blockMatrix (Nat.zero_add q) (1 : permGroup 0).1 A.1 := by
  obtain ⟨β, hβ⟩ := LoopModels.exists_eq_permMatrix A.2
  rw [hβ, OneMemClass.coe_one, LoopModels.one_eq_permMatrix, LoopModels.blockMatrix_permMatrix]
  congr 1
  exact Equiv.ext fun i => Fin.ext (by simp [LoopModels.permSum_val])

/-- The extension `v ↦ σ(y, v)` of a point `y ∈ Y₀` to a map of symmetric spectra `𝕊 → Y`. -/
def extend (Y : MatrixGroupSpectrum.{0} ℝ permGroup) (y : Y.X 0) : symSphere ⟶ Y where
  f q v := Y.σ 0 q q (Nat.zero_add q) y v
  continuous_f q := (Y.continuous_σ 0 q q _).comp (continuous_const.prodMk continuous_id)
  f_base q := Y.σ_infty _ _ _ _ _
  f_act q A v := by
    have e := Y.σ_equivariant 0 q q (Nat.zero_add q) 1 A A (blockMatrix_zero_left A) y v
    rw [Y.act_one] at e
    exact e
  f_σ q p k h v w := by
    induction v using OnePoint.rec with
    | infty =>
      change Y.σ 0 k k _ y ∞ = Y.σ q p k h (Y.σ 0 q q _ y ∞) w
      rw [Y.σ_infty, Y.σ_infty, Y.σ_base]
    | coe v =>
      induction w using OnePoint.rec with
      | infty =>
        change Y.σ 0 k k _ y (LoopModels.cat q p k h (OnePoint.some v) ∞) = _
        rw [Y.σ_infty]
        exact Y.σ_infty _ _ _ _ _
      | coe w =>
        change Y.σ 0 k k _ y (OnePoint.some (Fin.append v w ∘ Fin.cast h.symm)) =
          Y.σ q p k h (Y.σ 0 q q _ y (OnePoint.some v)) (OnePoint.some w)
        rw [Y.σ_assoc]
        exact LoopModels.σ_cast Y h.symm _ _ y _

/-- `σ(0, v) = v` in the symmetric sphere: `𝕊ₙ` is generated from `S⁰` by `σ`. -/
theorem symSphere_σ_unit (q : ℕ) (v : symSphere.X q) :
    symSphere.σ 0 q q (Nat.zero_add q) ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) v = v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (funext fun i => ?_)
    simp [LoopModels.append_apply]

/-- Inhabitant: the symmetric sphere spectrum `𝕊` (`D = Σ`, `Gₙ = Σₙ` as permutation matrices) as
the free symmetric spectrum `F_0S⁰`: the unit `S⁰ = 𝕊₀` is the identity, and a based map
`g : S⁰ → Y₀` extends uniquely by `v ↦ σ(g 0, v)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4; no λ is
built here.
Catalogue: none; auxiliary to ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
def symSphereFree : FreeOnSphere.{0} permGroup 0 0 where
  obj := symSphere
  unit := ContinuousMap.id _
  unit_infty := rfl
  lift {Y} g _ := extend Y (g ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
  lift_unit {Y} g hg v := by
    induction v using OnePoint.rec with
    | infty => exact (Y.σ_infty _ _ _ _ _).trans hg.symm
    | coe v =>
      rw [Subsingleton.elim v 0]
      exact Y.σ_zero 0 _
  lift_unique {Y} g hg φ hφ := LoopModels.hom_ext fun q => funext fun v => by
    have e1 := φ.f_σ 0 q q (Nat.zero_add q) ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) v
    exact (congrArg (φ.f q) (symSphere_σ_unit q v)).symm.trans
      (e1.trans (congrArg (fun z => Y.σ 0 q q (Nat.zero_add q) z v) (hφ _)))

/-- The swap of `Σ₂`, as a permutation matrix. -/
def swapTwo : permGroup 2 :=
  ⟨(Equiv.swap (0 : Fin 2) 1).permMatrix ℝ, LoopModels.permMatrix_mem_permGroup _ _⟩

/-- Non-degeneracy: `Σ₂` acts on `(F_0S⁰)₂ = S²` through the coordinates; the swap sends
`(1, 2)` to `(2, 1)`. So the term uses the symmetric structure, not a trivial action.
Catalogue: none; auxiliary to ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem symSphereFree_act_swap :
    symSphereFree.obj.act 2 swapTwo ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) =
      ((![2, 1] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) := by
  change OnePoint.some _ = OnePoint.some _
  refine congrArg OnePoint.some (funext fun i => ?_)
  rw [swapTwo, Matrix.permMatrix_mulVec]
  fin_cases i <;> simp

/-- Refusal beside the term: the sequential sphere with the trivial `Σₙ`-action is not a symmetric
spectrum; `σ(0, -) : S² → S²` would have to carry `A·v` to `1·σ(0, v)` for the swap `A`, and
`σ(0, A·(1, 2)) = (2, 1) ≠ (1, 2)`.
Catalogue: none; auxiliary to ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem trivialAction_refused : ¬ ∀ v : OnePoint (Fin 2 → ℝ),
    symSphere.σ 0 2 2 rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
      (OnePoint.map (swapTwo : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) =
    symSphere.σ 0 2 2 rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) v := by
  intro H
  have h := H ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))
  have h' : OnePoint.map (swapTwo : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) =
      ((![1, 2] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) :=
    (symSphere_σ_unit 2 _).symm.trans (h.trans (symSphere_σ_unit 2 _))
  have h2 := symSphereFree_act_swap.symm.trans h'
  have h0 := congrFun (Option.some_injective _ h2) 0
  norm_num at h0

end SymmetricSphereFree
