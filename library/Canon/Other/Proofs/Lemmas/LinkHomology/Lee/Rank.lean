import Canon.Other.Proofs.LinkHomology.Lee.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.ColourBasis
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Colouring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Lee homology in the basis of coloured states

The homotopy that contracts the cubes shows that the coloured states without a monochrome
crossing give a basis of Lee homology; they correspond to the alternating colourings.
-/

open Finset Matrix

namespace Canon

open LinkHomology

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- An alternating colouring colours exactly one state, which has no monochrome crossing. -/
lemma exists_colouredState_of_isAlternating (k : D.SlotColouring)
    (hk : D.IsAlternatingColouring k.1) :
    ∃ i : D.ColouredState, i.key = k ∧ monochrome i.key = ∅ := by
  obtain ⟨i, hi, -⟩ := exists_colouredState
    (univ.filter fun c => k.1 (c, 0) ≠ k.1 (c, 1)) k hk.1 fun x => by
    obtain ⟨c, s⟩ := x
    have h2 : k.1 (c, 2) = !k.1 (c, 0) := hk.2 (c, 0)
    have h3 : k.1 (c, 3) = !k.1 (c, 1) := hk.2 (c, 1)
    by_cases h : k.1 (c, 0) = k.1 (c, 1)
    · fin_cases s <;> simp [smoothPartner, h, h2, h3]
    · have h' : k.1 (c, 1) = !k.1 (c, 0) := by
        revert h
        cases k.1 (c, 0) <;> cases k.1 (c, 1) <;> decide
      fin_cases s <;> simp [smoothPartner, h2, h3, h']
  refine ⟨i, hi, eq_empty_of_forall_notMem fun c hc => ?_⟩
  have h := (mem_filter.1 hc).2 2
  rw [hi] at h
  have h2 : k.1 (c, 2) = !k.1 (c, 0) := hk.2 (c, 0)
  rw [h2] at h
  exact Bool.not_ne_self _ h

/-- A coloured state without a monochrome crossing has an alternating colouring. -/
lemma ColouredState.isAlternatingColouring (i : D.ColouredState) (hi : monochrome i.key = ∅) :
    D.IsAlternatingColouring i.key.1 := by
  refine ⟨i.key_edge, ?_⟩
  rintro ⟨c, s⟩
  have hc : c ∉ monochrome i.key := by simp [hi]
  simp only [monochrome, mem_filter, mem_univ, true_and, not_forall] at hc
  obtain ⟨t, ht⟩ := hc
  have hp := fun u => i.key_smoothPartner (c, u)
  by_cases hB : c ∈ i.1
  · have h03 : i.key.1 (c, 3) = i.key.1 (c, 0) := by simpa [smoothPartner, hB] using hp 0
    have h12 : i.key.1 (c, 2) = i.key.1 (c, 1) := by simpa [smoothPartner, hB] using hp 1
    have hne : i.key.1 (c, 1) = !i.key.1 (c, 0) := by
      refine Bool.eq_not_iff.2 fun h => ht ?_
      fin_cases t
      exacts [rfl, h, h12.trans h, h03]
    show i.key.1 (c, s + 2) = !i.key.1 (c, s)
    fin_cases s <;> simp [h03, h12, hne]
  · have h01 : i.key.1 (c, 1) = i.key.1 (c, 0) := by simpa [smoothPartner, hB] using hp 0
    have h23 : i.key.1 (c, 3) = i.key.1 (c, 2) := by simpa [smoothPartner, hB] using hp 2
    have hne : i.key.1 (c, 2) = !i.key.1 (c, 0) := by
      refine Bool.eq_not_iff.2 fun h => ht ?_
      fin_cases t
      exacts [rfl, h01, h, h23.trans h]
    show i.key.1 (c, s + 2) = !i.key.1 (c, s)
    fin_cases s <;> simp [h01, h23, hne]

/-- The coloured states that survive to homology. -/
abbrev SurvivingState (D : UnorientedDiagram) : Type :=
  {i : D.ColouredState // monochrome i.key = ∅}

/-- A surviving state has no other colouring of its key. -/
lemma SurvivingState.key_injective :
    Function.Injective fun i : D.SurvivingState => i.1.key := by
  intro i j h
  refine Subtype.ext (ColouredState.ext_of_key h ?_)
  ext c
  have hi := i.1.key_smoothPartner (c, 0)
  have hj := j.1.key_smoothPartner (c, 0)
  have h2 : i.1.key.1 (c, 2) = !i.1.key.1 (c, 0) :=
    (i.1.isAlternatingColouring i.2).2 (c, 0)
  have h3 : i.1.key.1 (c, 3) = !i.1.key.1 (c, 1) :=
    (i.1.isAlternatingColouring i.2).2 (c, 1)
  rw [← show i.1.key = j.1.key from h] at hj
  by_cases hci : c ∈ i.1.1 <;> by_cases hcj : c ∈ j.1.1 <;>
    simp [smoothPartner, hci, hcj] at hi hj ⊢
  all_goals
    revert hi hj h3
    cases i.1.key.1 (c, 0) <;> cases i.1.key.1 (c, 1) <;> cases i.1.key.1 (c, 3) <;> decide

/-- Surviving states correspond to alternating colourings with colours on the free circles. -/
noncomputable def survivingStateEquiv :
    D.SurvivingState ≃ {col // D.IsAlternatingColouring col} × (Fin D.numFreeCircles → Bool) :=
  Equiv.ofBijective (fun i => (⟨i.1.key.1, i.1.isAlternatingColouring i.2⟩, i.1.key.2))
    ⟨fun i j h => SurvivingState.key_injective
        (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2) h)),
      fun p => by
        obtain ⟨i, hi, hm⟩ := exists_colouredState_of_isAlternating (p.1.1, p.2) p.1.2
        exact ⟨⟨i, hm⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hi :)) (congrArg Prod.snd hi :)⟩⟩

/-- With one alternating colouring there are two surviving states for each component. -/
lemma card_survivingState {col₀ : Fin D.numCrossings × Fin 4 → Bool}
    (h₀ : D.IsAlternatingColouring col₀) :
    Fintype.card D.SurvivingState = 2 ^ D.numComponents := by
  rw [Fintype.card_congr survivingStateEquiv, Fintype.card_prod, card_alternatingColouring h₀,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, numComponents, pow_add]

/-- The diagonal matrix of the surviving states. -/
def survivingDiagonal (D : UnorientedDiagram) : Matrix D.ColouredState D.ColouredState ℚ :=
  diagonal fun i => if monochrome i.key = ∅ then 1 else 0

variable (hD : D.HasSaddles) (hsq : D.leeGeneratorMatrix * D.leeGeneratorMatrix = 0)
include hD

lemma leeGeneratorMatrix_eq :
    D.leeGeneratorMatrix = D.leeBasisInvMatrix * D.leeColourMatrix * D.leeBasisMatrix := by
  rw [Matrix.mul_assoc, ← leeBasisMatrix_mul_generatorMatrix hD, ← Matrix.mul_assoc,
    leeBasisInvMatrix_mul, Matrix.one_mul]

lemma leeGeneratorMatrix_mul_inv :
    D.leeGeneratorMatrix * D.leeBasisInvMatrix = D.leeBasisInvMatrix * D.leeColourMatrix := by
  rw [leeGeneratorMatrix_eq hD, Matrix.mul_assoc, leeBasisMatrix_mul_inv, Matrix.mul_one]

include hsq

/-- Off the surviving states the identity is homotopic to zero. -/
theorem exists_homotopy :
    ∃ H : Matrix (KhovanovGenerator D) (KhovanovGenerator D) ℚ,
      H * D.leeGeneratorMatrix + D.leeGeneratorMatrix * H =
        1 - D.leeBasisInvMatrix * D.survivingDiagonal * D.leeBasisMatrix := by
  have hc := cubicalMatrix hD hsq
  let h := CubicalMatrix.homotopy D.leeColourMatrix (fun i : D.ColouredState => i.1)
    ColouredState.key monochrome
  refine ⟨D.leeBasisInvMatrix * h * D.leeBasisMatrix, ?_⟩
  have h1 : D.leeBasisMatrix * D.leeGeneratorMatrix = D.leeColourMatrix * D.leeBasisMatrix :=
    leeBasisMatrix_mul_generatorMatrix hD
  have h2 := leeGeneratorMatrix_mul_inv hD
  have hsum : h * D.leeColourMatrix + D.leeColourMatrix * h = 1 - D.survivingDiagonal := by
    rw [hc.homotopy_mul_add, survivingDiagonal, ← diagonal_one, diagonal_sub]
    congr 1
    funext i
    split_ifs <;> simp
  calc _ = D.leeBasisInvMatrix * (h * D.leeColourMatrix + D.leeColourMatrix * h) *
        D.leeBasisMatrix := by
        rw [Matrix.mul_add, Matrix.add_mul]
        congr 1
        · rw [Matrix.mul_assoc, h1]
          simp only [Matrix.mul_assoc]
        · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
          simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hsum, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, leeBasisInvMatrix_mul]

lemma leeColourMatrix_apply_surviving (i j : D.ColouredState)
    (h : monochrome i.key = ∅ ∨ monochrome j.key = ∅) : D.leeColourMatrix i j = 0 :=
  h.elim (fun h => (cubicalMatrix hD hsq).entry_eq_zero_of_dirs_empty h j)
    fun h => (cubicalMatrix hD hsq).entry_eq_zero_of_dirs_empty_right h i

end UnorientedDiagram

namespace LinkHomology

variable {D : LinkDiagram}

lemma leeDifferential_apply (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    leeDifferential D v = v ᵥ* D.leeGeneratorMatrix := by
  funext g'
  simp only [leeDifferential, bracketDifferential, Matrix.mulVecLin_apply, mulVec, dotProduct,
    vecMul, of_apply]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

variable (D) in
/-- Extension by zero from the surviving states. -/
def extendSurvivors : (D.SurvivingState → ℚ) →ₗ[ℚ] (D.ColouredState → ℚ) where
  toFun f i := if h : UnorientedDiagram.monochrome i.key = ∅ then f ⟨i, h⟩ else 0
  map_add' f g := by
    funext i
    by_cases h : UnorientedDiagram.monochrome i.key = ∅ <;> simp [h]
  map_smul' a f := by
    funext i
    by_cases h : UnorientedDiagram.monochrome i.key = ∅ <;> simp [h]

variable (D) in
/-- A function on the surviving states as a chain. -/
def survivorChain :
    (D.SurvivingState → ℚ) →ₗ[ℚ] (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  (vecMulLinear D.leeBasisMatrix).comp (extendSurvivors D)

lemma survivorChain_apply (f : D.SurvivingState → ℚ) :
    survivorChain D f = extendSurvivors D f ᵥ* D.leeBasisMatrix := rfl

variable (hD : D.HasSaddles) (hsq : D.leeGeneratorMatrix * D.leeGeneratorMatrix = 0)
include hD hsq

open UnorientedDiagram in
lemma leeDifferential_survivorChain (f : D.SurvivingState → ℚ) :
    leeDifferential D (survivorChain D f) = 0 := by
  rw [leeDifferential_apply, survivorChain_apply, vecMul_vecMul,
    leeBasisMatrix_mul_generatorMatrix hD, ← vecMul_vecMul]
  refine (congrArg (· ᵥ* D.leeBasisMatrix) ?_).trans (zero_vecMul _)
  funext j
  refine sum_eq_zero fun i _ => ?_
  show (if h : monochrome i.key = ∅ then f ⟨i, h⟩ else 0) * _ = _
  by_cases h : monochrome i.key = ∅
  · exact mul_eq_zero_of_right _ (leeColourMatrix_apply_surviving hD hsq i j (.inl h))
  · rw [dif_neg h, zero_mul]

/-- The class of a combination of surviving states. -/
def survivorClass : (D.SurvivingState → ℚ) →ₗ[ℚ] leeHomology D :=
  (leeClass D).comp ((survivorChain D).codRestrict (LinearMap.ker (leeDifferential D))
    fun f => LinearMap.mem_ker.2 (leeDifferential_survivorChain hD hsq f))

open UnorientedDiagram in
lemma survivorClass_injective : Function.Injective (survivorClass hD hsq) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, survivorClass, LinearMap.comp_apply] at hf
  replace hf := (Submodule.Quotient.mk_eq_zero (leeBoundaries D)).1 hf
  rw [Submodule.mem_comap] at hf
  obtain ⟨w, hw⟩ := hf
  have hw' : w ᵥ* D.leeGeneratorMatrix = extendSurvivors D f ᵥ* D.leeBasisMatrix :=
    (leeDifferential_apply w).symm.trans hw
  have h := congrArg (· ᵥ* D.leeBasisInvMatrix) hw'
  simp only [vecMul_vecMul, leeBasisMatrix_mul_inv, leeGeneratorMatrix_mul_inv hD, vecMul_one] at h
  funext ⟨i, hi⟩
  have hi' := congrFun h i
  rw [← vecMul_vecMul] at hi'
  simp only [extendSurvivors, LinearMap.coe_mk, AddHom.coe_mk, hi, dite_true] at hi'
  rw [Pi.zero_apply, ← hi']
  exact sum_eq_zero fun j _ =>
    mul_eq_zero_of_right _ (leeColourMatrix_apply_surviving hD hsq j i (.inr hi))

open UnorientedDiagram in
lemma survivorClass_surjective : Function.Surjective (survivorClass hD hsq) := by
  intro a
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine ⟨fun i => (v ᵥ* D.leeBasisInvMatrix) i.1, (Submodule.Quotient.eq _).2 ?_⟩
  obtain ⟨H, hH⟩ := exists_homotopy hD hsq
  have hv' : v ᵥ* D.leeGeneratorMatrix = 0 := by
    rw [← leeDifferential_apply]
    exact hv
  refine ⟨-(v ᵥ* H), ?_⟩
  have hf : survivorChain D (fun i => (v ᵥ* D.leeBasisInvMatrix) i.1) =
      v ᵥ* (D.leeBasisInvMatrix * D.survivingDiagonal * D.leeBasisMatrix) := by
    rw [← vecMul_vecMul, ← vecMul_vecMul]
    rw [survivorChain_apply]
    congr 1
    funext i
    simp only [extendSurvivors, LinearMap.coe_mk, AddHom.coe_mk, survivingDiagonal, vecMul_diagonal]
    by_cases h : monochrome i.key = ∅ <;> simp [h]
  rw [map_neg, leeDifferential_apply, vecMul_vecMul]
  have h := congrArg (v ᵥ* ·) hH
  simp only [vecMul_add, vecMul_sub, vecMul_one, ← vecMul_vecMul v D.leeGeneratorMatrix, hv',
    zero_vecMul, add_zero] at h
  rw [h]
  show _ = survivorChain D _ - v
  rw [hf, neg_sub]

/-- The coloured states without monochrome crossing give a basis of Lee homology. -/
noncomputable def survivorEquiv : (D.SurvivingState → ℚ) ≃ₗ[ℚ] leeHomology D :=
  LinearEquiv.ofBijective (survivorClass hD hsq)
    ⟨survivorClass_injective hD hsq, survivorClass_surjective hD hsq⟩

/-- Lee homology has dimension `2` to the number of components. -/
theorem finrank_leeHomology_of_colouring {col₀ : Fin D.numCrossings × Fin 4 → Bool}
    (h₀ : D.IsAlternatingColouring col₀) :
    Module.finrank ℚ (leeHomology D) = 2 ^ D.numComponents := by
  rw [← (survivorEquiv hD hsq).finrank_eq, Module.finrank_fintype_fun_eq_card,
    UnorientedDiagram.card_survivingState h₀]

end LinkHomology

end Canon
