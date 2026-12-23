/-
The lifts of products of two reflections compose like products of vectors in a Clifford algebra.
-/
import Canon.Lemmas.SymmetryType.SpinCover.TurnSystem

/-!
# Composition of lifted products of reflections

For a `TurnSystem` in dimension `n ≥ 3` and unit vectors `a`, `b`, `c` the lifts satisfy
`pairLift a b * pairLift b c = pairLift a c`.  In the three-space of the vectors every unit vector
has a lift of the half turn about it, and the lift of a product of two reflections is, up to the
full turn, the product of two of these.
-/

noncomputable section

open Matrix

namespace TurnSystem

variable {n : ℕ} {G : Type*} [Group G] (S : TurnSystem n G)

/-- The linear map of an orthonormal frame of three vectors. -/
def frameMap (f : Fin 3 → Fin n → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin n → ℝ := Fintype.linearCombination ℝ f

theorem frameMap_dotProduct {f : Fin 3 → Fin n → ℝ}
    (hf : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0) (p q : Fin 3 → ℝ) :
    frameMap f p ⬝ᵥ frameMap f q = p ⬝ᵥ q := by
  simp [frameMap, Fintype.linearCombination_apply, Fin.sum_univ_three, hf, dotProduct_comm]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- A frame carries orthonormal pairs to orthonormal pairs. -/
theorem isOrthoPair_frameMap {f : Fin 3 → Fin n → ℝ}
    (hf : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0) {p q : Fin 3 → ℝ} (h : IsOrthoPair p q) :
    IsOrthoPair (frameMap f p) (frameMap f q) := by
  constructor <;> rw [frameMap_dotProduct hf]
  exacts [h.left, h.right, h.inner]

/-- The cross product of an orthonormal pair completes it to an orthonormal frame. -/
theorem isOrthoPair_cross {p q : Fin 3 → ℝ} (h : IsOrthoPair p q) :
    IsOrthoPair q (p ⨯₃ q) ∧ IsOrthoPair p (p ⨯₃ q) :=
  have hz : (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) = 1 := by simp [cross_dot_cross, h.left, h.right, h.inner,
    h.inner']
  ⟨⟨h.right, hz, dot_cross_self p q⟩, ⟨h.left, hz, dot_self_cross p q⟩⟩

/-- Half turns of pairs of a three-space with one cross product are one element. -/
theorem halfTurn_eq {f : Fin 3 → Fin n → ℝ} (hf : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0)
    {p q p' q' : Fin 3 → ℝ} (h : IsOrthoPair p q) (h' : IsOrthoPair p' q')
    (e : p ⨯₃ q = p' ⨯₃ q') :
    S.turn (frameMap f p) (frameMap f q) Real.pi =
        S.turn (frameMap f p') (frameMap f q') Real.pi := by
  obtain ⟨hqz, hpz⟩ := isOrthoPair_cross h
  have hp'z : (p ⨯₃ q) ⬝ᵥ p' = 0 := by rw [e, dotProduct_comm, dot_self_cross]
  -- `p'` lies in the plane of `p` and `q`
  have hpq : p' = (p ⬝ᵥ p') • p + (q ⬝ᵥ p') • q := by
    have hz := (isOrthoPair_cross hpz).1
    have h1 : (p ⨯₃ q) ⨯₃ p' ⨯₃ (p ⨯₃ q) = p' := by
      rw [cross_cross_eq_smul_sub_smul, hpz.right, dotProduct_comm p', hp'z]; simp
    conv_lhs => rw [← h1, cross_cross_eq_smul_sub_smul p q p']
    rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, cross_cross_eq_smul_sub_smul' q, cross_cross_eq_smul_sub_smul' p,
      h.right, h.left, h.inner]
    module
  have hq' : q' = (p ⨯₃ q) ⨯₃ p' := by
    rw [e, cross_cross_eq_smul_sub_smul, h'.left, h'.inner']; simp
  have hc : (p ⬝ᵥ p') ^ 2 + (q ⬝ᵥ p') ^ 2 = 1 := by
    have := h'.left
    nth_rewrite 1 [hpq] at this
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  obtain ⟨φ, hφc, hφs⟩ : ∃ φ, Real.cos φ = p ⬝ᵥ p' ∧ Real.sin φ = q ⬝ᵥ p' := by
    let z : ℂ := ⟨p ⬝ᵥ p', q ⬝ᵥ p'⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linear_combination hc
    refine ⟨Complex.arg z, ?_, ?_⟩
    · rw [Complex.cos_arg (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), hz, div_one]
    · rw [Complex.sin_arg, hz, div_one]
  have hq'' : q' = -(q ⬝ᵥ p') • p + (p ⬝ᵥ p') • q := by
    rw [hq', cross_cross_eq_smul_sub_smul]; module
  rw [← S.turn_turned (isOrthoPair_frameMap hf h) φ, hφc, hφs, ← map_smul, ← map_smul, ← map_add,
    ← map_smul, ← map_smul, ← map_add, ← hpq, ← hq'']

/-- The lift of the half turn about a unit vector of a three-space. -/
def halfTurn (f : Fin 3 → Fin n → ℝ) (c : Fin 3 → ℝ) : G :=
  open Classical in
  if h : ∃ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), IsOrthoPair p.1 p.2 ∧ p.1 ⨯₃ p.2 = c then
    S.turn (frameMap f h.choose.1) (frameMap f h.choose.2) Real.pi
  else 1

theorem halfTurn_cross {f : Fin 3 → Fin n → ℝ}
    (hf : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0) {p q : Fin 3 → ℝ} (h : IsOrthoPair p q) :
    S.halfTurn f (p ⨯₃ q) = S.turn (frameMap f p) (frameMap f q) Real.pi := by
  have hex : ∃ r : (Fin 3 → ℝ) × (Fin 3 → ℝ), IsOrthoPair r.1 r.2 ∧ r.1 ⨯₃ r.2 = p ⨯₃ q :=
    ⟨(p, q), h, rfl⟩
  rw [halfTurn, dif_pos hex]
  exact S.halfTurn_eq hf hex.choose_spec.1 h hex.choose_spec.2

variable (hn : 3 ≤ n) {f : Fin 3 → Fin n → ℝ} (hf : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0)
include hn hf

/-- The product of two half turns is, up to the full turn, the lift of two reflections. -/
theorem halfTurn_mul_halfTurn {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    S.halfTurn f a * S.halfTurn f b =
      S.fullTurn (by omega) * S.pairLift (frameMap f a) (frameMap f b) := by
  obtain ⟨x, hx, hx'⟩ := exists_unit_orthogonal (n := 3) (ι := Unit) (by simp) fun _ => a
  obtain ⟨w, -, α, haw, e⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top ha hb
    ⟨x, Submodule.mem_top, ha, hx, hx' ()⟩
  obtain ⟨hwz, haz⟩ := isOrthoPair_cross haw
  set z := a ⨯₃ w with hz
  have e1 : w ⨯₃ z = a := by
    rw [hz, cross_cross_eq_smul_sub_smul', haw.right, haw.inner]; simp
  have e2 : z ⨯₃ a = w := by
    rw [hz, cross_cross_eq_smul_sub_smul, haw.left, haw.inner']; simp
  set A := frameMap f a
  set W := frameMap f w
  set Z := frameMap f z
  have hAW : IsOrthoPair A W := isOrthoPair_frameMap hf haw
  have hWZ : IsOrthoPair W Z := isOrthoPair_frameMap hf hwz
  have hAZ : IsOrthoPair A Z := isOrthoPair_frameMap hf haz
  set P := S.turn W Z Real.pi with hP
  set R := S.turn A W α with hR
  have hw' : IsOrthoPair (-Real.sin α • a + Real.cos α • w) z := by
    refine ⟨(haw.turn α).right, hwz.right, ?_⟩
    simp [add_dotProduct, haz.inner, hwz.inner]
  have hPa : S.halfTurn f a = P := by rw [← e1]; exact S.halfTurn_cross hf hwz
  have hPb : S.halfTurn f b = R * P * R⁻¹ := by
    have : (-Real.sin α • a + Real.cos α • w) ⨯₃ z = b := by
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, ← cross_anticomm z a, e2, e1, e]
      module
    rw [← this, S.halfTurn_cross hf hw', map_add, map_smul, map_smul, hP, S.conj_turn R hWZ]
    congr 1
    · rw [hR, S.coe_π_turn hAW, rotationIn_mulVec_right hAW]
    · rw [hR, S.coe_π_turn hAW, rotationIn_mulVec_of_orthogonal hAZ.inner hWZ.inner]
  have hflip : P * R * P⁻¹ = R⁻¹ := by
    have hm : S.mat P *ᵥ A = A ∧ S.mat P *ᵥ W = -W := by
      rw [mat, hP, S.coe_π_turn hWZ, rotationIn_mulVec_left hWZ,
        rotationIn_mulVec_of_orthogonal hAW.inner' hAZ.inner', Real.cos_pi, Real.sin_pi]
      simp
    rw [hR, S.conj_turn P hAW, show (S.π P : Matrix _ _ ℝ) *ᵥ A = A from hm.1,
      show (S.π P : Matrix _ _ ℝ) *ᵥ W = -W from hm.2, S.turn_neg_right hAW, S.turn_inv hAW]
  have hPP : P * P = S.fullTurn (by omega) := by
    rw [hP, ← S.turn_add hWZ, ← two_mul, S.turn_two_pi hn hWZ]
  have hPR : P * R = R⁻¹ * P := mul_inv_eq_iff_eq_mul.1 hflip
  rw [hPa, hPb, S.pairLift_eq hn hAW (b := frameMap f b) (α := α) (by rw [e, map_add, map_smul,
    map_smul])]
  calc P * (R * P * R⁻¹) = P * R * P * R⁻¹ := by group
    _ = R⁻¹ * (P * P) * R⁻¹ := by rw [hPR]; group
    _ = S.fullTurn (by omega) * (R⁻¹ * R⁻¹) := by
        rw [hPP, (S.commute_fullTurn hn R⁻¹).eq, mul_assoc]
    _ = _ := by rw [hR, S.turn_inv hAW, ← S.turn_add hAW]; ring_nf

omit f hf in
/-- The lifts of products of two reflections compose. -/
theorem pairLift_mul_pairLift {a b c : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hc : c ⬝ᵥ c = 1) : S.pairLift a b * S.pairLift b c = S.pairLift a c := by
  obtain ⟨f₁', hf₁'⟩ := exists_orthoPair hn ha
  obtain ⟨f₁, -, α, h₁, eb⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top ha hb
    ⟨f₁', Submodule.mem_top, hf₁'⟩
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | a ⬝ᵥ x = 0}
      add_mem' := fun {x y} (hx : a ⬝ᵥ x = 0) (hy : a ⬝ᵥ y = 0) =>
        show a ⬝ᵥ (x + y) = 0 by simp [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun c x (hx : a ⬝ᵥ x = 0) => show a ⬝ᵥ (c • x) = 0 by simp [hx] }
  obtain ⟨w, -, β, h₂, ec⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top ha hc
    ⟨f₁, Submodule.mem_top, h₁⟩
  obtain ⟨z, hz, hz'⟩ := exists_unit_orthogonal (n := n) (ι := Fin 2) (by simp; omega) ![a, f₁]
  obtain ⟨f₂, hf₂, γ, h₁₂, ew⟩ := exists_turn_eq V (a := f₁) (b := w) h₁.inner h₂.inner h₁.right
    h₂.right ⟨z, hz' 0, h₁.right, hz, hz' 1⟩
  have hf : ∀ i j, ![a, f₁, f₂] i ⬝ᵥ ![a, f₁, f₂] j = if i = j then 1 else 0 := by
    have h02 : a ⬝ᵥ f₂ = 0 := hf₂
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, h₁.right, h₁₂.right, h₁.inner, h₁.inner', h₁₂.inner, h₁₂.inner', h02,
        dotProduct_comm f₂ a]
  set F := frameMap ![a, f₁, f₂]
  have eA : F ![1, 0, 0] = a := by
    simp [F, frameMap, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have eB : F ![Real.cos α, Real.sin α, 0] = b := by
    simp [F, frameMap, Fintype.linearCombination_apply, Fin.sum_univ_three, eb]
  have eC : F ![Real.cos β, Real.sin β * Real.cos γ, Real.sin β * Real.sin γ] = c := by
    simp [F, frameMap, Fintype.linearCombination_apply, Fin.sum_univ_three, ec, ew]
    module
  have unit : ∀ p : Fin 3 → ℝ, F p ⬝ᵥ F p = 1 → p ⬝ᵥ p = 1 := fun p hp => by
    rwa [frameMap_dotProduct hf] at hp
  have hA := unit _ (eA.symm ▸ ha)
  have hB := unit _ (eB.symm ▸ hb)
  have hC := unit _ (eC.symm ▸ hc)
  have hab := S.halfTurn_mul_halfTurn hn hf hA hB
  have hbc := S.halfTurn_mul_halfTurn hn hf hB hC
  have hac := S.halfTurn_mul_halfTurn hn hf hA hC
  have hbb := S.halfTurn_mul_halfTurn hn hf hB hB
  rw [S.pairLift_self hn (by rw [frameMap_dotProduct hf]; exact hB), mul_one] at hbb
  rw [eA, eB] at hab
  rw [eB, eC] at hbc
  rw [eA, eC] at hac
  set k := S.fullTurn (by omega : 2 ≤ n)
  set PA := S.halfTurn ![a, f₁, f₂] ![1, 0, 0]
  set PB := S.halfTurn ![a, f₁, f₂] ![Real.cos α, Real.sin α, 0]
  set PC := S.halfTurn ![a, f₁, f₂] ![Real.cos β, Real.sin β * Real.cos γ, Real.sin β * Real.sin γ]
  have h3 : k * (k * (S.pairLift a b * S.pairLift b c)) = k * (k * S.pairLift a c) :=
    calc k * (k * (S.pairLift a b * S.pairLift b c))
        = k * S.pairLift a b * (k * S.pairLift b c) := by
          rw [mul_assoc k (S.pairLift a b) (k * _), ← mul_assoc (S.pairLift a b),
            (S.commute_fullTurn hn (S.pairLift a b)).eq, mul_assoc k (S.pairLift a b)]
      _ = PA * PB * (PB * PC) := by rw [hab, hbc]
      _ = PA * (k * PC) := by rw [← hbb]; group
      _ = k * (PA * PC) := by
          rw [← mul_assoc, (S.commute_fullTurn hn PA).eq, mul_assoc]
      _ = _ := by rw [hac]
  exact mul_left_cancel (mul_left_cancel h3)

omit f hf in
/-- Interchanging the vectors inverts the lift. -/
theorem pairLift_inv {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    (S.pairLift a b)⁻¹ = S.pairLift b a :=
  inv_eq_of_mul_eq_one_right
    (by rw [S.pairLift_mul_pairLift hn ha hb ha, S.pairLift_self hn ha])

end TurnSystem

end
