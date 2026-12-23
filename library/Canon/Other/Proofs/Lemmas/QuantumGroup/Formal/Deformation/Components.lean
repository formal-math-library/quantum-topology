import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Mathlib.Logic.Relation

/-!
# Spreading a rational trivialisation over components

Rescaling `ℏ` by `c` turns the relations of `U_ℏ` with scalings `d` into those with scalings `c d`.
Two families of symmetrisers differ by a constant on each component of the Dynkin diagram, and the
generators of different components commute. So a solution of the relations by series over the
classical limit over `ℚ` gives one over every `ℚ`-algebra and for every family of symmetrisers.

## Main statements

* `Canon.FormalQuantumGroup.exists_solution_of_rat`
-/

noncomputable section

open Finset

namespace Canon.FormalQuantumGroup

open PowerSeries

section Scale

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k B]

/-- A ring map in each degree followed by rescaling `ℏ` to `c ℏ`. -/
def scaleMap (c : k) (ρ : A →+* B) : PowerSeries A →+* PowerSeries B where
  toFun u := .mk fun n ↦ c ^ n • ρ (coeff n u)
  map_one' := by ext (_ | n) <;> simp [coeff_one]
  map_mul' u v := by
    ext n
    simp only [coeff_mk, coeff_mul, map_sum, map_mul, smul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, HasAntidiagonal.mem_antidiagonal.1 hp]
  map_zero' := by ext n; simp
  map_add' u v := by ext n; simp

/-- The coefficients after rescaling. -/
@[simp] theorem coeff_scaleMap (c : k) (ρ : A →+* B) (u : PowerSeries A) (n : ℕ) :
    coeff n (scaleMap c ρ u) = c ^ n • ρ (coeff n u) := by simp [scaleMap]

/-- Rescaling fixes constant series up to the map. -/
theorem scaleMap_C (c : k) (ρ : A →+* B) (x : A) :
    scaleMap c ρ (PowerSeries.C x) = PowerSeries.C (ρ x) := by
  ext (_ | n) <;> simp [coeff_C]

variable [Algebra ℚ k] [Algebra ℚ A] {c : k} {ρ : A →+* B}
  (hρ : ∀ r : ℚ, ρ (algebraMap ℚ A r) = algebraMap k B (algebraMap ℚ k r))

include hρ in
/-- Rescaling a rational scalar series rescales the scalars. -/
theorem scaleMap_scalarSeries (s : PowerSeries ℚ) :
    scaleMap c ρ (scalarSeries s) = scalarSeries (scaleMap c (algebraMap ℚ k) s) := by
  ext n
  simp [scalarSeries, hρ, Algebra.smul_def]

variable {I : Type*} {d₀ : I → ℚˣ} {d : I → kˣ} {i : I}
  (hd : (d i : k) = c * algebraMap ℚ k (d₀ i))

include hd in
omit [Ring A] [Algebra ℚ A] in
/-- The halved scalings correspond. -/
theorem half_eq_mul : half d i = c * algebraMap ℚ k (half d₀ i) := by
  simp only [half, Algebra.algebraMap_self, RingHom.id_apply, map_mul, hd]
  ring

include hd in
omit [Ring A] [Algebra ℚ A] in
/-- Rescaling takes `q_i` to `q_i`. -/
theorem scaleMap_q :
    Units.map (scaleMap c (algebraMap ℚ k) : PowerSeries ℚ →* PowerSeries k) (q d₀ i) = q d i := by
  ext n
  simp [q, QuantumGroup.formalExp, coeff_rescale, coeff_exp, half_eq_mul hd, mul_pow]
  ring

include hd in
omit [Ring A] [Algebra ℚ A] in
/-- Rescaling takes `q_i - q_i⁻¹` to the same series. -/
theorem scaleMap_qDiff : scaleMap c (algebraMap ℚ k) (qDiff d₀ i) = qDiff d i := by
  rw [qDiff, qDiff, map_sub, ← scaleMap_q hd]
  rfl

include hρ hd in
/-- Rescaling takes `K_i` to `K_i`. -/
theorem scaleMap_kSeries (h : A) :
    scaleMap c ρ (kSeries (k := ℚ) d₀ i h) = kSeries d i (ρ h) := by
  have hs : ∀ (r : ℚ) (x : A), ρ (r • x) = algebraMap ℚ k r • ρ x := fun r x ↦ by
    rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def]
  ext n
  simp only [kSeries, expSeries, coeff_scaleMap, coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hs, map_pow, hs, half_eq_mul hd, smul_pow, smul_pow, smul_smul, smul_smul, smul_smul,
    mul_pow]
  congr 1
  ring

include hρ hd in
/-- Rescaling takes `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` to the same series. -/
theorem scaleMap_kRatio (h : A) :
    scaleMap c ρ (kRatio (k := ℚ) d₀ i h) = kRatio d i (ρ h) := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio, ← map_neg ρ, ← scaleMap_kSeries hρ hd, ← scaleMap_kSeries hρ hd, ← map_sub,
    ← qDiff_mul_kRatio, map_mul, scaleMap_scalarSeries hρ, scaleMap_qDiff hd]

include hρ hd in
/-- Rescaling takes quantum Serre elements to quantum Serre elements. -/
theorem scaleMap_serre (a : I → I → ℤ) (x : I → PowerSeries A) (j : I) :
    scaleMap c ρ (serre d₀ a x i j) = serre d a (fun l ↦ scaleMap c ρ (x l)) i j := by
  simp only [serre, map_sum, map_mul, map_pow]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [scaleMap_scalarSeries hρ, scaleMap_scalarSeries hρ, map_neg, map_one, map_qBinom]
  exact congrArg (fun u ↦ _ * scalarSeries (qBinom u _ s) * _) (scaleMap_q hd)

end Scale

variable {I : Type*} {k : Type*} [CommRing k] {a : I → I → ℤ}

/-- The index of a symbol. -/
def symbolIndex : I ⊕ I ⊕ I → I := Sum.elim id (Sum.elim id id)

/-- A continuous extension takes quantum Serre elements to quantum Serre elements. -/
theorem extend_serre [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] PowerSeries B) (d : I → kˣ) (g : I → A) (i j : I) :
    HAdic.extend φ (serre d a (fun l ↦ PowerSeries.C (g l)) i j) =
      serre d a (fun l ↦ φ (g l)) i j := by
  simp [serre, HAdic.extend_scalarSeries, HAdic.extend_apply_C]

/-- For commuting indices the quantum Serre element is the commutator. -/
theorem serre_of_eq_zero [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A] (d : I → kˣ)
    (x : I → PowerSeries A) {i j : I} (h : a i j = 0) :
    serre d a x i j = x i * x j - x j * x i := by
  simp [serre, h, sum_range_succ, sub_eq_add_neg]

section Component

variable [Algebra ℚ k] (P : I → Prop) (hP : ∀ i j, a i j ≠ 0 → (P i ↔ P j))
  (hsymm : ∀ i j, a i j = 0 → a j i = 0)

/-- The map of symbols that keeps those of a union of components and kills the others. -/
def componentGen (x : I ⊕ I ⊕ I) : Classical a k := by
  classical exact if P (symbolIndex x) then Classical.mk a k (FreeAlgebra.ι k x) else 0

include hP in
/-- The classical relations hold after killing the other components. -/
theorem exists_componentHom :
    ∃ ρ : Classical a ℚ →+* Classical a k,
      (∀ r : ℚ, ρ (algebraMap ℚ _ r) = algebraMap k _ (algebraMap ℚ k r)) ∧
      ∀ x, ρ (Classical.mk a ℚ (FreeAlgebra.ι ℚ x)) = componentGen P x := by
  classical
  let _ : Algebra ℚ (Classical a k) :=
    ((algebraMap k (Classical a k)).comp (algebraMap ℚ k)).toAlgebra' fun r x ↦
      Algebra.commutes (algebraMap ℚ k r) x
  let φ : Free I ℚ →ₐ[ℚ] Classical a k := FreeAlgebra.lift ℚ (componentGen P)
  have hH : ∀ i, φ (freeH i) = if P i then Classical.H a k i else 0 := fun i ↦
    FreeAlgebra.lift_ι_apply _ _
  have hE : ∀ i, φ (freeE i) = if P i then Classical.E a k i else 0 := fun i ↦
    FreeAlgebra.lift_ι_apply _ _
  have hF : ∀ i, φ (freeF i) = if P i then Classical.F a k i else 0 := fun i ↦
    FreeAlgebra.lift_ι_apply _ _
  have hpow : ∀ (x y : Classical a k) (n : ℕ),
      (ExpAdjoint.adjoint ℚ x ^ n) y = (ExpAdjoint.adjoint k x ^ n) y := fun x y n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', ih]
  have hz : ∀ i j, a i j ≠ 0 → (P i ↔ P j) := hP
  have hrel : ∀ ⦃x y⦄, ClassicalRel a ℚ x y → φ x = φ y := by
    intro x y h
    cases h with
    | H_H i j =>
      simp only [map_mul, hH]
      split_ifs <;> simp [Classical.H_mul_H i j]
    | H_E i j =>
      have e := Classical.ad_H_E (a := a) (k := k) i j
      simp only [ExpAdjoint.adjoint_apply, Int.cast_smul_eq_zsmul] at e
      simp only [map_mul, map_sub, hH, hE, Int.cast_smul_eq_zsmul, map_zsmul]
      by_cases hij : a i j = 0
      · simp only [hij, zero_smul] at e ⊢
        split_ifs <;> simp [e]
      · have := hz i j hij
        split_ifs <;> simp_all
    | H_F i j =>
      have e := Classical.ad_H_F (a := a) (k := k) i j
      simp only [ExpAdjoint.adjoint_apply, neg_smul, Int.cast_smul_eq_zsmul] at e
      simp only [map_mul, map_sub, map_neg, neg_smul, hH, hF, Int.cast_smul_eq_zsmul, map_zsmul]
      by_cases hij : a i j = 0
      · simp only [hij, zero_smul, neg_zero] at e ⊢
        split_ifs <;> simp [e]
      · have := hz i j hij
        split_ifs <;> simp_all
    | E_F_self i =>
      simp only [map_mul, map_sub, hH, hE, hF]
      split_ifs
      · simpa using Classical.ad_E_F_self (a := a) (k := k) i
      · simp
    | E_F_ne i j hij =>
      simp only [map_mul, hE, hF]
      have := Classical.ad_E_F_ne (a := a) (k := k) hij
      simp only [ExpAdjoint.adjoint_apply, sub_eq_zero] at this
      split_ifs <;> simp [this]
    | serre_E i j hij =>
      rw [ExpAdjoint.map_adjoint_pow, map_zero, hE, hE, hpow]
      by_cases h : a i j = 0
      · have := Classical.serre_E (k := k) (a := a) hij
        simp only [h, sub_zero, Int.toNat_one, pow_one] at this ⊢
        split_ifs <;> simp_all
      · by_cases hi : P i
        · rw [if_pos hi, if_pos ((hz i j h).1 hi)]
          exact Classical.serre_E hij
        · rw [if_neg hi, if_neg (fun hj ↦ hi ((hz i j h).2 hj)), map_zero]
    | serre_F i j hij =>
      rw [ExpAdjoint.map_adjoint_pow, map_zero, hF, hF, hpow]
      by_cases h : a i j = 0
      · have := Classical.serre_F (k := k) (a := a) hij
        simp only [h, sub_zero, Int.toNat_one, pow_one] at this ⊢
        split_ifs <;> simp_all
      · by_cases hi : P i
        · rw [if_pos hi, if_pos ((hz i j h).1 hi)]
          exact Classical.serre_F hij
        · rw [if_neg hi, if_neg (fun hj ↦ hi ((hz i j h).2 hj)), map_zero]
  refine ⟨(Classical.lift φ hrel).toRingHom, (Classical.lift φ hrel).commutes, fun x ↦ ?_⟩
  exact (Classical.lift_mk φ hrel _).trans (FreeAlgebra.lift_ι_apply _ _)

variable {P} {Q : I → Prop} (hQ : ∀ i, P i → Q i → False)

include hP hsymm hQ in
omit [Algebra ℚ k] in
/-- Generators of different components commute. -/
theorem commute_componentGen (x y : I ⊕ I ⊕ I) :
    Commute (componentGen (a := a) (k := k) P x) (componentGen Q y) := by
  classical
  unfold componentGen
  split_ifs with hx hy <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ | skip
  have hne : symbolIndex x ≠ symbolIndex y := fun e ↦ hQ _ hx (e ▸ hy)
  have ha : a (symbolIndex x) (symbolIndex y) = 0 :=
    by_contra fun h ↦ hQ _ ((hP _ _ h).1 hx) hy
  have ha' : a (symbolIndex y) (symbolIndex x) = 0 := hsymm _ _ ha
  have hHE : ∀ {i j}, a i j = 0 → Commute (Classical.H a k i) (Classical.E a k j) := fun {i j} h ↦
    sub_eq_zero.1 (by simpa [h] using Classical.ad_H_E (a := a) (k := k) i j)
  have hHF : ∀ {i j}, a i j = 0 → Commute (Classical.H a k i) (Classical.F a k j) := fun {i j} h ↦
    sub_eq_zero.1 (by simpa [h] using Classical.ad_H_F (a := a) (k := k) i j)
  have hEE : ∀ {i j}, i ≠ j → a i j = 0 → Commute (Classical.E a k i) (Classical.E a k j) :=
    fun {i j} h h' ↦ sub_eq_zero.1 (by simpa [h'] using Classical.serre_E (a := a) (k := k) h)
  have hFF : ∀ {i j}, i ≠ j → a i j = 0 → Commute (Classical.F a k i) (Classical.F a k j) :=
    fun {i j} h h' ↦ sub_eq_zero.1 (by simpa [h'] using Classical.serre_F (a := a) (k := k) h)
  have hEF : ∀ {i j}, i ≠ j → Commute (Classical.E a k i) (Classical.F a k j) :=
    fun {i j} h ↦ sub_eq_zero.1 (by simpa using Classical.ad_E_F_ne (a := a) (k := k) h)
  rcases x with i | i | i <;> rcases y with j | j | j <;>
    simp only [symbolIndex, Sum.elim_inl, Sum.elim_inr, id] at hne ha ha'
  · exact Classical.H_mul_H i j
  · exact hHE ha
  · exact hHF ha
  · exact (hHE ha').symm
  · exact hEE hne ha
  · exact hEF hne
  · exact (hHF ha').symm
  · exact (hEF hne.symm).symm
  · exact hFF hne ha

include hP hsymm hQ in
/-- The images of maps to different components commute. -/
theorem commute_componentHom {ρ σ : Classical a ℚ →+* Classical a k}
    (hρ : ∀ r : ℚ, ρ (algebraMap ℚ _ r) = algebraMap k _ (algebraMap ℚ k r))
    (hρg : ∀ x, ρ (Classical.mk a ℚ (FreeAlgebra.ι ℚ x)) = componentGen P x)
    (hσ : ∀ r : ℚ, σ (algebraMap ℚ _ r) = algebraMap k _ (algebraMap ℚ k r))
    (hσg : ∀ x, σ (Classical.mk a ℚ (FreeAlgebra.ι ℚ x)) = componentGen Q x)
    (u v : Classical a ℚ) : Commute (ρ u) (σ v) := by
  obtain ⟨u, rfl⟩ := Classical.mk_surjective a ℚ u
  obtain ⟨v, rfl⟩ := Classical.mk_surjective a ℚ v
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, hρ]; exact Algebra.commute_algebraMap_left _ _
  | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_left hy
  | add x y hx hy => rw [map_add, map_add]; exact hx.add_left hy
  | grade1 x =>
    rw [hρg]
    induction v using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, hσ]; exact Algebra.commute_algebraMap_right _ _
    | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
    | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
    | grade1 y => rw [hσg]; exact commute_componentGen hP hsymm hQ x y

end Component

/-- A solution over `ℚ` fixing the `H i` gives one over every `ℚ`-algebra, for all symmetrisers. -/
theorem exists_solution_of_rat [Algebra ℚ k] {d₀ : I → ℚˣ} {d : I → kˣ}
    (hd₀ : ∀ i j, (d₀ i : ℚ) * a i j = d₀ j * a j i)
    (hd : ∀ i j, (d i : k) * (a i j : k) = d j * (a j i : k))
    (ψ : Free I ℚ →ₐ[ℚ] PowerSeries (Classical a ℚ))
    (hψ : ∀ x, constantCoeff (ψ x) = Classical.mk a ℚ x)
    (hrel : ∀ r, Rel d₀ a r → HAdic.extend ψ r = 0)
    (hH : ∀ i, ψ (freeH i) = PowerSeries.C (Classical.H a ℚ i)) :
    ∃ ψ' : Free I k →ₐ[k] PowerSeries (Classical a k),
      (∀ x, constantCoeff (ψ' x) = Classical.mk a k x) ∧
      (∀ r, Rel d a r → HAdic.extend ψ' r = 0) ∧
      ∀ i, ψ' (freeH i) = PowerSeries.C (Classical.H a k i) := by
  classical
  have hsymm : ∀ i j, a i j = 0 → a j i = 0 := fun i j h ↦ by
    have := hd₀ i j
    rw [h, Int.cast_zero, mul_zero] at this
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (d₀ j).ne_zero)
  let comp : I → I → Prop := Relation.EqvGen fun i j ↦ a i j ≠ 0
  have hP : ∀ l i j, a i j ≠ 0 → (comp l i ↔ comp l j) := fun l i j h ↦
    ⟨fun e ↦ .trans _ _ _ e (.rel _ _ h), fun e ↦ .trans _ _ _ e (.symm _ _ (.rel _ _ h))⟩
  choose ρ hρ hρg using fun l ↦ exists_componentHom (k := k) (comp l) (hP l)
  let c : I → k := fun i ↦ (d i : k) * algebraMap ℚ k ↑(d₀ i)⁻¹
  have hc : ∀ i, (d i : k) = c i * algebraMap ℚ k (d₀ i) := fun i ↦ by
    simp only [c, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  have hcomp : ∀ {i j}, comp i j → c i = c j := fun {i j} h ↦ by
    induction h with
    | refl => rfl
    | symm _ _ _ e => exact e.symm
    | trans _ _ _ _ _ e e' => exact e.trans e'
    | rel i j hij =>
      have e0 : algebraMap ℚ k (d₀ i) * (a i j : k) = algebraMap ℚ k (d₀ j) * (a j i : k) := by
        rw [← map_intCast (algebraMap ℚ k) (a i j), ← map_intCast (algebraMap ℚ k) (a j i),
          ← map_mul, ← map_mul, hd₀]
      have hu : IsUnit ((a i j : k) * algebraMap ℚ k (d₀ i)) := by
        rw [← map_intCast (algebraMap ℚ k) (a i j), ← map_mul]
        exact (isUnit_iff_ne_zero.2 (mul_ne_zero (Int.cast_ne_zero.2 hij) (d₀ i).ne_zero)).map _
      refine hu.mul_left_injective ?_
      change c i * _ = c j * _
      linear_combination (hd i j) - (a i j : k) * (hc i) - (c j) * e0 + (a j i : k) * (hc j)
  have hsame : ∀ {i j}, comp i j → ρ i = ρ j := fun {i j} h ↦ by
    refine RingHom.ext fun u ↦ ?_
    obtain ⟨u, rfl⟩ := Classical.mk_surjective a ℚ u
    induction u using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, hρ, hρ]
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
    | grade1 x =>
      rw [hρg, hρg]
      refine if_congr ⟨fun e ↦ .trans _ _ _ (.symm _ _ h) e, fun e ↦ .trans _ _ _ h e⟩ rfl rfl
  let Φ : I → PowerSeries (Classical a ℚ) →+* PowerSeries (Classical a k) := fun i ↦
    scaleMap (c i) (ρ i)
  have hΦ : ∀ {i j}, comp i j → Φ i = Φ j := fun h ↦ by simp only [Φ, hcomp h, hsame h]
  have hcommute : ∀ {i j}, ¬ comp i j → ∀ u v, Commute (Φ i u) (Φ j v) := fun {i j} h u v ↦ by
    have hc := commute_componentHom (hP i) hsymm
      (fun l hi hj ↦ h (.trans _ _ _ hi (.symm _ _ hj))) (hρ i) (hρg i) (hρ j) (hρg j)
    ext n
    simp only [coeff_mul, Φ, coeff_scaleMap]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact sum_congr rfl fun p _ ↦ ((hc _ _).smul_left _).smul_right _
  have hgen : ∀ x, ρ (symbolIndex x) (Classical.mk a ℚ (FreeAlgebra.ι ℚ x)) =
      Classical.mk a k (FreeAlgebra.ι k x) := fun x ↦ by
    rw [hρg]; exact if_pos (Relation.EqvGen.refl _)
  let ψ' : Free I k →ₐ[k] PowerSeries (Classical a k) :=
    FreeAlgebra.lift k fun x ↦ Φ (symbolIndex x) (ψ (FreeAlgebra.ι ℚ x))
  have hH' : ∀ i, ψ' (freeH i) = Φ i (ψ (freeH i)) := fun i ↦ FreeAlgebra.lift_ι_apply _ _
  have hE' : ∀ i, ψ' (freeE i) = Φ i (ψ (freeE i)) := fun i ↦ FreeAlgebra.lift_ι_apply _ _
  have hF' : ∀ i, ψ' (freeF i) = Φ i (ψ (freeF i)) := fun i ↦ FreeAlgebra.lift_ι_apply _ _
  have hconst : ∀ i, Φ i (PowerSeries.C (Classical.H a ℚ i)) =
      PowerSeries.C (Classical.H a k i) := fun i ↦ by
    simp only [Φ, scaleMap_C]
    exact congrArg _ (hgen (Sum.inl i))
  refine ⟨ψ', fun x ↦ ?_, fun r hr ↦ ?_, fun i ↦ by rw [hH', hH, hconst]⟩
  · induction x using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; simp [PowerSeries.algebraMap_apply]
    | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | grade1 x =>
      rw [← hgen, ← hψ, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
      simp only [ψ', FreeAlgebra.lift_ι_apply, Φ, coeff_scaleMap, pow_zero, one_smul]
  · cases hr with
    | H_H i j =>
      simp only [HAdic.extend_apply_C, map_sub, map_mul, hH', hH, hconst]
      rw [← map_mul, ← map_mul, ← map_sub, Classical.H_mul_H, sub_self, map_zero]
    | H_E i j =>
      have e := hrel _ (Rel.H_E (d := d₀) (a := a) i j)
      simp only [HAdic.extend_apply_C, map_sub, map_mul, Int.cast_smul_eq_zsmul, map_zsmul] at e
      simp only [HAdic.extend_apply_C, map_sub, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, hH',
        hE']
      by_cases h : comp i j
      · rw [← hΦ h, ← map_zsmul (Φ i), ← map_mul (Φ i), ← map_mul (Φ i), ← map_sub, ← map_sub, e,
          map_zero]
      · rw [(hcommute h _ _).eq, sub_self, by_contra fun hij ↦ h (.rel _ _ hij), zero_smul,
          sub_zero]
    | H_F i j =>
      have e := hrel _ (Rel.H_F (d := d₀) (a := a) i j)
      simp only [HAdic.extend_apply_C, map_add, map_sub, map_mul, Int.cast_smul_eq_zsmul,
        map_zsmul] at e
      simp only [HAdic.extend_apply_C, map_add, map_sub, map_mul, Int.cast_smul_eq_zsmul,
        map_zsmul, hH', hF']
      by_cases h : comp i j
      · rw [← hΦ h, ← map_zsmul (Φ i), ← map_mul (Φ i), ← map_mul (Φ i), ← map_sub, ← map_add, e,
          map_zero]
      · rw [(hcommute h _ _).eq, sub_self, by_contra fun hij ↦ h (.rel _ _ hij), zero_smul,
          add_zero]
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        have e := hrel _ (Rel.E_F (d := d₀) (a := a) i i)
        simp only [if_pos, map_sub, HAdic.extend_apply_C, map_mul,
          extend_kRatio d₀ ψ i (hH i)] at e
        simp only [if_pos, map_sub, HAdic.extend_apply_C, map_mul, hE', hF',
          extend_kRatio d ψ' i (show ψ' (freeH i) = PowerSeries.C (Classical.H a k i) by
            rw [hH', hH, hconst])]
        rw [← show ρ i (Classical.H a ℚ i) = Classical.H a k i from hgen (Sum.inl i),
          ← scaleMap_kRatio (hρ i) (hc i), ← map_mul (Φ i), ← map_mul (Φ i), ← map_sub]
        change Φ i _ - Φ i _ = 0
        rw [← map_sub, e, map_zero]
      · have e := hrel _ (Rel.E_F (d := d₀) (a := a) i j)
        simp only [if_neg hij, sub_zero, map_sub, HAdic.extend_apply_C, map_mul] at e
        simp only [if_neg hij, sub_zero, map_sub, HAdic.extend_apply_C, map_mul, hE', hF']
        by_cases h : comp i j
        · rw [← hΦ h, ← map_mul (Φ i), ← map_mul (Φ i), ← map_sub, e, map_zero]
        · rw [(hcommute h _ _).eq, sub_self]
    | serre_E i j hij =>
      have e := hrel _ (Rel.serre_E (d := d₀) (a := a) i j hij)
      rw [extend_serre] at e ⊢
      by_cases h : comp i j
      · have e' := congrArg (Φ i) e
        rw [map_zero, scaleMap_serre (hρ i) (hc i)] at e'
        simp only [serre, hE', ← hΦ h]
        exact e'
      · rw [serre_of_eq_zero _ _ (by_contra fun hij ↦ h (.rel _ _ hij)), hE', hE',
          (hcommute h _ _).eq, sub_self]
    | serre_F i j hij =>
      have e := hrel _ (Rel.serre_F (d := d₀) (a := a) i j hij)
      rw [extend_serre] at e ⊢
      by_cases h : comp i j
      · have e' := congrArg (Φ i) e
        rw [map_zero, scaleMap_serre (hρ i) (hc i)] at e'
        simp only [serre, hF', ← hΦ h]
        exact e'
      · rw [serre_of_eq_zero _ _ (by_contra fun hij ↦ h (.rel _ _ hij)), hF', hF',
          (hcommute h _ _).eq, sub_self]

end Canon.FormalQuantumGroup

end
