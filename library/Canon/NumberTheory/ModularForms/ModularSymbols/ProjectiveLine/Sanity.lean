import Canon.NumberTheory.ModularForms.ModularSymbols.ProjectiveLine
import Mathlib.RepresentationTheory.Maschke

open Matrix OnePoint Complex
open scoped MatrixGroups

noncomputable section

namespace ModularSymbols.ProjectiveLineSanity

open ZMod Matrix.GeneralLinearGroup

/-- `Mat₂(ℤ)_n`, the integer matrices of determinant `n`. -/
abbrev MatDet (n : ℕ+) : Type := {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = n}

/-- `M ∈ Mat₂(ℤ)_n` as an element of `GL(2, ℚ)`. -/
def glOf {n : ℕ+} (M : MatDet n) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℚ).mapMatrix M.1)
    (by rw [← RingHom.map_det, M.2, eq_intCast]; exact_mod_cast n.ne_zero)

/-- `(2 0; 0 1)`. -/
def A2 : MatDet 2 := ⟨!![2, 0; 0, 1], by rw [det_fin_two_of]; rfl⟩
/-- `(1 0; 0 2)`. -/
def B2 : MatDet 2 := ⟨!![1, 0; 0, 2], by rw [det_fin_two_of]; rfl⟩
/-- `(2 1; 0 1)`. -/
def C2 : MatDet 2 := ⟨!![2, 1; 0, 1], by rw [det_fin_two_of]; rfl⟩
/-- `(1 0; 1 2)`. -/
def D2 : MatDet 2 := ⟨!![1, 0; 1, 2], by rw [det_fin_two_of]; rfl⟩
/-- Merel's `h₂ = [(2 0; 0 1)] + [(1 0; 0 2)] + [(2 1; 0 1)] + [(1 0; 1 2)]`. -/
def h2 : MatDet 2 →₀ ℂ :=
  Finsupp.single A2 1 + Finsupp.single B2 1 + Finsupp.single C2 1 + Finsupp.single D2 1
/-- The identity in `Mat₂(ℤ)_1`. -/
def oneDet1 : MatDet 1 := ⟨1, by simp⟩

/-- `diag(a, b) ∈ GL(2, ℂ)`. -/
def diagGL (a b : ℂ) (h : a * b ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, b] (by simpa [det_fin_two_of] using h)
/-- The translation `(1 1; 0 1) ∈ GL(2, ℂ)`. -/
def transGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two_of])
/-- `(1 2; 3 4) ∈ GL(2, ℂ)`. -/
def g1234 : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 2; 3, 4] (by rw [det_fin_two_of]; norm_num)
/-- The scalar `(2 0; 0 2) ∈ GL(2, ℂ)`. -/
def scalar2 : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2] (by rw [det_fin_two_of]; norm_num)
/-- The unipotent `u = (1 1; 0 1) ∈ GL(2, 𝔽₂)`. -/
def u2 : GL (Fin 2) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by rw [det_fin_two_of]; decide)

/-- A conjugate of `diag(a, b)` that is diagonal is `diag(a, b)` or `diag(b, a)`. -/
theorem conj_diag_eigen {a b l m : ℂ} (α P : GL (Fin 2) ℂ)
    (hα : (α : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, b])
    (h : ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![l, 0; 0, m]) :
    (l = a ∧ m = b) ∨ (l = b ∧ m = a) := by
  have ht : trace ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      trace (α : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Units.val_mul, Units.val_mul, trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  have hd : det ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      det (α : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Units.val_mul, Units.val_mul, coe_units_inv, det_conj P.isUnit]
  rw [h, hα, trace_fin_two_of, trace_fin_two_of] at ht
  rw [h, hα, det_fin_two_of, det_fin_two_of] at hd
  have hp : (l - a) * (l - b) = 0 := by linear_combination l * ht - hd
  rcases mul_eq_zero.1 hp with h1 | h1
  · exact Or.inl ⟨by linear_combination h1, by linear_combination ht - h1⟩
  · exact Or.inr ⟨by linear_combination h1, by linear_combination ht - h1⟩

/-- Summing an `if p a then u • v a else 0` family over `f + g`. -/
theorem sum_add_ite_smul {α X : Type*} [AddCommGroup X] [Module ℂ X] (p : α → Prop)
    [DecidablePred p] (v : α → X) (f g : α →₀ ℂ) :
    (f + g).sum (fun a u => if p a then u • v a else 0) =
      f.sum (fun a u => if p a then u • v a else 0) +
        g.sum (fun a u => if p a then u • v a else 0) :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp [add_smul])

/-- Summing an `if p a then u • v a else 0` family over a single. -/
theorem sum_single_ite_smul {α X : Type*} [AddCommGroup X] [Module ℂ X] (p : α → Prop)
    [DecidablePred p] (v : α → X) (a : α) (c : ℂ) :
    (Finsupp.single a c).sum (fun a u => if p a then u • v a else 0) =
      if p a then c • v a else 0 :=
  Finsupp.sum_single_index (by simp)

/-- `(2 1; 0 1) ∈ (2 1; 0 1) SL(2, ℤ)`. -/
theorem C2_mem : ∃ γ : SL(2, ℤ), C2.1 = C2.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := ⟨1, by simp⟩

/-- `(1 0; 1 2) = (2 1; 0 1) (0 -1; 1 2) ∈ (2 1; 0 1) SL(2, ℤ)`. -/
theorem D2_mem : ∃ γ : SL(2, ℤ), D2.1 = C2.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨⟨!![0, -1; 1, 2], by rw [det_fin_two_of]; norm_num⟩, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C2, D2, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `(2 0; 0 1) ∉ (2 1; 0 1) SL(2, ℤ)` (though it lies in `SL(2, ℤ) (2 1; 0 1)`). -/
theorem A2_not_mem : ¬ ∃ γ : SL(2, ℤ), A2.1 = C2.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨γ, hγ⟩
  have h01 := congrFun (congrFun hγ 0) 1
  have h11 := congrFun (congrFun hγ 1) 1
  simp [A2, C2, Matrix.mul_apply, Fin.sum_univ_two] at h01 h11
  omega

/-- `(1 0; 0 2) ∉ (2 1; 0 1) SL(2, ℤ)`. -/
theorem B2_not_mem : ¬ ∃ γ : SL(2, ℤ), B2.1 = C2.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨γ, hγ⟩
  have h00 := congrFun (congrFun hγ 0) 0
  have h10 := congrFun (congrFun hγ 1) 0
  simp [B2, C2, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  omega

/-- `(2 0; 0 1) ∉ (1 0; 0 2) SL(2, ℤ)`. -/
theorem A2_not_mem_B2 : ¬ ∃ γ : SL(2, ℤ), A2.1 = B2.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨γ, hγ⟩
  have h11 := congrFun (congrFun hγ 1) 1
  simp [A2, B2, Matrix.mul_apply, Fin.sum_univ_two] at h11
  omega

/-- The identity lies in every `K SL(2, ℤ)`, `K ∈ SL(2, ℤ)`: take `γ = adj K`. -/
theorem one_mem_coset (K : MatDet 1) :
    ∃ γ : SL(2, ℤ), oneDet1.1 = K.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨⟨adjugate K.1, by rw [det_adjugate, K.2]; simp⟩, by
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) = K.1 * adjugate K.1
    rw [mul_adjugate, K.2]; simp⟩

/-- `gcd(2, 4, 5) = 1` but `gcd(2, 2, 4) = 2`, and `(0, 0)` is a pair for `N = 1`. -/
theorem isP1Pair_test :
    ZMod.IsP1Pair 5 (2, 4) ∧ ¬ ZMod.IsP1Pair 4 (2, 2) ∧ ZMod.IsP1Pair 1 (0, 0) := by decide

/-- On `(2, 4)` mod `5`, `IsP1Pair` is the `gcd(a, b, N) = 1` of Mathlib's `Nat.gcd`. -/
theorem isP1Pair_iff_gcd : ZMod.IsP1Pair 5 (2, 4) ↔ Nat.gcd (Nat.gcd 2 4) 5 = 1 := by decide

/-- In `ℙ¹(ℤ/4ℤ)`, `(1 : 0) = (3 : 0)` (scale by the unit `3`) but `(1 : 0) ≠ (1 : 2)`. -/
theorem p1Setoid_four :
    (ZMod.p1Setoid 4).r ⟨(1, 0), by decide⟩ ⟨(3, 0), by decide⟩ ∧
      ¬ (ZMod.p1Setoid 4).r ⟨(1, 0), by decide⟩ ⟨(1, 2), by decide⟩ := by decide +kernel

/-- `|ℙ¹(ℤ/4ℤ)| = 4 (1 + 1/2) = 6`. -/
theorem card_projectiveLine_four : Fintype.card (ZMod.ProjectiveLine 4) = 6 := by decide +kernel

/-- `ℙ¹(ℤ/1ℤ)` is a single point. -/
theorem card_projectiveLine_one : Fintype.card (ZMod.ProjectiveLine 1) = 1 := by decide +kernel

/-- `|ℙ¹(ℤ/6ℤ)| = 12`, the length of Stein's list (Algorithm 8.32) of its points. -/
theorem card_projectiveLine_six :
    Fintype.card (ZMod.ProjectiveLine 6) = 12 ∧ (ZMod.p1List 6).length = 12 := by decide +kernel

/-- Mathlib's `OnePoint.instGLAction`: `(1 2; 3 4) · 1 = 3/7`, `(1 2; 3 4) · ∞ = 1/3`, and the
scalar `2` acts trivially. -/
theorem linearFractional_agreement :
    SMul.smul (self := (OnePoint.instGLAction : MulAction (GL (Fin 2) ℂ) (OnePoint ℂ)).toSMul)
        g1234 ((1 : ℂ) : OnePoint ℂ) = ((3 / 7 : ℂ) : OnePoint ℂ) ∧
      g1234 • (∞ : OnePoint ℂ) = ((1 / 3 : ℂ) : OnePoint ℂ) ∧
      scalar2 • ((5 : ℂ) : OnePoint ℂ) = ((5 : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · change g1234 • ((1 : ℂ) : OnePoint ℂ) = _
    rw [smul_some_eq_ite]; norm_num [g1234]
  · rw [smul_infty_eq_ite]; norm_num [g1234]
  · rw [smul_some_eq_ite]; norm_num [scalar2]

/-- Mathlib's parabolic predicate on `GL(2, ℂ)` (nonscalar, zero discriminant) is Milne's
Jordan-form reading: `α` is conjugate to `(λ 1; 0 λ)`. -/
theorem isParabolic_iff_exists_conj_jordan (α : GL (Fin 2) ℂ) :
    α.IsParabolic ↔ ∃ (P : GL (Fin 2) ℂ) (l : ℂ),
      ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![l, 1; 0, l] := by
  constructor
  · rintro ⟨hns, hd⟩
    rw [discr_fin_two, trace_fin_two, det_fin_two] at hd
    set a := (α : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set b := (α : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    set c := (α : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    set d := (α : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hα : (α : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    suffices h : ∃ (Q : GL (Fin 2) ℂ) (l : ℂ), (α : Matrix (Fin 2) (Fin 2) ℂ) * Q =
        (Q : Matrix (Fin 2) (Fin 2) ℂ) * !![l, 1; 0, l] by
      obtain ⟨Q, l, hQ⟩ := h
      refine ⟨Q⁻¹, l, ?_⟩
      rw [inv_inv, Units.val_mul, Units.val_mul, mul_assoc, hQ, ← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
    by_cases hc0 : c = 0
    · have had : a = d := by
        have : (a - d) ^ 2 = 0 := by rw [hc0] at hd; linear_combination hd
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have hb0 : b ≠ 0 := by
        rintro hb0
        refine hns ⟨a, ?_⟩
        rw [hα, hb0, hc0, ← had]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![b, 0; 0, 1]
        (by simpa [det_fin_two_of] using hb0), a, ?_⟩
      rw [hα, hc0, ← had]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![(a - d) / 2, 1; c, 0]
        (by simpa [det_fin_two_of] using hc0), (a + d) / 2, ?_⟩
      rw [hα]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · linear_combination (1 / 4 : ℂ) * hd
      all_goals ring
  · rintro ⟨P, l, h⟩
    rw [← Matrix.GeneralLinearGroup.isParabolic_conj_iff P,
      Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular] <;> simp [h]

/-- The translation `z ↦ z + 1` is parabolic. -/
theorem isMoebiusParabolic_trans : transGL.IsParabolic :=
  (isParabolic_iff_exists_conj_jordan transGL).2 ⟨1, 1, by simp [transGL]⟩

/-- The identity (a scalar) has none of the four types. -/
theorem not_moebiusType_one :
    ¬ (1 : GL (Fin 2) ℂ).IsParabolic ∧ ¬ IsMoebiusElliptic 1 ∧ ¬ IsMoebiusHyperbolic 1 ∧
      ¬ IsLoxodromic 1 := by
  have key : ∀ (P : GL (Fin 2) ℂ) (l m : ℂ), l ≠ m →
      ((P * 1 * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠ !![l, 0; 0, m] := by
    intro P l m hlm h
    simp only [mul_one, mul_inv_cancel, Units.val_one] at h
    have h0 : (1 : ℂ) = l := by simpa using congrFun (congrFun h 0) 0
    have h1 : (1 : ℂ) = m := by simpa using congrFun (congrFun h 1) 1
    exact hlm (h0.symm.trans h1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isParabolic_iff_exists_conj_jordan]
    rintro ⟨P, l, h⟩
    simp only [mul_one, mul_inv_cancel, Units.val_one] at h
    simpa using congrFun (congrFun h 0) 1
  · rintro ⟨P, l, m, hlm, h, -⟩; exact key P l m hlm h
  · rintro ⟨P, l, m, hlm, h, -⟩; exact key P l m hlm h
  · rintro ⟨P, l, m, hlm, h, -⟩; exact key P l m hlm h

/-- `z ↦ i z` (`c = i`, `|c| = 1`) is elliptic. -/
theorem isMoebiusElliptic_diag_I : IsMoebiusElliptic (diagGL 1 I (by simp)) :=
  ⟨1, 1, I, fun h => by simpa using congrArg Complex.im h, by simp [diagGL], by simp⟩

/-- `z ↦ 2 z` (`c = 2`) is hyperbolic. -/
theorem isMoebiusHyperbolic_diag_two : IsMoebiusHyperbolic (diagGL 1 2 (by norm_num)) :=
  ⟨1, 1, 2, by norm_num, by simp [diagGL], 2, by norm_num, by norm_num⟩

/-- `z ↦ -z` (`c = -1`, real but negative) is not hyperbolic. -/
theorem not_isMoebiusHyperbolic_diag_neg_one :
    ¬ IsMoebiusHyperbolic (diagGL 1 (-1) (by norm_num)) := by
  rintro ⟨P, l, m, -, h, r, hr, hc⟩
  rcases conj_diag_eigen _ P rfl h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · have := congrArg Complex.re hc
    norm_num at this
    linarith

/-- `z ↦ -2 z` (`c = -2`, real negative, `|c| ≠ 1`) is loxodromic. -/
theorem isLoxodromic_diag_neg_two : IsLoxodromic (diagGL 1 (-2) (by norm_num)) :=
  ⟨1, 1, -2, by norm_num, by simp [diagGL], by norm_num, fun r hr h => by
    have := congrArg Complex.re h
    norm_num at this
    linarith⟩

/-- `z ↦ i z` is not loxodromic. -/
theorem not_isLoxodromic_diag_I : ¬ IsLoxodromic (diagGL 1 I (by simp)) := by
  rintro ⟨P, l, m, -, h, hn, -⟩
  rcases conj_diag_eigen _ P rfl h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hn

/-- The trivial subgroup of `GL(2, 𝔽₂)` is semisimple, as is Mathlib's trivial representation. -/
theorem isSemisimpleSubgroup_bot_iff :
    IsSemisimpleSubgroup (⊥ : Subgroup (GL (Fin 2) (ZMod 2))) ↔
      Representation.IsSemisimpleRepresentation
        (Representation.trivial (ZMod 2) (⊥ : Subgroup (GL (Fin 2) (ZMod 2)))
          (Fin 2 → ZMod 2)) := by
  have : NeZero (Nat.card (⊥ : Subgroup (GL (Fin 2) (ZMod 2))) : ZMod 2) := ⟨by simp⟩
  exact iff_of_true (by unfold IsSemisimpleSubgroup; infer_instance) inferInstance

/-- The unipotent subgroup `⟨(1 1; 0 1)⟩ ≤ GL(2, 𝔽₂)` is not semisimple: the line `𝔽₂ e₁` has no
stable complement. -/
theorem not_isSemisimpleSubgroup_zpowers_u2 : ¬ IsSemisimpleSubgroup (Subgroup.zpowers u2) := by
  intro hss
  obtain ⟨ρ, hρ, hss⟩ : ∃ ρ : Representation (ZMod 2) (Subgroup.zpowers u2) (Fin 2 → ZMod 2),
      (∀ g v, ρ g v = ((g : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v) ∧
        ρ.IsSemisimpleRepresentation := ⟨_, fun _ _ => rfl, hss⟩
  have hfix : ∀ g ∈ Subgroup.zpowers u2,
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![1, 0] = ![1, 0] := by
    intro g hg
    rw [Subgroup.zpowers_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      ext i; fin_cases i <;> simp [u2, mulVec, dotProduct, Fin.sum_univ_two]
    | one => simp
    | mul x y _ _ hx hy => rw [Units.val_mul, ← mulVec_mulVec, hy, hx]
    | inv x _ hx =>
      conv_lhs => rw [← hx]
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  let W : Subrepresentation ρ := ⟨Submodule.span (ZMod 2) {![1, 0]}, fun g v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [_root_.map_smul, hρ, hfix g g.2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
  have := hss
  obtain ⟨W', hc⟩ := exists_isCompl W
  have htop : W.toSubmodule ⊔ W'.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hc.codisjoint.eq_top
  have hbot : W.toSubmodule ⊓ W'.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hc.disjoint.eq_bot
  have he2 : (![0, 1] : Fin 2 → ZMod 2) ∈ W.toSubmodule ⊔ W'.toSubmodule := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 he2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hz' : ρ ⟨u2, Subgroup.mem_zpowers u2⟩ z - z ∈ W'.toSubmodule :=
    sub_mem (W'.apply_mem_toSubmodule _ hz) hz
  have hdiff : ρ ⟨u2, Subgroup.mem_zpowers u2⟩ z - z = ![1, 0] := by
    rw [hρ, eq_sub_of_add_eq' hyz]
    ext i; fin_cases i <;> simp [u2]
  have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈ W.toSubmodule ⊓ W'.toSubmodule :=
    ⟨Submodule.subset_span rfl, hdiff ▸ hz'⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact absurd (congrFun hmem 0) (by decide)

/-- For `h₂` and the coset `K = (2 1; 0 1) SL(2, ℤ) ∋ (1 0; 1 2)`:
`([∞] - [1]) + ([1] - [0]) = [∞] - [0]`. -/
theorem cosetBoundarySum_h2_C2 :
    cosetBoundarySum 2 h2 C2 =
      Finsupp.single ∞ 1 - Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1 := by
  classical
  have e : ∀ (n : ℕ+) (h : MatDet n →₀ ℂ) (K : MatDet n), cosetBoundarySum n h K =
      h.sum fun M u => if ∃ γ : SL(2, ℤ), M.1 = K.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) then
        u • (Finsupp.single (glOf M • ∞) 1 - Finsupp.single (glOf M • ((0 : ℚ) : OnePoint ℚ)) 1)
      else 0 := fun _ _ _ => rfl
  rw [e]
  simp only [h2, sum_add_ite_smul, sum_single_ite_smul]
  rw [if_neg A2_not_mem, if_neg B2_not_mem, if_pos C2_mem, if_pos D2_mem]
  simp [glOf, C2, D2, smul_infty_eq_ite, smul_some_eq_ite]

/-- `[1] ∈ ℂ[Mat₂(ℤ)_1]` satisfies condition `C_1`. -/
theorem satisfiesConditionCn_one : SatisfiesConditionCn 1 (Finsupp.single oneDet1 1) := by
  classical
  have e : ∀ (n : ℕ+) (h : MatDet n →₀ ℂ) (K : MatDet n), cosetBoundarySum n h K =
      h.sum fun M u => if ∃ γ : SL(2, ℤ), M.1 = K.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) then
        u • (Finsupp.single (glOf M • ∞) 1 - Finsupp.single (glOf M • ((0 : ℚ) : OnePoint ℚ)) 1)
      else 0 := fun _ _ _ => rfl
  intro K
  rw [e, sum_single_ite_smul, if_pos (one_mem_coset K)]
  simp [glOf, oneDet1, smul_infty_eq_ite, smul_some_eq_ite]

/-- `[(2 0; 0 1)]` alone fails condition `C_2` at the coset `(1 0; 0 2) SL(2, ℤ)`. -/
theorem not_satisfiesConditionCn_single_A2 : ¬ SatisfiesConditionCn 2 (Finsupp.single A2 1) := by
  classical
  have e : ∀ (n : ℕ+) (h : MatDet n →₀ ℂ) (K : MatDet n), cosetBoundarySum n h K =
      h.sum fun M u => if ∃ γ : SL(2, ℤ), M.1 = K.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) then
        u • (Finsupp.single (glOf M • ∞) 1 - Finsupp.single (glOf M • ((0 : ℚ) : OnePoint ℚ)) 1)
      else 0 := fun _ _ _ => rfl
  intro hC
  have h := hC B2
  rw [e, sum_single_ite_smul, if_neg A2_not_mem_B2] at h
  have := congrArg (fun f => f ∞) h
  simp at this

end ModularSymbols.ProjectiveLineSanity

