/-
Classification of the solutions of the pentagon system with the Tambara–Yamagami fusion rules,
up to gauge transformations: every solution is gauge equivalent to the standard F-symbols
`fSymbol χ τ` of a symmetric non-degenerate bicharacter `χ` and a scalar `τ` with `|A| τ² = 1`,
and the group `A` is then commutative.

The file has four parts: gauge fixing, normalised solutions, the classification, and the
compatibility of the standard F-symbols with relabelling.
-/
import Mathlib.Algebra.Group.Equiv.Defs
import Canon.Lemmas.FSymbol.Basic
import Canon.Lemmas.TambaraYamagami.Components

/-!
## Gauge fixing

Gauge fixing for solutions of the pentagon system with the Tambara–Yamagami fusion rules.

A solution is brought, by three explicit gauge transformations, to a form in which the entries
`F^{abm}_m`, `F^{mam}_1` and `F^{amm}_{ay}` are all equal to `1`.
-/

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*} [Group A] [Field k]
variable {F : Option A → Option A → Option A → Option A → Option A → Option A → k}

/-- A solution of the pentagon system for the Tambara–Yamagami fusion rules: F-symbols supported
on the fusion rules that satisfy the pentagon equation and whose one-by-one blocks are
invertible. -/
structure IsSolution [Fintype A]
    (F : Option A → Option A → Option A → Option A → Option A → Option A → k) : Prop where
  supp : Supported fusion F
  pent : Pentagon F
  neAAA : ∀ a b c, cAAA F a b c ≠ 0
  neAAM : ∀ a b, cAAM F a b ≠ 0
  neMAA : ∀ a b, cMAA F a b ≠ 0
  neAMA : ∀ a b, cAMA F a b ≠ 0
  neAMM : ∀ a y, cAMM F a y ≠ 0
  neMMA : ∀ x a, cMMA F x a ≠ 0
  neMAM : ∀ a c, cMAM F a c ≠ 0

/-- Supported F-symbols with blockwise inverses that satisfy the pentagon equation form a
solution. -/
theorem IsSolution.of_isInverse [Fintype A] [DecidableEq A] (hs : Supported fusion F)
    (hp : Pentagon F)
    {G : Option A → Option A → Option A → Option A → Option A → Option A → k}
    (hG : IsInverse fusion F G) : IsSolution F where
  supp := hs
  pent := hp
  neAAA a b c := hG.ne_zero hs (s := some a) (t := some b) (u := some c) rfl rfl (fun _ h _ => h)
  neAAM a b := hG.ne_zero hs (s := some a) (t := some b) (u := none) rfl rfl (fun _ h _ => h)
  neMAA a b := hG.ne_zero hs (s := none) (t := some a) (u := some b) rfl rfl (fun _ h _ => h)
  neAMA a b := hG.ne_zero hs (s := some a) (t := none) (u := some b) rfl rfl (fun _ h _ => h)
  neAMM a y := hG.ne_zero hs (s := some a) (t := none) (u := none) (v := some (a * y)) rfl
    (Option.some_ne_none _) (fun y' _ h => by
      rcases y' with _ | y'
      · exact absurd h (Option.some_ne_none _)
      · exact congrArg some (mul_left_cancel (Option.some.inj h)).symm)
  neMMA x a := hG.ne_zero hs (s := none) (t := none) (u := some a) (v := some (x * a))
    (Option.some_ne_none _) rfl (fun _ h _ => h)
  neMAM a c := hG.ne_zero hs (s := none) (t := some a) (u := none) (v := some c) rfl
    (Option.some_ne_none _) (fun _ h _ => h)

/-- Gauge transformations preserve solutions. -/
theorem IsSolution.gauge [Fintype A] (h : IsSolution F)
    (g : Option A → Option A → Option A → kˣ) : IsSolution (gauge g F) where
  supp := h.supp.gauge g
  pent := h.pent.gauge g
  neAAA a b c := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neAAA a b c)
  neAAM a b := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neAAM a b)
  neMAA a b := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neMAA a b)
  neAMA a b := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neAMA a b)
  neAMM a y := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neAMM a y)
  neMMA x a := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neMMA x a)
  neMAM a c := (gauge_apply_ne_zero_iff g F _ _ _ _ _ _).2 (h.neMAM a c)

/-- The unit with value `x` if `x ≠ 0`, and `1` otherwise. -/
noncomputable def unitOrOne (x : k) : kˣ := by
  classical exact if h : x = 0 then 1 else Units.mk0 x h

/-- The value of `unitOrOne x` for `x ≠ 0`. -/
theorem unitOrOne_val {x : k} (h : x ≠ 0) : (unitOrOne x : k) = x := by
  simp [unitOrOne, h]

/-- The value of `unitOrOne` at `1`. -/
theorem unitOrOne_one : unitOrOne (1 : k) = 1 := by
  simp [unitOrOne]

/-- First gauge: rescale the basis vectors `ab ⟶ a ⊗ b` so that `F^{abm}_m` becomes `1`. -/
noncomputable def gaugeA (F : Option A → Option A → Option A → Option A → Option A → Option A → k) :
    Option A → Option A → Option A → kˣ
  | some a, some b, _ => (unitOrOne (cAAM F a b))⁻¹
  | _, _, _ => 1

/-- Second gauge: rescale the basis vectors `m ⟶ m ⊗ a` so that `F^{mam}_1` becomes `1`. -/
noncomputable def gaugeB (F : Option A → Option A → Option A → Option A → Option A → Option A → k) :
    Option A → Option A → Option A → kˣ
  | none, some a, _ => (unitOrOne (cMAM F a 1))⁻¹
  | _, _, _ => 1

/-- Third gauge: rescale the basis vectors `a ⟶ m ⊗ m` so that `F^{amm}_{ay}` becomes `1`. -/
noncomputable def gaugeC (F : Option A → Option A → Option A → Option A → Option A → Option A → k) :
    Option A → Option A → Option A → kˣ
  | none, none, some a => (unitOrOne (cAMM F a 1))⁻¹
  | _, _, _ => 1

section ComponentGauge

variable (g : Option A → Option A → Option A → kˣ)
variable (F : Option A → Option A → Option A → Option A → Option A → Option A → k)

/-- The effect of a gauge transformation on `F^{abm}_m`. -/
theorem cAAM_gauge (a b : A) : cAAM (gauge g F) a b =
    ((g (some a) (some b) (some (a * b)) * g (some (a * b)) none none *
      (g (some b) none none)⁻¹ * (g (some a) none none)⁻¹ : kˣ) : k) * cAAM F a b := rfl

/-- The effect of a gauge transformation on `F^{amm}_{ay}`. -/
theorem cAMM_gauge (a y : A) : cAMM (gauge g F) a y =
    ((g (some a) none none * g none none (some (a * y)) *
      (g none none (some y))⁻¹ * (g (some a) (some y) (some (a * y)))⁻¹ : kˣ) : k) *
      cAMM F a y := rfl

omit [Group A] in
/-- The effect of a gauge transformation on `F^{mam}_c`. -/
theorem cMAM_gauge (a c : A) : cMAM (gauge g F) a c =
    ((g none (some a) none * g none none (some c) *
      (g (some a) none none)⁻¹ * (g none none (some c))⁻¹ : kˣ) : k) * cMAM F a c := rfl

end ComponentGauge

section Normalized

/-- For normalised F-symbols, `F^{a1c}_{ac} = 1`. -/
theorem cAAA_one_of_normalized (hN : Normalized fusion (some 1) F) (a c : A) :
    cAAA F a 1 c = 1 := by
  have h := hN (some a) (some c) (some (a * c)) rfl
  simpa [cAAA] using h

/-- For normalised F-symbols, `F^{a1m}_m = 1`. -/
theorem cAAM_one_right_of_normalized (hN : Normalized fusion (some 1) F) (a : A) :
    cAAM F a 1 = 1 := by
  have h := hN (some a) none none rfl
  simpa [cAAM] using h

/-- For a normalised solution, `F^{1cm}_m = 1`. -/
theorem cAAM_one_left_of_normalized [Fintype A] (h : IsSolution F)
    (hN : Normalized fusion (some 1) F) (c : A) : cAAM F 1 c = 1 := by
  have h2 := pent_AAAM h.supp h.pent 1 1 c
  rw [cAAA_one_of_normalized hN, cAAM_one_right_of_normalized hN] at h2
  simp only [mul_one, one_mul] at h2
  have h0 := h.neAAM 1 c
  field_simp at h2
  exact h2.symm

/-- For normalised F-symbols, `F^{m1m}_c = 1`. -/
theorem cMAM_one_of_normalized (hN : Normalized fusion (some 1) F) (c : A) :
    cMAM F 1 c = 1 :=
  hN none none (some c) (Option.some_ne_none c)

end Normalized

section StepA

variable [Fintype A]

/-- After the first gauge, `F^{abm}_m = 1`. -/
theorem cAAM_gaugeA (h : IsSolution F) (a b : A) : cAAM (gauge (gaugeA F) F) a b = 1 := by
  rw [cAAM_gauge]
  simp [gaugeA, unitOrOne_val (h.neAAM a b), h.neAAM a b]

/-- The first gauge is unital for a normalised solution. -/
theorem unitalGauge_gaugeA (h : IsSolution F) (hN : Normalized fusion (some 1) F) :
    UnitalGauge (some 1) (gaugeA F) := by
  intro s
  rcases s with _ | a
  · exact ⟨rfl, rfl⟩
  · constructor
    · simp [gaugeA, cAAM_one_left_of_normalized h hN, unitOrOne_one]
    · simp [gaugeA, cAAM_one_right_of_normalized hN, unitOrOne_one]

end StepA

section StepB

/-- The second gauge does not change `F^{abm}_m`. -/
theorem cAAM_gaugeB (a b : A) : cAAM (gauge (gaugeB F) F) a b = cAAM F a b := by
  rw [cAAM_gauge]
  simp [gaugeB]

/-- After the second gauge, `F^{mam}_1 = 1`. -/
theorem cMAM_gaugeB [Fintype A] (h : IsSolution F) (a : A) :
    cMAM (gauge (gaugeB F) F) a 1 = 1 := by
  rw [cMAM_gauge]
  simp [gaugeB, unitOrOne_val (h.neMAM a 1), h.neMAM a 1]

/-- The second gauge is unital for normalised F-symbols. -/
theorem unitalGauge_gaugeB (hN : Normalized fusion (some 1) F) :
    UnitalGauge (some 1) (gaugeB F) := by
  intro s
  rcases s with _ | a
  · exact ⟨rfl, by simp [gaugeB, cMAM_one_of_normalized hN, unitOrOne_one]⟩
  · exact ⟨rfl, rfl⟩

end StepB

section StepC

/-- The third gauge does not change `F^{abm}_m`. -/
theorem cAAM_gaugeC (a b : A) : cAAM (gauge (gaugeC F) F) a b = cAAM F a b := by
  rw [cAAM_gauge]
  simp [gaugeC]

/-- The third gauge does not change `F^{mam}_c`. -/
theorem cMAM_gaugeC (a c : A) : cMAM (gauge (gaugeC F) F) a c = cMAM F a c := by
  rw [cMAM_gauge]
  simp [gaugeC]

/-- If `F^{abm}_m = 1` for a solution then `F^{abc}_{abc} = 1`. -/
theorem cAAA_eq_one [Fintype A] (h : IsSolution F) (h1 : ∀ a b, cAAM F a b = 1) (a b c : A) :
    cAAA F a b c = 1 := by
  have h2 := pent_AAAM h.supp h.pent a b c
  simp only [h1, mul_one] at h2
  exact h2.symm

/-- After the third gauge, `F^{amm}_{ay} = 1`. -/
theorem cAMM_gaugeC [Fintype A] (h : IsSolution F) (h1 : ∀ a b, cAAM F a b = 1) (a y : A) :
    cAMM (gauge (gaugeC F) F) a y = 1 := by
  rw [cAMM_gauge]
  have h6 := pent_AAMM h.supp h.pent a y 1
  simp only [h1, cAAA_eq_one h h1, mul_one, one_mul] at h6
  have e1 := h.neAMM (a * y) 1
  have e2 := h.neAMM y 1
  simp only [gaugeC, unitOrOne_val e1, unitOrOne_val e2, Units.val_mul, Units.val_inv_eq_inv_val,
    inv_inv, inv_one, one_mul, mul_one]
  rw [h6]
  have e3 := h.neAMM a y
  field_simp

/-- The third gauge is unital. -/
theorem unitalGauge_gaugeC : UnitalGauge (some 1) (gaugeC F) := by
  intro s
  rcases s with _ | a
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end StepC

end TambaraYamagami

/-!
## Normalised solutions

Normalised solutions of the pentagon system with the Tambara–Yamagami fusion rules.

A solution with `F^{abm}_m = 1`, `F^{mam}_1 = 1` and `F^{amm}_{ay} = 1` is the standard one:
`F^{amb}_m = χ(a, b)` is a symmetric non-degenerate bicharacter, `F^{mam}_c = χ(a, c)`,
`F^{mmm}_m(a, b) = τ χ(a, b)⁻¹` with `|A| τ² = 1`, every other admissible entry is `1`, and the
group `A` is commutative.
-/

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*} [Group A] [Fintype A] [Field k]
variable {F : Option A → Option A → Option A → Option A → Option A → Option A → k}

/-- A solution of the pentagon system in which the entries `F^{abm}_m`, `F^{mam}_1` and
`F^{amm}_{ay}` are equal to `1`. -/
structure IsNormalSolution
    (F : Option A → Option A → Option A → Option A → Option A → Option A → k) : Prop
    extends IsSolution F where
  oneAAM : ∀ a b, cAAM F a b = 1
  oneMAM : ∀ a, cMAM F a 1 = 1
  oneAMM : ∀ a y, cAMM F a y = 1

namespace IsNormalSolution

variable (h : IsNormalSolution F)
include h

/-- In a normalised solution `F^{abc}_{abc} = 1`. -/
theorem oneAAA (a b c : A) : cAAA F a b c = 1 :=
  cAAA_eq_one h.toIsSolution h.oneAAM a b c

/-- In a normalised solution `F^{mab}_m = 1`. -/
theorem oneMAA (a b : A) : cMAA F a b = 1 := by
  have h11 := pent_MAAM h.supp h.pent a b 1
  simp only [h.oneMAM, h.oneAAM, mul_one] at h11
  exact h11.symm

/-- In a normalised solution `F^{amb}_m` is multiplicative in `a`. -/
theorem cAMA_mul_left (a b c : A) : cAMA F (a * b) c = cAMA F a c * cAMA F b c := by
  have h4 := pent_AAMA h.supp h.pent a b c
  simpa only [h.oneAAM, mul_one, one_mul] using h4

/-- In a normalised solution `F^{amb}_m` is multiplicative in `b`. -/
theorem cAMA_mul_right (a b c : A) : cAMA F a (b * c) = cAMA F a b * cAMA F a c := by
  have h5 := pent_AMAA h.supp h.pent a b c
  simpa only [h.oneMAA, mul_one, one_mul] using h5

/-- In a normalised solution `F^{mam}_c = F^{cma}_m`. -/
theorem cMAM_eq_flip (a c : A) : cMAM F a c = cAMA F c a := by
  have h9 := pent_AMAM h.supp h.pent c a 1
  simpa only [h.oneAMM, h.oneMAM, mul_one] using h9

/-- In a normalised solution `F^{mam}_c = F^{amc}_m`. -/
theorem cMAM_eq (a c : A) : cMAM F a c = cAMA F a c := by
  have h10 := pent_MAMA h.supp h.pent a 1 c
  simp only [h.oneMAM, one_mul] at h10
  exact mul_left_cancel₀ (h.neMMA 1 c) h10

/-- In a normalised solution `F^{amb}_m` is symmetric. -/
theorem cAMA_symm (a b : A) : cAMA F a b = cAMA F b a := by
  rw [← h.cMAM_eq, h.cMAM_eq_flip]

/-- In a normalised solution `F^{am1}_m = 1`. -/
theorem cAMA_one_right (a : A) : cAMA F a 1 = 1 := by
  have h1 := h.cAMA_mul_right a 1 1
  rw [mul_one] at h1
  exact (mul_eq_left₀ (h.neAMA a 1)).1 h1.symm

/-- In a normalised solution `F^{mm1}_1 = 1`. -/
theorem cMMA_one_one : cMMA F 1 1 = 1 := by
  have h7 := pent_MMAA h.supp h.pent 1 1 1
  rw [h.oneAAA, h.oneMAA, one_mul, mul_one, mul_one] at h7
  exact (mul_eq_left₀ (h.neMMA 1 1)).1 h7.symm

/-- In a normalised solution `F^{mmm}_m(a, b) = F^{mmm}_m(1, 1) / F^{amb}_m`. -/
theorem cMMM_eq (a b : A) : cMMM F a b = cMMM F 1 1 * (cAMA F a b)⁻¹ := by
  have h12 := pent_AMMM h.supp h.pent a 1 b
  simp only [h.oneAMM, h.oneAAM, mul_one, one_mul] at h12
  have h13 := pent_MAMM h.supp h.pent b 1 1
  simp only [h.oneMAA, h.oneAMM, mul_one, h.cMAM_eq, h.cAMA_one_right, one_mul] at h13
  rw [h13, ← h12, mul_assoc, mul_inv_cancel₀ (h.neAMA a b), mul_one]

/-- In a normalised solution `|A| τ² = 1` for `τ = F^{mmm}_m(1, 1)`. -/
theorem card_mul_sq [DecidableEq A] : (Fintype.card A : k) * cMMM F 1 1 ^ 2 = 1 := by
  have h16 := pent_MMMM h.supp h.pent 1 1 1
  rw [if_pos (mul_one 1).symm, h.oneAMM, h.cMMA_one_one, mul_one] at h16
  rw [h16]
  have e : ∀ r : A, cMMM F 1 r * cMAM F r 1 * cMMM F r 1 = cMMM F 1 1 ^ 2 := by
    intro r
    rw [h.cMMM_eq 1 r, h.cMMM_eq r 1, h.oneMAM, h.cAMA_one_right, h.cAMA_symm 1 r,
      h.cAMA_one_right]
    simp [sq]
  rw [Finset.sum_congr rfl (fun r _ => e r)]
  simp

/-- In a normalised solution `τ = F^{mmm}_m(1, 1)` is non-zero. -/
theorem cMMM_one_one_ne_zero [DecidableEq A] : cMMM F 1 1 ≠ 0 := by
  intro h0
  have e := h.card_mul_sq
  rw [h0] at e
  simp at e

/-- In a normalised solution `F^{mma}_{xa} = 1`. -/
theorem oneMMA [DecidableEq A] (x a : A) : cMMA F x a = 1 := by
  have h14 := pent_MMAM h.supp h.pent x a 1
  rw [h.oneAAM, one_mul, h.oneMAM, mul_one, h.cMMM_eq x 1, h.cMMM_eq (x * a) 1,
    h.cAMA_one_right, h.cAMA_one_right, inv_one, mul_one] at h14
  exact ((mul_eq_right₀ h.cMMM_one_one_ne_zero).1 h14.symm)

/-- In a normalised solution, `τ² ∑_r F^{rmg}_m` is `1` for `g = 1` and `0` otherwise. -/
theorem sq_mul_sum [DecidableEq A] (g : A) :
    cMMM F 1 1 ^ 2 * ∑ r, cAMA F r g = if g = 1 then 1 else 0 := by
  have h16 := pent_MMMM h.supp h.pent 1 1 g
  rw [h.oneAMM, h.oneMMA, mul_one, mul_one] at h16
  rw [h16, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [h.cMMM_eq 1 r, h.cMMM_eq r 1, h.cAMA_one_right, h.cAMA_symm 1 r, h.cAMA_one_right,
    h.cMAM_eq]
  simp only [inv_one, mul_one]
  ring

/-- The bicharacter `χ(a, b) = F^{amb}_m` of a normalised solution. -/
noncomputable def chi : A →* A →* kˣ :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => Units.mk0 (cAMA F a b) (h.neAMA a b))
    (fun b c => Units.ext (h.cAMA_mul_right a b c)))
    (fun a b => MonoidHom.ext fun c => Units.ext (h.cAMA_mul_left a b c))

/-- The values of the bicharacter of a normalised solution. -/
theorem chi_apply (a b : A) : ((h.chi a b : kˣ) : k) = cAMA F a b := rfl

/-- The bicharacter of a normalised solution is symmetric. -/
theorem chi_symm (a b : A) : h.chi a b = h.chi b a :=
  Units.ext (h.cAMA_symm a b)

/-- An element on which all characters `χ(r, ·)` of a normalised solution are trivial is `1`. -/
theorem eq_one_of_chi_eq_one [DecidableEq A] (g : A) (hg : ∀ r, h.chi r g = 1) : g = 1 := by
  have e := h.sq_mul_sum g
  have e1 : ∑ r, cAMA F r g = (Fintype.card A : k) := by
    rw [Finset.sum_congr rfl (fun r _ => show cAMA F r g = 1 by
      rw [← h.chi_apply, hg r, Units.val_one])]
    simp
  rw [e1, mul_comm, h.card_mul_sq] at e
  by_contra hne
  rw [if_neg hne] at e
  exact one_ne_zero e

/-- The bicharacter of a normalised solution is non-degenerate. -/
theorem chi_injective [DecidableEq A] : Function.Injective h.chi := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine h.eq_one_of_chi_eq_one g (fun r => ?_)
  rw [h.chi_symm r g, hg]
  rfl

/-- A group that admits a normalised solution is commutative. -/
theorem mul_comm_of_isNormalSolution [DecidableEq A] (a b : A) : a * b = b * a := by
  have e : a * b * a⁻¹ * b⁻¹ = 1 := by
    refine h.eq_one_of_chi_eq_one _ (fun r => ?_)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (h.chi r a), mul_assoc,
      mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by simp [mul_assoc]
    _ = b * a := by rw [e, one_mul]

/-- A normalised solution is the standard one attached to its bicharacter `χ` and the scalar
`τ = F^{mmm}_m(1, 1)`. -/
theorem eq_fSymbol [DecidableEq A] : F = fSymbol (fun a b => h.chi a b) (cMMM F 1 1) := by
  funext s t u v x y
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change cMMM F x y = cMMM F 1 1 * ((h.chi x y)⁻¹ : kˣ)
    rw [Units.val_inv_eq_inv_val, h.chi_apply]
    exact h.cMMM_eq x y
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change F none none (some c) (some d) (some x) none = if d = x * c then 1 else 0
    split_ifs with hd
    · subst hd
      exact h.oneMMA x c
    · exact h.supp.eq_zero (fun hf => hd (Option.some.inj hf.2.1))
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    exact h.cMAM_eq b d
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change F none (some b) (some c) none none (some y) = if y = b * c then 1 else 0
    split_ifs with hy
    · subst hy
      exact h.oneMAA b c
    · exact h.supp.eq_zero (fun hf => hy (Option.some.inj hf.2.2.1))
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change F (some a) none none (some d) none (some y) = if d = a * y then 1 else 0
    split_ifs with hd
    · subst hd
      exact h.oneAMM a y
    · exact h.supp.eq_zero (fun hf => hd (Option.some.inj hf.2.2.2))
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    rfl
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change F (some a) (some b) none none (some x) none = if x = a * b then 1 else 0
    split_ifs with hx
    · subst hx
      exact h.oneAAM a b
    · exact h.supp.eq_zero (fun hf => hx (Option.some.inj hf.1))
  · rcases v with _ | d <;> rcases x with _ | x <;> rcases y with _ | y <;>
      first | exact h.supp.eq_zero (fun hf => by simp [fusion] at hf) | skip
    change F (some a) (some b) (some c) (some d) (some x) (some y) =
      if x = a * b ∧ y = b * c ∧ d = a * b * c then 1 else 0
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      exact h.oneAAA a b c
    · exact h.supp.eq_zero (fun hf => hc ⟨Option.some.inj hf.1, Option.some.inj hf.2.2.1, by
        rw [Option.some.inj hf.2.1, Option.some.inj hf.1]⟩)

end IsNormalSolution

end TambaraYamagami

/-!
## The classification

Classification of the solutions of the pentagon system with the Tambara–Yamagami fusion rules,
up to gauge transformations: every solution is gauge equivalent to the standard F-symbols
`fSymbol χ τ` of a symmetric non-degenerate bicharacter `χ` and a scalar `τ` with `|A| τ² = 1`,
the group `A` is then commutative, and `χ`, `τ` are determined by the solution.
-/

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*} [Group A] [Fintype A] [DecidableEq A] [Field k]
variable {F : Option A → Option A → Option A → Option A → Option A → Option A → k}

/-- Every solution of the pentagon system with the Tambara–Yamagami fusion rules is gauge
equivalent to the standard F-symbols of a symmetric non-degenerate bicharacter `χ` and a scalar
`τ` with `|A| τ² = 1`; the group `A` is commutative; the gauge can be taken unital when the
solution is normalised with respect to the unit. -/
theorem IsSolution.exists_gauge_eq_fSymbol (h : IsSolution F) :
    ∃ (χ : A →* A →* kˣ) (τ : k) (g : Option A → Option A → Option A → kˣ),
      (∀ a b, χ a b = χ b a) ∧ Function.Injective χ ∧ (Fintype.card A : k) * τ ^ 2 = 1 ∧
      (∀ a b : A, a * b = b * a) ∧ FSymbol.gauge g F = fSymbol (fun a b => χ a b) τ ∧
      (Normalized fusion (some 1) F → UnitalGauge (some 1) g) := by
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, F₁ = FSymbol.gauge (gaugeA F) F := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, F₂ = FSymbol.gauge (gaugeB F₁) F₁ := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, F₃ = FSymbol.gauge (gaugeC F₂) F₂ := ⟨_, rfl⟩
  have h₁ : IsSolution F₁ := hF₁ ▸ h.gauge _
  have a₁ : ∀ a b, cAAM F₁ a b = 1 := hF₁ ▸ cAAM_gaugeA h
  have h₂ : IsSolution F₂ := hF₂ ▸ h₁.gauge _
  have a₂ : ∀ a b, cAAM F₂ a b = 1 := fun a b => by rw [hF₂, cAAM_gaugeB]; exact a₁ a b
  have b₂ : ∀ a, cMAM F₂ a 1 = 1 := hF₂ ▸ cMAM_gaugeB h₁
  have hn : IsNormalSolution F₃ :=
    { (hF₃ ▸ h₂.gauge _ : IsSolution F₃) with
      oneAAM := fun a b => by rw [hF₃, cAAM_gaugeC]; exact a₂ a b
      oneMAM := fun a => by rw [hF₃, cMAM_gaugeC]; exact b₂ a
      oneAMM := hF₃ ▸ cAMM_gaugeC h₂ a₂ }
  refine ⟨hn.chi, _, gaugeC F₂ * (gaugeB F₁ * gaugeA F), hn.chi_symm, hn.chi_injective,
    hn.card_mul_sq, hn.mul_comm_of_isNormalSolution, ?_, fun hN => ?_⟩
  · rw [gauge_mul, gauge_mul, ← hF₁, ← hF₂, ← hF₃]
    exact hn.eq_fSymbol
  · have u₁ : UnitalGauge (some 1) (gaugeA F) := unitalGauge_gaugeA h hN
    have hN₁ : Normalized fusion (some 1) F₁ := hF₁ ▸ hN.gauge u₁
    exact unitalGauge_gaugeC.mul ((unitalGauge_gaugeB hN₁).mul u₁)

/-- Supported F-symbols with blockwise inverses that satisfy the pentagon equation for the
Tambara–Yamagami fusion rules are gauge equivalent to the standard ones. -/
theorem exists_gauge_eq_fSymbol (hs : Supported fusion F) (hp : Pentagon F)
    {G : Option A → Option A → Option A → Option A → Option A → Option A → k}
    (hG : IsInverse fusion F G) :
    ∃ (χ : A →* A →* kˣ) (τ : k) (g : Option A → Option A → Option A → kˣ),
      (∀ a b, χ a b = χ b a) ∧ Function.Injective χ ∧ (Fintype.card A : k) * τ ^ 2 = 1 ∧
      (∀ a b : A, a * b = b * a) ∧ gauge g F = fSymbol (fun a b => χ a b) τ ∧
      (Normalized fusion (some 1) F → UnitalGauge (some 1) g) :=
  (IsSolution.of_isInverse hs hp hG).exists_gauge_eq_fSymbol

end TambaraYamagami

/-!
## Relabelling

The Tambara–Yamagami fusion rules and the standard F-symbols are compatible with relabelling
along a group isomorphism.
-/

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*} [DecidableEq A] [Field k]

omit [DecidableEq A] in
/-- The Tambara–Yamagami fusion rules are compatible with relabelling along a multiplicative
bijection. -/
theorem fusion_map {A' : Type*} [Mul A] [Mul A'] (f : A ≃* A') (s t u : Option A) :
    fusion (s.map f) (t.map f) (u.map f) ↔ fusion s t u := by
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;>
    simp [fusion, ← map_mul]

/-- The standard F-symbols are compatible with relabelling along a multiplicative bijection. -/
theorem fSymbol_map {A' : Type*} [DecidableEq A'] [Mul A] [Mul A'] (f : A ≃* A')
    (χ' : A' → A' → kˣ) (τ : k) (s t u v x y : Option A) :
    fSymbol χ' τ (s.map f) (t.map f) (u.map f) (v.map f) (x.map f) (y.map f) =
      fSymbol (fun a b => χ' (f a) (f b)) τ s t u v x y := by
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;> rcases v with _ | d <;>
    rcases x with _ | x <;> rcases y with _ | y <;> simp [fSymbol, ← map_mul]

end TambaraYamagami
