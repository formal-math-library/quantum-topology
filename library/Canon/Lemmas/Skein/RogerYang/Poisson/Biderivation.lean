/-
Brackets that agree with Mondello's bracket on generators agree with it everywhere.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Teichmuller.MondelloBracket
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Agreement of a bracket with Mondello's bracket

A bracket on a commutative algebra with a homomorphism to functions of lambda lengths goes to a
multiple of Mondello's bracket as soon as it does so on generators, if every element times one
with nonvanishing value lies in the algebra that the generators generate.  For the skein algebra
of arcs and links the generators are the edges of a triangulation and the multipliers are
monomials in them.

## Main statements

* `Teichmuller.mondelloBracket_eq_sum`: the bracket as a sum of one product for two ends.
* `Teichmuller.exists_pairing_mondelloBracket`: the bracket pairs the differentials bilinearly.
* `Teichmuller.mondelloBracket_coordinate`: the bracket of two lambda lengths.
* `Skein.RogerYang.mondelloBracket_eq_of_generators`: agreement on the generated algebra.
* `Skein.RogerYang.mondelloBracket_eq_of_den`: agreement everywhere.
* `Skein.RogerYang.mondelloBracket_eq_of_decorated`: both on decorated space.
-/

open Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Teichmuller

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- The coefficient of two ends is antisymmetric, so both terms of every wedge have the same sum. -/
theorem mondelloBracket_eq_sum (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (f g : (E → ℝ) → ℂ) :
    mondelloBracket T y f g = 1 / 4 * ∑ p : F × Fin 3, ∑ q : F × Fin 3,
      (((generalizedAngle T y q p - generalizedAngle T y p q) /
          (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) *
        lengthDerivative y (T.side p.1 p.2) f * lengthDerivative y (T.side q.1 q.2) g := by
  have h : ∑ p : F × Fin 3, ∑ q : F × Fin 3,
      (((generalizedAngle T y q p - generalizedAngle T y p q) /
          (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) *
        (lengthDerivative y (T.side p.1 p.2) g * lengthDerivative y (T.side q.1 q.2) f) =
      -∑ p : F × Fin 3, ∑ q : F × Fin 3,
        (((generalizedAngle T y q p - generalizedAngle T y p q) /
            (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) *
          lengthDerivative y (T.side p.1 p.2) f * lengthDerivative y (T.side q.1 q.2) g := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← neg_sub (generalizedAngle T y q p), neg_div, add_comm (generalizedAngle T y q p)]
    push_cast
    ring
  simp only [mondelloBracket, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, h,
    mul_assoc]
  ring

omit [Fintype E] in
/-- The bracket at a point is a bilinear form in the two differentials. -/
theorem exists_pairing_mondelloBracket (T : Surface.IdealTriangulation S F E) (y : E → ℝ) :
    ∃ β : ((E → ℝ) →L[ℝ] ℂ) →ₗ[ℂ] ((E → ℝ) →L[ℝ] ℂ) →ₗ[ℂ] ℂ,
      ∀ f g, mondelloBracket T y f g = β (fderiv ℝ f y) (fderiv ℝ g y) := by
  refine ⟨LinearMap.mk₂ ℂ (fun φ ψ => 1 / 4 * ∑ p : F × Fin 3, ∑ q : F × Fin 3,
    (((generalizedAngle T y q p - generalizedAngle T y p q) /
        (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) *
      ((y (T.side p.1 p.2) / 2) • φ (Pi.single (T.side p.1 p.2) 1)) *
      ((y (T.side q.1 q.2) / 2) • ψ (Pi.single (T.side q.1 q.2) 1))) ?_ ?_ ?_ ?_,
    fun f g => mondelloBracket_eq_sum T y f g⟩ <;>
  · intros
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    try exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit [Fintype E] in
/-- **The bracket of two lambda lengths.** -/
theorem mondelloBracket_coordinate (T : Surface.IdealTriangulation S F E) (y : E → ℝ) (i j : E) :
    mondelloBracket T y (fun z => (z i : ℂ)) (fun z => (z j : ℂ)) =
      ((y i * y j / 16 * ∑ p : F × Fin 3, ∑ q : F × Fin 3,
        if T.side p.1 p.2 = i ∧ T.side q.1 q.2 = j then
          (generalizedAngle T y q p - generalizedAngle T y p q) /
            (generalizedAngle T y p q + generalizedAngle T y q p)
        else 0 : ℝ) : ℂ) := by
  have hd : ∀ k l, fderiv ℝ (fun z : E → ℝ => (z k : ℂ)) y (Pi.single l 1) =
      if l = k then 1 else 0 := fun k l => by
    rw [show (fun z : E → ℝ => (z k : ℂ)) =
      fun z => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k) z from rfl,
      ContinuousLinearMap.fderiv]
    rcases eq_or_ne l k with rfl | h
    · simp
    · simp [h, Ne.symm h]
  simp only [mondelloBracket_eq_sum, lengthDerivative, hd, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : T.side p.1 p.2 = i ∧ T.side q.1 q.2 = j
  · rw [if_pos h, if_pos h.1, if_pos h.2, h.1, h.2]
    simp only [Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [if_neg h]
    rcases not_and_or.1 h with h | h <;> simp [if_neg h]

end Teichmuller

namespace Skein.RogerYang

open Teichmuller

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [Fintype E] [DecidableEq E]
  (T : Surface.IdealTriangulation S F E) {y : E → ℝ} {C : Type*} [AddCommGroup C]
  {mul br : C → C → C} {Φ : C →+ (E → ℝ) → ℂ} {c : ℂ}

/-- The elements generated by the family `g`: closed under sums, products and multiplication by
numbers, and containing the unit. -/
inductive IsGenerated (mul : C → C → C) (sc : ℂ → C → C) (one : C) {ι : Type*} (g : ι → C) :
    C → Prop
  /-- A generator is generated. -/
  | gen (e : ι) : IsGenerated mul sc one g (g e)
  /-- The unit is generated. -/
  | unit : IsGenerated mul sc one g one
  /-- Sums of generated elements are generated. -/
  | add {a b : C} : IsGenerated mul sc one g a → IsGenerated mul sc one g b →
      IsGenerated mul sc one g (a + b)
  /-- Products of generated elements are generated. -/
  | prod {a b : C} : IsGenerated mul sc one g a → IsGenerated mul sc one g b →
      IsGenerated mul sc one g (mul a b)
  /-- Multiples of generated elements are generated. -/
  | scale (z : ℂ) {a : C} : IsGenerated mul sc one g a → IsGenerated mul sc one g (sc z a)

variable (hmul : ∀ a b, Φ (mul a b) = Φ a * Φ b) (hdiff : ∀ a, DifferentiableAt ℝ (Φ a) y)
  (hbadd : ∀ a a' b, br (a + a') b = br a b + br a' b)
  (hanti : ∀ a b, br b a = -br a b)
  (hleib : ∀ a a' b, br (mul a a') b = mul (br a b) a' + mul a (br a' b))

include hmul hdiff hbadd hanti hleib in
/-- **Agreement on generators gives agreement on what they generate.** -/
theorem mondelloBracket_eq_of_generators {ι : Type*} {g : ι → C} {sc : ℂ → C → C} {one : C}
    (hone : Φ one = 1) (hsc : ∀ z a, Φ (sc z a) = z • Φ a)
    (hbsc : ∀ z a b, br (sc z a) b = sc z (br a b)) (hbone : ∀ b, br one b = 0)
    (hgen : ∀ e e', mondelloBracket T y (Φ (g e)) (Φ (g e')) = c * Φ (br (g e) (g e')) y)
    {a b : C} (ha : IsGenerated mul sc one g a) (hb : IsGenerated mul sc one g b) :
    mondelloBracket T y (Φ a) (Φ b) = c * Φ (br a b) y := by
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  simp only [hβ] at hgen ⊢
  induction ha generalizing b with
  | gen e =>
    induction hb with
    | gen e' => exact hgen e e'
    | unit =>
      rw [hanti one (g e), hbone, neg_zero, map_zero, hone, Pi.zero_apply, mul_zero,
        show (1 : (E → ℝ) → ℂ) = fun _ => 1 from rfl, fderiv_fun_const]
      simp
    | @add a b _ _ iha ihb =>
      rw [map_add, fderiv_add (hdiff a) (hdiff b), map_add, iha, ihb, hanti (a + b) (g e), hbadd,
        neg_add,
        ← hanti, ← hanti, map_add, Pi.add_apply, mul_add]
    | @prod a b _ _ iha ihb =>
      rw [hmul, fderiv_mul (hdiff a) (hdiff b), map_add, map_smul, map_smul, iha, ihb,
        hanti (mul a b) (g e), hleib, map_neg, map_add, hmul, hmul, hanti (g e) a, hanti (g e) b]
      simp only [map_neg, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
      ring
    | @scale z a _ iha =>
      rw [hsc, fderiv_const_smul (hdiff a), map_smul, iha, hanti (sc z a) (g e), hbsc, map_neg, hsc,
        hanti (g e) a]
      simp only [map_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  | unit =>
    rw [hone, hbone, map_zero, Pi.zero_apply, mul_zero,
      show (1 : (E → ℝ) → ℂ) = fun _ => 1 from rfl, fderiv_fun_const]
    simp
  | @add a a' _ _ iha iha' =>
    rw [map_add, fderiv_add (hdiff a) (hdiff a'), map_add, LinearMap.add_apply, iha hb,
      iha' hb, hbadd, map_add, Pi.add_apply, mul_add]
  | @prod a a' _ _ iha iha' =>
    rw [hmul, fderiv_mul (hdiff a) (hdiff a'), map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, iha hb, iha' hb, hleib, map_add, hmul, hmul]
    simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  | @scale z a _ iha =>
    rw [hsc, fderiv_const_smul (hdiff a), map_smul, LinearMap.smul_apply, iha hb, hbsc, hsc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

include hmul hdiff hanti hleib in
/-- **The Laurent lemma.**  If the brackets agree on a set `A` and every element has a multiplier
in `A` with nonzero value that brings it into `A`, they agree everywhere. -/
theorem mondelloBracket_eq_of_den {A : Set C}
    (hA : ∀ a ∈ A, ∀ b ∈ A, mondelloBracket T y (Φ a) (Φ b) = c * Φ (br a b) y)
    (hden : ∀ a, ∃ d ∈ A, mul d a ∈ A ∧ Φ d y ≠ 0) (a b : C) :
    mondelloBracket T y (Φ a) (Φ b) = c * Φ (br a b) y := by
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  simp only [hβ] at hA ⊢
  have key : ∀ {a b d : C}, β (fderiv ℝ (Φ d) y) (fderiv ℝ (Φ b) y) = c * Φ (br d b) y →
      β (fderiv ℝ (Φ (mul d a)) y) (fderiv ℝ (Φ b) y) = c * Φ (br (mul d a) b) y →
      Φ d y ≠ 0 → β (fderiv ℝ (Φ a) y) (fderiv ℝ (Φ b) y) = c * Φ (br a b) y := by
    intro a b d h1 h2 hd
    rw [hmul, fderiv_mul (hdiff d) (hdiff a), map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, h1, hleib, map_add, hmul, hmul] at h2
    simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul] at h2
    refine mul_left_cancel₀ hd ?_
    linear_combination h2
  have left : ∀ a, ∀ b ∈ A, β (fderiv ℝ (Φ a) y) (fderiv ℝ (Φ b) y) = c * Φ (br a b) y := by
    intro a b hb
    obtain ⟨d, hd, hda, hd0⟩ := hden a
    exact key (hA d hd b hb) (hA _ hda b hb) hd0
  obtain ⟨d, hd, hdb, hd0⟩ := hden b
  have h1 := left a d hd
  have h2 := left a _ hdb
  rw [hmul, fderiv_mul (hdiff d) (hdiff b), map_add, map_smul, map_smul, h1, hanti (mul d b) a,
    hleib,
    map_neg, map_add, hmul, hmul, hanti a d, hanti a b] at h2
  simp only [map_neg, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul] at h2
  refine mul_left_cancel₀ hd0 ?_
  linear_combination h2

omit [Fintype F] [DecidableEq E] in
/-- The positive orthant is open. -/
theorem isOpen_forall_pos : IsOpen {z : E → ℝ | ∀ e, 0 < z e} := by
  simpa only [Set.ofPred_forall] using
    isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)

omit [Fintype F] [DecidableEq E] in
/-- Smooth functions on decorated space are differentiable functions of the lambda lengths. -/
theorem differentiableAt_of_isSmooth {S : Type*} [TopologicalSpace S]
    {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {F E : Type} [Fintype E]
    {T : Surface.IdealTriangulation S F E} {f : DecoratedSpace j → ℂ}
    {inv : (E → ℝ) → DecoratedSpace j}
    (hinv : ∀ y : E → ℝ, (∀ e, 0 < y e) →
      (fun e => Real.exp (DecoratedSpace.signedLength (inv y) (T.edgeSet e) / 2)) = y)
    (hf : DecoratedSpace.IsSmooth f) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    DifferentiableAt ℝ (fun z => f (inv z)) y := by
  obtain ⟨G, hG, hGf⟩ := hf F E T
  have hopen := isOpen_forall_pos (E := E)
  refine ((hG.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)).congr_of_eventuallyEq
    ?_
  filter_upwards [hopen.mem_nhds hy] with z hz
  rw [hGf, hinv z hz]

/-- **Mondello's bracket on decorated space.**  For a map `Φ` to smooth functions that
sends generators to the lambda lengths of a triangulation, Mondello's bracket of two values is
`c` times the value of the bracket as soon as this holds for the generators, when every element
has a generated multiplier that vanishes nowhere and brings it into the generated elements. -/
theorem mondelloBracket_eq_of_decorated {S : Type*} [TopologicalSpace S] {Sbar : Type*}
    [TopologicalSpace Sbar] {j : S → Sbar} {g₀ n : ℕ} (hS : Surface.IsPuncturedSurface j g₀ n)
    {F E : Type} [Fintype F] [Fintype E] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E) {C : Type*} [AddCommGroup C] {mul br : C → C → C}
    {Φ : C →+ DecoratedSpace j → ℂ} (hmul : ∀ a b, Φ (mul a b) = Φ a * Φ b)
    (hsmooth : ∀ a, DecoratedSpace.IsSmooth (Φ a))
    (hbadd : ∀ a a' b, br (a + a') b = br a b + br a' b) (hanti : ∀ a b, br b a = -br a b)
    (hleib : ∀ a a' b, br (mul a a') b = mul (br a b) a' + mul a (br a' b))
    {sc : ℂ → C → C} {one : C} (hone : Φ one = 1) (hsc : ∀ z a, Φ (sc z a) = z • Φ a)
    (hbsc : ∀ z a b, br (sc z a) b = sc z (br a b)) (hbone : ∀ b, br one b = 0)
    {g : E → C}
    (hg : ∀ e x, Φ (g e) x =
      ((Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) : ℝ) : ℂ))
    {c : ℂ}
    (hgen : ∀ e e' x, mondelloBracket T
      (fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
      (fun z => (z e : ℂ)) (fun z => (z e' : ℂ)) = c * Φ (br (g e) (g e')) x)
    (hden : ∀ a, ∃ d, IsGenerated mul sc one g d ∧ IsGenerated mul sc one g (mul d a) ∧
      ∀ x, Φ d x ≠ 0)
    {a b : C} {Ga Gb : (E → ℝ) → ℂ}
    (hGa : ∀ x, Φ a x = Ga fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
    (hGb : ∀ x, Φ b x = Gb fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
    (x : DecoratedSpace j) :
    mondelloBracket T (fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2)) Ga Gb =
      c * Φ (br a b) x := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  let inv : (E → ℝ) → DecoratedSpace j := fun z =>
    Ψ.symm fun e => if h : 0 < z e then ⟨z e, h⟩ else ⟨1, one_pos⟩
  have hinv : ∀ z : E → ℝ, (∀ e, 0 < z e) →
      (fun e => Real.exp (DecoratedSpace.signedLength (inv z) (T.edgeSet e) / 2)) = z :=
    fun z hz => funext fun e => by rw [← hΨ, Ψ.apply_symm_apply, dif_pos (hz e)]
  set y := fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2) with hy
  have hpos : ∀ i, 0 < y i := fun i => Real.exp_pos _
  have hx : inv y = x := Ψ.injective (funext fun e => Subtype.ext (by
    rw [hΨ, hΨ]
    exact congr_fun (hinv y hpos) e))
  let Φ' : C →+ (E → ℝ) → ℂ :=
    { toFun := fun a z => Φ a (inv z)
      map_zero' := by ext z; simp
      map_add' := fun a b => by ext z; simp }
  have hopen := isOpen_forall_pos (E := E)
  -- near `y` two representatives of one element are equal
  have hrep : ∀ {a : C} {G : (E → ℝ) → ℂ},
      (∀ x, Φ a x = G fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2)) →
      Φ' a =ᶠ[𝓝 y] G := fun {a G} hG => by
    filter_upwards [hopen.mem_nhds hpos] with z hz
    change Φ a (inv z) = G z
    rw [hG, hinv z hz]
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  have hdiff : ∀ a, DifferentiableAt ℝ (Φ' a) y := fun a =>
    differentiableAt_of_isSmooth hinv (hsmooth a) hpos
  have hmul' : ∀ a b, Φ' (mul a b) = Φ' a * Φ' b := fun a b =>
    funext fun z => congr_fun (hmul a b) (inv z)
  have h := mondelloBracket_eq_of_den T (y := y) (c := c) (Φ := Φ') hmul' hdiff hanti hleib
    (A := {a | IsGenerated mul sc one g a}) (fun a ha b hb =>
      mondelloBracket_eq_of_generators T hmul' hdiff hbadd hanti hleib
        (funext fun z => congr_fun hone (inv z)) (fun z a => funext fun w => congr_fun (hsc z a) _)
        hbsc hbone (fun e e' => by
          rw [hβ, (hrep (G := fun z => (z e : ℂ)) (hg e)).fderiv_eq,
            (hrep (G := fun z => (z e' : ℂ)) (hg e')).fderiv_eq, ← hβ, hgen e e' x]
          exact congrArg (fun w => c * Φ (br (g e) (g e')) w) hx.symm) ha hb)
    (fun a => by
      obtain ⟨d, h1, h2, h3⟩ := hden a
      exact ⟨d, h1, h2, h3 _⟩) a b
  rw [hβ, ← (hrep hGa).fderiv_eq, ← (hrep hGb).fderiv_eq, ← hβ, h]
  exact congrArg (fun w => c * Φ (br a b) w) hx

end Skein.RogerYang
