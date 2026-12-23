import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Curves with the same derivatives at a parameter

Agreement of two smooth curves in the derivatives of order below `n` survives composition with
smooth maps and changes of the parameter.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The two curves have the same derivatives of order below `n` at zero. -/
def AgreeToOrder (n : ℕ) (c d : ℝ → E) : Prop :=
  ∀ j < n, iteratedDeriv j c 0 = iteratedDeriv j d 0

namespace AgreeToOrder

variable {n : ℕ} {c d e : ℝ → E}

/-- Agreement is reflexive. -/
lemma refl (n : ℕ) (c : ℝ → E) : AgreeToOrder n c c := fun _ _ => rfl

/-- Agreement is symmetric. -/
lemma symm (h : AgreeToOrder n c d) : AgreeToOrder n d c := fun j hj => (h j hj).symm

/-- Agreement is transitive. -/
lemma trans (h : AgreeToOrder n c d) (h' : AgreeToOrder n d e) : AgreeToOrder n c e :=
  fun j hj => (h j hj).trans (h' j hj)

/-- Agreement to some order gives agreement to any lower one. -/
lemma mono {m : ℕ} (h : AgreeToOrder n c d) (hm : m ≤ n) : AgreeToOrder m c d :=
  fun j hj => h j (hj.trans_le hm)

/-- Equal germs agree to all orders. -/
lemma of_eventuallyEq (h : c =ᶠ[𝓝 0] d) : AgreeToOrder n c d := fun j _ => h.iteratedDeriv_eq j

/-- Agreement to order `n + 1` is equality of values and agreement of the derivatives. -/
lemma succ_iff : AgreeToOrder (n + 1) c d ↔ c 0 = d 0 ∧ AgreeToOrder n (deriv c) (deriv d) := by
  constructor
  · refine fun h => ⟨by simpa using h 0 (Nat.succ_pos n), fun j hj => ?_⟩
    simpa only [iteratedDeriv_succ'] using h (j + 1) (Nat.succ_lt_succ hj)
  · rintro ⟨h₀, h₁⟩ (_ | j) hj
    · simpa using h₀
    · simpa only [iteratedDeriv_succ'] using h₁ j (Nat.lt_of_succ_lt_succ hj)

/-- The derivative of a smooth germ is smooth. -/
lemma contDiffAt_deriv {a : ℝ → E} {t : ℝ} (ha : ContDiffAt ℝ ∞ a t) :
    ContDiffAt ℝ ∞ (deriv a) t := by
  have h : deriv a = fun s => fderiv ℝ a s 1 := funext fun s => fderiv_apply_one_eq_deriv.symm
  rw [h]
  exact (ha.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- Pairs agree where both parts do. -/
lemma prodMk {c' d' : ℝ → F} (h : AgreeToOrder n c d) (h' : AgreeToOrder n c' d')
    (hc : ContDiffAt ℝ ∞ c 0) (hd : ContDiffAt ℝ ∞ d 0) (hc' : ContDiffAt ℝ ∞ c' 0)
    (hd' : ContDiffAt ℝ ∞ d' 0) :
    AgreeToOrder n (fun s => (c s, c' s)) fun s => (d s, d' s) := by
  induction n generalizing c d c' d' with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := succ_iff.1 h
    obtain ⟨h₀', h₁'⟩ := succ_iff.1 h'
    refine succ_iff.2 ⟨by rw [h₀, h₀'], ?_⟩
    have e : ∀ {a : ℝ → E} {b : ℝ → F}, ContDiffAt ℝ ∞ a 0 → ContDiffAt ℝ ∞ b 0 →
        deriv (fun s => (a s, b s)) =ᶠ[𝓝 0] fun s => (deriv a s, deriv b s) := fun ha hb => by
      filter_upwards [(ha.of_le (m := 1) (by simp)).eventually (by simp),
        (hb.of_le (m := 1) (by simp)).eventually (by simp)] with s h₁ h₂
      exact ((h₁.differentiableAt (by simp)).hasDerivAt.prodMk
        (h₂.differentiableAt (by simp)).hasDerivAt).deriv
    exact ((of_eventuallyEq (e hc hc')).trans (ih h₁ h₁' (contDiffAt_deriv hc) (contDiffAt_deriv hd)
      (contDiffAt_deriv hc') (contDiffAt_deriv hd'))).trans (of_eventuallyEq (e hd hd').symm)

/-- A smooth map keeps agreement. -/
lemma comp_left {f : E → F} (hf : ContDiffAt ℝ ∞ f (c 0)) (h : AgreeToOrder n c d)
    (hc : ContDiffAt ℝ ∞ c 0) (hd : ContDiffAt ℝ ∞ d 0) :
    AgreeToOrder n (fun s => f (c s)) fun s => f (d s) := by
  induction n generalizing E c d f with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := succ_iff.1 h
    refine succ_iff.2 ⟨by rw [h₀], ?_⟩
    let G : E × E → F := fun q => fderiv ℝ f q.1 q.2
    have hG : ∀ v, ContDiffAt ℝ ∞ G (c 0, v) := fun v =>
      ((hf.fderiv_right (by simp)).comp (c 0, v) contDiffAt_fst).clm_apply contDiffAt_snd
    have e : ∀ {a : ℝ → E}, ContDiffAt ℝ ∞ a 0 → a 0 = c 0 →
        deriv (fun s => f (a s)) =ᶠ[𝓝 0] fun s => G (a s, deriv a s) := fun {a} ha h => by
      have hf' : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ 1 f (a s) :=
        ha.continuousAt.eventually (h ▸ (hf.of_le (m := 1) (by simp)).eventually (by simp))
      filter_upwards [hf', (ha.of_le (m := 1) (by simp)).eventually (by simp)] with s h₁ h₂
      exact ((h₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        (h₂.differentiableAt (by simp)).hasDerivAt).deriv
    refine ((of_eventuallyEq (e hc rfl)).trans ?_).trans (of_eventuallyEq (e hd h₀.symm).symm)
    exact ih (f := G) (hG _)
      (prodMk (fun j hj => h j (hj.trans (Nat.lt_succ_self n))) h₁ hc hd (contDiffAt_deriv hc)
        (contDiffAt_deriv hd))
      (hc.prodMk (contDiffAt_deriv hc)) (hd.prodMk (contDiffAt_deriv hd))

/-- A change of the parameter that fixes zero keeps agreement. -/
lemma comp_right {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ 0) (hρ0 : ρ 0 = 0) (h : AgreeToOrder n c d)
    (hc : ContDiffAt ℝ ∞ c 0) (hd : ContDiffAt ℝ ∞ d 0) :
    AgreeToOrder n (fun s => c (ρ s)) fun s => d (ρ s) := by
  induction n generalizing c d with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := succ_iff.1 h
    refine succ_iff.2 ⟨by rw [hρ0, h₀], ?_⟩
    have e : ∀ {a : ℝ → E}, ContDiffAt ℝ ∞ a 0 →
        deriv (fun s => a (ρ s)) =ᶠ[𝓝 0] fun s => deriv ρ s • deriv a (ρ s) := fun {a} ha => by
      have ha' : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ 1 a (ρ s) :=
        hρ.continuousAt.eventually (hρ0.symm ▸ (ha.of_le (m := 1) (by simp)).eventually (by simp))
      filter_upwards [ha', (hρ.of_le (m := 1) (by simp)).eventually (by simp)] with s h₁ h₂
      exact ((h₁.differentiableAt (by simp)).hasDerivAt.scomp s
        (h₂.differentiableAt (by simp)).hasDerivAt).deriv
    have sm : ∀ {a : ℝ → E}, ContDiffAt ℝ ∞ a 0 → ContDiffAt ℝ ∞ (fun s => deriv a (ρ s)) 0 :=
      fun {a} ha => by
        have h : ContDiffAt ℝ ∞ (deriv a) (ρ 0) := by rw [hρ0]; exact contDiffAt_deriv ha
        exact h.comp (0 : ℝ) hρ
    refine ((of_eventuallyEq (e hc)).trans ?_).trans (of_eventuallyEq (e hd).symm)
    exact comp_left (f := fun q : ℝ × E => q.1 • q.2) (contDiffAt_fst.smul contDiffAt_snd)
      (prodMk (refl n (deriv ρ)) (ih h₁ (contDiffAt_deriv hc) (contDiffAt_deriv hd))
        (contDiffAt_deriv hρ) (contDiffAt_deriv hρ) (sm hc) (sm hd))
      ((contDiffAt_deriv hρ).prodMk (sm hc)) ((contDiffAt_deriv hρ).prodMk (sm hd))

/-- Agreement with a constant is vanishing of the derivatives. -/
lemma const_iff {v : E} : AgreeToOrder (n + 1) c (fun _ => v) ↔
    c 0 = v ∧ ∀ j, 1 ≤ j → j ≤ n → iteratedDeriv j c 0 = 0 := by
  refine ⟨fun h => ⟨by simpa using h 0 (Nat.succ_pos n), fun j h1 hn => ?_⟩,
    fun h j hj => ?_⟩
  · simpa [iteratedDeriv_const, Nat.one_le_iff_ne_zero.1 h1] using h j (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | h1
    · simpa using h.1
    · simpa [iteratedDeriv_const, h1.ne'] using h.2 j h1 (by omega)

/-- A smooth curve agrees to order four with its cubic Taylor polynomial. -/
lemma taylorThree (c : ℝ → E) :
    AgreeToOrder 4 c fun s => c 0 + s • deriv c 0 + ((1 / 2 : ℝ) * s ^ 2) • iteratedDeriv 2 c 0 +
      ((1 / 6 : ℝ) * s ^ 3) • iteratedDeriv 3 c 0 := by
  have d₃ : ∀ a v w x : E, deriv (fun s : ℝ => a + s • v + ((1 / 2 : ℝ) * s ^ 2) • w +
      ((1 / 6 : ℝ) * s ^ 3) • x) = fun s => v + s • w + ((1 / 2 : ℝ) * s ^ 2) • x := by
    intro a v w x
    funext s
    refine ((((((hasDerivAt_id s).smul_const v).const_add a).add
      ((((hasDerivAt_id s).pow 2).const_mul (1 / 2 : ℝ)).smul_const w)).add
      ((((hasDerivAt_id s).pow 3).const_mul (1 / 6 : ℝ)).smul_const x))).deriv.trans ?_
    simp [← mul_assoc]
    ring_nf
  have d₂ : ∀ v w x : E, deriv (fun s : ℝ => v + s • w + ((1 / 2 : ℝ) * s ^ 2) • x) =
      fun s => w + s • x := by
    intro v w x
    funext s
    refine (((((hasDerivAt_id s).smul_const w).const_add v).add
      ((((hasDerivAt_id s).pow 2).const_mul (1 / 2 : ℝ)).smul_const x))).deriv.trans ?_
    simp
  have d₁ : ∀ w x : E, deriv (fun s : ℝ => w + s • x) = fun _ => x := fun w x => funext fun s =>
    (((hasDerivAt_id s).smul_const x).const_add w).deriv.trans (one_smul ℝ x)
  refine succ_iff.2 ⟨by simp, ?_⟩
  rw [d₃]
  refine succ_iff.2 ⟨by simp, ?_⟩
  rw [d₂]
  refine succ_iff.2 ⟨by simp [iteratedDeriv_succ], ?_⟩
  rw [d₁]
  refine succ_iff.2 ⟨?_, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  simp [iteratedDeriv_succ]

end AgreeToOrder

/-- A regular real germ has a smooth inverse germ. -/
lemma exists_inverse_germ {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ ∞ f a) (h : deriv f a ≠ 0) :
    ∃ ρ : ℝ → ℝ, ContDiffAt ℝ ∞ ρ (f a) ∧ ρ (f a) = a ∧ deriv ρ (f a) ≠ 0 ∧
      ∀ᶠ s in 𝓝 (f a), f (ρ s) = s := by
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h) : ℝ ≃L[ℝ] ℝ) :
      ℝ →L[ℝ] ℝ) a := by
    have h' := (hf.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    exact h'.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  let P := hf.toOpenPartialHomeomorph f hd (by simp)
  have hP : ⇑P = f := rfl
  have ht : f a ∈ P.target := hf.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hs : a ∈ P.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hρ0 : P.symm (f a) = a := P.left_inv hs
  have hev : ∀ᶠ s in 𝓝 (f a), f (P.symm s) = s :=
    (P.eventually_right_inverse ht).mono fun s hs => hs
  refine ⟨P.symm, hf.to_localInverse hd (by simp), hρ0, fun h0 => ?_, hev⟩
  have hρ : HasDerivAt P.symm (deriv P.symm (f a)) (f a) :=
    ((hf.to_localInverse hd (by simp)).differentiableAt (by simp)).hasDerivAt
  have h1 : HasDerivAt (fun s => f (P.symm s)) (deriv f a * deriv P.symm (f a)) (f a) :=
    (hf.differentiableAt (by simp)).hasDerivAt.comp_of_eq (f a) hρ hρ0.symm
  have h2 := (h1.congr_of_eventuallyEq (hev.mono fun s hs => hs.symm)).unique (hasDerivAt_id _)
  simp [h0] at h2

end Canon

end
