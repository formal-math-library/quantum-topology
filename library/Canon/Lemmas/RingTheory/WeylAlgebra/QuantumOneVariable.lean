import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.Ring

/-!
# The q-Weyl algebra in one variable: size and faithful modules

Facts about `A_1 = QWeylAlgebra K p (Fin 1)` over a field that need no further definition:

* the ordered monomials `Q^a E^b` are linearly independent, through the representation on
  `(ℕ × ℕ) →₀ K`, so the zero ideal has homological dimension at least `2`
  (`two_le_homologicalDimension_bot`);
* for `p` not a root of unity, no nonzero operator annihilates the function `n ↦ e_n` with values
  in `ℕ →₀ K` (`annihilatorIdeal_single_eq_bot`), nor its analogue on `ℤ`
  (`annihilatorIdeal_int_single_eq_bot`); so the actions on functions are faithful there
  (`ker_actNat_finsupp`, `ker_actInt_finsupp`).
-/

noncomputable section

namespace QWeylAlgebra

namespace OneVariable

variable {K : Type*} [Field K] {p : Kˣ}

/-- `Q` on `(ℕ × ℕ) →₀ K`: `e_{i,j} ↦ e_{i+1,j}`. -/
def qOp : Module.End K ((ℕ × ℕ) →₀ K) :=
  Finsupp.linearCombination K fun x => Finsupp.single (x.1 + 1, x.2) 1

/-- `E` on `(ℕ × ℕ) →₀ K`: `e_{i,j} ↦ p^i e_{i,j+1}`. -/
def eOp (p : Kˣ) : Module.End K ((ℕ × ℕ) →₀ K) :=
  Finsupp.linearCombination K fun x => ((p ^ x.1 : Kˣ) : K) • Finsupp.single (x.1, x.2 + 1) 1

/-- The faithful representation of `A_1` on `(ℕ × ℕ) →₀ K`. -/
def rep (p : Kˣ) : QWeylAlgebra K p (Fin 1) →ₐ[K] Module.End K ((ℕ × ℕ) →₀ K) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim (fun _ => qOp) (fun _ => eOp p)),
    fun _ _ h => by
      induction h with
      | QQ i j => obtain rfl := Subsingleton.elim i j; rfl
      | EE i j => obtain rfl := Subsingleton.elim i j; rfl
      | QE i j h => exact absurd (Subsingleton.elim i j) h
      | EQ i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
          AlgHom.commutes]
        refine Finsupp.lhom_ext fun x c => ?_
        simp [qOp, eOp, Finsupp.smul_single, pow_succ, mul_comm, mul_left_comm]⟩

/-- `Q` acts through `rep` as `qOp`. -/
theorem rep_Q (p : Kˣ) : rep p (Q 0) = qOp := by
  simp [rep, Q]

/-- `E` acts through `rep` as `eOp`. -/
theorem rep_E (p : Kˣ) : rep p (E 0) = eOp p := by
  simp [rep, E]

/-- The ordered monomial `Q^a E^b` sends `e_{0,0}` to `e_{a,b}`. -/
theorem rep_monomial (p : Kˣ) (a b : ℕ) :
    rep p (Q 0 ^ a * E 0 ^ b) (Finsupp.single (0, 0) 1) = Finsupp.single (a, b) 1 := by
  have hE : ∀ b, rep p (E 0 ^ b) (Finsupp.single (0, 0) 1) = Finsupp.single (0, b) 1 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_E]
      simp [eOp]
  have hQ : ∀ a b, rep p (Q 0 ^ a) (Finsupp.single (0, b) 1) = Finsupp.single (a, b) 1 := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_Q]
      simp [qOp]
  rw [map_mul, Module.End.mul_apply, hE, hQ]

/-- The ordered monomials `Q^a E^b` of `A_1` are linearly independent, for every unit `p`. -/
theorem linearIndependent_monomial (p : Kˣ) :
    LinearIndependent K fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1)) := by
  refine LinearIndependent.of_comp ((LinearMap.applyₗ (Finsupp.single (0, 0) 1)).comp
    (rep p).toLinearMap) ?_
  have : ((LinearMap.applyₗ (Finsupp.single (0, 0) 1)).comp (rep p).toLinearMap ∘
      fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1))) =
      fun x => Finsupp.single x 1 := by
    funext x; exact rep_monomial p x.1 x.2
  rw [this]
  exact Finsupp.linearIndependent_single_one K (ℕ × ℕ)

/-- Every step of the degree filtration of `A_1` is finite-dimensional. -/
theorem fg_degFiltration (m : ℕ) :
    (degFiltration (p := p) (ι := Fin 1) m).FG := by
  refine Submodule.FG.pow (Submodule.FG.sup ?_ ?_) m
  · rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
  · exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

/-- `Q^a E^b` with `a, b ≤ k` lies in the step `2k` of the degree filtration. -/
theorem mem_degFiltration (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    (Q 0 ^ a * E 0 ^ b : QWeylAlgebra K p (Fin 1)) ∈ degFiltration (2 * k) := by
  set S : Submodule K (QWeylAlgebra K p (Fin 1)) := 1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E)
  have hQ : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
  have hE : (E 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
  have h1 : ∀ c, (1 : QWeylAlgebra K p (Fin 1)) ∈ S ^ c := fun c => by
    simpa using Submodule.pow_mem_pow S
      (Submodule.mem_sup_left (Submodule.one_le.1 le_rfl) : (1 : QWeylAlgebra K p (Fin 1)) ∈ S) c
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow S hQ a)
    (Submodule.pow_mem_pow S hE b)) (h1 (2 * k - (a + b)))
  rw [mul_one, ← pow_add, ← pow_add, Nat.add_sub_cancel' (by omega)] at this
  exact this

/-- The step `2k` of the degree filtration of `A_1` has dimension at least `(k + 1)^2`. -/
theorem le_finrank (k : ℕ) :
    (k + 1) ^ 2 ≤ Module.finrank K ((degFiltration (p := p) (ι := Fin 1) (2 * k)).map
      ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ) := by
  have hinj : Function.Injective
      ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; rfl
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm]
  have : Module.Finite K (degFiltration (p := p) (ι := Fin 1) (2 * k)) :=
    Module.Finite.iff_fg.2 (fg_degFiltration _)
  let v : Fin (k + 1) × Fin (k + 1) → degFiltration (p := p) (ι := Fin 1) (2 * k) :=
    fun x => ⟨Q 0 ^ (x.1 : ℕ) * E 0 ^ (x.2 : ℕ),
      mem_degFiltration k _ _ (Nat.lt_succ_iff.1 x.1.2) (Nat.lt_succ_iff.1 x.2.2)⟩
  have hv : LinearIndependent K v := by
    refine LinearIndependent.of_comp (Submodule.subtype _) ?_
    have hc : (Submodule.subtype _ ∘ v) = (fun x : ℕ × ℕ =>
        (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1))) ∘
          (fun x : Fin (k + 1) × Fin (k + 1) => ((x.1 : ℕ), (x.2 : ℕ))) := rfl
    rw [hc]
    refine (linearIndependent_monomial p).comp _ (fun x y h => ?_)
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  simpa [sq] using hv.fintype_card_le_finrank

/-- `d(A_1) ≥ 2`: the Hilbert function of `A_1` grows at least quadratically. -/
theorem two_le_homologicalDimension_bot :
    (2 : WithBot ℕ∞) ≤ homologicalDimension (⊥ : Ideal (QWeylAlgebra K p (Fin 1))) := by
  refine le_iInf₂ fun P hP => ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
  by_contra hlt
  have hdeg : P.degree ≤ 1 := by
    rcases hd : P.degree with _ | n
    · exact bot_le
    · rw [hd] at hlt
      have : ¬ 2 ≤ n := fun h2 => hlt (by
        change ((2 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞)
        exact WithBot.coe_le_coe.2 (Nat.cast_le.2 h2))
      exact WithBot.coe_le_coe.2 (by omega)
  rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg] at hN
  set a := P.coeff 1
  set b := P.coeff 0
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |a| + |b| + N)
  have hkN : N ≤ 2 * k := by
    have : (N : ℚ) < k := by linarith [abs_nonneg a, abs_nonneg b]
    exact_mod_cast (show (N : ℚ) ≤ 2 * k by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])
  have h := hN (2 * k) hkN
  have hle := le_finrank (p := p) k
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  push_cast at h
  have hle' : ((k + 1 : ℕ) : ℚ) ^ 2 ≤ a * (2 * k) + b := by
    rw [← h]; push_cast; exact_mod_cast hle
  push_cast at hle' hk
  have h1 : a * (2 * k) ≤ |a| * (2 * k) := by
    exact mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
  have h2 : b ≤ |b| := le_abs_self b
  have hk0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- For `ι = Fin 1` and a unit `p` that is not a root of unity, the function
`f : ℕ → (ℕ →₀ K)`, `f(n) = e_n`, has recursion ideal `I_f = 0`: no nonzero operator of `A_1`
annihilates it. -/
theorem annihilatorIdeal_single_eq_bot (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    annihilatorIdeal (actNat (q := p) (ℕ →₀ K))
      (fun n : Fin 1 → ℕ => Finsupp.single (n 0) (1 : K)) = ⊥ := by
  have hrel : QWeylAlgebra.Rel K p (Fin 1)
      (FreeAlgebra.ι K (.inr 0) * FreeAlgebra.ι K (.inl 0))
      (algebraMap K _ (p : K) * (FreeAlgebra.ι K (.inl 0) * FreeAlgebra.ι K (.inr 0))) :=
    QWeylAlgebra.Rel.EQ 0
  have hEQ : (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 =
      algebraMap K (QWeylAlgebra K p (Fin 1)) (p : K) * (Q 0 * E 0) := by
    have h := RingQuot.mkAlgHom_rel K hrel
    rw [map_mul, map_mul, map_mul, AlgHom.commutes] at h
    exact h
  have hEQa : ∀ a : ℕ, (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 ^ a =
      algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) * (Q 0 ^ a * E 0) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      calc (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 ^ (a + 1) = (E 0 * Q 0 ^ a) * Q 0 := by
            rw [pow_succ, mul_assoc]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) * (Q 0 ^ a * (E 0 * Q 0)) := by
            rw [ih, mul_assoc, mul_assoc]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) *
              (Q 0 ^ a * (algebraMap K (QWeylAlgebra K p (Fin 1)) (p : K) * (Q 0 * E 0))) := by
            rw [hEQ]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ (a + 1)) *
              (Q 0 ^ (a + 1) * E 0) := by
            rw [← mul_assoc (Q 0 ^ a), ← Algebra.commutes, pow_succ, pow_succ, map_mul]
            simp only [mul_assoc]
  let mono : (Σ _ : ℕ, ℕ) → QWeylAlgebra K p (Fin 1) := fun x => Q 0 ^ x.2 * E 0 ^ x.1
  let W : Submodule K (QWeylAlgebra K p (Fin 1)) := Submodule.span K (Set.range mono)
  have hQW : ∀ w ∈ W, (Q 0 : QWeylAlgebra K p (Fin 1)) * w ∈ W := by
    intro w hw
    have hle : W ≤ W.comap (LinearMap.mulLeft K (Q 0 : QWeylAlgebra K p (Fin 1))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨⟨b, a⟩, rfl⟩
        show (Q 0 : QWeylAlgebra K p (Fin 1)) * (Q 0 ^ a * E 0 ^ b) ∈ W
        rw [← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨⟨b, a + 1⟩, rfl⟩)
    exact hle hw
  have hEW : ∀ w ∈ W, (E 0 : QWeylAlgebra K p (Fin 1)) * w ∈ W := by
    intro w hw
    have hle : W ≤ W.comap (LinearMap.mulLeft K (E 0 : QWeylAlgebra K p (Fin 1))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨⟨b, a⟩, rfl⟩
        show (E 0 : QWeylAlgebra K p (Fin 1)) * (Q 0 ^ a * E 0 ^ b) ∈ W
        rw [← mul_assoc, hEQa, mul_assoc, mul_assoc, ← pow_succ', ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b + 1, a⟩, rfl⟩))
    exact hle hw
  have hmul : ∀ P : QWeylAlgebra K p (Fin 1), ∀ w ∈ W, P * w ∈ W := by
    intro P
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K p (Fin 1)) P
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro w hw
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hw
    | grade1 g =>
      intro w hw
      rcases g with i | i
      · obtain rfl := Subsingleton.elim i 0
        exact hQW w hw
      · obtain rfl := Subsingleton.elim i 0
        exact hEW w hw
    | mul a b ha hb =>
      intro w hw
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hw)
    | add a b ha hb =>
      intro w hw
      rw [map_add, add_mul]
      exact add_mem (ha _ hw) (hb _ hw)
  have hall : ∀ P : QWeylAlgebra K p (Fin 1), P ∈ W := by
    intro P
    have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ W :=
      Submodule.subset_span ⟨⟨0, 0⟩, by simp [mono]⟩
    simpa using hmul P 1 h1
  let h : ℕ → ℕ → (Fin 1 → ℕ) → (ℕ →₀ K) := fun a b n =>
    ((p : K) ^ a) ^ (n 0) • Finsupp.single (n 0 + b) 1
  have hQF : ∀ (F : (Fin 1 → ℕ) → (ℕ →₀ K)) (n : Fin 1 → ℕ),
      actNat (ℕ →₀ K) (Q 0 : QWeylAlgebra K p (Fin 1)) F n = ((p ^ n 0 : Kˣ) : K) • F n := by
    intro F n
    simp [actNat, actOn, Q, ops]
  have hEF : ∀ (F : (Fin 1 → ℕ) → (ℕ →₀ K)) (n : Fin 1 → ℕ),
      actNat (ℕ →₀ K) (E 0 : QWeylAlgebra K p (Fin 1)) F n = F (n + Pi.single 0 1) := by
    intro F n
    simp [actNat, actOn, E, ops]
  have hEb : ∀ b : ℕ, actNat (ℕ →₀ K) ((E 0 : QWeylAlgebra K p (Fin 1)) ^ b)
      (fun n : Fin 1 → ℕ => Finsupp.single (n 0) (1 : K)) = h 0 b := by
    intro b
    induction b with
    | zero =>
      funext n
      simp [h]
    | succ b ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih]
      funext n
      rw [hEF]
      simp only [h, pow_zero, one_pow, one_smul, Pi.add_apply, Pi.single_eq_same]
      congr 1
      omega
  have hQa : ∀ a b : ℕ,
      actNat (ℕ →₀ K) ((Q 0 : QWeylAlgebra K p (Fin 1)) ^ a) (h 0 b) = h a b := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih]
      funext n
      rw [hQF]
      simp only [h, smul_smul, Units.val_pow_eq_pow_val]
      congr 1
      ring
  let ev : QWeylAlgebra K p (Fin 1) →ₗ[K] ((Fin 1 → ℕ) → (ℕ →₀ K)) :=
    (LinearMap.applyₗ (fun n : Fin 1 → ℕ => Finsupp.single (n 0) (1 : K))).comp
      (actNat (q := p) (ℕ →₀ K)).toLinearMap
  have hevmono : ∀ x, ev (mono x) = h x.2 x.1 := by
    rintro ⟨b, a⟩
    show actNat (ℕ →₀ K) (Q 0 ^ a * E 0 ^ b) (fun n : Fin 1 → ℕ => Finsupp.single (n 0) (1 : K)) =
      h a b
    rw [map_mul, Module.End.mul_apply, hEb, hQa]
  let g : ℕ → (Fin 1 → ℕ) → K := fun a n => ((p : K) ^ a) ^ (n 0)
  have hinjp : Function.Injective fun n : ℕ => p ^ n :=
    injective_pow_iff_not_isOfFinOrder.2 fun hfin => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact hp n hn h1
  let χ : ℕ → (Multiplicative ℕ →* K) := fun a => powersHom K ((p : K) ^ a)
  have hχ : Function.Injective χ := by
    intro a b hab
    have h1 := DFunLike.congr_fun hab (Multiplicative.ofAdd 1)
    have h2 : (p : K) ^ a = (p : K) ^ b := by simpa [χ] using h1
    apply hinjp
    ext
    simpa using h2
  have hind : LinearIndependent K g := by
    have hlin := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp χ hχ
    let φ : (Multiplicative ℕ → K) →ₗ[K] ((Fin 1 → ℕ) → K) :=
      LinearMap.funLeft K K (fun n : Fin 1 → ℕ => Multiplicative.ofAdd (n 0))
    have hφ : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.2
      (LinearMap.funLeft_injective_of_surjective _ _
        (fun n : Fin 1 → ℕ => Multiplicative.ofAdd (n 0))
        (fun k => ⟨fun _ => Multiplicative.toAdd k, rfl⟩))
    have h3 := hlin.map' φ hφ
    have hg : g = ⇑φ ∘ (fun f : Multiplicative ℕ →* K => (f : Multiplicative ℕ → K)) ∘ χ := by
      funext a n
      simp [g, φ, χ, LinearMap.funLeft_apply]
    rw [hg]
    exact h3
  let L : ((Fin 1 → ℕ) → (ℕ →₀ K)) →ₗ[K] (ℕ → (Fin 1 → ℕ) → K) :=
    { toFun := fun F b n => F n (n 0 + b)
      map_add' := fun F G => by
        funext b n
        simp
      map_smul' := fun c F => by
        funext b n
        simp }
  have hLi : LinearIndependent K (fun x : (Σ _ : ℕ, ℕ) => Pi.single x.1 (g x.2) :
      (Σ _ : ℕ, ℕ) → ℕ → (Fin 1 → ℕ) → K) :=
    Pi.linearIndependent_single (fun _ a => g a) (fun _ => hind)
  have hcomp : (L ∘ ev ∘ mono) = fun x : (Σ _ : ℕ, ℕ) => Pi.single x.1 (g x.2) := by
    funext x b n
    simp only [Function.comp_apply, hevmono]
    show h x.2 x.1 n (n 0 + b) = (Pi.single x.1 (g x.2) : ℕ → (Fin 1 → ℕ) → K) b n
    simp only [h, g, Finsupp.smul_apply, Finsupp.single_apply, add_right_inj, Pi.single_apply,
      smul_eq_mul]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hevli : LinearIndependent K (ev ∘ mono) :=
    LinearIndependent.of_comp L (by rw [← Function.comp_assoc] at hcomp ⊢; rw [hcomp]; exact hLi)
  refine eq_bot_iff.2 fun P hP => ?_
  have hevP : ev P = 0 := hP
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hall P)
  rw [Submodule.mem_bot, ← hc]
  have hc0 : c = 0 := by
    refine linearIndependent_iff.1 hevli c ?_
    rw [Finsupp.linearCombination_apply, ← hevP, ← hc, map_finsuppSum]
    simp [Finsupp.sum, map_smul]
  simp [hc0]

/-- For `ι = Fin 1` and a unit `p` that is not a root of unity, the function
`f : ℤ → (ℤ →₀ K)`, `f(n) = e_n`, has recursion ideal `I_f = 0` for the action of `A_1` on
functions on `ℤ` (through the q-torus algebra): no nonzero operator of `A_1` annihilates it. -/
theorem annihilatorIdeal_int_single_eq_bot (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    annihilatorIdeal (actInt (q := p) (ℤ →₀ K))
      (fun n : Fin 1 → ℤ => Finsupp.single (n 0) (1 : K)) = ⊥ := by
  have hrel : QWeylAlgebra.Rel K p (Fin 1)
      (FreeAlgebra.ι K (.inr 0) * FreeAlgebra.ι K (.inl 0))
      (algebraMap K _ (p : K) * (FreeAlgebra.ι K (.inl 0) * FreeAlgebra.ι K (.inr 0))) :=
    QWeylAlgebra.Rel.EQ 0
  have hEQ : (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 =
      algebraMap K (QWeylAlgebra K p (Fin 1)) (p : K) * (Q 0 * E 0) := by
    have h := RingQuot.mkAlgHom_rel K hrel
    rw [map_mul, map_mul, map_mul, AlgHom.commutes] at h
    exact h
  have hEQa : ∀ a : ℕ, (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 ^ a =
      algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) * (Q 0 ^ a * E 0) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      calc (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 ^ (a + 1) = (E 0 * Q 0 ^ a) * Q 0 := by
            rw [pow_succ, mul_assoc]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) * (Q 0 ^ a * (E 0 * Q 0)) := by
            rw [ih, mul_assoc, mul_assoc]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ a) *
              (Q 0 ^ a * (algebraMap K (QWeylAlgebra K p (Fin 1)) (p : K) * (Q 0 * E 0))) := by
            rw [hEQ]
        _ = algebraMap K (QWeylAlgebra K p (Fin 1)) ((p : K) ^ (a + 1)) *
              (Q 0 ^ (a + 1) * E 0) := by
            rw [← mul_assoc (Q 0 ^ a), ← Algebra.commutes, pow_succ, pow_succ, map_mul]
            simp only [mul_assoc]
  let mono : (Σ _ : ℕ, ℕ) → QWeylAlgebra K p (Fin 1) := fun x => Q 0 ^ x.2 * E 0 ^ x.1
  let W : Submodule K (QWeylAlgebra K p (Fin 1)) := Submodule.span K (Set.range mono)
  have hQW : ∀ w ∈ W, (Q 0 : QWeylAlgebra K p (Fin 1)) * w ∈ W := by
    intro w hw
    have hle : W ≤ W.comap (LinearMap.mulLeft K (Q 0 : QWeylAlgebra K p (Fin 1))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨⟨b, a⟩, rfl⟩
        show (Q 0 : QWeylAlgebra K p (Fin 1)) * (Q 0 ^ a * E 0 ^ b) ∈ W
        rw [← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨⟨b, a + 1⟩, rfl⟩)
    exact hle hw
  have hEW : ∀ w ∈ W, (E 0 : QWeylAlgebra K p (Fin 1)) * w ∈ W := by
    intro w hw
    have hle : W ≤ W.comap (LinearMap.mulLeft K (E 0 : QWeylAlgebra K p (Fin 1))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨⟨b, a⟩, rfl⟩
        show (E 0 : QWeylAlgebra K p (Fin 1)) * (Q 0 ^ a * E 0 ^ b) ∈ W
        rw [← mul_assoc, hEQa, mul_assoc, mul_assoc, ← pow_succ', ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b + 1, a⟩, rfl⟩))
    exact hle hw
  have hmul : ∀ P : QWeylAlgebra K p (Fin 1), ∀ w ∈ W, P * w ∈ W := by
    intro P
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K p (Fin 1)) P
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro w hw
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hw
    | grade1 g =>
      intro w hw
      rcases g with i | i
      · obtain rfl := Subsingleton.elim i 0
        exact hQW w hw
      · obtain rfl := Subsingleton.elim i 0
        exact hEW w hw
    | mul a b ha hb =>
      intro w hw
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hw)
    | add a b ha hb =>
      intro w hw
      rw [map_add, add_mul]
      exact add_mem (ha _ hw) (hb _ hw)
  have hall : ∀ P : QWeylAlgebra K p (Fin 1), P ∈ W := by
    intro P
    have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ W :=
      Submodule.subset_span ⟨⟨0, 0⟩, by simp [mono]⟩
    simpa using hmul P 1 h1
  let h : ℕ → ℕ → (Fin 1 → ℤ) → (ℤ →₀ K) := fun a b n =>
    (((p ^ a) ^ (n 0) : Kˣ) : K) • Finsupp.single (n 0 + b) 1
  have hQF : ∀ (F : (Fin 1 → ℤ) → (ℤ →₀ K)) (n : Fin 1 → ℤ),
      actInt (ℤ →₀ K) (Q 0 : QWeylAlgebra K p (Fin 1)) F n = ((p ^ n 0 : Kˣ) : K) • F n := by
    intro F n
    simp only [actInt, AlgHom.coe_comp, Function.comp_apply, QWeylAlgebra.toQTorus, Q]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply, QTorusAlgebra.act]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [QTorusAlgebra.ops, ops]
  have hEF : ∀ (F : (Fin 1 → ℤ) → (ℤ →₀ K)) (n : Fin 1 → ℤ),
      actInt (ℤ →₀ K) (E 0 : QWeylAlgebra K p (Fin 1)) F n = F (n + Pi.single 0 1) := by
    intro F n
    simp only [actInt, AlgHom.coe_comp, Function.comp_apply, QWeylAlgebra.toQTorus, E]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply, QTorusAlgebra.act]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [QTorusAlgebra.ops, ops]
  have hEb : ∀ b : ℕ, actInt (ℤ →₀ K) ((E 0 : QWeylAlgebra K p (Fin 1)) ^ b)
      (fun n : Fin 1 → ℤ => Finsupp.single (n 0) (1 : K)) = h 0 b := by
    intro b
    induction b with
    | zero =>
      funext n
      simp [h]
    | succ b ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih]
      funext n
      rw [hEF]
      simp only [h, pow_zero, one_zpow, Units.val_one, one_smul, Pi.add_apply, Pi.single_eq_same]
      congr 1
      push_cast
      ring
  have hQa : ∀ a b : ℕ,
      actInt (ℤ →₀ K) ((Q 0 : QWeylAlgebra K p (Fin 1)) ^ a) (h 0 b) = h a b := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih]
      funext n
      rw [hQF]
      simp only [h, smul_smul, ← Units.val_mul]
      congr 2
      rw [pow_succ, mul_zpow, mul_comm]
  let ev : QWeylAlgebra K p (Fin 1) →ₗ[K] ((Fin 1 → ℤ) → (ℤ →₀ K)) :=
    (LinearMap.applyₗ (fun n : Fin 1 → ℤ => Finsupp.single (n 0) (1 : K))).comp
      (actInt (q := p) (ℤ →₀ K)).toLinearMap
  have hevmono : ∀ x, ev (mono x) = h x.2 x.1 := by
    rintro ⟨b, a⟩
    show actInt (ℤ →₀ K) (Q 0 ^ a * E 0 ^ b) (fun n : Fin 1 → ℤ => Finsupp.single (n 0) (1 : K)) =
      h a b
    rw [map_mul, Module.End.mul_apply, hEb, hQa]
  let g : ℕ → (Fin 1 → ℤ) → K := fun a n => (((p ^ a) ^ (n 0) : Kˣ) : K)
  have hinjp : Function.Injective fun n : ℕ => p ^ n :=
    injective_pow_iff_not_isOfFinOrder.2 fun hfin => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact hp n hn h1
  let χ : ℕ → (Multiplicative ℤ →* K) := fun a => (Units.coeHom K).comp (zpowersHom Kˣ (p ^ a))
  have hχ : Function.Injective χ := by
    intro a b hab
    have h1 := DFunLike.congr_fun hab (Multiplicative.ofAdd 1)
    have h2 : ((p ^ a : Kˣ) : K) = ((p ^ b : Kˣ) : K) := by simpa [χ] using h1
    exact hinjp (Units.ext h2)
  have hind : LinearIndependent K g := by
    have hlin := (linearIndependent_monoidHom (Multiplicative ℤ) K).comp χ hχ
    let φ : (Multiplicative ℤ → K) →ₗ[K] ((Fin 1 → ℤ) → K) :=
      LinearMap.funLeft K K (fun n : Fin 1 → ℤ => Multiplicative.ofAdd (n 0))
    have hφ : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.2
      (LinearMap.funLeft_injective_of_surjective _ _
        (fun n : Fin 1 → ℤ => Multiplicative.ofAdd (n 0))
        (fun k => ⟨fun _ => Multiplicative.toAdd k, rfl⟩))
    have h3 := hlin.map' φ hφ
    have hg : g = ⇑φ ∘ (fun f : Multiplicative ℤ →* K => (f : Multiplicative ℤ → K)) ∘ χ := by
      funext a n
      simp [g, φ, χ, LinearMap.funLeft_apply]
    rw [hg]
    exact h3
  let L : ((Fin 1 → ℤ) → (ℤ →₀ K)) →ₗ[K] (ℕ → (Fin 1 → ℤ) → K) :=
    { toFun := fun F b n => F n (n 0 + b)
      map_add' := fun F G => by
        funext b n
        simp
      map_smul' := fun c F => by
        funext b n
        simp }
  have hLi : LinearIndependent K (fun x : (Σ _ : ℕ, ℕ) => Pi.single x.1 (g x.2) :
      (Σ _ : ℕ, ℕ) → ℕ → (Fin 1 → ℤ) → K) :=
    Pi.linearIndependent_single (fun _ a => g a) (fun _ => hind)
  have hcomp : (L ∘ ev ∘ mono) = fun x : (Σ _ : ℕ, ℕ) => Pi.single x.1 (g x.2) := by
    funext x b n
    simp only [Function.comp_apply, hevmono]
    show h x.2 x.1 n (n 0 + b) = (Pi.single x.1 (g x.2) : ℕ → (Fin 1 → ℤ) → K) b n
    simp only [h, g, Finsupp.smul_apply, Finsupp.single_apply, add_right_inj, Nat.cast_inj,
      Pi.single_apply, smul_eq_mul]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hevli : LinearIndependent K (ev ∘ mono) :=
    LinearIndependent.of_comp L (by rw [← Function.comp_assoc] at hcomp ⊢; rw [hcomp]; exact hLi)
  refine eq_bot_iff.2 fun P hP => ?_
  have hevP : ev P = 0 := hP
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hall P)
  rw [Submodule.mem_bot, ← hc]
  have hc0 : c = 0 := by
    refine linearIndependent_iff.1 hevli c ?_
    rw [Finsupp.linearCombination_apply, ← hevP, ← hc, map_finsuppSum]
    simp [Finsupp.sum, map_smul]
  simp [hc0]

/-- For `p` not a root of unity the action of `A_1` on the functions `ℕ → (ℕ →₀ K)` is
faithful. -/
theorem ker_actNat_finsupp (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    RingHom.ker (actNat (q := p) (ι := Fin 1) (ℕ →₀ K)) = ⊥ :=
  eq_bot_iff.2 fun P hP => (annihilatorIdeal_single_eq_bot p hp).le
    (show actNat (ℕ →₀ K) P _ = 0 by rw [(RingHom.mem_ker).1 hP]; rfl)

/-- For `p` not a root of unity the action of `A_1` on the functions `ℤ → (ℤ →₀ K)` is
faithful. -/
theorem ker_actInt_finsupp (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    RingHom.ker (actInt (q := p) (ι := Fin 1) (ℤ →₀ K)) = ⊥ :=
  eq_bot_iff.2 fun P hP => (annihilatorIdeal_int_single_eq_bot p hp).le
    (show actInt (ℤ →₀ K) P _ = 0 by rw [(RingHom.mem_ker).1 hP]; rfl)

end OneVariable

end QWeylAlgebra
