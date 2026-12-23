/-
Invariants of the tensor powers of the seven-dimensional module are detected by functionals.
-/
import Canon.Lemmas.Skein.Spider.G2.Realization
import Canon.QuantumGroup.GenericParameterFact
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The contravariant form

The product of the squared lengths of the labels is a form on states for which `E_i` is adjoint to
`F_i K_i`.  With a conjugation of the scalars fixing `q`, an invariant vector therefore gives an
invariant functional, and over `ℂ(q)` this functional does not vanish at the vector, the squared
lengths being positive at positive values of `q`.  So every invariant is detected by a morphism to
the unit.

* `Skein.G2.formValue`: the squared length of a state.
* `Skein.G2.formValue_mul_act`: the adjointness.
* `Skein.G2.eq_zero_of_sum_formValue_eq_zero`: the form is anisotropic over `ℂ(q)`.
* `Skein.G2.eq_zero_of_forall_comp_eq_zero`: invariants are detected by functionals.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory TensorProduct

namespace Skein.G2

open PlanarWebSignature

/-- The squared length of a label. -/
def formWeight : Label → B2.Mono :=
  ![⟨1, 10, 0⟩, ⟨1, 9, 0⟩, ⟨1, 6, 0⟩, ⟨1, 4, 1⟩, ⟨1, 4, 0⟩, ⟨1, 1, 0⟩, 1]

/-- On one label `E_i` is adjoint to `F_i K_i`. -/
theorem formWeight_mul_raise : ∀ (i : Fin 2) (a b : Label),
    ((raise i a).filter fun p => p.2 = b).map (fun p => formWeight b * p.1) =
      ((lower i b).filter fun p => p.2 = a).map
        (fun p => formWeight a * ⟨1, torusExponent i b, 0⟩ * p.1) := by
  decide +kernel

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The squared length of a state. -/
def formValue (s : List Label) : K :=
  (s.map fun a => B2.Mono.eval q (formWeight a)).prod

omit hq in
/-- The coefficient of a combination of labels given by a list. -/
theorem sum_single_apply (l : List (B2.Mono × Label)) (b : Label) :
    (l.map fun p => Finsupp.single p.2 (B2.Mono.eval (K := K) q p.1)).sum b =
      ((l.filter fun p => p.2 = b).map fun p => B2.Mono.eval q p.1).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : p.2 = b <;> simp [h]

omit hq in
/-- A coefficient of a label in front of a combination of states. -/
theorem consLists_apply (u : Label →₀ K) (w : List Label →₀ K) (b : Label) (t : List Label) :
    StrandRealization.consLists K Label (u ⊗ₜ[K] w) (b :: t) = u b * w t := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => rw [add_tmul, map_add, Finsupp.add_apply, hu, hu', Finsupp.add_apply,
      add_mul]
  | single a c =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => rw [tmul_add, map_add, Finsupp.add_apply, hw, hw', Finsupp.add_apply,
        mul_add]
    | single s d =>
      classical
      rw [StrandRealization.consLists_single]
      simp only [Finsupp.single_apply, List.cons.injEq]
      split_ifs <;> simp_all

omit hq in
/-- A coefficient of a label in front of a combination of states at the empty state. -/
theorem consLists_apply_nil (z : (Label →₀ K) ⊗[K] (List Label →₀ K)) :
    StrandRealization.consLists K Label z [] = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | tmul u w =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => rw [add_tmul, map_add, Finsupp.add_apply, hu, hu', add_zero]
    | single a c =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w w' hw hw' => rw [tmul_add, map_add, Finsupp.add_apply, hw, hw', add_zero]
      | single s d => simp [StrandRealization.consLists_single]

/-- On states `E_i` is adjoint to `F_i K_i`. -/
theorem formValue_mul_act (i : Fin 2) : ∀ s t : List Label,
    formValue q t * B2.Mono.vec q ((Gen.raising i).act s) t =
      formValue q s * ((q ^ Gen.stateExponent i t : Kˣ) : K) *
        B2.Mono.vec q ((Gen.lowering i).act t) s
  | [], [] => by simp [Gen.act]
  | [], b :: t => by
    simp only [Gen.act, B2.Mono.vec_nil, B2.Mono.vec_append, vec_map_state, vec_map_cons_label,
      Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, consLists_apply_nil, add_zero, mul_zero]
  | a :: s, [] => by
    simp only [Gen.act, B2.Mono.vec_nil, B2.Mono.vec_append, vec_map_cons_state, vec_map_cons,
      Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, consLists_apply_nil, add_zero, mul_zero]
  | a :: s, b :: t => by
    classical
    have ih := formValue_mul_act i s t
    have h2 := qInt_two_ne_zero q
    have e := congrArg (fun l => (l.map (B2.Mono.eval (K := K) q)).sum)
      (formWeight_mul_raise i a b)
    simp only [List.map_map, Function.comp_def, B2.Mono.eval_mul q h2,
      List.sum_map_mul_left] at e
    simp only [Gen.act, B2.Mono.vec_append, vec_map_cons_state, vec_map_cons, vec_map_state,
      vec_map_cons_label, Finsupp.add_apply, consLists_apply, sum_single_apply,
      Finsupp.single_apply, formValue, List.map_cons, List.prod_cons, Gen.stateExponent,
      List.sum_cons, zpow_add, Units.val_mul, B2.Mono.eval_mk, Int.cast_one, zpow_zero, one_mul,
      mul_one] at ih e ⊢
    by_cases hst : s = t
    · subst hst
      by_cases hab : a = b
      · subst hab
        simp only [if_true, one_mul]
        rw [zpow_neg, Units.val_inv_eq_inv_val]
        have hb := Units.ne_zero (q ^ torusExponent i a)
        field_simp
        linear_combination ((s.map fun a => B2.Mono.eval q (formWeight a)).prod *
          ((q ^ (s.map (torusExponent i)).sum : Kˣ) : K)) * e +
            B2.Mono.eval q (formWeight a) * ih
      · simp only [if_true, hab, if_false, Ne.symm hab, zero_mul, add_zero, mul_one]
        linear_combination ((s.map fun a => B2.Mono.eval q (formWeight a)).prod *
          ((q ^ (s.map (torusExponent i)).sum : Kˣ) : K)) * e
    · by_cases hab : a = b
      · subst hab
        simp only [hst, Ne.symm hst, if_true, if_false, mul_zero, zero_add, one_mul]
        rw [zpow_neg, Units.val_inv_eq_inv_val]
        have hb := Units.ne_zero (q ^ torusExponent i a)
        field_simp
        linear_combination B2.Mono.eval q (formWeight a) * ih
      · simp [hst, Ne.symm hst, hab, Ne.symm hab]

omit hq in
/-- A ring endomorphism that fixes `q` fixes the coefficients of the action. -/
theorem map_vec (σ : K →+* K) (hσ : σ (q : K) = q) (l : List (B2.Mono × List Label))
    (o : List Label) : σ (B2.Mono.vec q l o) = B2.Mono.vec q l o := by
  have h2 : σ (qInt q 2) = qInt q 2 := by
    rw [qInt, Int.sign_eq_one_of_pos two_pos]
    simp [map_sum, map_zpow₀, hσ]
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨m, s⟩ := r
    classical
    rw [B2.Mono.vec_cons, Finsupp.add_apply, map_add, ih, Finsupp.single_apply]
    split_ifs <;> simp [B2.Mono.eval, map_zpow₀, h2, hσ]

/-- An invariant in coordinates is fixed by the torus and killed by `E` and `F`. -/
theorem actOp_wordCoord_invariant {k : ℕ}
    (v : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k)) (g : Gen) :
    actOp q g ((realization q).wordCoord (strands k) (v.1 (1 : K))) =
      (match g with | .torus _ => (1 : K) | _ => 0) •
        (realization q).wordCoord (strands k) (v.1 (1 : K)) := by
  have h0 := wordCoord_rho q (fun _ _ => trivial) (M := model q) g [] (1 : K)
  have h1 := LinearMap.congr_fun (v.2 (g.elt q)) (1 : K)
  refine (wordCoord_rho q (fun _ _ => trivial) (M := model q) g (strands k)
    (v.1 (1 : K))).symm.trans ?_
  have e : (tensorWord (fun _ => G2Fundamental.V q) ([] : List singleSignature.Colour)).ρ (g.elt q) (1 : K) =
      (match g with | .torus _ => (1 : K) | _ => 0) • (1 : K) := by
    refine (realization q).wordCoord_injective [] (h0.trans ?_)
    refine Eq.trans ?_ (map_smul ((realization q).wordCoord []) _ (1 : K)).symm
    change actOp q g (Finsupp.single [] 1) = _ • Finsupp.single [] 1
    rw [actOp_single]
    rcases g with i | i | i <;>
      simp [Gen.act, Gen.stateExponent, B2.Mono.vec_singleton, B2.Mono.eval_mk]
  refine (congrArg ((realization q).wordCoord (strands k)) (h1.symm.trans ?_)).trans
    (map_smul _ _ _)
  exact (congrArg v.1 e).trans (map_smul v.1 _ (1 : K))

/-- If the form is anisotropic for a conjugation that fixes `q`, an invariant killed by all
morphisms to the unit is zero. -/
theorem eq_zero_of_comp_eq_zero (σ : K →+* K) (hσ : σ (q : K) = q)
    (hpos : ∀ w : List Label →₀ K, (w.sum fun t c => formValue q t * σ c * c) = 0 → w = 0)
    {k : ℕ} (v : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k))
    (h : ∀ ψ : tensorWord (fun _ => G2Fundamental.V q) (strands k) ⟶
      𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))), v ≫ ψ = 0) :
    v = 0 := by
  classical
  set w := (realization q).wordCoord (strands k) (v.1 (1 : K)) with hw
  have hact : ∀ (g : Gen) (s : List Label),
      (w.sum fun t c => c * B2.Mono.vec q (g.act t) s) =
        (match g with | .torus _ => (1 : K) | _ => 0) * w s := fun g s => by
    have := DFunLike.congr_fun (actOp_wordCoord_invariant q v g) s
    rw [← hw, Finsupp.smul_apply, smul_eq_mul, actOp, Finsupp.linearCombination_apply,
      Finsupp.sum_apply] at this
    simpa using this
  have hK : ∀ (i : Fin 2) (t : List Label),
      ((q ^ Gen.stateExponent i t : Kˣ) : K) * w t = w t := fun i t => by
    have := hact (.torus i) t
    rw [Finsupp.sum, Finset.sum_eq_single t] at this
    · simpa [Gen.act, B2.Mono.vec_singleton, B2.Mono.eval_mk, mul_comm] using this
    · intro b _ hb
      simp [Gen.act, B2.Mono.vec_singleton, hb]
    · intro hb
      simp [Finsupp.notMem_support_iff.1 hb]
  let f : (List Label →₀ K) →ₗ[K] K :=
    w.sum fun t c => (formValue q t * σ c) • Finsupp.lapply t
  have hf : ∀ x, f x = w.sum fun t c => formValue q t * σ c * x t := fun x => by
    simp [f, Finsupp.sum, LinearMap.sum_apply]
  let L : (List Label →₀ K) →ₗ[K] (List Label →₀ K) := Finsupp.lsingle [] ∘ₗ f
  have hfg : ∀ (g : Gen) (s : List Label), f (B2.Mono.vec q (g.act s)) =
      (match g with | .torus _ => (1 : K) | _ => 0) * f (Finsupp.single s 1) := fun g s => by
    rw [hf, hf]
    rcases g with i | i | i
    · rw [zero_mul]
      have := congrArg (fun x => formValue q s * σ x) (hact (.lowering i) s)
      simp only [zero_mul, map_zero, mul_zero, map_finsuppSum, map_mul, map_vec q σ hσ,
        Finsupp.mul_sum] at this
      refine Eq.trans (Finsupp.sum_congr fun t _ => ?_) this
      have hKt := congrArg σ (hK i t)
      rw [map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hσ,
        ← Units.val_zpow_eq_zpow_val] at hKt
      linear_combination σ (w t) * formValue_mul_act q i s t +
        formValue q s * B2.Mono.vec q ((Gen.lowering i).act t) s * hKt
    · rw [zero_mul]
      have := congrArg (fun x => formValue q s * ((q ^ (-Gen.stateExponent i s) : Kˣ) : K) * σ x)
        (hact (.raising i) s)
      simp only [zero_mul, map_zero, mul_zero, map_finsuppSum, map_mul, map_vec q σ hσ,
        Finsupp.mul_sum] at this
      refine Eq.trans (Finsupp.sum_congr fun t _ => ?_) this
      have hu : ((q ^ (-Gen.stateExponent i s) : Kˣ) : K) *
          ((q ^ Gen.stateExponent i s : Kˣ) : K) = 1 := by
        rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      linear_combination
        -(σ (w t) * ((q ^ (-Gen.stateExponent i s) : Kˣ) : K)) * formValue_mul_act q i t s -
          formValue q t * σ (w t) * B2.Mono.vec q ((Gen.lowering i).act s) t * hu
    · simp only [one_mul, Gen.act, B2.Mono.vec_singleton, B2.Mono.eval_mk, Int.cast_one,
        zpow_zero, mul_one]
      refine Finsupp.sum_congr fun t _ => ?_
      by_cases hst : s = t
      · subst hst
        have hKt := congrArg σ (hK i s)
        rw [map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hσ,
          ← Units.val_zpow_eq_zpow_val] at hKt
        simp only [Finsupp.single_eq_same]
        linear_combination formValue q s * hKt
      · simp [Ne.symm hst]
  obtain ⟨ψ, hψ⟩ := exists_hom_of_commutes q (fun _ _ => trivial) (M := model q)
    (x := strands k) (y := []) L
    (fun x _ => Finsupp.single_mem_supported K _ List.Forall₂.nil)
    (fun g s _ => by
      change actOp q g (Finsupp.single [] (f (Finsupp.single s 1))) =
        Finsupp.single [] (f (actOp q g (Finsupp.single s 1)))
      rw [actOp_single, hfg g s, ← Finsupp.smul_single_one, map_smul, actOp_single]
      rcases g with i | i | i <;>
        simp [Gen.act, Gen.stateExponent, B2.Mono.vec_singleton, B2.Mono.eval_mk])
  have hvψ : ψ.1 (v.1 (1 : K)) = (0 : K) := congrArg (fun m => m.1 (1 : K)) (h ψ)
  have hz : Finsupp.single ([] : List Label) (f w) = 0 :=
    (hψ (v.1 (1 : K))).symm.trans ((congrArg _ hvψ).trans (map_zero _))
  rw [Finsupp.single_eq_zero, hf] at hz
  refine Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)
  refine (realization q).wordCoord_injective (strands k) ((hpos w hz).trans ?_)
  exact (map_zero _).symm

/-- The squared lengths are positive polynomials in `q`. -/
theorem formValue_generic_eq (t : List Label) :
    ∃ P : Polynomial ℂ, formValue (genericParameter ℂ) t = algebraMap _ (RatFunc ℂ) P ∧
      ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ P.eval (r : ℂ) = c := by
  induction t with
  | nil => exact ⟨1, by simp [formValue], fun r _ => ⟨1, one_pos, by simp⟩⟩
  | cons a t ih =>
    obtain ⟨P, hP, hP'⟩ := ih
    have key : ∃ Q : Polynomial ℂ,
        B2.Mono.eval (genericParameter ℂ) (formWeight a) = algebraMap _ (RatFunc ℂ) Q ∧
        ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ Q.eval (r : ℂ) = c := by
      have hX : ((genericParameter ℂ : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := RatFunc.algebraMap_X.symm
      by_cases ha : a = 3
      · subst ha
        refine ⟨Polynomial.X ^ 5 + Polynomial.X ^ 3, ?_,
          fun r hr => ⟨r ^ 5 + r ^ 3, by positivity, by simp⟩⟩
        have hq0 := (genericParameter ℂ).ne_zero
        simp only [formWeight, B2.Mono.eval_mk, Matrix.cons_val, qInt_two_eq, map_add, map_pow,
          ← hX, Units.val_inv_eq_inv_val, Int.cast_one, zpow_ofNat, Units.val_pow_eq_pow_val,
          one_mul]
        field_simp
      · refine ⟨Polynomial.X ^ (formWeight a).a.toNat, ?_,
          fun r hr => ⟨r ^ (formWeight a).a.toNat, by positivity, by simp⟩⟩
        rw [map_pow, ← hX]
        fin_cases a <;>
          first
          | exact absurd rfl ha
          | simp [formWeight, B2.Mono.eval_mk, show (1 : B2.Mono).a = 0 from rfl]
    obtain ⟨Q, hQ, hQ'⟩ := key
    refine ⟨Q * P, ?_, fun r hr => ?_⟩
    · rw [map_mul, ← hP, ← hQ]
      simp [formValue]
    · obtain ⟨c, hc, hce⟩ := hQ' r hr
      obtain ⟨d, hd, hde⟩ := hP' r hr
      exact ⟨c * d, mul_pos hc hd, by simp [hce, hde]⟩

/-- Conjugation of the coefficients of a rational function. -/
def conjCoeff : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (starRingEnd ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (starRingEnd ℂ).injective))

/-- Conjugation of a polynomial. -/
theorem conjCoeff_algebraMap (p : Polynomial ℂ) :
    conjCoeff (algebraMap _ (RatFunc ℂ) p) =
      algebraMap _ (RatFunc ℂ) (p.map (starRingEnd ℂ)) := by
  have := RatFunc.map_apply_div (φ := Polynomial.mapRingHom (starRingEnd ℂ))
    (hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (starRingEnd ℂ).injective)) p 1
  simpa [conjCoeff, RatFunc.coe_mapRingHom_eq_coe_map] using this

/-- Over `ℂ(q)` the form is anisotropic. -/
theorem eq_zero_of_sum_formValue_eq_zero (w : List Label →₀ RatFunc ℂ)
    (h : (w.sum fun t c => formValue (genericParameter ℂ) t * conjCoeff c * c) = 0) : w = 0 := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial ℂ))
    w.support fun t => w t
  choose p hp using hD
  choose P hP hP' using formValue_generic_eq
  let p' : List Label → Polynomial ℂ := fun t => if ht : t ∈ w.support then p t ht else 0
  have hp' : ∀ t ∈ w.support, algebraMap _ (RatFunc ℂ) (p' t) =
      algebraMap _ (RatFunc ℂ) (D : Polynomial ℂ) * w t := fun t ht => by
    simp [p', ht, hp t ht, Algebra.smul_def]
  have hsum : ∑ t ∈ w.support, P t * (p' t).map (starRingEnd ℂ) * p' t = 0 := by
    refine RatFunc.algebraMap_injective ℂ ?_
    rw [map_sum, map_zero, ← mul_zero ((conjCoeff (algebraMap _ (RatFunc ℂ) (D : Polynomial ℂ))) *
      algebraMap _ (RatFunc ℂ) (D : Polynomial ℂ)), ← h, Finsupp.mul_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [map_mul, map_mul, ← hP, ← conjCoeff_algebraMap, hp' t ht, map_mul]
    ring
  have hzero : ∀ t ∈ w.support, p' t = 0 := fun t ht => by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn))
    rintro _ ⟨r, hr, rfl⟩
    have he := congrArg (Polynomial.eval (r : ℂ)) hsum
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at he
    have hterm : ∀ t, ∃ c : ℝ, 0 < c ∧
        (P t * (p' t).map (starRingEnd ℂ) * p' t).eval (r : ℂ) =
          ((c * Complex.normSq ((p' t).eval (r : ℂ)) : ℝ) : ℂ) := fun t => by
      obtain ⟨c, hc, hce⟩ := hP' t r hr
      refine ⟨c, hc, ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hce, Polynomial.eval_map, mul_assoc,
        Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      conv_lhs => rw [← Complex.conj_ofReal r, Polynomial.eval₂_at_apply, Complex.conj_ofReal]
    choose c hc hce using hterm
    simp only [hce, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at he
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hc t).le (Complex.normSq_nonneg _)).1 he t ht
    exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hc t).ne')
  refine Finsupp.ext fun t => ?_
  by_contra hne
  have ht := Finsupp.mem_support_iff.2 hne
  have := hp' t ht
  rw [hzero t ht, map_zero] at this
  exact (mul_eq_zero.1 this.symm).elim
    (fun hD0 => nonZeroDivisors.coe_ne_zero D (RatFunc.algebraMap_injective ℂ
      (hD0.trans (map_zero _).symm))) hne

/-- Over `ℂ(q)` an invariant killed by all morphisms to the unit is zero. -/
theorem eq_zero_of_forall_comp_eq_zero {k : ℕ}
    (v : 𝟙_ (Hopf.FDRep (RatFunc ℂ) (Uq (RatFunc ℂ) (genericParameter ℂ)
        (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V (genericParameter ℂ)) (strands k))
    (h : ∀ ψ : tensorWord (fun _ => G2Fundamental.V (genericParameter ℂ)) (strands k) ⟶
      𝟙_ (Hopf.FDRep (RatFunc ℂ) (Uq (RatFunc ℂ) (genericParameter ℂ)
        (RootDatum.rootLattice CartanDatum.typeG2))), v ≫ ψ = 0) :
    v = 0 :=
  eq_zero_of_comp_eq_zero _ conjCoeff
    (by
      change conjCoeff RatFunc.X = RatFunc.X
      rw [← RatFunc.algebraMap_X, conjCoeff_algebraMap, Polynomial.map_X])
    eq_zero_of_sum_formValue_eq_zero v h

end

end Skein.G2
