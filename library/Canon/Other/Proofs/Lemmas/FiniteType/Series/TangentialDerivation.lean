import Canon.Other.Proofs.FiniteType.KashiwaraVergne.Derivation
import Canon.Other.Proofs.Lemmas.FiniteType.Series.Free
import Mathlib.Data.Nat.Choose.Cast

/-!
# Tangential derivations acting on series

The derivation of a tangential derivation satisfies the Leibniz rule and raises the degree; power
series in such an operator compose as the power series multiply, and its exponential is the
automorphism attached to the derivation.
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

variable {R : Type*} [CommRing R] {X Y : Type*}

namespace FreeSeries

theorem component_lift_var {k : ℕ} {a : FreeAlgebra R X} (ha : a ∈ freeGrading R X k) (m : ℕ) :
    component m (FreeAlgebra.lift R (var : X → FreeSeries R X) a) = if m = k then a else 0 := by
  have hw : ∀ w : List X, ∀ m, component m (FreeAlgebra.lift R (var : X → FreeSeries R X)
      (wordProd w)) = if m = w.length then wordProd w else 0 := by
    intro w
    induction w with
    | nil => intro m; simp [wordProd, component_one]
    | cons x l ih =>
      intro m
      have hx : (wordProd (x :: l) : FreeAlgebra R X) = FreeAlgebra.ι R x * wordProd l := by
        simp [wordProd]
      rw [hx, map_mul, component_mul]
      simp only [ih, FreeAlgebra.lift_ι_apply, component_var, ite_mul, zero_mul, mul_ite, mul_zero,
        List.length_cons]
      split_ifs with h
      · subst h
        rw [sum_eq_single (1, l.length) (fun p hp hne => ?_) (by simp [add_comm])]
        · simp
        · rw [mem_antidiagonal] at hp
          split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext h2 h1) hne
      · refine sum_eq_zero fun p hp => ?_
        rw [mem_antidiagonal] at hp
        split_ifs <;> first | rfl | omega
  rw [freeGrading_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    exact hw w m
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]; split_ifs <;> simp
  | smul r y _ hy => simp [hy]

/-- The first terms of a series, up to degree `n`. -/
def truncation (n : ℕ) (s : FreeSeries R X) : FreeSeries R X :=
  ∑ k ∈ range (n + 1), FreeAlgebra.lift R (var : X → FreeSeries R X) (component k s)

theorem sub_truncation_mem (n : ℕ) (s : FreeSeries R X) :
    s - truncation n s ∈ degreeGE (n + 1) := by
  intro m hm
  simp only [truncation, map_sub, map_sum, component_lift_var (component_mem _ s), sum_ite_eq,
    mem_range]
  simp [hm]

theorem eq_seriesSum_lift (s : FreeSeries R X) :
    s = seriesSum fun k => FreeAlgebra.lift R (var : X → FreeSeries R X) (component k s) := by
  refine GradedCompletion.ext fun n => ?_
  simp [seriesSum, component_lift_var (component_mem _ s)]

theorem algHom_ext_of_degreeGE {F G : FreeSeries R X →ₐ[R] FreeSeries R Y}
    (hF : ∀ k s, s ∈ degreeGE k → F s ∈ degreeGE k) (hG : ∀ k s, s ∈ degreeGE k → G s ∈ degreeGE k)
    (h : ∀ i, F (var i) = G (var i)) : F = G := by
  have e : F.comp (FreeAlgebra.lift R (var : X → FreeSeries R X)) =
      G.comp (FreeAlgebra.lift R (var : X → FreeSeries R X)) :=
    FreeAlgebra.hom_ext (funext fun i => by simp [h])
  refine AlgHom.ext fun s => GradedCompletion.ext fun n => ?_
  have hp : F (truncation n s) = G (truncation n s) := by
    simp only [truncation, map_sum]
    exact sum_congr rfl fun k _ => AlgHom.congr_fun e _
  have h1 := hF _ _ (sub_truncation_mem n s) n n.lt_succ_self
  have h2 := hG _ _ (sub_truncation_mem n s) n n.lt_succ_self
  rw [map_sub, map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2, hp]

theorem subst_mem_degreeGE (v : X → FreeSeries R Y) (hv : ∀ i, component 0 (v i) = 0) (k : ℕ)
    (s : FreeSeries R X) (hs : s ∈ degreeGE k) :
    FreeSeries.subst v hv s ∈ degreeGE k := by
  intro m hm
  rw [FreeSeries.subst, component_extend]
  exact sum_eq_zero fun j hj => by simp at hj; simp [hs j (by omega)]

@[simp]
theorem subst_var (v : X → FreeSeries R Y) (hv : ∀ i, component 0 (v i) = 0) (i : X) :
    FreeSeries.subst v hv (var i) = v i := by
  refine GradedCompletion.ext fun n => ?_
  rw [FreeSeries.subst, component_extend]
  rcases n with _ | n
  · simp [component_var, hv i]
  · rw [sum_eq_single 1 (fun k _ hk => by simp [component_var, hk]) (by simp)]
    simp [component_var]

end FreeSeries

/-- An operator on series which raises the degree by at least one. -/
def RaisesDegree (D : Module.End R (FreeSeries R X)) : Prop :=
  ∀ k s, s ∈ degreeGE k → D s ∈ degreeGE (k + 1)

theorem RaisesDegree.pow_mem {D : Module.End R (FreeSeries R X)} (hD : RaisesDegree D) {k : ℕ}
    {s : FreeSeries R X} (hs : s ∈ degreeGE k) (j : ℕ) : (D ^ j) s ∈ degreeGE (k + j) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ _ ih

theorem mem_degreeGE_zero (s : FreeSeries R X) : s ∈ degreeGE 0 := fun k hk =>
    absurd hk k.not_lt_zero

theorem RaisesDegree.pow_mem' {D : Module.End R (FreeSeries R X)} (hD : RaisesDegree D)
    (s : FreeSeries R X) (j : ℕ) : (D ^ j) s ∈ degreeGE j := by
  simpa using hD.pow_mem (mem_degreeGE_zero s) j

theorem evalOperator_apply (D : Module.End R (FreeSeries R X)) (f : PowerSeries R)
    (s : FreeSeries R X) : evalOperator D f s =
      seriesSum fun k => PowerSeries.coeff k f • (D ^ k) s := rfl

theorem sub_sum_range_mem {D : Module.End R (FreeSeries R X)} (hD : RaisesDegree D)
    (f : PowerSeries R) (s : FreeSeries R X) (n : ℕ) :
    evalOperator D f s - ∑ j ∈ range (n + 1), PowerSeries.coeff j f • (D ^ j) s ∈
      degreeGE (n + 1) := by
  intro m hm
  rw [evalOperator_apply, map_sub, component_seriesSum
    (fun k => Submodule.smul_mem _ _ (hD.pow_mem' s k)) hm]
  simp

theorem evalOperator_mul {D : Module.End R (FreeSeries R X)} (hD : RaisesDegree D)
    (f g : PowerSeries R) (s : FreeSeries R X) :
    evalOperator D (f * g) s = evalOperator D f (evalOperator D g s) := by
  refine GradedCompletion.ext fun n => ?_
  have h : ∀ k, component n ((D ^ k) (evalOperator D g s)) =
      ∑ j ∈ range (n + 1), PowerSeries.coeff j g • component n ((D ^ (k + j)) s) := by
    intro k
    have h1 := hD.pow_mem (sub_sum_range_mem hD g s n) k n (by omega)
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at h1
    simpa [pow_add, Module.End.mul_apply] using h1
  conv_rhs => rw [evalOperator_apply, seriesSum, component_mk]
  simp only [map_smul, h, smul_sum, smul_smul]
  rw [evalOperator_apply, seriesSum, component_mk]
  simp only [PowerSeries.coeff_mul, sum_smul, map_sum, map_smul]
  rw [← sum_product', sum_sigma']
  refine (sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_).symm
  · intro p hp hne
    simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
    by_contra hlt
    exact hne (by rw [hD.pow_mem' s (p.1 + p.2) n (by omega), smul_zero])
  · intro p _ _ q _ _ h
    simpa using congrArg Sigma.snd h
  · rintro ⟨k, p⟩ hp hne
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
    exact ⟨p, by simp only [mem_product, mem_range]; omega, by rwa [hp.2], by rw [hp.2]⟩
  · intro p _ _; rfl

theorem evalOperator_one (D : Module.End R (FreeSeries R X)) (s : FreeSeries R X) :
    evalOperator D 1 s = s := by
  refine GradedCompletion.ext fun n => ?_
  rw [evalOperator_apply, seriesSum, component_mk,
    sum_eq_single 0 (fun k _ hk => by simp [PowerSeries.coeff_one, hk]) (by simp)]
  simp

theorem evalOperator_add (D : Module.End R (FreeSeries R X)) (f g : PowerSeries R)
    (s : FreeSeries R X) :
    evalOperator D (f + g) s = evalOperator D f s + evalOperator D g s := by
  refine GradedCompletion.ext fun n => ?_
  simp [evalOperator_apply, seriesSum, add_smul, sum_add_distrib]

theorem evalOperator_smul_series (D : Module.End R (FreeSeries R X)) (r : R) (f : PowerSeries R)
    (s : FreeSeries R X) : evalOperator D (r • f) s = r • evalOperator D f s := by
  refine GradedCompletion.ext fun n => ?_
  simp [evalOperator_apply, seriesSum, mul_smul, smul_sum]

theorem evalOperator_mem_degreeGE {D : Module.End R (FreeSeries R X)} (hD : RaisesDegree D)
    (f : PowerSeries R) {k : ℕ} {s : FreeSeries R X} (hs : s ∈ degreeGE k) :
    evalOperator D f s ∈ degreeGE k := by
  intro m hm
  rw [evalOperator_apply, seriesSum, component_mk]
  exact sum_eq_zero fun j _ => by rw [map_smul, hD.pow_mem hs j m (by omega), smul_zero]

theorem coeff_evalOperator (D : Module.End R (FreeSeries R X)) (f : PowerSeries R)
    (s : FreeSeries R X) (w : List X) :
    coeff w (evalOperator D f s) =
      ∑ k ∈ range (w.length + 1), PowerSeries.coeff k f * coeff w ((D ^ k) s) := by
  simp [coeff, evalOperator_apply, seriesSum, map_sum, Finsupp.finsetSum_apply]

theorem evalOperator_of_apply_eq_zero {D : Module.End R (FreeSeries R X)} {s : FreeSeries R X}
    (h : D s = 0) (f : PowerSeries R) :
    evalOperator D f s = PowerSeries.coeff 0 f • s := by
  refine GradedCompletion.ext fun n => ?_
  rw [evalOperator_apply, seriesSum, component_mk,
    sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, Module.End.mul_apply, h, map_zero, smul_zero, map_zero]

namespace TangentialDerivation

variable {n : ℕ} (u : TangentialDerivation R n)

theorem component_bracket_var {k : ℕ} (hk : k ≤ 1) (i : Fin n) (a : FreeSeries R (Fin n)) :
    component k (var i * a - a * var i) = 0 := by
  have h0 : ∃ r : R, component 0 a = algebraMap R _ r := by
    have h := component_mem 0 a
    rw [freeGrading, Submodule.pow_zero] at h
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    exact ⟨r, hr.symm⟩
  obtain ⟨r, hr⟩ := h0
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp [component_mul, component_var]
  · simp [component_mul, component_var, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, hr, Algebra.commutes]

theorem fst_dualLift (a : FreeAlgebra R (Fin n)) :
    (u.dualLift a).fst = FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | grade1 i => simp [dualLift]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem snd_dualLift_mem {k : ℕ} {a : FreeAlgebra R (Fin n)} (ha : a ∈ freeGrading R (Fin n) k) :
    (u.dualLift a).snd ∈ degreeGE (k + 1) := by
  rw [freeGrading_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simp [wordProd, TrivSqZeroExt.snd_one]
    | cons i l ih =>
      have hx : (wordProd (i :: l) : FreeAlgebra R (Fin n)) = FreeAlgebra.ι R i * wordProd l := by
        simp [wordProd]
      rw [hx, map_mul, DualNumber.snd_mul, fst_dualLift, fst_dualLift, List.length_cons,
        FreeAlgebra.lift_ι_apply]
      have hv : (var i : FreeSeries R (Fin n)) ∈ degreeGE 1 :=
        mem_degreeGE_one.mpr (component_zero_var i)
      have hb : (u.dualLift (FreeAlgebra.ι R i)).snd ∈ degreeGE 2 := by
        have : (u.dualLift (FreeAlgebra.ι R i)).snd = var i * u.coord i - u.coord i * var i := by
          simp [dualLift]
        rw [this]
        exact fun k hk => component_bracket_var (by omega) i _
      have hl : FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) (wordProd l) ∈
          degreeGE l.length := fun m hm => by
        rw [component_lift_var (wordProd_mem l), if_neg (by omega)]
      refine Submodule.add_mem _ ?_ ?_
      · have := mul_mem_degreeGE hv ih
        rwa [add_comm 1] at this
      · have := mul_mem_degreeGE hb hl
        rwa [show 2 + l.length = l.length + 1 + 1 by omega] at this
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, TrivSqZeroExt.snd_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul, TrivSqZeroExt.snd_smul]; exact Submodule.smul_mem _ r hy

theorem raisesDegree_toEnd : RaisesDegree u.toEnd := by
  intro k s hs m hm
  simp only [toEnd, LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk]
  refine sum_eq_zero fun j _ => ?_
  rcases lt_or_ge j k with h | h
  · simp [hs j h]
  · exact u.snd_dualLift_mem (component_mem j s) m (by omega)

theorem toEnd_var (i : Fin n) : u.toEnd (var i) = var i * u.coord i - u.coord i * var i := by
  refine GradedCompletion.ext fun k => ?_
  simp only [toEnd, LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk]
  rcases k with _ | k
  · rw [component_bracket_var (Nat.zero_le 1)]
    simp [component_var]
  · rw [sum_eq_single 1 (fun j _ hj => by simp [component_var, hj]) (by simp)]
    simp [component_var, dualLift]

theorem toEnd_mul (a b : FreeSeries R (Fin n)) :
    u.toEnd (a * b) = a * u.toEnd b + u.toEnd a * b := by
  have hl : ∀ k, ∀ s : FreeSeries R (Fin n),
      FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) (component k s) ∈ degreeGE k :=
    fun k s m hm => by rw [component_lift_var (component_mem k s), if_neg (by omega)]
  have hd : ∀ k, ∀ s : FreeSeries R (Fin n),
      (u.dualLift (component k s)).snd ∈ degreeGE k :=
    fun k s m hm => u.snd_dualLift_mem (component_mem k s) m (by omega)
  suffices key : u.toEnd (a * b) =
      (seriesSum fun k => FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) (component k a)) *
          u.toEnd b + u.toEnd a *
        seriesSum fun k =>
          FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) (component k b) by
    rwa [← eq_seriesSum_lift a, ← eq_seriesSum_lift b] at key
  simp only [toEnd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [seriesSum_mul (fun k => hl k a) (fun k => hd k b),
    seriesSum_mul (fun k => hd k a) (fun k => hl k b)]
  refine GradedCompletion.ext fun m => ?_
  simp only [seriesSum, component_mk, map_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [component_mul, map_sum, TrivSqZeroExt.snd_sum, map_sum, map_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp [fst_dualLift]

theorem toEnd_pow_mul (a b : FreeSeries R (Fin n)) (k : ℕ) :
    (u.toEnd ^ k) (a * b) =
      ∑ i ∈ range (k + 1), k.choose i • ((u.toEnd ^ i) a * (u.toEnd ^ (k - i)) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    simp only [map_nsmul, toEnd_mul, smul_add, sum_add_distrib]
    rw [sum_range_succ' (fun i => (k + 1).choose i •
      ((u.toEnd ^ i) a * (u.toEnd ^ (k + 1 - i)) b))]
    simp only [Nat.choose_succ_succ', add_smul, sum_add_distrib, Nat.add_sub_add_right,
      Nat.sub_zero, Nat.choose_zero_right, one_smul, pow_zero, Module.End.one_apply]
    rw [sum_range_succ (fun i => k.choose (i + 1) • ((u.toEnd ^ (i + 1)) a *
      (u.toEnd ^ (k - i)) b)), Nat.choose_succ_self, zero_smul, add_zero,
      sum_range_succ' (fun i => k.choose i • ((u.toEnd ^ i) a * u.toEnd ((u.toEnd ^ (k - i)) b)))]
    have e1 : ∀ i ∈ range k, k.choose (i + 1) • ((u.toEnd ^ (i + 1)) a *
        u.toEnd ((u.toEnd ^ (k - (i + 1))) b)) =
        k.choose (i + 1) • ((u.toEnd ^ (i + 1)) a * (u.toEnd ^ (k - i)) b) := by
      intro i hi
      rw [mem_range] at hi
      rw [← Module.End.mul_apply, ← pow_succ', show k - (i + 1) + 1 = k - i by omega]
    rw [sum_congr rfl e1]
    simp only [← Module.End.mul_apply, ← pow_succ', Nat.choose_zero_right, one_smul, pow_zero,
      Module.End.one_apply, Nat.sub_zero]
    abel

variable [Algebra ℚ R]

/-- The exponential of the derivation as a homomorphism of algebras. -/
def expEnd : FreeSeries R (Fin n) →ₐ[R] FreeSeries R (Fin n) :=
  AlgHom.ofLinearMap (evalOperator u.toEnd (PowerSeries.exp R))
    (by
      refine GradedCompletion.ext fun m => ?_
      rw [evalOperator_apply, seriesSum, component_mk, sum_eq_single 0]
      · simp
      · intro k _ hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have h1 : u.toEnd 1 = 0 := by simpa using u.toEnd_mul 1 1
        rw [pow_succ, Module.End.mul_apply, h1, map_zero, smul_zero, map_zero]
      · simp)
    (by
      intro a b
      have hs : ∀ (s : FreeSeries R (Fin n)) k,
          PowerSeries.coeff k (PowerSeries.exp R) • (u.toEnd ^ k) s ∈ degreeGE k :=
        fun s k => Submodule.smul_mem _ _ ((u.raisesDegree_toEnd).pow_mem' s k)
      simp only [evalOperator_apply]
      rw [seriesSum_mul (hs a) (hs b)]
      refine congrArg seriesSum (funext fun k => ?_)
      rw [toEnd_pow_mul, smul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul R,
        smul_smul]
      congr 1
      simp only [PowerSeries.coeff_exp, ← map_natCast (algebraMap ℚ R), ← map_mul]
      refine congrArg _ ?_
      rw [Nat.cast_choose ℚ (by omega : i ≤ k)]
      field_simp)

theorem exp_eq_expEnd : u.exp = u.expEnd := by
  refine algHom_ext_of_degreeGE (fun k s hs => subst_mem_degreeGE _ _ k s hs)
    (fun k s hs => evalOperator_mem_degreeGE u.raisesDegree_toEnd _ hs) fun i => ?_
  rw [exp, subst_var]
  rfl

theorem exp_apply (s : FreeSeries R (Fin n)) :
    u.exp s = evalOperator u.toEnd (PowerSeries.exp R) s := by
  rw [exp_eq_expEnd]
  rfl

omit [Algebra ℚ R] in
/-- The multiple `c • u` of a tangential derivation. -/
def scale (c : R) (u : TangentialDerivation R n) : TangentialDerivation R n where
  coord i := c • u.coord i
  coord_mem i := Submodule.smul_mem _ c (u.coord_mem i)
  coeff_self i := by rw [map_smul, u.coeff_self, smul_zero]

omit [Algebra ℚ R] in
theorem toEnd_scale (c : R) : (u.scale c).toEnd = c • u.toEnd := by
  have h : ∀ a, ((u.scale c).dualLift a).snd = c • (u.dualLift a).snd := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r => simp [TrivSqZeroExt.algebraMap_eq_inl']
    | grade1 i => simp [dualLift, scale, smul_sub]
    | mul a b ha hb =>
      simp only [map_mul, DualNumber.snd_mul, fst_dualLift, ha, hb, smul_add, mul_smul_comm,
        smul_mul_assoc]
    | add a b ha hb => simp [ha, hb]
  refine LinearMap.ext fun s => GradedCompletion.ext fun m => ?_
  simp [toEnd, seriesSum, h, Finset.smul_sum]

omit [Algebra ℚ R] in
theorem evalOperator_smul (c : R) (D : Module.End R (FreeSeries R (Fin n))) (f : PowerSeries R)
    (s : FreeSeries R (Fin n)) :
    evalOperator (c • D) f s = evalOperator D (PowerSeries.rescale c f) s := by
  simp only [evalOperator_apply, smul_pow, LinearMap.smul_apply, smul_smul,
    PowerSeries.coeff_rescale, mul_comm]

omit [Algebra ℚ R] in
theorem divergenceSeries_scale (c : R) :
    (u.scale c).divergenceSeries = c • u.divergenceSeries := by
  have h : ∀ i, rightDeriv i (c • u.coord i) = c • rightDeriv i (u.coord i) := fun i => by
    refine ext_coeff fun w => ?_
    simp [rightDeriv]
  simp [divergenceSeries, scale, h, Finset.smul_sum]

theorem jacobian_add_scale (c d : R) :
    (u.scale (c + d)).jacobian = (u.scale c).jacobian +
      CyclicWords.tr R (Fin n) ((u.scale c).exp (evalOperator (u.scale d).toEnd
        (jacobianKernel R)
        (u.scale d).divergenceSeries)) := by
  set φ : PowerSeries R := jacobianKernel R with hφ
  have key : ∀ e : R, PowerSeries.X * (e • PowerSeries.rescale e φ) =
      PowerSeries.rescale e (PowerSeries.exp R) - 1 := by
    intro e
    ext (_ | k)
    · rw [map_sub, PowerSeries.coeff_rescale]
      simp
    · simp [φ, jacobianKernel, pow_succ, mul_comm, PowerSeries.coeff_rescale]
      ring
  have hid : (c + d) • PowerSeries.rescale (c + d) φ = c • PowerSeries.rescale c φ +
      PowerSeries.rescale c (PowerSeries.exp R) * (d • PowerSeries.rescale d φ) := by
    refine PowerSeries.X_mul_inj.mp ?_
    rw [key, mul_add, key, mul_left_comm, key, mul_sub, PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  simp only [jacobian, exp_apply, toEnd_scale, divergenceSeries_scale, evalOperator_smul,
    map_smul]
  rw [← evalOperator_mul u.raisesDegree_toEnd, ← map_smul (CyclicWords.tr R (Fin n)),
    ← map_smul (CyclicWords.tr R (Fin n)), ← map_smul (CyclicWords.tr R (Fin n)), ← map_add,
    ← evalOperator_smul_series, ← evalOperator_smul_series, ← evalOperator_smul_series,
    ← evalOperator_add, ← mul_smul_comm, hid]

omit [Algebra ℚ R] in
theorem component_commutator_mem (a b : FreeSeries R (Fin n)) (k : ℕ) :
    component k (a * b - b * a) ∈ commutatorSpan R (Fin n) := by
  rw [map_sub, component_mul, component_mul,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p => component p.1 b * component p.2 a),
    ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨(_, _), rfl⟩

omit [Algebra ℚ R] in
theorem tr_algHom_congr (F : FreeSeries R (Fin n) →ₐ[R] FreeSeries R (Fin n))
    (hF : ∀ k s, s ∈ degreeGE k → F s ∈ degreeGE k) {s t : FreeSeries R (Fin n)}
    (h : CyclicWords.tr R (Fin n) s = CyclicWords.tr R (Fin n) t) :
    CyclicWords.tr R (Fin n) (F s) = CyclicWords.tr R (Fin n) (F t) := by
  have hd := (Submodule.Quotient.eq _).mp h
  refine (Submodule.Quotient.eq _).mpr ?_
  rw [← map_sub]
  generalize s - t = d at hd ⊢
  simp only [cyclicRelations, Submodule.mem_iInf, Submodule.mem_comap] at hd ⊢
  intro m
  have h1 := hF _ _ (sub_truncation_mem (m + 1) d) (m + 1) (Nat.lt_succ_self _)
  rw [map_sub, map_sub, sub_eq_zero] at h1
  rw [h1, truncation, map_sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rcases k with _ | k
  · obtain ⟨r, hr⟩ : ∃ r : R, component 0 d = algebraMap R _ r := by
      have h := component_mem 0 d
      rw [freeGrading, Submodule.pow_zero] at h
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
      exact ⟨r, hr.symm⟩
    simp [hr, component_algebraMap]
  · have hk := hd k
    rw [commutatorSpan] at hk
    revert hk
    generalize component (k + 1) d = y
    intro hk
    induction hk using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨p, rfl⟩ := ha
      simp only [map_sub, map_mul]
      rw [← map_sub]
      exact component_commutator_mem _ _ _
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => simp only [map_smul]; exact Submodule.smul_mem _ r ha

end TangentialDerivation

end

end Canon
