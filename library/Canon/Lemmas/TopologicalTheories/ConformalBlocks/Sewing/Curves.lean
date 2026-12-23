/-
Curves in a vector space and families of loops, over an algebra of functions of a parameter.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.ConformalBlock.Sugawara.Loops
import Mathlib.Analysis.Complex.Basic

/-!
# Families of loops depending on a parameter

Let `R` be an algebra of complex functions of a parameter, such as those analytic on a disc.  The
curves in a vector space which are combinations of constant ones with coefficients in `R` form a
module, on which tuples of Laurent series with coefficients in `R` and poles of bounded order act
through smooth modules.

## Main definitions

* `FarTopology.ConformalBlocks.parameterCurves`, with `constCurve`: the module of curves.
* `FarTopology.ConformalBlocks.seriesFamilies`: the tuples of series depending on the parameter.
* `FarTopology.ConformalBlocks.familyAction`: their action on curves.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)}

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The functions of the parameter form a commutative ring, found quickly. -/
abbrev parameterCommRing : CommRing R :=
  Subalgebra.toCommRing _

attribute [local instance] parameterCommRing

variable (R V) in
/-- The curves in a vector space which are combinations of constant ones with coefficients
in `R`. -/
def parameterCurves : Submodule R (P → V) :=
  Submodule.span _ (Set.range fun v : V => Function.const P v)

/-- The curves form an additive group. -/
instance instAddCommGroupParameterCurves : AddCommGroup (parameterCurves R V) :=
  Submodule.addCommGroup _

/-- The curves form a module over the functions of the parameter. -/
instance instModuleParameterCurves : Module R (parameterCurves R V) :=
  Submodule.module _

/-- The functions of the parameter multiply the curves. -/
instance instSMulParameterCurves : SMul R (parameterCurves R V) :=
  instModuleParameterCurves.toSMul

/-- The endomorphisms of the curves form a module over the functions of the parameter. -/
instance instModuleCurveEnd : Module R (Module.End R (parameterCurves R V)) :=
  LinearMap.module

/-- The functions of the parameter multiply the endomorphisms of the curves. -/
instance instSMulCurveEnd : SMul R (Module.End R (parameterCurves R V)) :=
  instModuleCurveEnd.toSMul

/-- The endomorphisms of the curves form an algebra over the functions of the parameter. -/
instance instAlgebraCurveEnd : Algebra R (Module.End R (parameterCurves R V)) :=
  Module.End.instAlgebra R R _

variable (R) in
/-- The constant curve at a vector. -/
def constCurve (v : V) : parameterCurves R V :=
  ⟨Function.const P v, Submodule.subset_span ⟨v, rfl⟩⟩

@[simp]
theorem constCurve_apply (v : V) (t : P) : (constCurve R v).1 t = v := rfl

@[simp]
theorem smul_curve_apply (r : R) (F : parameterCurves R V) (t : P) :
    (r • F).1 t = r.1 t • F.1 t := rfl

/-- The constant curve of zero. -/
theorem constCurve_zero : constCurve R (0 : V) = 0 := rfl

/-- The constant curves span. -/
theorem span_range_constCurve :
    Submodule.span R (Set.range (constCurve R (V := V))) = ⊤ := by
  refine Submodule.map_injective_of_injective (f := (parameterCurves R V).subtype)
    Subtype.val_injective ?_
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  rfl

/-- An induction over the curves. -/
theorem curve_induction {motive : parameterCurves R V → Prop} (F : parameterCurves R V)
    (const : ∀ v, motive (constCurve R v)) (zero : motive 0)
    (add : ∀ F G, motive F → motive G → motive (F + G))
    (smul : ∀ (r : R) F, motive F → motive (r • F)) : motive F := by
  have hF : F ∈ Submodule.span R (Set.range (constCurve R (V := V))) :=
    span_range_constCurve (R := R) (V := V) ▸ Submodule.mem_top
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact const v
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => exact smul r x hx

/-- A linear form along a curve is in `R`. -/
theorem form_comp_mem (ℓ : V →ₗ[ℂ] ℂ) (F : parameterCurves R V) :
    (fun t => ℓ (F.1 t)) ∈ R := by
  induction F using curve_induction with
  | const v => exact R.algebraMap_mem (ℓ v)
  | zero =>
    exact (congrArg (· ∈ R) (funext fun t => (map_zero ℓ).symm)).mp (zero_mem _)
  | add F G hF hG =>
    exact (congrArg (· ∈ R) (funext fun t => (map_add ℓ _ _).symm)).mp
      (add_mem hF hG)
  | smul r F hF =>
    exact (congrArg (· ∈ R) (funext fun t => (map_smul ℓ _ _).symm)).mp
      (mul_mem r.2 hF)

/-- Pointwise a family of maps which takes constant curves to curves takes all curves to
curves. -/
theorem pointwise_mem_parameterCurves (T : P → V →ₗ[ℂ] W)
    (hT : ∀ v, (fun t => T t v) ∈ parameterCurves R W) (F : parameterCurves R V) :
    (fun t => T t (F.1 t)) ∈ parameterCurves R W := by
  induction F using curve_induction with
  | const v => exact hT v
  | zero =>
    exact (congrArg (· ∈ parameterCurves R W) (funext fun t => (map_zero (T t)).symm)).mp
      (zero_mem _)
  | add F G hF hG =>
    exact (congrArg (· ∈ parameterCurves R W) (funext fun t => (map_add (T t) _ _).symm)).mp
      (add_mem hF hG)
  | smul r F hF =>
    exact (congrArg (· ∈ parameterCurves R W) (funext fun t => (map_smul (T t) _ _).symm)).mp
      (Submodule.smul_mem _ r hF)

variable (R) in
/-- The tuples of Laurent series with poles of bounded order and coefficients in `R`. -/
def seriesFamilies (ι : Type*) :
    Submodule R (P → ι → LaurentSeries ℂ) where
  carrier := {c | (∃ N : ℤ, ∀ t i, ∀ k < N, (c t i).coeff k = 0) ∧
    ∀ i k, (fun t => (c t i).coeff k) ∈ R}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ _ => R.algebraMap_mem _⟩
  add_mem' := by
    rintro c d ⟨⟨N, hN⟩, hc⟩ ⟨⟨M, hM⟩, hd⟩
    exact ⟨⟨min N M, fun t i k hk => by
      simp [hN t i k (hk.trans_le (min_le_left _ _)), hM t i k (hk.trans_le (min_le_right _ _))]⟩,
      fun i k => (congrArg (· ∈ R) (funext fun t => by simp)).mp
        (add_mem (hc i k) (hd i k))⟩
  smul_mem' := by
    rintro r c ⟨⟨N, hN⟩, hc⟩
    have h : ∀ t i k, ((r • c) t i).coeff k = r.1 t * (c t i).coeff k := fun t i k => rfl
    refine ⟨⟨N, fun t i k hk => by rw [h, hN t i k hk, mul_zero]⟩, fun i k => ?_⟩
    simp only [h]
    exact R.mul_mem r.2 (hc i k)

variable {ι : Type*}

/-- The families form an additive group. -/
instance instAddCommGroupSeriesFamilies : AddCommGroup (seriesFamilies R ι) :=
  Submodule.addCommGroup _

/-- The families form a module over the functions of the parameter. -/
instance instModuleSeriesFamilies : Module R (seriesFamilies R ι) :=
  Submodule.module _

/-- The functions of the parameter multiply the families. -/
instance instSMulSeriesFamilies : SMul R (seriesFamilies R ι) :=
  instModuleSeriesFamilies.toSMul

variable (R) in
/-- The constant family of a tuple with finite poles. -/
def constSeriesFamily [Finite ι] (c : ι → LaurentSeries ℂ) : seriesFamilies R ι :=
  ⟨fun _ => c, by
    obtain ⟨N, hN⟩ := Finite.exists_le fun i => -(c i).order
    exact ⟨-N, fun _ i k hk => HahnSeries.coeff_eq_zero_of_lt_order (by linarith [hN i])⟩,
    fun _ _ => R.algebraMap_mem _⟩

@[simp]
theorem constSeriesFamily_apply [Finite ι] (c : ι → LaurentSeries ℂ) (t : P) :
    (constSeriesFamily R c).1 t = c := rfl

/-- A coefficient of a product of series with poles of bounded order. -/
theorem coeff_mul_eq_sum {f h : LaurentSeries ℂ} {N M : ℤ} (hf : ∀ k < N, f.coeff k = 0)
    (hh : ∀ k < M, h.coeff k = 0) (n : ℤ) :
    (f * h).coeff n = ∑ i ∈ Finset.Icc N (n - M), f.coeff i * h.coeff (n - i) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) (fun p hp hne => ?_)
    (fun p hp _ p' hp' _ h => ?_) (fun i hi hne => ⟨(i, n - i), ?_, hne, rfl⟩) fun p hp _ => ?_
  · have h1 : N ≤ p.1 := le_of_not_gt fun h => left_ne_zero_of_mul hne (hf _ h)
    have h2 : M ≤ p.2 := le_of_not_gt fun h => right_ne_zero_of_mul hne (hh _ h)
    have h3 := (Finset.mem_antidiagonal.1 hp).2.2
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · have h1 := (Finset.mem_antidiagonal.1 hp).2.2
    have h2 := (Finset.mem_antidiagonal.1 hp').2.2
    exact Prod.ext h (by omega)
  · exact Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne,
      add_sub_cancel i n⟩
  · rw [show n - p.1 = p.2 by have := (Finset.mem_antidiagonal.1 hp).2.2; omega]

/-- The families are closed under products. -/
theorem mul_mem_seriesFamilies {c d : P → ι → LaurentSeries ℂ} (hc : c ∈ seriesFamilies R ι)
    (hd : d ∈ seriesFamilies R ι) : (fun t => c t * d t) ∈ seriesFamilies R ι := by
  obtain ⟨⟨N, hN⟩, hca⟩ := hc
  obtain ⟨⟨M, hM⟩, hda⟩ := hd
  have h : ∀ t i n, ((c t * d t) i).coeff n =
      ∑ k ∈ Finset.Icc N (n - M), (c t i).coeff k * (d t i).coeff (n - k) := fun t i n =>
    coeff_mul_eq_sum (hN t i) (hM t i) n
  refine ⟨⟨N + M, fun t i k hk => ?_⟩, fun i n => ?_⟩
  · change ((c t * d t) i).coeff k = 0
    rw [h, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · simp only [h]
    exact (congrArg (· ∈ R) (funext fun t => Finset.sum_apply t _ _)).mp
      (sum_mem fun k _ => R.mul_mem (hca i k) (hda i (n - k)))

/-- The residue pairing of two families is in `R`. -/
theorem residuePairing_mem [Fintype ι] {c d : P → ι → LaurentSeries ℂ}
    (hc : c ∈ seriesFamilies R ι) (hd : d ∈ seriesFamilies R ι) :
    (fun t => ∑ i, LaurentSeries.residuePairing ℂ (c t i) (d t i)) ∈ R := by
  obtain ⟨⟨N, hN⟩, hca⟩ := hc
  obtain ⟨⟨M, hM⟩, hda⟩ := hd
  have h : ∀ t i, LaurentSeries.residuePairing ℂ (c t i) (d t i) =
      ∑ k ∈ Finset.Icc N (0 - M), (k : ℂ) * (c t i).coeff k * (d t i).coeff (0 - k) := fun t i =>
    coeff_mul_eq_sum (f := LaurentSeries.eulerOperator ℂ (c t i))
      (fun k hk => show (k : ℂ) * (c t i).coeff k = 0 by rw [hN t i k hk, mul_zero]) (hM t i) 0
  simp only [h]
  have hsum : (fun t => ∑ i, ∑ k ∈ Finset.Icc N (0 - M),
        (k : ℂ) * (c t i).coeff k * (d t i).coeff (0 - k)) =
      ∑ i, ∑ k ∈ Finset.Icc N (0 - M),
        (k : ℂ) • ((fun t => (c t i).coeff k) * fun t => (d t i).coeff (0 - k)) :=
    funext fun t => by simp [mul_assoc]
  rw [hsum]
  exact sum_mem fun i _ => sum_mem fun k _ => R.smul_mem (R.mul_mem (hca i k) (hda i (0 - k))) _

variable [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hsm : ∀ i, IsSmoothModule (ρ i))

include hsm in
/-- A tensor is killed by the tuples of loops of high order. -/
theorem exists_tupleAction_eq_zero (v : ⨂[ℂ] i, H i) :
    ∃ N : ℤ, ∀ (c : ι → LaurentSeries ℂ) (x : g), (∀ i, ∀ k < N, (c i).coeff k = 0) →
      tupleAction ρ c x v = 0 := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    choose N hN using fun i => hsm i (f i)
    obtain ⟨M, hM⟩ := Finite.exists_le N
    refine ⟨M, fun c x hc => ?_⟩
    rw [map_smul, tupleAction_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun i _ => ?_,
      smul_zero]
    rw [loopMap_apply, factorMap_tprod, hN i (c i) x fun k hk => hc i k (hk.trans_le (hM i))]
    exact (PiTensorProduct.tprod ℂ).map_update_zero _ _
  | add v w hv hw =>
    obtain ⟨N, hN⟩ := hv
    obtain ⟨M, hM⟩ := hw
    exact ⟨max N M, fun c x hc => by
      rw [map_add, hN c x fun i k hk => hc i k (hk.trans_le (le_max_left _ _)),
        hM c x fun i k hk => hc i k (hk.trans_le (le_max_right _ _)), add_zero]⟩

/-- The monomial `s ^ k` at one point. -/
def monomialAt (i : ι) (k : ℤ) : ι → LaurentSeries ℂ :=
  Pi.single i (HahnSeries.single k 1)

/-- A coefficient of a combination of monomials. -/
theorem coeff_sum_smul_monomialAt (a : ι → ℤ → ℂ) (s : Finset ℤ) (j : ι) (n : ℤ) :
    ((∑ i, ∑ k ∈ s, a i k • monomialAt i k) j).coeff n = if n ∈ s then a j n else 0 := by
  simp only [Finset.sum_apply, HahnSeries.coeff_sum, monomialAt, Pi.smul_apply,
    HahnSeries.coeff_smul]
  rw [Finset.sum_eq_single j (fun i _ h => by simp [Pi.single_eq_of_ne (Ne.symm h)]) (by simp)]
  simp [HahnSeries.coeff_single]

include hsm in
/-- A tensor sees finitely many coefficients of a tuple. -/
theorem exists_tupleAction_eq_sum (v : ⨂[ℂ] i, H i) :
    ∃ M : ℤ, ∀ (N hi : ℤ), M ≤ hi → ∀ (c : ι → LaurentSeries ℂ) (x : g),
      (∀ i, ∀ k < N, (c i).coeff k = 0) → tupleAction ρ c x v =
        ∑ i, ∑ k ∈ Finset.Icc N hi, (c i).coeff k • tupleAction ρ (monomialAt i k) x v := by
  obtain ⟨M, hM⟩ := exists_tupleAction_eq_zero hsm v
  refine ⟨M, fun N hi hhi c x hc => ?_⟩
  have h := hM (c - ∑ i, ∑ k ∈ Finset.Icc N hi, (c i).coeff k • monomialAt i k) x fun j n hn => by
    rw [Pi.sub_apply, HahnSeries.coeff_sub, coeff_sum_smul_monomialAt (fun i => (c i).coeff)]
    split_ifs with hmem
    · exact sub_self _
    · rw [sub_zero]
      exact hc j n (by simp only [Finset.mem_Icc] at hmem; omega)
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, sub_eq_zero] at h
  exact h

include hsm in
/-- A family of loops takes a constant curve to a curve. -/
theorem tupleAction_mem_parameterCurves {c : P → ι → LaurentSeries ℂ}
    (hc : c ∈ seriesFamilies R ι) (x : g) (v : ⨂[ℂ] i, H i) :
    (fun t => tupleAction ρ (c t) x v) ∈ parameterCurves R (⨂[ℂ] i, H i) := by
  obtain ⟨⟨N, hN⟩, hca⟩ := hc
  obtain ⟨M, hM⟩ := exists_tupleAction_eq_sum hsm v
  have h : (fun t => tupleAction ρ (c t) x v) = ∑ i, ∑ k ∈ Finset.Icc N M,
      (⟨_, hca i k⟩ : R) •
        Function.const P (tupleAction ρ (monomialAt i k) x v) := funext fun t => by
    rw [hM N M le_rfl (c t) x (hN t)]
    simp only [Finset.sum_apply]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The action of a family of loops on curves.** -/
def familyAction (x : g) : seriesFamilies R ι →ₗ[R]
    Module.End R (parameterCurves R (⨂[ℂ] i, H i)) where
  toFun c :=
    { toFun := fun F => ⟨fun t => tupleAction ρ (c.1 t) x (F.1 t),
        pointwise_mem_parameterCurves (fun t => tupleAction ρ (c.1 t) x)
          (tupleAction_mem_parameterCurves hsm c.2 x) F⟩
      map_add' := fun _ _ => Subtype.ext <| funext fun t => map_add (tupleAction ρ (c.1 t) x) _ _
      map_smul' := fun r _ => Subtype.ext <| funext fun t =>
        map_smul (tupleAction ρ (c.1 t) x) (r.1 t) _ }
  map_add' c d := LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    change tupleAction ρ (c.1 t + d.1 t) x (F.1 t) = _
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
    rfl
  map_smul' r c := LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    change tupleAction ρ (r.1 t • c.1 t) x (F.1 t) = _
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    rfl

@[simp]
theorem familyAction_apply (x : g) (c : seriesFamilies R ι)
    (F : parameterCurves R (⨂[ℂ] i, H i)) (t : P) :
    (familyAction hsm x c F).1 t = tupleAction ρ (c.1 t) x (F.1 t) := rfl

/-- The action is additive in the element of the algebra. -/
theorem familyAction_add (x y : g) :
    (familyAction hsm (x + y) : seriesFamilies R ι →ₗ[R] _) =
      familyAction hsm x + familyAction hsm y :=
  LinearMap.ext fun c => LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    rw [familyAction_apply, map_add, LinearMap.add_apply]
    rfl

/-- The action is homogeneous in the element of the algebra. -/
theorem familyAction_smul (a : ℂ) (x : g) (c : seriesFamilies R ι) :
    familyAction hsm (a • x) c = algebraMap ℂ R a • familyAction hsm x c :=
  LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    rw [familyAction_apply, map_smul, LinearMap.smul_apply]
    rfl

/-- The action is zero at the zero element. -/
theorem familyAction_zero :
    (familyAction hsm (0 : g) : seriesFamilies R ι →ₗ[R] _) = 0 :=
  LinearMap.ext fun c => LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    rw [familyAction_apply, map_zero, LinearMap.zero_apply]
    rfl

/-- The commutator of two families of loops. -/
theorem familyAction_commutator (c d : seriesFamilies R ι) (x y : g) :
    familyAction hsm x c * familyAction hsm y d - familyAction hsm y d * familyAction hsm x c =
      familyAction hsm ⁅x, y⁆ ⟨_, mul_mem_seriesFamilies c.2 d.2⟩ +
        (algebraMap ℂ R (κ x y * ℓ) *
          ⟨_, residuePairing_mem c.2 d.2⟩) • 1 :=
  LinearMap.ext fun F => Subtype.ext <| funext fun t => by
    have h := LinearMap.congr_fun (CFT.Propagation.tupleAction_comm ρ (c.1 t) (d.1 t) x y) (F.1 t)
    rw [show κ x y * (∑ i, LaurentSeries.residuePairing ℂ (c.1 t i) (d.1 t i)) * ℓ =
      κ x y * ℓ * ∑ i, LaurentSeries.residuePairing ℂ (c.1 t i) (d.1 t i) by ring] at h
    exact h

end FarTopology.ConformalBlocks
