import Canon.Lemmas.Stratified.BalancedTensor
import Canon.Lemmas.Stratified.FiltrationInduction
import Canon.RepresentationTheory.Stratified.Basic

/-!
# Standardization functors: first values

For a standard stratification `S` of a ring `A`: the standardization of the regular module of a
stratum is the bimodule `(A / Jᵢ) ēᵢ`, which is therefore a standard module; standard modules are
standardizations; and on a stratum whose idempotent becomes `1` in `A / Jᵢ` the standardization
functor does not change the underlying group of a module, `A` acting through `A → A / Jᵢ = Cᵢ`.
-/

universe u

open MulOpposite

namespace StandardStratification

variable {A : Type u} [Ring A] (S : StandardStratification A)

/-- The ideal of no idempotent is zero. -/
theorem chainIdeal_zero {n : ℕ} (e : Fin n → A) : chainIdeal e 0 = ⊥ := by
  have h : TwoSidedIdeal.span {a | ∃ j : Fin n, (j : ℕ) < 0 ∧ e j = a} = ⊥ :=
    le_bot_iff.1 (TwoSidedIdeal.span_le.2 fun a ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _))
  rw [chainIdeal, h, TwoSidedIdeal.bot_asIdeal]

/-- The `i`-th idempotent lies in the next ideal of the chain. -/
theorem idem_mem_ideal_succ (i : Fin S.length) : S.idem i ∈ S.ideal (i + 1) :=
  TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩)

/-- The standardization of the regular module of a stratum is the bimodule `(A / Jᵢ) ēᵢ`. -/
noncomputable def standardizationRegular (i : Fin S.length) :
    (S.standardization i).obj (ModuleCat.of (S.StratumRing i) (S.StratumRing i)) ≃ₗ[A]
      S.standardBimodule i :=
  Bimodule.balancedTensor.rid (A₁ := A) (A₂ := S.StratumRing i) (N := S.standardBimodule i)

/-- The module `(A / Jᵢ) ēᵢ` is a standard module, so it has a filtration by standard modules. -/
theorem hasFiltration_standardModule_standardBimodule (i : Fin S.length) :
    Tilting.HasFiltration A (fun x => S.standardModule x) (S.standardBimodule i) :=
  Tilting.hasFiltration_of_linearEquiv_apply (fun x => S.standardModule x)
    (i := ⟨i, ModuleCat.of (S.StratumRing i) (S.StratumRing i), Module.Projective.of_free⟩)
    (S.standardizationRegular i).symm

/-- A filtration by standard modules is a filtration by standardizations. -/
theorem hasFiltration_standardizationModule_of_standardModule {V : Type*} [AddCommGroup V]
    [Module A V] (h : Tilting.HasFiltration A (fun x => S.standardModule x) V) :
    Tilting.HasFiltration A (fun x => S.standardizationModule x) V :=
  h.mono fun x => ⟨⟨x.1, x.2.1⟩, ⟨LinearEquiv.refl A _⟩⟩

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, every element of `A / Jᵢ` lies in the
corner `ēᵢ (A / Jᵢ) ēᵢ`. -/
theorem mem_corner_of_stratumIdem_eq_one (i : Fin S.length) (h : S.stratumIdem i = 1)
    (x : A ⧸ S.ideal i) : x ∈ Subsemigroup.corner (S.stratumIdem i) :=
  (Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem i)).2
    ⟨by rw [h, one_mul], by rw [h, mul_one]⟩

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, every element of `A / Jᵢ` lies in the
bimodule `(A / Jᵢ) ēᵢ`. -/
theorem mem_standardBimodule_of_stratumIdem_eq_one (i : Fin S.length) (h : S.stratumIdem i = 1)
    (x : A ⧸ S.ideal i) : x ∈ S.standardBimodule i := by
  show x * S.stratumIdem i = x
  rw [h, mul_one]

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the algebra of the stratum is all of
`A / Jᵢ`: the map `A → Cᵢ`. -/
def toStratumRing (i : Fin S.length) (h : S.stratumIdem i = 1) : A →+* S.StratumRing i where
  toFun a := ⟨Ideal.Quotient.mk (S.ideal i) a, S.mem_corner_of_stratumIdem_eq_one i h _⟩
  map_one' := Subtype.ext h.symm
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The map `A → Cᵢ` is the quotient map `A → A / Jᵢ` on underlying elements. -/
theorem coe_toStratumRing (i : Fin S.length) (h : S.stratumIdem i = 1) (a : A) :
    (S.toStratumRing i h a).1 = Ideal.Quotient.mk (S.ideal i) a :=
  rfl

/-- The map `A → Cᵢ` is onto, the quotient map `A → A / Jᵢ` being onto. -/
theorem toStratumRing_surjective (i : Fin S.length) (h : S.stratumIdem i = 1) :
    Function.Surjective (S.toStratumRing i h) := fun c => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c.1
  exact ⟨a, Subtype.ext ha⟩

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the bimodule `(A / Jᵢ) ēᵢ` maps to the
algebra `Cᵢ` of the stratum: both are all of `A / Jᵢ`. -/
def standardBimoduleToStratumRing (i : Fin S.length) (h : S.stratumIdem i = 1) :
    S.standardBimodule i →+ S.StratumRing i where
  toFun x := ⟨x.1, S.mem_corner_of_stratumIdem_eq_one i h _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The map `(A / Jᵢ) ēᵢ → Cᵢ` carries the right action of `Cᵢ` to multiplication on the right. -/
theorem standardBimoduleToStratumRing_op_smul (i : Fin S.length) (h : S.stratumIdem i = 1)
    (b : S.StratumRing i) (n : S.standardBimodule i) :
    S.standardBimoduleToStratumRing i h (op b • n) = S.standardBimoduleToStratumRing i h n * b :=
  rfl

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the additive map from the tensor product
`(A / Jᵢ) ēᵢ ⊗ Q` over the algebra `Cᵢ` of the stratum to `Q` that sends the class of `x ⊗ q` to
`x • q`. -/
noncomputable def tensorAddHom (i : Fin S.length) (h : S.stratumIdem i = 1) (Q : Type u)
    [AddCommGroup Q] [Module (S.StratumRing i) Q] :
    Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) Q →+ Q :=
  Bimodule.balancedTensor.liftAddHom
    ((smulAddHom (S.StratumRing i) Q).comp (S.standardBimoduleToStratumRing i h))
    fun b n p => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, smulAddHom_apply, smulAddHom_apply,
        S.standardBimoduleToStratumRing_op_smul, mul_smul]

/-- The value of `tensorAddHom` on an elementary tensor: `x ⊗ q ↦ x • q`. -/
theorem tensorAddHom_tmul (i : Fin S.length) (h : S.stratumIdem i = 1) (Q : Type u)
    [AddCommGroup Q] [Module (S.StratumRing i) Q] (n : S.standardBimodule i) (q : Q) :
    S.tensorAddHom i h Q (Bimodule.balancedTensor.tmul A (S.StratumRing i) n q) =
      S.standardBimoduleToStratumRing i h n • q := by
  rw [tensorAddHom, Bimodule.balancedTensor.liftAddHom_tmul, AddMonoidHom.comp_apply,
    smulAddHom_apply]

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the tensor product `(A / Jᵢ) ēᵢ ⊗ Q` over
the algebra `Cᵢ` of the stratum has the underlying group of `Q`: the class of `x ⊗ q` goes to
`x • q`, and `q` comes from `1 ⊗ q`. -/
noncomputable def tensorAddEquiv (i : Fin S.length) (h : S.stratumIdem i = 1) (Q : Type u)
    [AddCommGroup Q] [Module (S.StratumRing i) Q] :
    Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) Q ≃+ Q where
  toFun := S.tensorAddHom i h Q
  invFun q := Bimodule.balancedTensor.tmul A (S.StratumRing i)
    (⟨1, S.mem_standardBimodule_of_stratumIdem_eq_one i h 1⟩ : S.standardBimodule i) q
  left_inv x := by
    show Bimodule.balancedTensor.tmul A (S.StratumRing i) _ (S.tensorAddHom i h Q x) = x
    induction x using Bimodule.balancedTensor.induction_on with
    | zero => rw [map_zero, Bimodule.balancedTensor.tmul_zero]
    | tmul n p =>
      rw [tensorAddHom_tmul]
      refine (Bimodule.balancedTensor.op_smul_tmul _ _ p).symm.trans ?_
      exact congrArg (Bimodule.balancedTensor.tmul A (S.StratumRing i) · p)
        (Subtype.ext (one_mul n.1))
    | add x y hx hy => rw [map_add, Bimodule.balancedTensor.tmul_add, hx, hy]
  right_inv q := by
    show S.tensorAddHom i h Q (Bimodule.balancedTensor.tmul A (S.StratumRing i) _ q) = q
    rw [tensorAddHom_tmul]
    exact (congrArg (fun c : S.StratumRing i => c • q) (Subtype.ext h.symm)).trans
      (one_smul _ q)
  map_add' := map_add _

/-- The value of `tensorAddEquiv` on an elementary tensor: `x ⊗ q ↦ x • q`. -/
theorem tensorAddEquiv_tmul (i : Fin S.length) (h : S.stratumIdem i = 1) (Q : Type u)
    [AddCommGroup Q] [Module (S.StratumRing i) Q] (n : S.standardBimodule i) (q : Q) :
    S.tensorAddEquiv i h Q (Bimodule.balancedTensor.tmul A (S.StratumRing i) n q) =
      S.standardBimoduleToStratumRing i h n • q :=
  S.tensorAddHom_tmul i h Q n q

/-- Under `tensorAddEquiv`, the algebra `A` acts through `A → Cᵢ`. -/
theorem tensorAddEquiv_smul (i : Fin S.length) (h : S.stratumIdem i = 1) (Q : Type u)
    [AddCommGroup Q] [Module (S.StratumRing i) Q] (a : A)
    (x : Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) Q) :
    S.tensorAddEquiv i h Q (a • x) = S.toStratumRing i h a • S.tensorAddEquiv i h Q x := by
  induction x using Bimodule.balancedTensor.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul n p =>
    rw [Bimodule.balancedTensor.smul_tmul, tensorAddEquiv_tmul, tensorAddEquiv_tmul, ← mul_smul]
    refine congrArg (· • p) (Subtype.ext ?_)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective n.1
    show a • n.1 = Ideal.Quotient.mk (S.ideal i) a * n.1
    rw [← hb]
    rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the standardization of a module `Q` has
the underlying group of `Q`: the class of `x ⊗ q` goes to `x • q`. -/
noncomputable def standardizationAddEquiv (i : Fin S.length) (h : S.stratumIdem i = 1)
    (Q : ModuleCat.{u} (S.StratumRing i)) : (S.standardization i).obj Q ≃+ Q :=
  S.tensorAddEquiv i h Q

/-- Under `standardizationAddEquiv`, the algebra `A` acts through `A → Cᵢ`. -/
theorem standardizationAddEquiv_smul (i : Fin S.length) (h : S.stratumIdem i = 1)
    (Q : ModuleCat.{u} (S.StratumRing i)) (a : A) (x : (S.standardization i).obj Q) :
    S.standardizationAddEquiv i h Q (a • x) =
      S.toStratumRing i h a • S.standardizationAddEquiv i h Q x :=
  S.tensorAddEquiv_smul i h Q a x

end StandardStratification
