import Canon.Other.Proofs.Lemmas.Algebra.Adic.Eval
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Actions of the quantum group on finite free modules over formal power series

An action of the symbols `H i`, `E i`, `F i` on a finite free module over `k⟦ℏ⟧` extends
continuously to series over the free algebra; if the extension kills the relators it kills the
closed ideal they generate and so is an action of `U_ℏ`. On an eigenvector of `H i` of integer
eigenvalue `m` the series `(K i - K i⁻¹) / (q i - (q i)⁻¹)` is the quantum integer `[m]`.

## Main definitions

* `Canon.WeightRepresentation.intertwiner`: the subalgebra on which a linear map intertwines two
  actions.
* `Canon.FormalQuantumGroup.liftEval`: the action of `U_ℏ` given by an action of the symbols.

## Main results

* `Canon.adicEval_eq`: the extension to series is the only one which takes `X` to `X`.
* `Canon.FormalQuantumGroup.adicEval_kRatio`: the value of `(K i - K i⁻¹) / (q i - (q i)⁻¹)`.
-/

open PowerSeries (X)

noncomputable section

namespace Canon

section Adic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {B : Type*} [Ring B]
  [Algebra (PowerSeries k) B] [Algebra k B] [IsScalarTower k (PowerSeries k) B]
  [Module.Free (PowerSeries k) B] [Module.Finite (PowerSeries k) B]

/-- A homomorphism that takes `X` to `X` is the extension of its values on constants. -/
theorem adicEval_eq (ρ : A →ₐ[k] B) (Φ : PowerSeries A →ₐ[k] B)
    (hC : ∀ a, Φ (PowerSeries.C a) = ρ a) (hX : Φ X = (X : PowerSeries k) • 1) :
    Φ = adicEval ρ := by
  refine AlgHom.ext fun u => ?_
  rw [adicEval_apply]
  refine adicSum_unique (k := k) (fun m => ρ (PowerSeries.coeff m u)) fun N => ?_
  induction N generalizing u with
  | zero => exact ⟨Φ u, by rw [Finset.sum_range_zero, sub_zero, pow_zero, one_smul]⟩
  | succ N ih =>
    obtain ⟨r, hr⟩ := ih (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) u)
    refine ⟨r, ?_⟩
    simp only [PowerSeries.coeff_mk] at hr
    rw [sub_eq_iff_eq_add] at hr
    conv_lhs => arg 1; rw [PowerSeries.eq_shift_mul_X_add_const u]
    rw [map_add, map_mul, hC, hX, mul_smul_comm, mul_one, hr, Finset.sum_range_succ', pow_zero,
      one_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply, smul_add, Finset.smul_sum,
      smul_smul, ← pow_succ']
    simp only [smul_smul, ← pow_succ']
    abel

/-- The extension takes `X` to `X`. -/
theorem adicEval_X (ρ : A →ₐ[k] B) : adicEval ρ X = (X : PowerSeries k) • 1 := by
  rw [adicEval_apply]
  refine (adicSum_unique (k := k) (fun m => ρ (PowerSeries.coeff m (X : PowerSeries A))) fun N =>
      ?_).symm
  have h1 : ∀ m, ρ (PowerSeries.coeff m (X : PowerSeries A)) = if m = 1 then 1 else 0 := fun m => by
    rw [PowerSeries.coeff_X, apply_ite ρ, map_one, map_zero]
  simp only [h1, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rcases N with _ | _ | N
  · exact ⟨(X : PowerSeries k) • 1, by rw [if_neg (by omega), sub_zero, pow_zero, one_smul]⟩
  · exact ⟨1, by rw [if_neg (by omega), sub_zero, pow_one]⟩
  · exact ⟨0, by rw [if_pos (by omega), pow_one, sub_self, smul_zero]⟩

/-- The extension of a composite with a homomorphism of the coefficients. -/
theorem adicEval_map {A' : Type*} [Ring A'] [Algebra k A'] (ρ : A →ₐ[k] B) (g : A' →ₐ[k] A)
    (u : PowerSeries A') :
    adicEval ρ (PowerSeries.mapAlgHom g u) = adicEval (ρ.comp g) u := by
  simp [adicEval_apply, PowerSeries.mapAlgHom_apply]

/-- Series of scalars act as themselves. -/
theorem adicEval_ofId (r : PowerSeries k) : adicEval (Algebra.ofId k B) r = r • (1 : B) := by
  refine (AlgHom.congr_fun (adicEval_eq (Algebra.ofId k B)
    ((Algebra.ofId (PowerSeries k) B).restrictScalars k) (fun a => ?_) ?_) r).symm.trans ?_
  · exact (IsScalarTower.algebraMap_apply k (PowerSeries k) B a).symm
  · exact Algebra.algebraMap_eq_smul_one _
  · exact Algebra.algebraMap_eq_smul_one _

/-- Scalar series act as themselves. -/
theorem adicEval_scalarSeries (ρ : A →ₐ[k] B) (r : PowerSeries k) :
    adicEval ρ (FormalQuantumGroup.scalarSeries r) = r • (1 : B) := by
  rw [← adicEval_ofId, show FormalQuantumGroup.scalarSeries r =
      PowerSeries.mapAlgHom (Algebra.ofId k A) r from PowerSeries.ext fun n => by
        simp [FormalQuantumGroup.scalarSeries, PowerSeries.mapAlgHom_apply],
    adicEval_map, show ρ.comp (Algebra.ofId k A) = Algebra.ofId k B from Subsingleton.elim _ _]

/-- An extension which kills a set of series kills the closed ideal it generates. -/
theorem adicEval_eq_zero_of_mem_closedSpan (ρ : A →ₐ[k] B) {S : Set (PowerSeries A)}
    (hS : ∀ x ∈ S, adicEval ρ x = 0) {u : PowerSeries A} (hu : u ∈ HAdic.closedSpan S) :
    adicEval ρ u = 0 := by
  refine eq_zero_of_X_pow_smul (k := k) fun N => ?_
  let J : TwoSidedIdeal (PowerSeries A) := .mk' {y | ∃ r, adicEval ρ y = (X : PowerSeries k) ^ N •
      r}
    ⟨0, by simp⟩
    (fun {y z} ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨r + r', by simp [hr, hr']⟩)
    (fun {y} ⟨r, hr⟩ => ⟨-r, by simp [hr]⟩)
    (fun {y z} ⟨r, hr⟩ => ⟨adicEval ρ y * r, by rw [map_mul, hr, mul_smul_comm]⟩)
    (fun {y z} ⟨r, hr⟩ => ⟨r * adicEval ρ z, by rw [map_mul, hr, smul_mul_assoc]⟩)
  have hJ : TwoSidedIdeal.span (S ∪ {X ^ N}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    · exact ⟨0, by simp [hS y hy]⟩
    · exact ⟨1, by rw [map_pow, adicEval_X, smul_pow, one_pow]⟩
  have h := hJ ((TwoSidedIdeal.mem_iInf _).1 hu N)
  rwa [TwoSidedIdeal.mem_mk'] at h

end Adic

namespace FormalQuantumGroup

section Lift

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B]
  [Algebra (PowerSeries k) B] [Algebra k B] [IsScalarTower k (PowerSeries k) B]
  [Module.Free (PowerSeries k) B] [Module.Finite (PowerSeries k) B]
  {a : I → I → ℤ} {d : I → kˣ}

/-- The homomorphism out of `U_ℏ` given by values of the symbols in a finite free algebra over
`k⟦ℏ⟧` whose extension kills the relators. -/
def liftEval (φ : Free I k →ₐ[k] B) (h : ∀ r, Rel d a r → adicEval φ r = 0) :
    FormalQuantumGroup a d →ₐ[k] B where
  toFun := Quotient.lift (adicEval φ) fun x y hxy => by
    rw [← sub_eq_zero, ← map_sub]
    exact adicEval_eq_zero_of_mem_closedSpan φ h ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
  map_one' := map_one (adicEval φ)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_mul (adicEval φ) x y
  map_zero' := map_zero (adicEval φ)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_add (adicEval φ) x y
  commutes' c := (adicEval φ).commutes c

/-- The value at the class of a series. -/
@[simp]
theorem liftEval_mk (φ : Free I k →ₐ[k] B) (h : ∀ r, Rel d a r → adicEval φ r = 0)
    (u : PowerSeries (Free I k)) : liftEval φ h (mk a d u) = adicEval φ u := rfl

end Lift

end FormalQuantumGroup

namespace WeightRepresentation

attribute [local instance] endAlgebra

section Endomorphisms

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]

/-- The endomorphisms form a scalar tower over the coefficients. -/
theorem endAlgebra_isScalarTower : IsScalarTower k (PowerSeries k) (Module.End (PowerSeries k) M) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] endAlgebra_isScalarTower

variable {A : Type*} [Ring A] [Algebra k A] {M' : Type*} [AddCommGroup M']
  [Module (PowerSeries k) M']

/-- The subalgebra of the elements whose actions are intertwined by a linear map. -/
def intertwiner (f : M →ₗ[PowerSeries k] M') (ρ : A →ₐ[k] Module.End (PowerSeries k) M)
    (ρ' : A →ₐ[k] Module.End (PowerSeries k) M') : Subalgebra k A where
  carrier := {a | f ∘ₗ ρ a = ρ' a ∘ₗ f}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_eq_comp] at ha hb ⊢
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.comp_add, LinearMap.add_comp] at ha hb ⊢
    rw [ha, hb]
  algebraMap_mem' c := by
    show f ∘ₗ ρ (algebraMap k A c) = ρ' (algebraMap k A c) ∘ₗ f
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun x => map_smul f (PowerSeries.C c) x

/-- Membership of the intertwiner. -/
theorem mem_intertwiner {f : M →ₗ[PowerSeries k] M'}
    {ρ : A →ₐ[k] Module.End (PowerSeries k) M} {ρ' : A →ₐ[k] Module.End (PowerSeries k) M'}
    {a : A} : a ∈ intertwiner f ρ ρ' ↔ f ∘ₗ ρ a = ρ' a ∘ₗ f := Iff.rfl

variable [Module.Free (PowerSeries k) M] [Module.Finite (PowerSeries k) M]

/-- On an eigenvector the series in one element act through the eigenvalue. -/
theorem adicEval_map_apply_eigenvector (ρ : A →ₐ[k] Module.End (PowerSeries k) M) {x : A} {t : k}
    {v : M} (hv : ρ x v = PowerSeries.C t • v) (u : PowerSeries (Polynomial k)) :
    adicEval ρ (PowerSeries.mapAlgHom (Polynomial.aeval x) u) v =
      PowerSeries.mapAlgHom (Polynomial.aeval t) u • v := by
  let f : PowerSeries k →ₗ[PowerSeries k] M := LinearMap.toSpanSingleton (PowerSeries k) M v
  let ρ₁ := (Algebra.ofId k (Module.End (PowerSeries k) (PowerSeries k))).comp
    (Polynomial.aeval t : Polynomial k →ₐ[k] k)
  have hp : ∀ p : Polynomial k, ρ (Polynomial.aeval x p) v = PowerSeries.C (p.eval t) • v := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => simp [hp, hp', add_smul]
    | monomial n c =>
      have hn : ∀ n, (ρ x ^ n) v = PowerSeries.C (t ^ n) • v := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul,
            ← map_mul, pow_succ]
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, map_pow,
        WeightRepresentation.endAlgebra_smul, LinearMap.smul_apply, hn, smul_smul, ← map_mul,
        Polynomial.eval_monomial]
  have h : ∀ p, f ∘ₗ ρ₁ p = (ρ.comp (Polynomial.aeval x)) p ∘ₗ f := fun p =>
    LinearMap.ext_ring <| by
      simp [f, ρ₁, hp, Algebra.algebraMap_eq_smul_one, WeightRepresentation.endAlgebra_smul]
  have e := LinearMap.congr_fun (adicEval_intertwine ρ₁ _ f h u) 1
  rw [← adicEval_map, ← adicEval_map, adicEval_ofId] at e
  simpa [f] using e.symm

end Endomorphisms

end WeightRepresentation

namespace FormalQuantumGroup

attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {d : I → kˣ} {M : Type*}
  [AddCommGroup M] [Module (PowerSeries k) M]
  [Module.Free (PowerSeries k) M] [Module.Finite (PowerSeries k) M]
  (φ : Free I k →ₐ[k] Module.End (PowerSeries k) M)

/-- At an integer `m` in the place of `H i` the series `(K i - K i⁻¹) / (q i - (q i)⁻¹)` is the
quantum integer `[m]`. -/
theorem kRatio_intCast (i : I) (m : ℤ) : kRatio d i (m : k) = qInt (q d i) m := by
  refine qDiff_mul_left_cancel d i ?_
  rw [show scalarSeries (A := k) (qDiff d i) = qDiff d i by ext j; simp [scalarSeries]]
  exact (sub_mul_kRatio_intCast d i m).trans (sub_inv_mul_qInt _ m).symm

/-- On an eigenvector of `H i` with integer eigenvalue `(K i - K i⁻¹) / (q i - (q i)⁻¹)` is the
quantum integer. -/
theorem adicEval_kRatio (i : I) {v : M} {m : ℤ} (h : φ (freeH i) v = (m : PowerSeries k) • v) :
    adicEval φ (kRatio d i (freeH i)) v = qInt (q d i) m • v := by
  have hx : φ (freeH i) v = PowerSeries.C ((m : ℤ) : k) • v := by rw [h, map_intCast]
  have e := WeightRepresentation.adicEval_map_apply_eigenvector φ hx
      (kRatio d i (Polynomial.X : Polynomial k))
  rwa [mapAlgHom_kRatio, mapAlgHom_kRatio, Polynomial.aeval_X, Polynomial.aeval_X,
    kRatio_intCast] at e

/-- The Serre relators act as the quantum Serre elements of the operators. -/
theorem adicEval_serre {D : CartanDatum I} {q' : (PowerSeries k)ˣ}
    (hq : ∀ i, q' ^ D.d i = q d i) (x : I → Free I k) (i j : I) :
    adicEval φ (serre d D.a (fun l => PowerSeries.C (x l)) i j) =
      D.quantumSerre q' (fun l => φ (x l)) i j := by
  rw [serre, CartanDatum.quantumSerre, map_sum, hq]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul (adicEval φ), map_pow (adicEval φ), adicEval_scalarSeries, adicEval_C,
    smul_mul_assoc, one_mul]

end FormalQuantumGroup

end Canon

end
