/-
A simple module of quantum affine sl(2) at q = i with a square that is not simple.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSignTensor
import Canon.QuantumGroup.QuantumAffineRepGroup
import Mathlib.Tactic.Module

/-!
# A simple module with a square that is not simple, at `q = i`

At `q = i` the Drinfeld relations hold for `x^+_r = P + (-1) ^ r Q`, `x^-_r = 0`, `h_r = 0` and
`k = K`, whenever `P² = Q² = 0`, `K² = 1` and `K` anticommutes with `P` and `Q`.

* `EvalSign.evenOddHom`: this map.
* `EvalSign.exists_simple_square_not_simple`: for the two-dimensional module with `P`, `Q` the
  matrix units and `K = diag(1, -1)`, the square has dimension four and the line of the tensor
  product of the top vectors generates a plane.
-/

open TensorProduct

noncomputable section

namespace QuantumGroup.QuantumAffine.EvalSign

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The value of `q_i` for `sl(2)`. -/
theorem qPow_slTwo (i : Fin 1) : qPow CartanDatum.slTwo unitI i = unitI := by
  simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The value of `q_i ^ (± a_ij)` for `sl(2)`. -/
theorem coe_zpow_cartan (s : ℤˣ) (i j : Fin 1) :
    ((qPow CartanDatum.slTwo unitI i ^ ((s : ℤ) * CartanDatum.slTwo.cartan i j) : ℂˣ) : ℂ) =
      -1 := by
  rw [Subsingleton.elim j i, qPow_slTwo, CartanDatum.cartan_diag]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [unitI, zpow_ofNat, zpow_neg]

/-- The `q`-integers `[2n]` vanish at `q = i`. -/
theorem qInt_mul_two (n : ℤ) : qInt unitI (n * 2) = 0 := by
  have h : (unitI : ℂ) - ((unitI⁻¹ : ℂˣ) : ℂ) ≠ 0 := by simp [unitI, Complex.inv_I]
  apply mul_left_cancel₀ h
  rw [sub_inv_mul_qInt, mul_zero, sub_eq_zero, mul_comm, zpow_mul, zpow_neg, zpow_mul]
  have h2 : unitI ^ (2 : ℤ) = -1 := Units.ext (by simp [unitI])
  rw [h2, ← inv_zpow]
  simp

/-- The values on the generators. -/
def evenOddGen (P Q K : A) : Gen (Fin 1) → A
  | .inl (s, _, r) => if s = 1 then P + ((-1 : ℂ) ^ r) • Q else 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => K
  | .inr (.inr (.inr _)) => 1

/-- The Cartan modes other than the one of degree zero vanish. -/
theorem evenOdd_freePhi (P Q K : A) (s : ℤˣ) (i : Fin 1) (n : ℤ) :
    FreeAlgebra.lift ℂ (evenOddGen P Q K) (freePhi CartanDatum.slTwo unitI s i n) =
      if n = 0 then K else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, evenOddGen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hN : ((s : ℤ) * n).toNat ≠ 0 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega
      have hz : ∀ b : ℕ → A, (∀ m, b m = 0) → expCoeff b ((s : ℤ) * n).toNat = 0 := by
        intro b hb
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else b m) = 0 := by ext m; simp [hb]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ fun m => by split <;> simp [freeH, evenOddGen], mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The algebra map with `x^+_r ↦ P + (-1) ^ r Q`, `x^-_r ↦ 0`, `h_r ↦ 0` and `k ↦ K`. -/
def evenOddHom (P Q K : A) (hK : K * K = 1) (hP : P * P = 0) (hQ : Q * Q = 0)
    (hKP : K * P = -(P * K)) (hKQ : K * Q = -(Q * K)) :
    QuantumAffine CartanDatum.slTwo unitI →ₐ[ℂ] A :=
  lift (evenOddGen P Q K) (by
    have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ (evenOddGen P Q K) (freeCPow n) = 1 := by
      intro n
      unfold freeCPow freeC
      split <;> simp [evenOddGen]
    have hz : ∀ n : ℤ, (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := fun n => by
      rw [zpow_add_one₀ (by norm_num)]
      ring
    rintro u w (⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, evenOddGen]
    · simp [freeC, evenOddGen]
    · simp [freeK, evenOddGen, hK]
    · simp [freeK, evenOddGen]
    · simp [freeK, freeH, evenOddGen]
    · rw [coe_zpow_cartan]
      simp only [freeK, freeX, map_mul, map_smul, FreeAlgebra.lift_ι_apply, evenOddGen]
      split
      · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hKP, hKQ]
        module
      · simp
    · split <;> simp [freeH, evenOddGen, hc]
    · rw [Subsingleton.elim j i, qPow_slTwo, CartanDatum.cartan_diag, qInt_mul_two, mul_zero,
        zero_smul]
      simp [freeH, freeX, evenOddGen]
    · rw [coe_zpow_cartan]
      simp only [freeX, map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, evenOddGen]
      split
      · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hP, hQ, hz]
        module
      · simp
    · rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hc, hc, one_mul, one_mul,
        evenOdd_freePhi, evenOdd_freePhi, sub_self, smul_zero]
      simp [freeX, evenOddGen]
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij)

/-- The value at a generator. -/
theorem evenOddHom_mk_ι (P Q K : A) (hK : K * K = 1) (hP : P * P = 0) (hQ : Q * Q = 0)
    (hKP : K * P = -(P * K)) (hKQ : K * Q = -(Q * K)) (g : Gen (Fin 1)) :
    evenOddHom P Q K hK hP hQ hKP hKQ (mk CartanDatum.slTwo unitI (FreeAlgebra.ι ℂ g)) =
      evenOddGen P Q K g := by
  rw [evenOddHom, lift_mk, FreeAlgebra.lift_ι_apply]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A module given by such endomorphisms is of type 1. -/
theorem evenOdd_isTypeOne (P Q K : Module.End ℂ V) (hK : K * K = 1) (hP : P * P = 0)
    (hQ : Q * Q = 0) (hKP : K * P = -(P * K)) (hKQ : K * Q = -(Q * K)) :
    IsTypeOne CartanDatum.slTwo unitI (RepModule (evenOddHom P Q K hK hP hQ hKP hKQ)) := by
  set ρ := evenOddHom P Q K hK hP hQ hKP hKQ
  refine ⟨fun v => ?_, eq_top_iff.2 fun v _ => ?_⟩
  · rw [RepModule.smul_def, show ρ (cHalf CartanDatum.slTwo unitI 1) = 1 from
      evenOddHom_mk_ι P Q K hK hP hQ hKP hKQ _]
    rfl
  · obtain ⟨u, rfl⟩ := (RepModule.of ρ).surjective v
    have hu : u = (1 / 2 : ℂ) • (u + K u) + (1 / 2 : ℂ) • (u - K u) := by module
    have hk : ∀ i, ρ (k CartanDatum.slTwo unitI 1 i) = K := fun i =>
      evenOddHom_mk_ι P Q K hK hP hQ hKP hKQ _
    have hKK : K (K u) = u := LinearMap.congr_fun hK u
    rw [hu, map_add, map_smul, map_smul]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fun _ => 0) fun i => ?_))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fun _ => 2) fun i => ?_))
    · rw [RepModule.smul_of, hk, zpow_zero, Units.val_one, one_smul, map_add, hKK, add_comm]
    · rw [RepModule.smul_of, hk, qPow_slTwo, ← map_smul]
      congr 1
      simp [unitI, zpow_ofNat, hKK]

section Model

/-- The first matrix unit. -/
def upperUnit : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := ![v 1, 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- The second matrix unit. -/
def lowerUnit : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := ![0, v 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- The grading `diag(1, -1)`. -/
def gradingSign : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := ![v 0, -v 1]
  map_add' v w := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- The relations of the three endomorphisms. -/
theorem model_rels :
    gradingSign * gradingSign = 1 ∧ upperUnit * upperUnit = 0 ∧ lowerUnit * lowerUnit = 0 ∧
      gradingSign * upperUnit = -(upperUnit * gradingSign) ∧
      gradingSign * lowerUnit = -(lowerUnit * gradingSign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun v => funext fun i => ?_ <;>
    fin_cases i <;> simp [gradingSign, upperUnit, lowerUnit]

/-- An endomorphism of the square given by the coproduct of an odd one. -/
def pairOdd (X : Module.End ℂ (Fin 2 → ℂ)) :
    Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  TensorProduct.map X gradingSign + TensorProduct.map LinearMap.id X

/-- The grading of the square. -/
def pairSign : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  TensorProduct.map gradingSign gradingSign

/-- The coproduct of an odd endomorphism with square zero is one. -/
theorem pairOdd_rels {X : Module.End ℂ (Fin 2 → ℂ)} (hX : X * X = 0)
    (hKX : gradingSign * X = -(X * gradingSign)) :
    pairOdd X * pairOdd X = 0 ∧ pairSign * pairOdd X = -(pairOdd X * pairSign) := by
  have h1 : ∀ v, X (X v) = 0 := LinearMap.congr_fun hX
  have h2 : ∀ v, gradingSign (X v) = -X (gradingSign v) := LinearMap.congr_fun hKX
  constructor <;> refine TensorProduct.ext' fun v w => ?_
  · simp [pairOdd, h1, h2, TensorProduct.tmul_neg]
  · simp [pairOdd, pairSign, h2, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    abel

/-- The grading of the square is an involution. -/
theorem pairSign_mul_pairSign : pairSign * pairSign = 1 := by
  refine TensorProduct.ext' fun v w => ?_
  simp only [pairSign, Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply]
  rw [show ∀ u, gradingSign (gradingSign u) = u from LinearMap.congr_fun model_rels.1,
    show ∀ u, gradingSign (gradingSign u) = u from LinearMap.congr_fun model_rels.1]

/-- The representation on the plane. -/
abbrev planeHom : QuantumAffine CartanDatum.slTwo unitI →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  evenOddHom upperUnit lowerUnit gradingSign model_rels.1 model_rels.2.1 model_rels.2.2.1
    model_rels.2.2.2.1 model_rels.2.2.2.2

/-- The representation on the square of the plane. -/
abbrev pairHom : QuantumAffine CartanDatum.slTwo unitI →ₐ[ℂ]
    Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  evenOddHom (pairOdd upperUnit) (pairOdd lowerUnit) pairSign pairSign_mul_pairSign
    (pairOdd_rels model_rels.2.1 model_rels.2.2.2.1).1
    (pairOdd_rels model_rels.2.2.1 model_rels.2.2.2.2).1
    (pairOdd_rels model_rels.2.1 model_rels.2.2.2.1).2
    (pairOdd_rels model_rels.2.2.1 model_rels.2.2.2.2).2

/-- The plane as a type 1 module. -/
def planeModule : TypeOneModule CartanDatum.slTwo unitI :=
  @TypeOneModule.mk _ _ unitI (RepModule planeHom) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))) (evenOdd_isTypeOne _ _ _ _ _ _ _ _)

/-- The square of the plane as a type 1 module. -/
def pairModule : TypeOneModule CartanDatum.slTwo unitI :=
  @TypeOneModule.mk _ _ unitI (RepModule pairHom) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))))
    (evenOdd_isTypeOne _ _ _ _ _ _ _ _)

/-- The square of the plane is its tensor product with itself. -/
theorem isTensorProduct_planeModule :
    IsTensorProduct CartanDatum.slTwo unitI planeModule planeModule pairModule := by
  let φ : planeModule ⊗[ℂ] planeModule ≃ₗ[ℂ] pairModule :=
    (TensorProduct.congr (RepModule.of planeHom).symm (RepModule.of planeHom).symm).trans
      (RepModule.of pairHom)
  refine ⟨[], 0, isHighestRootPath_nil, φ, fun v w => ?_⟩
  let v₀ : Fin 2 → ℂ := (RepModule.of planeHom).symm v
  let w₀ : Fin 2 → ℂ := (RepModule.of planeHom).symm w
  have h₁ : ∀ a : QuantumAffine CartanDatum.slTwo unitI,
      a • φ (v ⊗ₜ w) = RepModule.of pairHom (pairHom a (v₀ ⊗ₜ w₀)) := fun a => rfl
  have h₂ : ∀ a b : QuantumAffine CartanDatum.slTwo unitI,
      φ ((a • v) ⊗ₜ (b • w)) = RepModule.of pairHom (planeHom a v₀ ⊗ₜ planeHom b w₀) :=
    fun a b => rfl
  have h₃ : ∀ a : QuantumAffine CartanDatum.slTwo unitI,
      φ ((a • v) ⊗ₜ w) = RepModule.of pairHom (planeHom a v₀ ⊗ₜ w₀) := fun a => rfl
  have h₄ : ∀ b : QuantumAffine CartanDatum.slTwo unitI,
      φ (v ⊗ₜ (b • w)) = RepModule.of pairHom (v₀ ⊗ₜ planeHom b w₀) := fun b => rfl
  have hg : ∀ g, pairHom (mk _ _ (FreeAlgebra.ι ℂ g)) = _ := evenOddHom_mk_ι _ _ _ _ _ _ _ _
  have hg' : ∀ g, planeHom (mk _ _ (FreeAlgebra.ι ℂ g)) = _ := evenOddHom_mk_ι _ _ _ _ _ _ _ _
  have hf : fZero CartanDatum.slTwo unitI [] 0 =
      k CartanDatum.slTwo unitI 1 0 * x CartanDatum.slTwo unitI 1 0 (-1) := by
    rw [fZero, kTheta, show (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
        ((1 : ℤˣ) : ℤ) * pathSum [] 0 y) = Finsupp.single 0 1 from
      Finsupp.ext fun y => by simp [pathSum, Fin.eq_zero y], kMonomial_single, zpow_one]
    rfl
  have ht : ∀ s : ℤˣ, kTheta CartanDatum.slTwo unitI [] 0 s = k CartanDatum.slTwo unitI s 0 := by
    intro s
    rw [kTheta, show (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
        (s : ℤ) * pathSum [] 0 y) = Finsupp.single 0 (s : ℤ) from
      Finsupp.ext fun y => by simp [pathSum, Fin.eq_zero y], kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> rfl
  have hKK : ∀ u, gradingSign (gradingSign u) = u := LinearMap.congr_fun model_rels.1
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩
  all_goals
    simp only [h₁, map_add φ, h₂, h₃, h₄]
    first
      | refine (congrArg (RepModule.of pairHom) ?_).trans (map_add (RepModule.of pairHom) _ _)
      | refine congrArg (RepModule.of pairHom) ?_
    simp only [eZero_slTwo, hf, ht, map_mul, x, k, freeX, freeK, hg, hg', evenOddGen,
      Module.End.mul_apply]
  · simp [pairOdd, TensorProduct.tmul_add, TensorProduct.add_tmul]
    module
  · simp
  · simp [pairSign]
  · simp
  · simp [pairOdd, pairSign, hKK, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module

/-- The plane is simple. -/
theorem isSimpleModule_planeModule :
    IsSimpleModule (QuantumAffine CartanDatum.slTwo unitI) planeModule := by
  have : Nontrivial planeModule := inferInstanceAs (Nontrivial (Fin 2 → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw u => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.of planeHom).surjective w
  obtain ⟨u, rfl⟩ := (RepModule.of planeHom).surjective u
  have hx : ∀ r, planeHom (x CartanDatum.slTwo unitI 1 0 r) =
      upperUnit + ((-1 : ℂ) ^ r) • lowerUnit := fun r => evenOddHom_mk_ι _ _ _ _ _ _ _ _ _
  let E := (1 / 2 : ℂ) • (x CartanDatum.slTwo unitI 1 0 0 + x CartanDatum.slTwo unitI 1 0 1)
  let F := (1 / 2 : ℂ) • (x CartanDatum.slTwo unitI 1 0 0 - x CartanDatum.slTwo unitI 1 0 1)
  have hE : planeHom E = upperUnit := by
    simp only [E, map_smul, map_add, hx, zpow_zero, zpow_one]
    module
  have hF : planeHom F = lowerUnit := by
    simp only [F, map_smul, map_sub, hx, zpow_zero, zpow_one]
    module
  obtain ⟨z, hz⟩ : ∃ z, planeHom z w = ![1, 0] := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (by
        rw [show w = 0 from funext fun j => by fin_cases j <;> assumption, map_zero]
        rfl)
      refine ⟨(w 1)⁻¹ • E, ?_⟩
      rw [map_smul, hE]
      funext j
      fin_cases j <;> simp [upperUnit, h1]
    · exact ⟨(w 0)⁻¹ • (E * F), by rw [map_smul, map_mul, hE, hF]; simp [upperUnit, lowerUnit, h0]⟩
  refine ⟨(u 0 • (1 : QuantumAffine CartanDatum.slTwo unitI) + u 1 • F) * z, ?_⟩
  refine Eq.trans (?_ : _ = RepModule.of planeHom
    (planeHom ((u 0 • (1 : QuantumAffine CartanDatum.slTwo unitI) + u 1 • F) * z) w)) ?_
  · rfl
  rw [map_mul, Module.End.mul_apply, hz, map_add, map_smul, map_smul, map_one, hF]
  congr 1
  funext j
  fin_cases j <;> simp [lowerUnit]

/-- The square of the plane is not simple: the product of the top vectors generates a plane. -/
theorem not_isSimpleModule_pairModule :
    ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo unitI) pairModule := by
  intro h
  let e : Fin 2 → ℂ := ![1, 0]
  let f : Fin 2 → ℂ := ![0, 1]
  let a : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := e ⊗ₜ e
  let b : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := f ⊗ₜ e + e ⊗ₜ f
  let N := Submodule.span ℂ ({a, b} : Set ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))
  have v : upperUnit e = 0 ∧ upperUnit f = e ∧ lowerUnit e = f ∧ lowerUnit f = 0 ∧
      gradingSign e = e ∧ gradingSign f = -f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [upperUnit, lowerUnit, gradingSign, e, f]
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := v
  have Pa : pairOdd upperUnit a = 0 := by simp [pairOdd, a, v₁]
  have Pb : pairOdd upperUnit b = (2 : ℂ) • a := by
    simp [pairOdd, a, b, v₁, v₂, v₅, v₆]
    module
  have Qa : pairOdd lowerUnit a = b := by simp [pairOdd, a, b, v₃, v₅]
  have Qb : pairOdd lowerUnit b = 0 := by
    simp [pairOdd, b, v₃, v₄, v₅, v₆, TensorProduct.tmul_neg]
  have Ka : pairSign a = a := by simp [pairSign, a, v₅]
  have Kb : pairSign b = -b := by
    simp [pairSign, b, v₅, v₆, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    abel
  have ha : a ∈ N := Submodule.subset_span (by simp)
  have hb : b ∈ N := Submodule.subset_span (by simp)
  have hgen : ∀ X ∈ ({pairOdd upperUnit, pairOdd lowerUnit, pairSign} :
      Set (Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))), ∀ n ∈ N, X n ∈ N := by
    intro X hX n hn
    refine (Submodule.span_le (p := N.comap X)).2 ?_ hn
    rintro y (rfl | rfl) <;> rcases hX with rfl | rfl | rfl <;>
      simp only [SetLike.mem_coe, Submodule.mem_comap, Pa, Pb, Qa, Qb, Ka, Kb]
    exacts [zero_mem _, hb, ha, Submodule.smul_mem _ _ ha, zero_mem _, neg_mem hb]
  have hall : ∀ z, ∀ n ∈ N, pairHom z n ∈ N := by
    intro z
    obtain ⟨z, rfl⟩ := mk_surjective z
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      intro n hn
      rw [AlgHom.commutes, AlgHom.commutes]
      exact Submodule.smul_mem _ _ hn
    | grade1 g =>
      intro n hn
      rw [show pairHom (mk _ _ (FreeAlgebra.ι ℂ g)) = _ from evenOddHom_mk_ι _ _ _ _ _ _ _ _ g]
      match g with
      | .inl (s, _, r) =>
        simp only [evenOddGen]
        split
        · exact add_mem (hgen _ (.inl rfl) n hn)
            (Submodule.smul_mem _ _ (hgen _ (.inr (.inl rfl)) n hn))
        · exact zero_mem _
      | .inr (.inl _) => exact zero_mem _
      | .inr (.inr (.inl _)) => exact hgen _ (.inr (.inr rfl)) n hn
      | .inr (.inr (.inr _)) => exact hn
    | mul y z hy hz =>
      intro n hn
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact hy _ (hz n hn)
    | add y z hy hz =>
      intro n hn
      rw [map_add, map_add]
      exact add_mem (hy n hn) (hz n hn)
  let M : Submodule (QuantumAffine CartanDatum.slTwo unitI) pairModule :=
    { carrier := {m | (RepModule.of pairHom).symm m ∈ N}
      add_mem' := fun hm hn => N.add_mem hm hn
      zero_mem' := N.zero_mem
      smul_mem' := fun z m hm => hall z _ hm }
  have htop : M = ⊤ := by
    refine (eq_bot_or_eq_top M).resolve_left fun hM => ?_
    have h0 : a = 0 := (Submodule.mem_bot (QuantumAffine CartanDatum.slTwo unitI)
      (M := pairModule)).1 (hM ▸ (show (RepModule.of pairHom a : pairModule) ∈ M from ha))
    have := congrArg (TensorProduct.lid ℂ ℂ ∘ TensorProduct.map
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) h0
    simp [a, e] at this
  have hff : f ⊗ₜ[ℂ] f ∈ N := show RepModule.of pairHom (f ⊗ₜ[ℂ] f) ∈ M from htop ▸ trivial
  let g := (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)
  have hg : N ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro y (rfl | rfl) <;> simp [g, a, b, e, f]
  have h1 : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0 := by simpa [g, f] using hg hff
  simpa using congrArg (TensorProduct.lid ℂ ℂ) h1

/-- A square of the plane for the coproduct that is not simple. -/
theorem exists_simple_square_not_simple :
    ∃ S T : TypeOneModule CartanDatum.slTwo unitI,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo unitI) S ∧
        IsTensorProduct CartanDatum.slTwo unitI S S T ∧
        ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo unitI) T :=
  ⟨planeModule, pairModule, isSimpleModule_planeModule, isTensorProduct_planeModule,
    not_isSimpleModule_pairModule⟩

end Model

end QuantumGroup.QuantumAffine.EvalSign
