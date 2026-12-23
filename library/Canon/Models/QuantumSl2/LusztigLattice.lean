import Canon.Models.QuantumSl2.DividedPowers
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core

noncomputable section
open FreeAlgebra QuantumGroup

namespace UqSl2
universe u
variable {k : Type u} [Field k]

/-- The Cartan matrix `(2)` of `sl₂`, indexed by `Fin 1`. -/
abbrev sl2Cartan : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- The symmetriser `d = 1` of `sl₂`. -/
abbrev sl2Sym : Fin 1 → ℕ := ![1]

/-- The library's generators over `Fin 1`, read as generators of `U q`. -/
def ofLGen : QuantumGroup.Gen (Fin 1) → Gen
  | .E _ => .E
  | .F _ => .F
  | .K _ => .K
  | .Kinv _ => .Kinv

/-- `((q ^ sl2Sym i) ^ sl2Cartan i j : kˣ) = q ^ 2`. -/
theorem sl2_coeff (q : kˣ) (i j : Fin 1) :
    ((q ^ sl2Sym i) ^ sl2Cartan i j : kˣ) = q ^ 2 := by
  fin_cases i; fin_cases j; simp [zpow_ofNat]

/-- The map `UqAt (2) 1 q → U q`, generators to generators. -/
def ofUqAt (q : kˣ) : UqAt sl2Cartan sl2Sym q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => gen (ofLGen g), by
    intro x y h
    cases h with
    | K_Kinv i => simp [ofLGen, K_mul_Kinv]
    | Kinv_K i => simp [ofLGen, Kinv_mul_K]
    | K_K i j => simp [ofLGen]
    | K_E i j => simpa [ofLGen, sl2_coeff] using K_mul_E (q := q)
    | K_F i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ofLGen]
      rw [zpow_neg, sl2_coeff, K_mul_F]; simp
    | E_F i => simpa [ofLGen] using E_F_comm (q := q)
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- `ofUqAt q (UqAt.gen sl2Cartan sl2Sym q g) = gen (ofLGen g)`. -/
theorem ofUqAt_gen (q : kˣ) (g : QuantumGroup.Gen (Fin 1)) :
    ofUqAt q (UqAt.gen sl2Cartan sl2Sym q g) = gen (ofLGen g) := by
  simp [ofUqAt, UqAt.gen]

/-- `((ratParam k : RatFunc k)) ^ 2 ≠ 1`. -/
theorem ratParam_sq_ne_one : ((ratParam k : RatFunc k)) ^ 2 ≠ 1 := by
  intro h
  have h2 : (Polynomial.X ^ 2 : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective k
    simpa [ratParam, RatFunc.algebraMap_X] using h
  have := congrArg Polynomial.natDegree h2
  simp at this

section Lattice
variable (q : kˣ)

/-- If `f ∈ regularAt k (q : k)` and `RatFunc.eval (RingHom.id k) (q : k) f ≠ 0`, then `f⁻¹ ∈
regularAt k (q : k)`. -/
theorem inv_mem_regularAt {f : RatFunc k} (hf : f ∈ regularAt k (q : k))
    (h : RatFunc.eval (RingHom.id k) (q : k) f ≠ 0) : f⁻¹ ∈ regularAt k (q : k) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at h
  show Polynomial.eval₂ _ _ _ ≠ 0
  intro h0
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_inv_dvd hf0) h0
  apply h
  rw [RatFunc.eval, this, zero_div]

/-- An element of `O = regularAt q` with nonzero value at `q`, as a unit of `O`. -/
def regUnit (f : regularAt k (q : k)) (h : evalAt k (q : k) f ≠ 0) :
    (regularAt k (q : k))ˣ where
  val := f
  inv := ⟨(f : RatFunc k)⁻¹, inv_mem_regularAt q f.2 h⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (by rintro h0; apply h; simp [evalAt, h0]))
  inv_val := Subtype.ext (inv_mul_cancel₀ (by rintro h0; apply h; simp [evalAt, h0]))

/-- `(RatFunc.X : RatFunc k) ∈ regularAt k (q : k)`. -/
theorem X_mem_regularAt : (RatFunc.X : RatFunc k) ∈ regularAt k (q : k) := by
  show Polynomial.eval₂ _ _ _ ≠ 0
  simp

/-- `evalAt k (q : k) ⟨RatFunc.X, X_mem_regularAt q⟩ = q`. -/
theorem evalAt_X : evalAt k (q : k) ⟨RatFunc.X, X_mem_regularAt q⟩ = q := by
  simp [evalAt]

/-- The parameter `v` as a unit of `O`. -/
def vO : (regularAt k (q : k))ˣ :=
  regUnit q ⟨RatFunc.X, X_mem_regularAt q⟩ (by rw [evalAt_X]; exact q.ne_zero)

/-- `Units.map (regularAt k (q : k)).val.toMonoidHom (vO q) = ratParam k`. -/
theorem map_vO_val : Units.map (regularAt k (q : k)).val.toMonoidHom (vO q) = ratParam k :=
  Units.ext rfl

/-- `Units.map (evalAt k (q : k)).toMonoidHom (vO q) = q`. -/
theorem map_vO_ev : Units.map (evalAt k (q : k)).toMonoidHom (vO q) = q :=
  Units.ext (evalAt_X q)

/-- `((((vO q ^ m : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) : RatFunc k) = ((ratParam k :
RatFunc k)) ^ m`. -/
theorem val_vO_zpow (m : ℤ) :
    ((((vO q ^ m : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) : RatFunc k) =
      ((ratParam k : RatFunc k)) ^ m := by
  have h := congrArg (fun u : (RatFunc k)ˣ => (u : RatFunc k))
    (map_zpow (Units.map (regularAt k (q : k)).val.toMonoidHom) (vO q) m)
  simp only [map_vO_val, Units.coe_map] at h
  rw [← Units.val_zpow_eq_zpow_val]; exact h

/-- `evalAt k (q : k) (((vO q ^ m : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) = (q : k) ^ m`.
-/
theorem ev_vO_zpow (m : ℤ) :
    evalAt k (q : k) (((vO q ^ m : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) =
      (q : k) ^ m := by
  have h := congrArg (fun u : kˣ => (u : k))
    (map_zpow (Units.map (evalAt k (q : k)).toMonoidHom) (vO q) m)
  simp only [map_vO_ev, Units.coe_map] at h
  rw [← Units.val_zpow_eq_zpow_val]; exact h

variable {q}

/-- If `(q : k) ^ 2 ≠ 1`, then `evalAt k (q : k) (((vO q : (regularAt k (q : k))ˣ) : regularAt k (q
: k)) - ((vO q)⁻¹ : (regularAt k (q : k))ˣ)) ≠ 0`. -/
theorem ev_sub_ne (hq : (q : k) ^ 2 ≠ 1) :
    evalAt k (q : k) (((vO q : (regularAt k (q : k))ˣ) : regularAt k (q : k)) -
      ((vO q)⁻¹ : (regularAt k (q : k))ˣ)) ≠ 0 := by
  have h1 := ev_vO_zpow q 1
  have h2 := ev_vO_zpow q (-1)
  simp only [zpow_one, zpow_neg] at h1 h2
  rw [map_sub, h1, h2, sub_ne_zero]
  intro h
  apply hq
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  field_simp at h
  simpa [sq] using h

/-- `v - v⁻¹` as a unit of `O` (for `q² ≠ 1`). -/
def wO (hq : (q : k) ^ 2 ≠ 1) : (regularAt k (q : k))ˣ := regUnit q _ (ev_sub_ne hq)

/-- `[a]_v / (v - v⁻¹)` in `O`, the coefficient of the PBW operator of `E`. -/
def eO (hq : (q : k) ^ 2 ≠ 1) (a : ℕ) : regularAt k (q : k) :=
  ((((vO q ^ (a : ℤ) : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) -
    ((vO q ^ (-(a : ℤ)) : (regularAt k (q : k))ˣ))) * (((wO hq)⁻¹ : (regularAt k (q : k))ˣ) ^ 2)

/-- If `(q : k) ^ 2 ≠ 1`, then `((eO hq a : regularAt k (q : k)) : RatFunc k) = eCoeff (ratParam k)
a`. -/
theorem val_eO (hq : (q : k) ^ 2 ≠ 1) (a : ℕ) :
    ((eO hq a : regularAt k (q : k)) : RatFunc k) = eCoeff (ratParam k) a := by
  have h1 := val_vO_zpow q (-1)
  simp only [zpow_neg, zpow_one] at h1
  simp only [eO, eCoeff, wO, regUnit, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow,
    val_vO_zpow, Units.inv_mk]
  rw [div_eq_mul_inv, ← inv_pow]
  congr 3

/-- If `(q : k) ^ 2 ≠ 1`, then `evalAt k (q : k) (eO hq a) = eCoeff q a`. -/
theorem ev_eO (hq : (q : k) ^ 2 ≠ 1) (a : ℕ) : evalAt k (q : k) (eO hq a) = eCoeff q a := by
  have h1 := ev_vO_zpow q 1
  have h2 := ev_vO_zpow q (-1)
  simp only [zpow_neg, zpow_one] at h1 h2
  have hw : evalAt k (q : k) (((wO hq)⁻¹ : (regularAt k (q : k))ˣ) : regularAt k (q : k)) =
      ((q : k) - (q : k)⁻¹)⁻¹ := by
    have hw' : evalAt k (q : k) ((wO hq : (regularAt k (q : k))ˣ) : regularAt k (q : k)) =
        (q : k) - (q : k)⁻¹ := by
      rw [show ((wO hq : (regularAt k (q : k))ˣ) : regularAt k (q : k)) =
        ((vO q : (regularAt k (q : k))ˣ) : regularAt k (q : k)) -
          ((vO q)⁻¹ : (regularAt k (q : k))ˣ) from rfl, map_sub, h1, h2]
    apply eq_inv_of_mul_eq_one_left
    rw [← hw', ← map_mul, Units.inv_mul, map_one]
  simp only [eO, eCoeff, map_mul, map_sub, map_pow, ev_vO_zpow, hw, div_eq_mul_inv, inv_pow]

end Lattice

section Lattice
variable (q : kˣ)

/-- The `O`-lattice `O[ℕ × ℤ × ℕ]`, `O = regularAt q`. -/
abbrev Lat := (ℕ × ℤ × ℕ) →₀ regularAt k (q : k)

/-- The inclusion of the lattice into the PBW module of `U_v` over `k(v)`. -/
def latIncl : Lat q →ₗ[regularAt k (q : k)] PBWModule (RatFunc k) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap (regularAt k (q : k)) (RatFunc k))

/-- The reduction of the lattice to the PBW module of `U_q`, `v ↦ q`. -/
def latRed : Lat q →+ PBWModule k :=
  Finsupp.mapRange.addMonoidHom (evalAt k (q : k)).toRingHom.toAddMonoidHom

variable {q}

/-- `latIncl q (Finsupp.single σ o) = Finsupp.single σ (o : RatFunc k)`. -/
@[simp] theorem latIncl_single (σ : ℕ × ℤ × ℕ) (o : regularAt k (q : k)) :
    latIncl q (Finsupp.single σ o) = Finsupp.single σ (o : RatFunc k) := by
  simp [latIncl]

/-- `latRed q (Finsupp.single σ o) = Finsupp.single σ (evalAt k (q : k) o)`. -/
@[simp] theorem latRed_single (σ : ℕ × ℤ × ℕ) (o : regularAt k (q : k)) :
    latRed q (Finsupp.single σ o) = Finsupp.single σ (evalAt k (q : k) o) := by
  simp [latRed]

/-- `latRed q (o • l) = evalAt k (q : k) o • latRed q l`. -/
theorem latRed_smul (o : regularAt k (q : k)) (l : Lat q) :
    latRed q (o • l) = evalAt k (q : k) o • latRed q l := by
  ext σ; simp [latRed]

/-- `Function.Injective (latIncl q)`. -/
theorem latIncl_injective : Function.Injective (latIncl q) :=
  Finsupp.mapRange_injective _ (by simp) Subtype.val_injective

/-- `(((((vO q ^ m)⁻¹ : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) : RatFunc k) = (((ratParam k
: RatFunc k)) ^ m)⁻¹`. -/
theorem val_vO_zpow_inv (m : ℤ) :
    (((((vO q ^ m)⁻¹ : (regularAt k (q : k))ˣ)) : regularAt k (q : k)) : RatFunc k) =
      (((ratParam k : RatFunc k)) ^ m)⁻¹ := by
  rw [← zpow_neg, val_vO_zpow, zpow_neg]

/-- `evalAt k (q : k) (((vO q ^ m)⁻¹ : (regularAt k (q : k))ˣ) : regularAt k (q : k)) = ((q : k) ^
m)⁻¹`. -/
theorem ev_vO_zpow_inv (m : ℤ) :
    evalAt k (q : k) (((vO q ^ m)⁻¹ : (regularAt k (q : k))ˣ) : regularAt k (q : k)) =
      ((q : k) ^ m)⁻¹ := by
  rw [← zpow_neg, ev_vO_zpow, zpow_neg]

variable (hq : (q : k) ^ 2 ≠ 1)

local notation "vz" m => (((vO q ^ (m : ℤ) : (regularAt k (q : k))ˣ)) : regularAt k (q : k))

/-- The lattice operator of `E`. -/
def latE : Lat q →ₗ[regularAt k (q : k)] Lat q :=
  Finsupp.linearCombination _ fun σ =>
    (vz (-2 * σ.2.1)) • Finsupp.single (σ.1, σ.2.1, σ.2.2 + 1) 1 +
      eO hq σ.1 • ((vz (1 - (σ.1 : ℤ))) • Finsupp.single (σ.1 - 1, σ.2.1 + 1, σ.2.2) 1 -
        (vz ((σ.1 : ℤ) - 1)) • Finsupp.single (σ.1 - 1, σ.2.1 - 1, σ.2.2) 1)

/-- The lattice operator of `F`. -/
def latF : Lat q →ₗ[regularAt k (q : k)] Lat q :=
  Finsupp.linearCombination _ fun σ => Finsupp.single (σ.1 + 1, σ.2.1, σ.2.2) 1

/-- The lattice operator of `K`. -/
def latK : Lat q →ₗ[regularAt k (q : k)] Lat q :=
  Finsupp.linearCombination _ fun σ =>
    (vz (-2 * (σ.1 : ℤ))) • Finsupp.single (σ.1, σ.2.1 + 1, σ.2.2) 1

/-- The lattice operator of `K⁻¹`. -/
def latKinv : Lat q →ₗ[regularAt k (q : k)] Lat q :=
  Finsupp.linearCombination _ fun σ =>
    (vz (2 * (σ.1 : ℤ))) • Finsupp.single (σ.1, σ.2.1 - 1, σ.2.2) 1

/-- The lattice operators of the generators. -/
def latGen : Gen → Lat q →ₗ[regularAt k (q : k)] Lat q
  | .E => latE hq
  | .F => latF
  | .K => latK
  | .Kinv => latKinv

/-- `latIncl q (latGen hq g (Finsupp.single σ 1)) = opGen (ratParam k) g (latIncl q (Finsupp.single
σ 1))`. -/
theorem latIncl_latGen_single (g : Gen) (σ : ℕ × ℤ × ℕ) :
    latIncl q (latGen hq g (Finsupp.single σ 1)) =
      opGen (ratParam k) g (latIncl q (Finsupp.single σ 1)) := by
  cases g <;>
    simp [latGen, latE, latF, latK, latKinv, opGen, opE, opF, opK, opKinv, Subalgebra.smul_def,
      val_vO_zpow, val_vO_zpow_inv, val_eO]

/-- `latRed q (latGen hq g (Finsupp.single σ 1)) = opGen q g (latRed q (Finsupp.single σ 1))`. -/
theorem latRed_latGen_single (g : Gen) (σ : ℕ × ℤ × ℕ) :
    latRed q (latGen hq g (Finsupp.single σ 1)) =
      opGen q g (latRed q (Finsupp.single σ 1)) := by
  cases g <;>
    simp [latGen, latE, latF, latK, latKinv, opGen, opE, opF, opK, opKinv, latRed_smul,
      ev_vO_zpow, ev_eO]

/-- `latIncl q (latGen hq g l) = opGen (ratParam k) g (latIncl q l)`. -/
theorem latIncl_latGen (g : Gen) (l : Lat q) :
    latIncl q (latGen hq g l) = opGen (ratParam k) g (latIncl q l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single σ o =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, latIncl_latGen_single,
      LinearMap.map_smul_of_tower]

/-- `latRed q (latGen hq g l) = opGen q g (latRed q l)`. -/
theorem latRed_latGen (g : Gen) (l : Lat q) :
    latRed q (latGen hq g l) = opGen q g (latRed q l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single σ o =>
    rw [← Finsupp.smul_single_one, map_smul, latRed_smul, latRed_smul, latRed_latGen_single,
      map_smul]

end Lattice

end UqSl2
