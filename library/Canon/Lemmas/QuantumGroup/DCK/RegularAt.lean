/-
Rational functions regular at a value of the quantum parameter.
-/
import Canon.Lemmas.QuantumGroup.DCK.Form
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.QuantumGroup.IntegralForm
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Evaluation

/-!
# Rational functions regular at a point

* `QuantumGroup.div_mem_regularAt`, `QuantumGroup.inv_mem_regularAt`: membership in the ring of
  functions regular at `ζ`.
* `QuantumGroup.Uq.isFormRing_regularAt`: it contains the scalars needed for the De Concini–Kac
  form when no `ζ_i - ζ_i⁻¹` and no `[m]_{ζ_i}!`, `m ≤ -a_ij`, vanishes.
-/

noncomputable section

open Polynomial

namespace QuantumGroup

variable {k : Type*} [Field k]

variable {ζ : k}

/-- A rational function is regular at `ζ` when its denominator does not vanish there. -/
theorem mem_regularAt {x : RatFunc k} : x ∈ regularAt k ζ ↔ x.denom.eval ζ ≠ 0 := by
  change Polynomial.eval₂ (RingHom.id k) ζ x.denom ≠ 0 ↔ _
  rw [Polynomial.eval₂_id]

/-- A quotient of polynomials is regular at `ζ` when the denominator does not vanish there. -/
theorem div_mem_regularAt (p : k[X]) {r : k[X]} (hr : r.eval ζ ≠ 0) :
    algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) r ∈ regularAt k ζ := by
  obtain ⟨c, hc⟩ := RatFunc.denom_div_dvd p r
  rw [mem_regularAt]
  intro h
  rw [hc, eval_mul, h, zero_mul] at hr
  exact hr rfl

/-- Polynomials are regular everywhere. -/
theorem algebraMap_mem_regularAt (p : k[X]) : algebraMap k[X] (RatFunc k) p ∈ regularAt k ζ := by
  rw [mem_regularAt, RatFunc.denom_algebraMap, eval_one]
  exact one_ne_zero

/-- The value of a polynomial. -/
theorem evalAt_algebraMap (p : k[X]) :
    evalAt k ζ ⟨_, algebraMap_mem_regularAt p⟩ = p.eval ζ :=
  (RatFunc.eval_algebraMap (RingHom.id k) ζ p).trans Polynomial.eval₂_id

/-- A rational function regular at `ζ` with nonzero value there has a regular inverse. -/
theorem inv_mem_regularAt {x : RatFunc k} (hx : x ∈ regularAt k ζ)
    (h : evalAt k ζ ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ regularAt k ζ := by
  have h' : x.num.eval ζ ≠ 0 := by
    intro h0
    exact h (show x.eval (RingHom.id k) ζ = 0 by
      rw [RatFunc.eval, Polynomial.eval₂_id, h0, zero_div])
  rw [← RatFunc.num_div_denom x, inv_div]
  exact div_mem_regularAt _ h'

variable {I : Type*} {C : CartanDatum I}

namespace Uq

/-- The conditions on a value `ζ` of the parameter under which the De Concini–Kac form over the
functions regular at `ζ` has its braid operators: no `ζ_i - ζ_i⁻¹` and no `[m]_{ζ_i}!`,
`m ≤ -a_ij`, vanishes. -/
structure IsGoodValue (C : CartanDatum I) (ζ : kˣ) : Prop where
  /-- `ζ_i ≠ ζ_i⁻¹`. -/
  sub_inv_ne_zero : ∀ i, ((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i)⁻¹ : kˣ) ≠ 0
  /-- `[m]_{ζ_i}! ≠ 0` for `m ≤ -a_ij`. -/
  qFactorial_ne_zero : ∀ i j, i ≠ j → ∀ m ≤ (-C.cartan i j).toNat,
    qFactorial (ζ ^ C.d i) m ≠ 0

/-- The parameter `v` as a unit of the functions regular at a unit `ζ`. -/
def regularAtParameter (ζ : kˣ) : (regularAt k (ζ : k))ˣ where
  val := ⟨RatFunc.X, by rw [← RatFunc.algebraMap_X]; exact algebraMap_mem_regularAt _⟩
  inv := ⟨(RatFunc.X)⁻¹, by
    rw [← RatFunc.algebraMap_X, inv_eq_one_div, ← map_one (algebraMap k[X] (RatFunc k))]
    exact div_mem_regularAt _ (by simp)⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ RatFunc.X_ne_zero)

/-- The parameter in the field. -/
theorem map_regularAtParameter (ζ : kˣ) :
    Units.map ((algebraMap (regularAt k (ζ : k)) (RatFunc k) : regularAt k (ζ : k) →+* RatFunc k) :
      regularAt k (ζ : k) →* RatFunc k) (regularAtParameter ζ) = genericParameter k :=
  Units.ext rfl

/-- The value of the parameter is `ζ`. -/
theorem eval_regularAtParameter (ζ : kˣ) :
    Units.map ((evalAt k (ζ : k) : regularAt k (ζ : k) →+* k) : regularAt k (ζ : k) →* k)
      (regularAtParameter ζ) = ζ :=
  Units.ext (show (RatFunc.X : RatFunc k).eval (RingHom.id k) (ζ : k) = ζ from RatFunc.eval_X (RingHom.id k) (ζ : k))

/-- **The functions regular at a good value form a coefficient ring for the form.** -/
theorem isFormRing_regularAt {ζ : kˣ} (hζ : IsGoodValue C ζ) :
    IsFormRing (regularAt k (ζ : k)) (genericParameter k) C := by
  set v := regularAtParameter ζ
  let ι : regularAt k (ζ : k) →+* RatFunc k := algebraMap _ _
  let ev : regularAt k (ζ : k) →+* k := evalAt k (ζ : k)
  have hι : Units.map (ι : _ →* RatFunc k) v = genericParameter k := map_regularAtParameter ζ
  have hev : Units.map (ev : _ →* k) v = ζ := eval_regularAtParameter ζ
  have key : ∀ s : regularAt k (ζ : k), ev s ≠ 0 → (ι s)⁻¹ ∈ ι.range := fun s hs =>
    ⟨⟨_, inv_mem_regularAt s.2 hs⟩, rfl⟩
  have hpow : ∀ d : ℕ, genericParameter k ^ d = Units.map (ι : _ →* RatFunc k) (v ^ d) ∧
      ζ ^ d = Units.map (ev : _ →* k) (v ^ d) := fun d => by
    rw [map_pow, map_pow, hι, hev]; exact ⟨rfl, rfl⟩
  refine ⟨⟨(v : regularAt k (ζ : k)), rfl⟩, ⟨((v⁻¹ : _ˣ) : regularAt k (ζ : k)), rfl⟩,
    fun i => ?_, fun i j hij m hm => ?_⟩
  · rw [(hpow (C.d i)).1, ← map_inv, Units.coe_map, Units.coe_map, MonoidHom.coe_coe, ← map_sub]
    refine key _ ?_
    have := hζ.sub_inv_ne_zero i
    rw [(hpow (C.d i)).2, ← map_inv, Units.coe_map, Units.coe_map, MonoidHom.coe_coe,
      ← map_sub] at this
    exact this
  · rw [(hpow (C.d i)).1, ← map_qFactorial]
    refine key _ ?_
    rw [map_qFactorial, ← (hpow (C.d i)).2]
    exact hζ.qFactorial_ne_zero i j hij m hm

/-- The generic parameter is not a root of unity. -/
theorem genericParameter_not_root (n : ℕ) (hn : n ≠ 0) : genericParameter k ^ n ≠ 1 := fun h => by
  have h1 := congrArg (fun u : (RatFunc k)ˣ => (u : RatFunc k).intDegree) h
  simp only [Units.val_pow_eq_pow_val, Units.val_one, RatFunc.intDegree_one] at h1
  have h2 : ((genericParameter k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl
  rw [h2, ← zpow_natCast, intDegree_X_zpow] at h1
  exact hn (by exact_mod_cast h1)

end Uq

end QuantumGroup
