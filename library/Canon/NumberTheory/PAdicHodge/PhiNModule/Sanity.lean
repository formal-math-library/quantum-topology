import Canon.NumberTheory.PAdicHodge.PhiNModule
import Mathlib.LinearAlgebra.Contraction

open TensorProduct Module FilteredPhiNModule
open scoped Isocrystal

noncomputable section

namespace PhiNModuleSanity

/-- The trivial group `Gal(ℚ₂/ℚ₂)`. -/
abbrev Gal := ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]

instance : Subsingleton Gal :=
  ⟨fun g h => AlgEquiv.ext fun a => (g.commutes a).trans (h.commutes a).symm⟩

lemma hGal :
    ∀ (g : Gal) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun g a => by simp

/-- `(φ, N)`-modules over `ℚ₂`. -/
abbrev PN := PhiNModuleCat.{0, 0, 0} 2 (RingHom.id ℚ_[2]) Gal

/-- The unit object `(ℚ₂, φ = σ = id, N = 0)` of `Mod^{φ,N}_{ℚ₂}`. -/
def unitObj : PN where
  carrier := ℚ_[2]
  str := PhiNGModule.unit 2 (RingHom.id ℚ_[2]) Gal (fun _ _ => rfl)
  phi_bijective := ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

/-- The unit object of `MF^{φ,N}_{ℚ₂}`. -/
abbrev U : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2] :=
  unit 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal

/-- `rankOne` over `ℚ₂`. -/
abbrev R1 (a : ℚ_[2]) (ha : a ≠ 0) (r : ℤ) :
    FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2] :=
  rankOne 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal a ha r

lemma hp2 : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num

section Witt

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- Test (Fontaine–Ouyang, Remark 6.35(2)): `K₀` itself, with `φ = σ` (the Frobenius of
`K₀ = W(k)[1/p]`) and `N = 0`, is a `(φ, N)`-module over `K₀`. -/
theorem witt_unit_mem :
    ∃ X : WittVector.PhiNModuleCat.{0} p k, ∃ e : X.carrier ≃ₗ[K(p, k)] K(p, k),
      X.str.monodromy = 0 ∧ ∀ x, e (X.str.phi x) = WittVector.FractionRing.frobenius p k (e x) :=
  ⟨{ carrier := K(p, k)
     str := PhiNGModule.unit p φ(p, k) _ (fun g a => by
       obtain rfl := Subsingleton.elim g 1
       simp only [one_smul])
     phi_bijective := (WittVector.FractionRing.frobenius p k).bijective },
    LinearEquiv.refl _ _, rfl, fun _ => rfl⟩

/-- In `Mod^{φ,N}_{K₀}`, `φ` is semilinear for the Frobenius of `K₀`, not linear:
`φ(c • d) = σ(c) • φ(d)`. -/
theorem witt_phi_smul (X : WittVector.PhiNModuleCat.{0} p k) (c : K(p, k)) (d : X.carrier) :
    X.str.phi (c • d) = WittVector.FractionRing.frobenius p k c • X.str.phi d :=
  map_smulₛₗ X.str.phi c d

omit [PerfectRing k p] in
/-- `p - 1 ≠ 0` in `K₀ = W(k)[1/p]`, since its image in `k` is nonzero. -/
lemma natCast_pred_ne_zero : ((p - 1 : ℕ) : K(p, k)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hk : ((p - 1 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos one_pos)
  have hu : IsUnit ((p - 1 : ℕ) : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    show WittVector.constantCoeff ((p - 1 : ℕ) : WittVector p k) ≠ 0
    rwa [map_natCast]
  rw [← map_natCast (algebraMap (WittVector p k) K(p, k))]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hu.ne_zero

/-- Non-instance (Brinon–Conrad, Definition 8.2.5): `N = id` is excluded on every nonzero
object. With `N = id`, `N φ = p φ N` gives `(p - 1) φ = 0`, and `p - 1 ≠ 0` in `K₀`, so the
carrier is zero. This depends on the factor `p`: under `N φ = φ N`, `K₀` with `N = id` would be
an object. -/
theorem witt_subsingleton_of_monodromy_eq_id (X : WittVector.PhiNModuleCat.{0} p k)
    (h : ∀ d, X.str.monodromy d = d) : Subsingleton X.carrier := by
  have hp : p.Prime := Fact.out
  suffices H : ∀ d : X.carrier, d = 0 from ⟨fun a b => by rw [H a, H b]⟩
  intro d
  obtain ⟨e, rfl⟩ := X.phi_bijective.2 d
  have h1 := X.str.monodromy_phi e
  rw [h, h] at h1
  have h2 : (p - 1 : ℕ) • X.str.phi e = 0 := by
    have h3 : (p - 1 + 1 : ℕ) • X.str.phi e = p • X.str.phi e := by
      rw [Nat.sub_add_cancel hp.one_lt.le]
    rw [succ_nsmul, ← h1] at h3
    exact add_eq_right.mp h3
  rw [← Nat.cast_smul_eq_nsmul K(p, k)] at h2
  exact (smul_eq_zero.mp h2).resolve_left (natCast_pred_ne_zero p k)

end Witt

/-- Leibniz rule on pure tensors: `N(a ⊗ b) = N a ⊗ b + a ⊗ N b`. -/
theorem tensor_monodromy_tmul (X Y : PN) (a : X.carrier) (b : Y.carrier) :
    (X.tensor Y).str.monodromy (a ⊗ₜ b) =
      X.str.monodromy a ⊗ₜ b + a ⊗ₜ Y.str.monodromy b := by
  show (X.str.monodromy.rTensor Y.carrier + Y.str.monodromy.lTensor X.carrier) (a ⊗ₜ b) = _
  rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rfl

/-- The unit is neutral for `N`: on `K₀ ⊗ D`, `N(1 ⊗ x) = 1 ⊗ N x`. -/
theorem unit_tensor_monodromy (X : PN) (x : X.carrier) :
    (unitObj.tensor X).str.monodromy ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] x) =
      (1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] X.str.monodromy x := by
  show (LinearMap.rTensor X.carrier (0 : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) +
    X.str.monodromy.lTensor ℚ_[2]) ((1 : ℚ_[2]) ⊗ₜ x) = _
  rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.zero_apply,
    TensorProduct.zero_tmul, zero_add]

/-- `N(L) = N_{D'} ∘ L - L ∘ N_D` on `Hom(D, D')`. -/
theorem ihom_monodromy_apply (X Y : PN) (η : X.carrier →ₗ[ℚ_[2]] Y.carrier) (d : X.carrier) :
    (show X.carrier →ₗ[ℚ_[2]] Y.carrier from (X.ihom Y).str.monodromy η) d =
      Y.str.monodromy (η d) - η (X.str.monodromy d) := by
  show (Y.str.monodromy ∘ₗ η - η ∘ₗ X.str.monodromy) d = _
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]

/-- The natural map `D^∨ ⊗ D' → Hom(D, D')` intertwines `N_{D^∨ ⊗ D'}` (with `N_{D^∨} = -N_D^∨`)
and `N_{Hom(D, D')}`, on pure tensors. -/
theorem dualTensorHom_monodromy (X Y : PN) (f : Module.Dual ℚ_[2] X.carrier) (n : Y.carrier)
    (m : X.carrier) :
    (show X.carrier →ₗ[ℚ_[2]] Y.carrier from
      (X.ihom Y).str.monodromy (dualTensorHom ℚ_[2] X.carrier Y.carrier (f ⊗ₜ n))) m =
      dualTensorHom ℚ_[2] X.carrier Y.carrier
        ((X.str.dual X.phi_bijective).monodromy f ⊗ₜ n + f ⊗ₜ Y.str.monodromy n) m := by
  show Y.str.monodromy (dualTensorHom ℚ_[2] X.carrier Y.carrier (f ⊗ₜ n) m) -
      dualTensorHom ℚ_[2] X.carrier Y.carrier (f ⊗ₜ n) (X.str.monodromy m) =
    dualTensorHom ℚ_[2] X.carrier Y.carrier
      ((-X.str.monodromy.dualMap) f ⊗ₜ n + f ⊗ₜ Y.str.monodromy n) m
  rw [map_add, LinearMap.add_apply, dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply,
    dualTensorHom_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
    map_smul, neg_smul]
  abel

/-- On `Hom(K₀, D) ≅ D`, `N(L)(1) = N_D(L(1))` (the unit has `N = 0`). -/
theorem ihom_unit_monodromy (X : PN) (η : ℚ_[2] →ₗ[ℚ_[2]] X.carrier) :
    (show ℚ_[2] →ₗ[ℚ_[2]] X.carrier from (unitObj.ihom X).str.monodromy η) 1 =
      X.str.monodromy (η 1) := by
  show X.str.monodromy (η 1) - η ((0 : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) 1) = _
  rw [LinearMap.zero_apply, map_zero, sub_zero]

/-- `K₀⟨1⟩` has `φ = p⁻¹ σ`: `φ(1) = 1/2` over `ℚ₂`. -/
theorem tateTwist_unit_phi : (U.tateTwist hp2 1).phi 1 = (2 : ℚ_[2])⁻¹ := by
  show ((2 : ℕ) : ℚ_[2]) ^ (-(1 : ℤ)) • ((1 : ℚ_[2]) * 1) = (2 : ℚ_[2])⁻¹
  rw [smul_eq_mul, mul_one, mul_one, zpow_neg, zpow_one, Nat.cast_ofNat]

/-- `K₀⟨1⟩` has its Hodge jump at `-1`: `Fil^{-1} = D_K` and `Fil^0 = 0`. -/
theorem tateTwist_unit_fil :
    (U.tateTwist hp2 1).fil (-1) = ⊤ ∧ (U.tateTwist hp2 1).fil 0 = ⊥ := by
  constructor
  · show (if (-1 : ℤ) + 1 ≤ 0 then ⊤ else ⊥) = ⊤
    exact if_pos (by norm_num)
  · show (if (0 : ℤ) + 1 ≤ 0 then ⊤ else ⊥) = ⊥
    exact if_neg (by norm_num)

/-- `K₀⟨i⟩` is the rank-one object `(K₀, φ = p^{-i} σ, N = 0)` with Hodge jump `-i`, so
`t_H = t_N = -i` (Fontaine–Ouyang §7.1.4). -/
theorem tateTwist_unit_eq_rankOne (i : ℤ) :
    (U.tateTwist hp2 i).phi = (R1 ((2 : ℚ_[2]) ^ (-i)) (zpow_ne_zero _ two_ne_zero) (-i)).phi ∧
      (U.tateTwist hp2 i).fil =
        (R1 ((2 : ℚ_[2]) ^ (-i)) (zpow_ne_zero _ two_ne_zero) (-i)).fil := by
  refine ⟨LinearMap.ext fun x => ?_, funext fun r => ?_⟩
  · show ((2 : ℕ) : ℚ_[2]) ^ (-i) • ((1 : ℚ_[2]) * x) = (2 : ℚ_[2]) ^ (-i) * x
    rw [smul_eq_mul, one_mul, Nat.cast_ofNat]
  · show (if r + i ≤ 0 then ⊤ else ⊥) = (if r ≤ -i then ⊤ else ⊥)
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

end PhiNModuleSanity
