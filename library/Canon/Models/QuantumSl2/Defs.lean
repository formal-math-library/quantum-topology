import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Opposite

noncomputable section

open FreeAlgebra

namespace UqSl2

universe u

inductive Gen | E | F | K | Kinv
  deriving DecidableEq

variable {k : Type u} [Field k]

inductive Rel (q : kˣ) : FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | K_Kinv : Rel q (ι k .K * ι k .Kinv) 1
  | Kinv_K : Rel q (ι k .Kinv * ι k .K) 1
  | K_E : Rel q (ι k .K * ι k .E) ((((q ^ 2 : kˣ)) : k) • (ι k .E * ι k .K))
  | K_F : Rel q (ι k .K * ι k .F) ((((q ^ (-2 : ℤ) : kˣ)) : k) • (ι k .F * ι k .K))
  | E_F : Rel q ((((q : k) - ((q⁻¹ : kˣ) : k))) • (ι k .E * ι k .F - ι k .F * ι k .E))
      (ι k .K - ι k .Kinv)

abbrev U (q : kˣ) : Type u := RingQuot (Rel q)

variable {q : kˣ}

abbrev gen (g : Gen) : U q := RingQuot.mkAlgHom k (Rel q) (ι k g)

theorem K_mul_Kinv : (gen .K * gen .Kinv : U q) = 1 := by
  simpa only [map_mul, map_one] using RingQuot.mkAlgHom_rel k (Rel.K_Kinv (q := q))

theorem Kinv_mul_K : (gen .Kinv * gen .K : U q) = 1 := by
  simpa only [map_mul, map_one] using RingQuot.mkAlgHom_rel k (Rel.Kinv_K (q := q))

theorem K_mul_E : (gen .K * gen .E : U q) = ((q ^ 2 : kˣ) : k) • (gen .E * gen .K) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.K_E (q := q))

theorem K_mul_F : (gen .K * gen .F : U q) = ((q ^ (-2 : ℤ) : kˣ) : k) • (gen .F * gen .K) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.K_F (q := q))

theorem E_F_comm : ((q : k) - ((q⁻¹ : kˣ) : k)) • (gen .E * gen .F - gen .F * gen .E : U q) =
    gen .K - gen .Kinv := by
  simpa only [map_mul, map_smul, map_sub] using RingQuot.mkAlgHom_rel k (Rel.E_F (q := q))

def Kunit : (U q)ˣ := ⟨gen .K, gen .Kinv, K_mul_Kinv, Kinv_mul_K⟩

def pbw (σ : ℕ × ℤ × ℕ) : U q :=
  gen .F ^ σ.1 * ((Kunit ^ σ.2.1 : (U q)ˣ) : U q) * gen .E ^ σ.2.2

def pbwMap (q : kˣ) : ((ℕ × ℤ × ℕ) →₀ k) →ₗ[k] U q := Finsupp.linearCombination k pbw

open TensorProduct in
def comulGen (q : kˣ) : Gen → U q ⊗[k] U q
  | .E => gen .E ⊗ₜ gen .K + 1 ⊗ₜ gen .E
  | .F => gen .F ⊗ₜ 1 + gen .Kinv ⊗ₜ gen .F
  | .K => gen .K ⊗ₜ gen .K
  | .Kinv => gen .Kinv ⊗ₜ gen .Kinv

def counitGen : Gen → k
  | .E => 0
  | .F => 0
  | .K => 1
  | .Kinv => 1

def antipodeGen (q : kˣ) : Gen → (U q)ᵐᵒᵖ
  | .E => .op (-(gen .E * gen .Kinv))
  | .F => .op (-(gen .K * gen .F))
  | .K => .op (gen .Kinv)
  | .Kinv => .op (gen .K)

abbrev PBWModule (k : Type u) [Field k] : Type u := (ℕ × ℤ × ℕ) →₀ k

abbrev δ (a : ℕ) (b : ℤ) (c : ℕ) : PBWModule k := Finsupp.single (a, b, c) 1

def eCoeff (q : kˣ) (a : ℕ) : k :=
  ((q : k) ^ (a : ℤ) - (q : k) ^ (-(a : ℤ))) / ((q : k) - (q : k)⁻¹) ^ 2

def opF : Module.End k (PBWModule k) :=
  Finsupp.linearCombination k fun σ => δ (σ.1 + 1) σ.2.1 σ.2.2

def opK (q : kˣ) : Module.End k (PBWModule k) :=
  Finsupp.linearCombination k fun σ => (q : k) ^ (-2 * (σ.1 : ℤ)) • δ σ.1 (σ.2.1 + 1) σ.2.2

def opKinv (q : kˣ) : Module.End k (PBWModule k) :=
  Finsupp.linearCombination k fun σ => (q : k) ^ (2 * (σ.1 : ℤ)) • δ σ.1 (σ.2.1 - 1) σ.2.2

def opE (q : kˣ) : Module.End k (PBWModule k) :=
  Finsupp.linearCombination k fun σ =>
    (q : k) ^ (-2 * σ.2.1) • δ σ.1 σ.2.1 (σ.2.2 + 1) +
      eCoeff q σ.1 • ((q : k) ^ (1 - (σ.1 : ℤ)) • δ (σ.1 - 1) (σ.2.1 + 1) σ.2.2 -
        (q : k) ^ ((σ.1 : ℤ) - 1) • δ (σ.1 - 1) (σ.2.1 - 1) σ.2.2)

def opGen (q : kˣ) : Gen → Module.End k (PBWModule k)
  | .E => opE q
  | .F => opF
  | .K => opK q
  | .Kinv => opKinv q

end UqSl2
