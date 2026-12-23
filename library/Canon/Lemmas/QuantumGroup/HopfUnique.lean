/-
Uniqueness of a bialgebra structure on the quantum group with given values on the generators.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.Frobenius.DualBases
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Bialgebra structures on `U_q(𝔤)` are determined by their values on the generators

The coproduct and the counit of a bialgebra are algebra maps, and an algebra map out of
`QuantumGroup.Uq k q R` is determined by its values on the generators `E_i`, `F_i`, `K_μ`
(`Uq.hom_ext`).  Hence a bialgebra structure on the algebra `U_q(𝔤)` whose coproduct and counit
have the same values on the generators as two algebra maps `Δ` and `ε` is the structure
`Bialgebra.ofAlgHom Δ ε` (`Uq.bialgebra_mk_eq_ofAlgHom`); the form
`Uq.bialgebra_mk_eq_ofAlgHom_lift` is for maps given by the universal property `Uq.lift`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- A bialgebra structure on the algebra `U_q(𝔤)` whose coproduct and counit take the same values
on the generators `E_i`, `F_i`, `K_μ` as two algebra maps `Δ` and `ε` is the bialgebra structure
`Bialgebra.ofAlgHom Δ ε`: the coproduct and the counit of a bialgebra are algebra maps, and an
algebra map out of `U_q(𝔤)` is determined by its values on the generators. -/
theorem bialgebra_mk_eq_ofAlgHom {coalg : Coalgebra k (Uq k q R)} {b1 : _} {b2 : _} {b3 : _}
    {b4 : _} {Δ : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R} {ε : Uq k q R →ₐ[k] k} {h₁ : _} {h₂ : _}
    {h₃ : _}
    (hE : ∀ i, coalg.comul (E k q R i) = Δ (E k q R i))
    (hF : ∀ i, coalg.comul (F k q R i) = Δ (F k q R i))
    (hK : ∀ μ, coalg.comul (K k q R μ) = Δ (K k q R μ))
    (hE' : ∀ i, coalg.counit (E k q R i) = ε (E k q R i))
    (hF' : ∀ i, coalg.counit (F k q R i) = ε (F k q R i))
    (hK' : ∀ μ, coalg.counit (K k q R μ) = ε (K k q R μ)) :
    (Bialgebra.mk b1 b2 b3 b4 : Bialgebra k (Uq k q R)) = Bialgebra.ofAlgHom Δ ε h₁ h₂ h₃ := by
  have hΔ : AlgHom.ofLinearMap coalg.comul b3
      (fun x y => DFunLike.congr_fun (DFunLike.congr_fun b4 x) y) = Δ := hom_ext hE hF hK
  have hε : AlgHom.ofLinearMap coalg.counit b1
      (fun x y => DFunLike.congr_fun (DFunLike.congr_fun b2 x) y) = ε := hom_ext hE' hF' hK'
  have hC : coalg = (Bialgebra.ofAlgHom Δ ε h₁ h₂ h₃).toCoalgebra :=
    Frobenius.coalgebra_ext _ _ (congrArg AlgHom.toLinearMap hΔ) (congrArg AlgHom.toLinearMap hε)
  subst hC
  rfl

/-- A bialgebra structure on the algebra `U_q(𝔤)` whose coproduct has the values `cE i`, `cF i`,
`cK μ` and whose counit has the values `eE i`, `eF i`, `eK μ` on the generators `E_i`, `F_i`,
`K_μ` is the bialgebra structure assembled from the algebra maps that the universal property
`Uq.lift` gives for these values. -/
theorem bialgebra_mk_eq_ofAlgHom_lift {coalg : Coalgebra k (Uq k q R)} {b1 : _} {b2 : _} {b3 : _}
    {b4 : _} {cE cF : I → Uq k q R ⊗[k] Uq k q R} {cK : Λ → Uq k q R ⊗[k] Uq k q R}
    {c1 : _} {c2 : _} {c3 : _} {c4 : _} {c5 : _} {c6 : _} {c7 : _} {c8 : _}
    {eE eF : I → k} {eK : Λ → k}
    {e1 : _} {e2 : _} {e3 : _} {e4 : _} {e5 : _} {e6 : _} {e7 : _} {e8 : _}
    {h₁ : _} {h₂ : _} {h₃ : _}
    (hE : ∀ i, coalg.comul (E k q R i) = cE i) (hF : ∀ i, coalg.comul (F k q R i) = cF i)
    (hK : ∀ μ, coalg.comul (K k q R μ) = cK μ)
    (hE' : ∀ i, coalg.counit (E k q R i) = eE i) (hF' : ∀ i, coalg.counit (F k q R i) = eF i)
    (hK' : ∀ μ, coalg.counit (K k q R μ) = eK μ) :
    (Bialgebra.mk b1 b2 b3 b4 : Bialgebra k (Uq k q R)) =
      Bialgebra.ofAlgHom (lift cE cF cK c1 c2 c3 c4 c5 c6 c7 c8)
        (lift eE eF eK e1 e2 e3 e4 e5 e6 e7 e8) h₁ h₂ h₃ :=
  bialgebra_mk_eq_ofAlgHom (fun i => (hE i).trans (lift_E ..).symm)
    (fun i => (hF i).trans (lift_F ..).symm) (fun μ => (hK μ).trans (lift_K ..).symm)
    (fun i => (hE' i).trans (lift_E ..).symm) (fun i => (hF' i).trans (lift_F ..).symm)
    (fun μ => (hK' μ).trans (lift_K ..).symm)

end Uq

end QuantumGroup
