import Canon.AlgebraicGeometry.Adic.ProEtale
import Canon.RingTheory.Perfectoid.Integral
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

universe u v

namespace AffinoidAlgebra

variable {k : Type u} [NormedField k] [IsUltrametricDist k] [IsNonarchimedeanField k]
  {A : Type u} [CommRing A] [TopologicalSpace A] [Algebra k A] (P : AffinoidAlgebra k A)

/-- An object `U` of `pro-X_ét` is pro-étale over `X`: it is isomorphic in `pro-X_ét` to
`⸣lim⸣_{i ∈ I} Uᵢ`, the limit of the constant pro-objects of a functor `I → X_ét`, `i ↦ Uᵢ`, from a
small cofiltered category `I`, all of whose transition maps `Uᵢ → Uⱼ` are finite étale and
surjective on `|·|`.
See more: bms-integral-padic-hodge, §5.1, prose ([58, Definition 3.9]).
Catalogue: nt-def-pro-tale-object. -/
def IsProEtaleObject : ObjectProperty (ProObject P.EtaleOver) := fun U =>
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ P.EtaleOver)
    (c : Cone (D ⋙ ProObject.of _)), Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ U) ∧
    ∀ ⦃i j : I⦄ (t : i ⟶ j), (EtaleOver.Hom.toAlgHom (D.map t)).Finite ∧
      Function.Surjective (proSpa.map (𝟭 _) ((ProObject.of _).map (D.map t)))

end AffinoidAlgebra

namespace Ainf.ThetaFamily

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  (T : Ainf.ThetaFamily O p)

/-- The underlying `A_inf`-module of the Breuil–Kisin–Fargues Tate twist
`A_inf{1} = lim_r W_r(O){1}` (its Frobenius is `Ainf.ThetaFamily.TateTwistFrobenius`), where
`W_r(O){1} = ker θ̃_r / (ker θ̃_r)²` and the limit is along the natural maps
`W_{r+1}(O){1} → W_r(O){1}` divided by `p`: the sequences `(x_r)_r`, `x_r ∈ W_r(O){1}`, whose
image under the natural map `W_{r+1}(O){1} → W_r(O){1}` is `p · x_r`.
See more: bms-integral-padic-hodge, Example 4.24.
Catalogue: nt-con-tate-twist-2. -/
def tateTwist : Submodule (Ainf O p) (∀ r : ℕ, (RingHom.ker (T.thetaTilde r)).Cotangent) where
  carrier := {x | ∀ r, Ideal.mapCotangent _ _ (AlgHom.id (Ainf O p) (Ainf O p)) (fun a ha => by
      rw [Ideal.mem_comap, AlgHom.id_apply, RingHom.mem_ker, ← T.frobenius_comp r,
        RingHom.comp_apply, RingHom.mem_ker.1 ha, map_zero])
      (x (r + 1)) = (p : Ainf O p) • x r}
  add_mem' {x y} hx hy r := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, hx r, hy r, smul_add] at *
  zero_mem' r := by simp only [Pi.zero_apply, map_zero, smul_zero]
  smul_mem' c x hx r := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, map_smul] at *
    rw [hx r, smul_comm]

/-- The Frobenius `φ_{A_inf{1}}` of the Breuil–Kisin–Fargues twist, recorded as `ξ̃φ_{A_inf{1}}`
for a generator `ξ` of `ker θ̃_1` (the source's chosen `ξ̃ = φ(ξ)`; the field `ker_thetaTilde_one`
requires `ker θ̃_1 = (ξ)`): a `φ`-semilinear
endomorphism of `A_inf{1}`, `φ = W(Frobenius of O♭)`, with `(ξ̃φ x)_{r+1} ≡ ξ̃·φ(x_r)` modulo
`ker θ̃_{r+1} · φ(ker θ̃_r)`. For `ker θ̃_r = (ξ̃_r)` this is `(a_1ξ̃_1, a_2ξ̃_2, …) ↦
(φ(a_1)ξ̃_2, φ(a_2)ξ̃_3, …)`, i.e. `φ(e) = ξ̃⁻¹e` on the basis `e = (ξ̃_r)_r`.
See more: bms-integral-padic-hodge, Example 4.24.
Catalogue: nt-con-tate-twist-2. -/
structure TateTwistFrobenius (ξ : Ainf O p) where
  /-- The map `ξ̃φ_{A_inf{1}}`. -/
  toLinearMap :
    T.tateTwist →ₛₗ[WittVector.map (p := p) (frobenius (PreTilt O p) p)] T.tateTwist
  /-- `(ξ̃φ x)_{r+1} ≡ ξ̃·φ(x_r)` modulo `ker θ̃_{r+1} · φ(ker θ̃_r)`, for every representative `a`
  of `x_r` and `b` of `(ξ̃φ x)_{r+1}`. -/
  apply_succ : ∀ x r (a : RingHom.ker (T.thetaTilde r)) (b : RingHom.ker (T.thetaTilde (r + 1))),
    Ideal.toCotangent _ a = x.1 r → Ideal.toCotangent _ b = (toLinearMap x).1 (r + 1) →
    (b : Ainf O p) - ξ * WittVector.map (p := p) (frobenius (PreTilt O p) p) a ∈
      RingHom.ker (T.thetaTilde (r + 1)) *
        (RingHom.ker (T.thetaTilde r)).map (WittVector.map (p := p) (frobenius (PreTilt O p) p))
  /-- `ξ̃` generates `ker θ̃_1`. -/
  ker_thetaTilde_one : RingHom.ker (T.thetaTilde 1) = Ideal.span {ξ}

/-- The twist `M{n} = M ⊗_{A_inf} A_inf{1}^{⊗n}` of an `A_inf`-module `M`, `n ∈ ℤ`; for `n < 0`,
`A_inf{1}^{⊗n} = (A_inf{1}^∨)^{⊗(-n)}`.
See more: bms-integral-padic-hodge, p. 41, prose.
Catalogue: nt-not-twist-notation-m-n-for-ainf-modules. -/
abbrev tateTwistTensor (M : Type v) [AddCommGroup M] [Module (Ainf O p) M] (n : ℤ) :
    Type (max u v) :=
  M ⊗[Ainf O p] (⨂[Ainf O p]^n.toNat T.tateTwist ⊗[Ainf O p]
    ⨂[Ainf O p]^(-n).toNat (Module.Dual (Ainf O p) T.tateTwist))

end Ainf.ThetaFamily
