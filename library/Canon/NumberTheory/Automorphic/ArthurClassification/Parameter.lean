import Canon.NumberTheory.Automorphic.ArthurClassification.TwistedEndoscopy
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open scoped MatrixGroups TensorProduct

open Matrix Matrix.GeneralLinearGroup MvPolynomial

universe u

namespace ArthurGLData

variable (D : ArthurGLData.{u}) {N : ℕ}

/-- `Ψ_2(GL(N))`: the single `μ ⊠ ν` (`r = ℓ_1 = 1`, `μ` cuspidal of `GL(m)`, `N = mn`).
See more: arthur-intro-trace-formula, §30, unnumbered, p. 238.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 238.
See more: clay-harmonic-analysis-trace-formula, §30, equation (30.5).
Catalogue: nt-def-arthur-parameter. -/
def discreteParams (N : ℕ) : Set (D.Param N) := {ψ | Multiset.card ψ.1 = 1}

/-- `η_ψ = ∏_i ω(μ_i)^{ℓ_i n_i}`, the central character of `π_ψ`; for primitive `ψ = μ`, `ω(μ)`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 239.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-def-primitive-arthur-parameter-and-its-central-character. -/
def centralCharacter {C : Type*} [Group C] (ω : D.Block → C →* ℂˣ) (ψ : D.Param N) : C →* ℂˣ :=
  (ψ.1.map fun x => ω x.1 ^ (x.2 : ℕ)).prod

/-- `ψ^θ = ⊞ ℓ_i (μ_i^∨ ⊠ ν_i)`: `θ` replaces each `μ_i` by its contragredient, fixing `ν_i`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 239.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-con-action-of-the-outer-automorphism-on-arthur-parameters-and-re. -/
def thetaDual (ψ : D.Param N) : D.Param N :=
  ⟨ψ.1.map (Prod.map D.dual id), by
    simpa only [Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id, D.rank_dual]
      using ψ.2⟩

variable [DecidableEq D.Block]

/-- `ψ = (⊞_{i ∈ I} ℓ_i ψ_i) ⊞ (⊞_{j ∈ J ⊔ J'} ℓ_j ψ_j)`: the `θ`-fixed components and the rest.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 240 (continues onto p. 241).
Catalogue: nt-con-decomposition-of-a-self-dual-arthur-parameter-into-primitive. -/
def thetaSplit (ψ : Multiset (D.Block × ℕ+)) :
    Multiset (D.Block × ℕ+) × Multiset (D.Block × ℕ+) :=
  (ψ.filter fun x => D.dual x.1 = x.1, ψ.filter fun x => D.dual x.1 ≠ x.1)

/-- `ν_n`, the `n`-dimensional irreducible representation of `SL(2, ℂ)`: binary forms of degree
`n - 1`, `(g · p)(x) = p(ᵗg x)`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 238.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 238.
See more: clay-harmonic-analysis-trace-formula, §30, equation (30.5).
Catalogue: nt-def-arthur-parameter. -/
def sl2Rep (n : ℕ+) :
    Representation ℂ SL(2, ℂ) (homogeneousSubmodule (Fin 2) ℂ ((n : ℕ) - 1)) where
  toFun g := (bind₁ fun i => ∑ j, C ((g : Matrix (Fin 2) (Fin 2) ℂ) j i) * X j).toLinearMap.restrict
    fun p hp => by
      have h := ((mem_homogeneousSubmodule _ _).1 hp).aeval
        (fun i => ∑ j, C ((g : Matrix (Fin 2) (Fin 2) ℂ) j i) * X j) fun i =>
          IsHomogeneous.sum Finset.univ (fun j => C ((g : Matrix (Fin 2) (Fin 2) ℂ) j i) * X j) 1
            fun j _ => (isHomogeneous_X ℂ j).C_mul _
      rw [one_mul] at h
      exact h
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    have h1 : (fun i => ∑ j, C (((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) j i) * X j :
        Fin 2 → MvPolynomial (Fin 2) ℂ) = X :=
      funext fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, SpecialLinearGroup.coe_one,
            Matrix.one_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
            Fin.sum_univ_two, C_1, C_0, one_mul, zero_mul, add_zero, zero_add]
    show bind₁ (fun i => ∑ j, C (((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) j i) * X j) p.1 = p.1
    rw [h1, bind₁_X_left, AlgHom.id_apply]
  map_mul' g h := LinearMap.ext fun p => Subtype.ext <| by
    show bind₁ _ p.1 = bind₁ _ (bind₁ _ p.1)
    rw [bind₁_bind₁]
    refine congrArg (fun f => bind₁ f p.1) (funext fun i => ?_)
    simp only [Fin.sum_univ_two, map_add, map_mul, bind₁_C_right, bind₁_X_right,
      SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    ring

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (Gμ : ∀ μ, D.dual μ = μ → TwistedEndoscopicDatum (D.rank μ) Γ)

/-- `L_ψ ≤ (∏_α GL(rank μ_α, ℂ)) × Γ`, the fibre product over `Γ` of the `ᴸG_α`, `α = (μ_α, n_α)`
running over the distinct components of `ψ`: `ᴸG_{μ_α}` for self-dual `μ_α` (`α ∈ I`),
`GL(m_α, ℂ) × Γ` embedded by `g ↦ g ⊕ ᵗg⁻¹` for `α ∈ J` (`g_{(μ^∨, n)} = ᵗg_{(μ, n)}⁻¹`).
See more: arthur-intro-trace-formula, §30, eq. (30.8)-(30.9), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formulas (30.8)-(30.9), pp. 240-241.
Catalogue: nt-con-arthur-parameter-for-gl-n. -/
def lPsi (ψ : D.Param N) :
    Subgroup ((∀ x : {x // x ∈ ψ.1}, GL (Fin (D.rank x.1.1)) ℂ) × Γ) :=
  (⨅ (x : {x // x ∈ ψ.1}) (h : D.dual x.1.1 = x.1.1), (Gμ x.1.1 h).L.comap
    ((Pi.evalMonoidHom (fun x : {x // x ∈ ψ.1} => GL (Fin (D.rank x.1.1)) ℂ) x).prodMap
      (MonoidHom.id Γ))) ⊓
  ⨅ (x : {x // x ∈ ψ.1}) (y : {x // x ∈ ψ.1}) (h : y.1 = (D.dual x.1.1, x.1.2))
    (_ : D.dual x.1.1 ≠ x.1.1),
    ((Units.map (MonoidHomClass.toMonoidHom (reindexAlgEquiv ℂ ℂ
        (finCongr (show D.rank y.1.1 = D.rank x.1.1 by rw [h]; exact D.rank_dual _))))).comp
      ((Pi.evalMonoidHom (fun x : {x // x ∈ ψ.1} => GL (Fin (D.rank x.1.1)) ℂ) y).comp
        (MonoidHom.fst _ Γ))).eqLocus ((transposeInv ℂ).toMonoidHom.comp
      ((Pi.evalMonoidHom (fun x : {x // x ∈ ψ.1} => GL (Fin (D.rank x.1.1)) ℂ) x).comp
        (MonoidHom.fst _ Γ)))

/-- The space `⊕_{entries (μ, n) of ψ} ℂ^{rank μ} ⊗ ν_n` of `ψ̃`, of dimension `N`.
See more: arthur-intro-trace-formula, §30, eq. (30.8)-(30.9), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formulas (30.8)-(30.9), pp. 240-241.
Catalogue: nt-con-arthur-parameter-for-gl-n. -/
abbrev ParamSpace (ψ : D.Param N) : Type u :=
  DirectSum ψ.1.ToType fun e => (Fin (D.rank (e : D.Block × ℕ+).1) → ℂ) ⊗[ℂ]
    homogeneousSubmodule (Fin 2) ℂ (((e : D.Block × ℕ+).2 : ℕ) - 1)

/-- `ψ̃ = (⊕_{i ∈ I} ℓ_i (μ̂_i ⊗ ν_i)) ⊕ (⊕_{j ∈ J} ℓ_j (μ̂_j ⊗ ν_j))` on `L_ψ × SL(2, ℂ)`: an
entry of component `α = (μ, n)` acts by `g_α ⊗ ν_n`.
See more: arthur-intro-trace-formula, §30, eq. (30.8)-(30.9), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formulas (30.8)-(30.9), pp. 240-241.
Catalogue: nt-con-arthur-parameter-for-gl-n. -/
def lEmbedding (ψ : D.Param N) : Representation ℂ (D.lPsi Gμ ψ × SL(2, ℂ)) (D.ParamSpace ψ) :=
  Representation.directSum fun e => Representation.tprod
    ((toLinAlgEquiv' : Matrix _ _ ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp ((Units.coeHom _).comp
      ((Pi.evalMonoidHom (fun x : {x // x ∈ ψ.1} => GL (Fin (D.rank x.1.1)) ℂ)
        ⟨(e : D.Block × ℕ+), Multiset.coe_mem⟩).comp
          ((MonoidHom.fst _ Γ).comp ((Subgroup.subtype _).comp (MonoidHom.fst _ _))))))
    ((sl2Rep (e : D.Block × ℕ+).2).comp (MonoidHom.snd _ _))

/-- The `ψ_G : L_ψ × SL(2, ℂ) → ᴸG` over `Γ` with `ξ ∘ ψ_G ≅ ψ̃` (the `Aut_{G̃}(G)`-orbit `ψ_G`).
See more: arthur-intro-trace-formula, §30, eq. (30.10), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formula (30.10), p. 241.
Catalogue: nt-def-g-parameters-factoring-through-g-the-homomorphism-g-and-autg. -/
def lifts (ψ : D.Param N) (G : TwistedEndoscopicDatum N Γ) :
    Set (D.lPsi Gμ ψ × SL(2, ℂ) →* G.L) :=
  {ψG | ∃ e : D.ParamSpace ψ ≃ₗ[ℂ] (Fin N → ℂ), ∀ x,
    toLin' ((ψG x).1.1 : Matrix (Fin N) (Fin N) ℂ) = e.conj (D.lEmbedding Gμ ψ x) ∧
      (ψG x).1.2 = x.1.1.2}

/-- `Ψ(G)`: the `ψ ∈ Ψ̃` with `ψ̃` factoring through `ξ : ᴸG → ᴸGL(N)`.
See more: arthur-intro-trace-formula, §30, eq. (30.10), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formula (30.10), p. 241.
Catalogue: nt-def-g-parameters-factoring-through-g-the-homomorphism-g-and-autg. -/
def factorsParams (G : TwistedEndoscopicDatum N Γ) : Set (D.Param N) :=
  {ψ | ψ ∈ D.selfDualParams N ∧ (D.lifts Gμ ψ G).Nonempty}

/-- `Ψ̃_prim(G) = Ψ̃(G) ∩ Ψ̃_prim`.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 242.
Catalogue: nt-def-prim-the-primitive-elements-of-and-prim-g. -/
def primitiveFactorsParams (G : TwistedEndoscopicDatum N Γ) : Set (D.Param N) :=
  D.factorsParams Gμ G ∩ D.primitiveParams N

/-- `Ψ̃_2(G) = Ψ̃(G) ∩ Ψ̃_2`.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 242.
Catalogue: nt-def-2-g-the-elliptic-parameters-attached-to-g. -/
def ellipticParams (G : TwistedEndoscopicDatum N Γ) : Set (D.Param N) :=
  D.factorsParams Gμ G ∩ D.squareIntegrableParams N

/-- `Φ̃_2(G) = Φ̃_{temp,2}(G)`: the `ψ ∈ Ψ̃_2(G)` whose `SL(2, ℂ)`-components `ν_i` are trivial.
See more: arthur-intro-trace-formula, §30, p. 249, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered (just before (30.17)).
Catalogue: nt-def-2-g-temp-2-g-the-global-tempered-elliptic-parameters. -/
def temperedEllipticParams (G : TwistedEndoscopicDatum N Γ) : Set (D.Param N) :=
  {ψ | ψ ∈ D.ellipticParams Gμ G ∧ ∀ x ∈ ψ.1, x.2 = 1}

/-- `m_ψ`: the number of `Ĝ`-orbits (`Ĝ = {g | (g, 1) ∈ ᴸG}`, by conjugation) in `ψ_G`.
See more: arthur-intro-trace-formula, §30, Remark 4 after Theorem 30.2, p. 247, unnumbered.
Catalogue: nt-def-the-multiplicity-m. -/
def multiplicity (G : TwistedEndoscopicDatum N Γ) (ψ : D.Param N) : ℕ :=
  Nat.card (Quot fun a b : D.lifts Gμ ψ G => ∃ g : GL (Fin N) ℂ, (g, (1 : Γ)) ∈ G.L ∧
    ∀ x, (b.1 x).1 = (g, 1) * (a.1 x).1 * (g, 1)⁻¹)

end ArthurGLData

namespace ArthurParameter

/-- `H(G̃)`, `I(G̃)`, `SI(G̃)`: the `f ∈ F` (`F = H(G)`, `I(G)`, `SI(G)`, functions on `X`)
symmetric under `Out_{G̃}(G)`, acting on `X` through `s` (for `H(G)`, a section to `Aut(G(k))`).
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-def-the-outg-g-invariant-symmetric-spaces-si-g-i-g-h-g. -/
def outSymmetric {N : ℕ} {Γ X : Type*} [Group Γ] {L : Subgroup (GL (Fin N) ℂ × Γ)}
    (s : LGroupOut L → Equiv.Perm X) (F : Submodule ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) :=
  F ⊓ ⨅ o, LinearMap.ker (LinearMap.funLeft ℂ ℂ (s o) - LinearMap.id)

end ArthurParameter
