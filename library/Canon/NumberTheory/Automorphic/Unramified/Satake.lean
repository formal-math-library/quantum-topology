import Canon.NumberTheory.Automorphic.Adelic.RightRegular
import Canon.NumberTheory.Automorphic.LGroup.Dual
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.RepresentationTheory.Smooth.Satake
import Canon.RepresentationTheory.Smooth.Unramified
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

noncomputable section

open CategoryTheory MeasureTheory
open scoped InnerProductSpace RestrictedProduct

universe u

namespace LanglandsDual

/-- The L-map `Ĝ ⋊_{act ∘ ι} Γ' → Ĝ ⋊ Γ`, `(g, γ) ↦ (g, ι γ)`: from the Weil form (`ι : W_k → Γ_k`),
or the embedding `^L G_v → ^L G` (`ι : Γ_{k_v} → Γ_k`), trivial on `Ĝ`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 181.
See more: lafforgue-v-chtoucas, p. 149, prose.
Catalogue: nt-def-l-group. -/
def pullbackLMap {E : Type u} [CommRing E] {Γ Γ' : Type*} [Group Γ] [Group Γ']
    {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} (act : Γ →* Aut N) (ι : Γ' →* Γ) (R : CommAlgCat.{u} E) :
    SemidirectLGroup (act.comp ι) R →* SemidirectLGroup act R :=
  SemidirectProduct.map (MonoidHom.id _) ι fun _ => rfl

/-- The canonical homomorphism `λ ↦ q^{-λ}` from `a*_{T,ℂ} ⊆ Hom(X^*(T̂), ℂ)` to the complex dual
torus `T̂ = Hom(X^*(T̂), ℂ^×)`, `q^{-λ}(μ) = exp(-λ(μ) log q)`; it factors through
`a*_{T,ℂ}/Λ_v`, `Λ_v = (2πi/log q) Hom(X^*(T̂), ℤ)`.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-canonical-homomorphism-q-v-to-the-complex-dual-torus. -/
def qPowNegHom (Xd : Type*) [AddCommGroup Xd] (q : ℕ) :
    Multiplicative (Xd →+ ℂ) →* (Multiplicative Xd →* ℂ) where
  toFun ν := qPowNeg q ν.toAdd
  map_one' := MonoidHom.ext fun _ => by
    simp only [qPowNeg, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_one, AddMonoidHom.zero_apply,
      neg_zero, zero_mul, Complex.exp_zero, MonoidHom.one_apply]
  map_mul' _ _ := MonoidHom.ext fun _ => by
    simp only [qPowNeg, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul, AddMonoidHom.add_apply,
      neg_add, add_mul, Complex.exp_add, MonoidHom.mul_apply]

end LanglandsDual

namespace Matrix.GeneralLinearGroup

/-- The restricted form `^L GL(n) = GL(n, ℂ) ⋊[1] Γ → Ĝ = GL(n, ℂ)`, `(g, σ) ↦ g`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 185.
Catalogue: nt-con-dual-group-of-gl-n. -/
def lGroupRestrict (n Γ : Type*) [Fintype n] [DecidableEq n] [Group Γ] :
    GL n ℂ ⋊[1] Γ →* GL n ℂ where
  toFun x := x.left
  map_one' := rfl
  map_mul' _ _ := rfl

variable (n : ℕ) (F : Type*) [NormedField F]

/-- The Borel subgroup `B ⊆ GL(n, F)` of upper triangular matrices.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 185.
See more: clay-harmonic-analysis-trace-formula, p. 661, eq. (4).
Catalogue: nt-con-explicit-unramified-principal-series-of-gl-n. -/
def upperTriangular : Subgroup (GL (Fin n) F) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) F).BlockTriangular id}
  mul_mem' ha hb := by simpa only [Set.mem_ofPred_eq, Units.val_mul] using ha.mul hb
  one_mem' := blockTriangular_one
  inv_mem' {g} hg := by
    have := g.invertible
    simpa only [Set.mem_ofPred_eq, coe_units_inv] using blockTriangular_inv_of_blockTriangular hg

variable [IsUltrametricDist F] [LocallyCompactSpace F]

/-- `b ↦ |b_11|^{λ_1+(n-1)/2} ⋯ |b_nn|^{λ_n-(n-1)/2}` on `B` (`1_{v,λ} δ_B^{1/2}`; indices from
`0`), with `|·| = distribHaarChar F` the normalised absolute value (`|ϖ| = q⁻¹`) of the
nonarchimedean locally compact field `F`; the diagonal entries of `b ∈ B` are units.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 185.
See more: clay-harmonic-analysis-trace-formula, p. 661, eq. (4).
Catalogue: nt-con-explicit-unramified-principal-series-of-gl-n. -/
def unramifiedBorelCharacter (ν : Fin n → ℂ) (b : upperTriangular n F) : ℂ :=
  ∏ i : Fin n, ((distribHaarChar F (Units.mk0 (((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i)
      (by
        have h := (b : GL (Fin n) F).val.det_ne_zero_of_left_inverse (b : GL (Fin n) F).inv_mul
        rw [Matrix.det_of_isUpperTriangular b.2] at h
        exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))) : ℝ) : ℂ) ^
    (ν i + ((n : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))

/-- `I_{B_v}(1_{v,λ})`: right translation on smooth `φ` with `φ(bx) = 1_{v,λ}(b) φ(x)`, `b ∈ B`,
for `F` nonarchimedean locally compact (smooth: fixed by an open subgroup).
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 185.
See more: clay-harmonic-analysis-trace-formula, p. 661, eq. (4).
Catalogue: nt-con-explicit-unramified-principal-series-of-gl-n. -/
def unramifiedPrincipalSeriesGL (ν : Fin n → ℂ) :
    Representation ℂ (GL (Fin n) F)
      ((upperTriangular n F).smoothInducedSpace (unramifiedBorelCharacter n F ν)) :=
  (upperTriangular n F).inducedRep _

end Matrix.GeneralLinearGroup

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedAddCommGroup V]

/-- The Satake parameter `c(π) : H(G, K) → ℂ` of `π` with `V^K ≠ 0` (`K = K^S`, `π = π^S`
unramified): `π(h) = ∫ h(g) π(g) dμ(g)` acts on `V^K` as the scalar `c(π, h)`.
See more: arthur-intro-trace-formula, equation (2.3).
See more: clay-harmonic-analysis-trace-formula, equation (2.3).
Catalogue: nt-def-satake-parameter. -/
structure SatakeParameter [NormedSpace ℂ V] [CompleteSpace V] (π : Representation ℂ G V)
    (μ : Measure G) (K : Subgroup G) where
  /-- `h ↦ c(π, h)`. -/
  toFun : K.sphericalHeckeAlgebra ℂ → ℂ
  /-- `π` is unramified: `V^K ≠ 0`. -/
  invariants_ne_bot : invariants (π.comp K.subtype) ≠ ⊥
  /-- `π(h) v = c(π, h) v` for `v ∈ V^K`. -/
  integral_smul : ∀ (h : K.sphericalHeckeAlgebra ℂ) (v : V), v ∈ invariants (π.comp K.subtype) →
    ∫ g, (h : G → ℂ) g • π g v ∂μ = toFun h • v

/-- `π` on a Hilbert space `V` is tempered: unitary, strongly continuous, irreducible, and weakly
contained in the right regular representation `R` on `L²(G, μ)`: for every `v`, compact `C` and
`ε > 0` there are
`w₁, …, wₙ ∈ L²(G)` with `|⟨π(g)v, v⟩ - Σᵢ ⟨R(g)wᵢ, wᵢ⟩| < ε` on `C`.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 145.
See more: clay-harmonic-analysis-trace-formula, p. 662, prose.
See more: clay-harmonic-analysis-trace-formula, §23, p.145, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, footnote 118, §14.1.
See more: frenkel-lectures-langlands-cft, p. 48, prose.
Catalogue: nt-def-tempered-representation. -/
def IsTempered [InnerProductSpace ℂ V] [CompleteSpace V] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulRightInvariant] (π : Representation ℂ G V) : Prop :=
  (∀ g v, ‖π g v‖ = ‖v‖) ∧ (∀ v, Continuous fun g => π g v) ∧ π.IsIrreducibleClosedSubspace ⊤ ∧
    ∀ v : V, ∀ C : Set G, IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (w : Fin n → Lp ℂ 2 μ),
      ∀ g ∈ C, ‖⟪π g v, v⟫_ℂ - ∑ i, ⟪Lp.compMeasurePreserving (· * g)
        (measurePreserving_mul_right μ g) (w i), w i⟫_ℂ‖ < ε

end Representation

namespace ConjClasses

variable {L : Type*} [Group L] {N : ℕ} (r : L →* GL (Fin N) ℂ)

/-- The local factor `L_v(s) = det(1 - r(c) q^{-s})⁻¹` of a class `c` of `^L G` (`c = c_v(π)`,
`q = q_v`); independent of the representative.
See more: arthur-intro-trace-formula, (26.2).
See more: clay-harmonic-analysis-trace-formula, equation (26.2), p. 182.
See more: clay-harmonic-analysis-trace-formula, p. 252, unnumbered.
Catalogue: nt-def-automorphic-l-function. -/
def unramifiedLFactor (q : ℕ) (s : ℂ) (c : ConjClasses L) : ℂ :=
  Quotient.lift (fun t => (Matrix.det (1 - (q : ℂ) ^ (-s) • (r t : Matrix (Fin N) (Fin N) ℂ)))⁻¹)
    (fun a b hab => by
      obtain ⟨c, rfl⟩ := isConj_iff.1 hab
      have e : (1 : Matrix (Fin N) (Fin N) ℂ) - (q : ℂ) ^ (-s) • (r (c * a * c⁻¹) : Matrix _ _ ℂ) =
          (r c).val * (1 - (q : ℂ) ^ (-s) • (r a : Matrix _ _ ℂ)) * (r c)⁻¹.val := by
        rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one,
          Units.mul_inv, mul_smul_comm, smul_mul_assoc]
      rw [e, Matrix.det_units_conj]) c

/-- The partial L-function `L^S(s, π, r) = ∏_{v ∉ S} det(1 - r(c_v(π)) q_v^{-s})⁻¹`.
See more: arthur-intro-trace-formula, (26.2).
See more: clay-harmonic-analysis-trace-formula, equation (26.2), p. 182.
See more: clay-harmonic-analysis-trace-formula, p. 252, unnumbered.
Catalogue: nt-def-automorphic-l-function. -/
def partialLFunction {P : Type*} (S : Finset P) (c : P → ConjClasses L) (q : P → ℕ) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, unramifiedLFactor r (q v) s (c v)

end ConjClasses
