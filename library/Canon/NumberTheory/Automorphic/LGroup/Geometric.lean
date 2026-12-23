import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.Group.Reductive.LanglandsDual
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Reductive.RealForm
import Canon.CategoryTheory.Monoidal.Tannakian.Reconstruction
import Canon.NumberTheory.PAdicHodge.Kisin.Variety
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

universe u

open CategoryTheory

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y]

/-- The Langlands dual group `ᴸG` of the split reductive group `(G, T)` over `E`: a split
reductive group `Ǧ = Spec coord` over `E` with maximal torus `Ť`, and an identification of its
root datum with the dual root datum of `G`: characters of `Ť` are cocharacters of `T`, and roots
of `Ǧ` are coroots of `G`. For `E = ℂ`, `ᴸG(ℂ)` is `Points ℂ Gv.coord ℂ`.
See more: frenkel-lectures-langlands-cft, §5.2, p. 58, prose.
Catalogue: rt-def-langlands-dual-group-11. -/
structure LanglandsDualGroup (G : SplitReductiveGroup k H ι X Y) (E : Type u) [CommRing E]
    (ι' X' Y' : Type*) [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
    [Module.Finite ℤ Y'] where
  /-- The coordinate ring `E[Ǧ]`. -/
  coord : Type u
  /-- The ring structure of `E[Ǧ]`. -/
  [commRing : CommRing coord]
  /-- The Hopf `E`-algebra structure of `E[Ǧ]` (`Ǧ = Spec E[Ǧ]` is a group scheme over `E`). -/
  [hopfAlgebra : HopfAlgebra E coord]
  /-- `(Ǧ, Ť)` as a split reductive group over `E`. -/
  split : SplitReductiveGroup E coord ι' X' Y'
  /-- The root datum of `(Ǧ, Ť)` is the dual root datum of `(G, T)`. -/
  equiv : RootPairing.Equiv split.rootDatum G.rootDatum.flip

attribute [instance] LanglandsDualGroup.commRing LanglandsDualGroup.hopfAlgebra

namespace LanglandsDualGroup

variable {G : SplitReductiveGroup k H ι X Y} {E : Type u} [CommRing E] {ι' X' Y' : Type*}
  [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
  (Gv : G.LanglandsDualGroup E ι' X' Y')

/-- The analytic action of `σ` on `Ǧ`: `a` is the pinned automorphism of `(Ǧ, B̌, Ť, {x_α})`
dual to the automorphism `σ` of the root datum of `G` (for `G` over `𝔽_q`, `σ` the Frobenius on
`X^*(A)`): it permutes the simple root homomorphisms of the pinning `pv` and pulls back characters
of `Ť`, i.e. cocharacters of `T`, by `σ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 6.7.1.
Catalogue: rt-def-analytic-frobenius-action-dual-group. -/
def IsDualPinnedAut (pv : Gv.split.Pinning) (σ : G.rootDatum.Aut)
    (a : Aut (convPointsFunctor E Gv.coord)) : Prop :=
  pv.IsPinnedAut a ((RootPairing.Equiv.weightEquiv _ _ Gv.equiv).toAddEquiv.trans
    ((RootPairing.Equiv.coweightEquiv _ _ σ).toAddEquiv.trans
      (RootPairing.Equiv.weightEquiv _ _ Gv.equiv).symm.toAddEquiv))

/-- The data of the Langlands dual group `ᴸG = Γ ⋉ ᴸG°`: an action `ρ` of `Γ` on the
based root datum of `G`, and the action of `Γ` on `ᴸG° = Ǧ` by pinned automorphisms dual to `ρ`.
The group `ᴸG` is `LanglandsDual.SemidirectLGroup D.act (.of E E)`.
See more: frenkel-langlands-loop-groups, §1.1.5, unnumbered.
Catalogue: rt-def-langlands-dual-group-10. -/
structure DualAction (pv : Gv.split.Pinning) (Γ : Type*) [Group Γ] where
  /-- The action `ρ` of `Γ` on the root datum of `G`. -/
  onRootDatum : Γ →* G.rootDatum.Aut
  /-- The action of `Γ` on `Ǧ`. -/
  act : Γ →* Aut (convPointsFunctor E Gv.coord)
  /-- Each `act γ` is the pinned automorphism of `(Ǧ, pv)` dual to `ρ γ`. -/
  isDualPinnedAut : ∀ γ, Gv.IsDualPinnedAut pv (onRootDatum γ) (act γ)

variable {Gv} in
/-- The full Langlands dual group `ᴸG^alg = Ǧ ⋊_{act_alg} Γ_k`, a pro-algebraic group (a group
functor on `E`-algebras), for `Γ_k` profinite acting by the pinned dual action through a finite
continuous quotient.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 77).
Catalogue: rt-def-langlands-dual-group-19. -/
def DualAction.algebraicLGroup {pv : Gv.split.Pinning} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    (D : Gv.DualAction pv Γ) (hfin : D.act.ker.FiniteIndex) (hopen : IsOpen (D.act.ker : Set Γ))
    (hN : LanglandsDual.IsProductPreserving (convPointsFunctor E Gv.coord)) :
    CommAlgCat.{u} E ⥤ GrpCat.{u} :=
  LanglandsDual.AlgebraicAction.lGroup ⟨D.act, hfin, hopen⟩ hN

end LanglandsDualGroup

variable {H : Type u} [CommRing H] [HopfAlgebra ℂ H] {G : SplitReductiveGroup ℂ H ι X Y}
  {ι' X' Y' : Type*} [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
  [Module.Finite ℤ Y'] (Gv : G.LanglandsDualGroup ℂ ι' X' Y')

namespace LanglandsDualGroup

/-- The L-group `G^L = G^∨ ⋊ Gal(ℂ/ℝ)` of the quasi-split real form `(G, θ)`, `θ` a holomorphic
involution: a dual action of `Gal(ℂ/ℝ)` whose `conj` acts on the based root datum by `σ` with `-σ`
the action of `θ ∘ Int(g)` on `gTg⁻¹`, and `σ` preserving a positive system (so `θ B' = B'⁻`,
`B' = gBg⁻¹`). `conj` acts on `G^∨` by the pinned involution `θ^∨` dual to `σ`; the group is
`LanglandsDual.SemidirectLGroup R.act (.of ℂ ℂ)`.
See more: ben-zvi-nadler-betti, §4.9, unnumbered.
Catalogue: rt-def-l-group. -/
structure RealFormAction (pv : Gv.split.Pinning) (θ : H ≃ₐc[ℂ] H) extends
    Gv.DualAction pv (ℂ ≃ₐ[ℝ] ℂ) where
  /-- `θ` is an involution. -/
  involutive : ∀ h, θ (θ h) = h
  /-- For some `g ∈ G(ℂ)` and base `b`, `θ ∘ Int(g)` preserves `gTg⁻¹` and acts on `X` by `-σ`,
  `σ` the action of `conj` on the root datum, and `σ` preserves the positive roots of `b`. -/
  exists_opposite : ∃ (g : Points ℂ H ℂ) (b : G.rootDatum.Base),
    ((G.torus : H →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp (conjAlgHom g)).comp (θ : H →ₐ[ℂ] H) =
      (AddMonoidAlgebra.mapDomainBialgHom ℂ
          (-((RootPairing.Equiv.weightEquiv _ _ (onRootDatum Complex.conjAe)).toLinearMap :
            X →+ X)) : AddMonoidAlgebra ℂ X →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp
        ((G.torus : H →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp (conjAlgHom g)) ∧
    ∀ i, b.IsPos i → b.IsPos ((onRootDatum Complex.conjAe).indexEquiv i)

end LanglandsDualGroup

end HopfAlgebra.SplitReductiveGroup

namespace LanglandsDual

/-- The Langlands dual group `ᴸG^geo = Ĝ ⋊_{act_geo} Γ_k` at an `E`-algebra `R`: the group
`Ĝ(R) ⋊ Γ` with `γ n γ⁻¹ = act(γ)(n)`, for an action `act` by automorphisms of `Ĝ` not assumed to
factor through a finite quotient (with `act` a pinned dual action it is `ᴸG`).
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 77).
Catalogue: rt-def-geometric-langlands-dual-group-l-g-geo. -/
abbrev SemidirectLGroup {E : Type u} [CommRing E] {Γ : Type*} [Group Γ]
    {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} (act : Γ →* Aut N) (R : CommAlgCat.{u} E) : Type _ :=
  N.obj R ⋊[{ toFun := fun γ => ((act γ).app R).groupIsoToMulEquiv
              map_one' := by ext x; rw [map_one]; rfl
              map_mul' := fun γ δ => by ext x; rw [map_mul]; rfl }] Γ

end LanglandsDual

namespace AlgebraicTopology

/-- The total singular cohomology `H^*(X; ℂ) = ⊕_i H^i(X; ℂ)`, `H^i(X; ℂ) = Hom_ℂ(H_i(X; ℂ), ℂ)`.
See more: frenkel-lectures-langlands-cft, §5.6, p. 64, prose, unnumbered.
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
abbrev TotalSingularCohomology (X : TopCat.{0}) : Type :=
  DirectSum ℕ fun i => Module.Dual ℂ
    (((singularHomologyFunctor (ModuleCat.{0} ℂ) i).obj (ModuleCat.of ℂ ℂ)).obj X)

end AlgebraicTopology

namespace LanglandsDual

open AlgebraicTopology

/-- The Tannakian dual group of `GL_n`: the group `Aut(H^*(Gr_{ω₁}, ℂ))` of linear automorphisms of
the total cohomology of `X = Gr_{ω₁} ≅ ℙ^{n-1}(ℂ)` (a copy of `GL_n`, distinct from `GL_n`).
See more: frenkel-lectures-langlands-cft, §5.6, p. 64, prose, unnumbered.
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
abbrev TannakianDualGroup (X : TopCat.{0}) : Type :=
  TotalSingularCohomology X ≃ₗ[ℂ] TotalSingularCohomology X

end LanglandsDual

namespace AlgebraicGeometry.AffineGrassmannian

open HopfAlgebra

variable (k : Type*) [Field k] [Fintype k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- The affine Deligne–Lusztig variety `X(μ, b) ⊆ Gr(L)` over `k = 𝔽_q`, on `L`-points for an
algebraically closed field `L` over `k`, `σ` the `q`-Frobenius on the coefficients of `L((t))`:
the closed locus of points `gG(L[[t]])` with `Inv(g, bσ(g)) ≤ μ`, i.e.
`g⁻¹ b σ(g) ∈ (LG)_{≤μ}(L) = ⋃_{λ ≤ μ} G(L[[t]]) t^λ G(L[[t]])` (`LoopGroup.schubertLE`), for a
root datum `P` of `G` with base `B`, cocharacters `cochar` and a coweight `μ` of `P`.
See more: zhu-intro-affine-grassmannians, §2.2, Example (ii).
Catalogue: rt-def-affine-deligne-lusztig-variety. -/
def affineDeligneLusztig (B : P.Base) (cochar : N → H →ₐc[k] LaurentPolynomial k) (μ : N)
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra k L] (b : LoopGroup k H L) :
    Set (AffineGrassmannian k H L) :=
  {x | ∃ g : LoopGroup k H L, (QuotientGroup.mk g : AffineGrassmannian k H L) = x ∧
    g⁻¹ * b * LoopGroup.map k H (FiniteField.frobeniusAlgHom k L) g ∈
      LoopGroup.schubertLE H B cochar μ L}

end AlgebraicGeometry.AffineGrassmannian
