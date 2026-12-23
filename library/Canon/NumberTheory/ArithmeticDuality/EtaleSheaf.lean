import Canon.AlgebraicGeometry.EtaleCohomology.Specialization
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Canon.NumberTheory.ArithmeticDuality.PoitouTate

noncomputable section

universe u

open CategoryTheory

namespace Rep

variable (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]

/-- The topology on `M^D = Hom(M, K^{s×})` inherited from `K^s`: pointwise convergence, i.e. the
topology induced by `M^D → ∏_{m ∈ M} K^{s×}`, `f ↦ (f(m))_m`.
See more: milne-adt, p.28 (pdf p.36), unnumbered, prose, following Corollary 2.2.
Catalogue: nt-def-the-dual-module-m-d. -/
@[instance_reducible]
def unitsDualTopology [TopologicalSpace Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) :
    TopologicalSpace (Rep.unitsDual K Ks M) :=
  TopologicalSpace.induced
    (fun (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _) (m : M) => f m)
    Pi.topologicalSpace

/-- `M^d = Hom(M, R^{un×})`, the subgroup of `M^D = Hom(M, K^{s×})` of homomorphisms with values
in the units of `R^un`, the integral closure of `R` in the maximal unramified extension `K^un`.
See more: milne-adt, §2, 'Unramified cohomology', unnumbered, prose.
Catalogue: nt-def-the-submodule-m-d-of-m-d. -/
def unramifiedUnitsDual (R : Type u) [CommRing R] [HenselianLocalRing R] [Algebra R K]
    [Algebra R Ks] [IsScalarTower R K Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) :
    AddSubgroup (Rep.unitsDual K Ks M) where
  carrier := {f | ∀ m : M,
    Additive.toMul
        ((show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _ from f) m) ∈
      (integralClosure R Ks ⊓ Subalgebra.restrictScalars R
        (HenselianLocalRing.maxUnramifiedExtension R K Ks).toSubalgebra).toSubmonoid.units}
  add_mem' hf hg m := Subgroup.mul_mem _ (hf m) (hg m)
  zero_mem' _ := Subgroup.one_mem _
  neg_mem' hf m := Subgroup.inv_mem _ (hf m)

/-- `M^d = Hom(M, O^×)` for a group `G` acting on a ring `O`, with `(σf)(m) = σ f(σ⁻¹m)`; Milne's
`v ∉ S` reading of the dual of `M` as a group scheme over `Spec R_{K,S}`, `G = g_v`, `O = Ô_v^un`.
See more: milne-adt, §4, p. 58, prose.
Catalogue: nt-def-dual-m-d-of-a-finitely-generated-g-s-module-as-a-group-schem. -/
def ringUnitsDual (G O : Type u) [Group G] [CommRing O] [MulSemiringAction G O]
    (M : Rep.{u} ℤ G) : Rep.{u} ℤ G :=
  (Rep.ihom M).obj (@Rep.ofMulDistribMulAction G Oˣ _ _ Units.mulDistribMulActionRight)

end Rep

/-- `z(f) = [Ker f] / [Coker f]` for a homomorphism `f : X → Y` of abelian groups with finite
kernel and cokernel; the junk value `0` when `Ker f` or `Coker f` is infinite.
See more: Milne, Arithmetic duality theorems, §7, p. 96, unnumbered, prose before Lemma 7.2.
Catalogue: nt-def-herbrand-quotient. -/
def AddMonoidHom.herbrandQuotient {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    ℚ :=
  (Nat.card f.ker : ℚ) / Nat.card (Y ⧸ f.range)

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
  (I : ∀ v, Subgroup (Gv v)) [∀ v, (I v).Normal]

/-- Unramified cohomology `H^r_nr = {x ∈ H^r(G, M) | x_v ∈ H^r_un(K_v, M) for all v ∈ V}`: for
`G = Gal(K^s/K)`, `K = ℂ(X)` and `V` the divisorial valuations of a smooth projective threefold `X`,
`H^2_nr(X, ℚ/ℤ)`, which Poonen identifies with `H^3(X, ℤ)_tors`.
Original citation: Poonen (2017), Rational points on varieties, p. 266.
See more: Schreieder, Unramified cohomology, algebraic cycles and rationality, arXiv:2106.01057,
Definition 4.3.
Catalogue: nt-def-unramified-cohomology-2. -/
def everywhereUnramifiedCohomology (r : ℕ) : Submodule k (inhomogeneousCohomology A hA r) :=
  ⨅ v, (unramifiedCohomology A hA ι I v r).comap (localization A hA ι v r).hom

end ContinuousCohomology

namespace Ideal

variable {R : Type*} [CommRing R]

/-- `a` is primary at `𝔭 ∣ p` (`ζ` a primitive `p`th root of unity, `λ = ζ - 1`): `X^p ≡ a` has
a solution prime to `𝔭` modulo the `𝔭`-part of `λ^p`, i.e. modulo every `𝔭^n ⊇ (λ^p)`.
The usual definition takes `a` prime to `p`, where every solution is prime to `𝔭`, and asks for a nonzero one;
an `a` in `𝔭` is never primary here. An `a` that is a `p`th power is not excluded.
Original citation: Milne (2020), Class Field Theory, Remark A.6(b).
See more: Dalawat, Primary units in cyclotomic fields, arXiv:0911.2566.
Catalogue: nt-def-primary-element-at-a-prime-above-p. -/
def IsKummerPrimary (𝔭 : Ideal R) (p : ℕ) (ζ a : R) : Prop :=
  ∃ x : R, x ∉ 𝔭 ∧ ∀ n : ℕ, (ζ - 1) ^ p ∈ 𝔭 ^ n → x ^ p - a ∈ 𝔭 ^ n

/-- `a` is hyperprimary at `𝔭 ∣ p`: `X^p ≡ a` has a solution prime to `𝔭` modulo the `𝔭`-part of
`𝔭 λ^p`, i.e. modulo `𝔭^{n+1}` for every `𝔭^n ⊇ (λ^p)`, `λ = ζ - 1`.
The usual definition takes `a` prime to `p`, where every solution is prime to `𝔭`, and asks for a nonzero one;
an `a` in `𝔭` is never hyperprimary here. An `a` that is a `p`th power is not excluded.
Original citation: Milne (2020), Class Field Theory, Remark A.6(a).
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-hyperprimary-element-at-a-prime-above-p. -/
def IsKummerHyperprimary (𝔭 : Ideal R) (p : ℕ) (ζ a : R) : Prop :=
  ∃ x : R, x ∉ 𝔭 ∧ ∀ n : ℕ, (ζ - 1) ^ p ∈ 𝔭 ^ n → x ^ p - a ∈ 𝔭 ^ (n + 1)

end Ideal
