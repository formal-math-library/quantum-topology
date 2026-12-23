import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Maps.Proper.Basic

open Manifold TopologicalSpace CategoryTheory Opposite AlgebraicTopology Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

variable {FS : Type} [NormedAddCommGroup FS] [NormedSpace ℂ FS] {HS : Type} [TopologicalSpace HS]
  (IS : ModelWithCorners ℂ FS HS) (S : Type) [TopologicalSpace S] [ChartedSpace HS S]
  {FE : Type} [NormedAddCommGroup FE] [NormedSpace ℂ FE] {HE : Type} [TopologicalSpace HE]
  (IE : ModelWithCorners ℂ FE HE) (E : Type) [TopologicalSpace E] [ChartedSpace HE E]

/-- A family of elliptic curves (elliptic curve) over a finite-dimensional complex manifold `S`: a
holomorphic proper submersion `proj : E → S` with a holomorphic section `zero`, every fibre
`proj⁻¹{s}` being the bijective holomorphic image of a torus `ℂ ⧸ Λ` by a map sending `0` to
`zero s`. The model spaces of `S` and `E` are finite-dimensional, so the surjectivity of `d proj`
is the classical notion of submersion.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1).
Catalogue: nt-def-family-of-elliptic-curves-relative-elliptic-curve. -/
structure EllipticFamily [IS.Boundaryless] [IsManifold IS ⊤ S] [IE.Boundaryless] [IsManifold IE ⊤ E]
    [T2Space E] [FiniteDimensional ℂ FS] [FiniteDimensional ℂ FE] where
  /-- The structure map `f : E → S`. -/
  proj : E → S
  /-- The unit section `e : S → E`. -/
  zero : S → E
  /-- `f` is holomorphic. -/
  mdifferentiable_proj : MDifferentiable IE IS proj
  /-- `e` is holomorphic. -/
  mdifferentiable_zero : MDifferentiable IS IE zero
  /-- `e` is a section of `f`. -/
  proj_zero : ∀ s, proj (zero s) = s
  /-- `f` is proper. -/
  isProperMap_proj : IsProperMap proj
  /-- `f` is a submersion (flat with smooth fibres): `d proj` is surjective everywhere. -/
  surjective_mfderiv_proj : ∀ x, Function.Surjective (mfderiv IE IS proj x)
  /-- Each fibre is a complex torus `ℂ ⧸ Λ` with origin `e(s)`. -/
  exists_uniformization : ∀ s, ∃ (L : PeriodPair) (φ : ℂ → E), MDifferentiable 𝓘(ℂ) IE φ ∧
    φ 0 = zero s ∧ Set.range φ = proj ⁻¹' {s} ∧ ∀ a b, φ a = φ b ↔ a - b ∈ L.lattice

/-- The presheaf `U ↦ H¹(f⁻¹U; R) = Hom_R(H₁(f⁻¹U; R), R)` of a continuous map `f : E → S`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(b).
Catalogue: nt-con-homology-local-system-of-a-family-of-elliptic-curves. -/
def ContinuousMap.cohomologyPresheaf (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : (TopCat.of Y).Presheaf (ModuleCat.{0} R) :=
  (Opens.map (TopCat.ofHom f)).op ⋙ (Opens.toTopCat (TopCat.of X)).op ⋙
    ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).op ⋙
      (linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)

/-- The sheaf `R¹f_*R` of a continuous map `f : X → Y`: the sheafification of
`U ↦ H¹(f⁻¹U; R)` (`ContinuousMap.cohomologyPresheaf`).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(b).
Catalogue: nt-con-homology-local-system-of-a-family-of-elliptic-curves. -/
def ContinuousMap.cohomologySheaf (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : (TopCat.of Y).Sheaf (ModuleCat.{0} R) :=
  (presheafToSheaf (Opens.grothendieckTopology _) _).obj (f.cohomologyPresheaf R)

namespace EllipticFamily

variable [IS.Boundaryless] [IsManifold IS ⊤ S] [IE.Boundaryless] [IsManifold IE ⊤ E] [T2Space E]
  [FiniteDimensional ℂ FS] [FiniteDimensional ℂ FE] {IS S IE E} (F : EllipticFamily IS S IE E)

/-- The relative Lie algebra `Lie(E)` at `s`: the tangent space at `e(s)` of the fibre, i.e. the
kernel of `d proj` at `e(s)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(a).
Catalogue: nt-con-invariant-differentials-sheaf-of-an-elliptic-curve-lie-algeb. -/
def lieAlgebra (s : S) : Submodule ℂ (TangentSpace IE (F.zero s)) :=
  LinearMap.ker (mfderiv IE IS F.proj (F.zero s) :
    TangentSpace IE (F.zero s) →ₗ[ℂ] TangentSpace IS (F.proj (F.zero s)))

/-- The fibre at `s` of `ω = e*Ω¹_{E/S}`: covectors of `E` at `e(s)` modulo the covectors pulled
back from `S` along `proj`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(a).
Catalogue: nt-con-invariant-differentials-sheaf-of-an-elliptic-curve-lie-algeb. -/
abbrev invariantDifferentials (s : S) : Type :=
  Module.Dual ℂ (TangentSpace IE (F.zero s)) ⧸ LinearMap.range
    (mfderiv IE IS F.proj (F.zero s) :
      TangentSpace IE (F.zero s) →ₗ[ℂ] TangentSpace IS (F.proj (F.zero s))).dualMap

/-- The homology local system `T_ℤ(E) = R¹f_*ℤ` of `E/S`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(b).
Catalogue: nt-con-homology-local-system-of-a-family-of-elliptic-curves. -/
def homologyLocalSystem : (TopCat.of S).Sheaf (ModuleCat.{0} ℤ) :=
  ContinuousMap.cohomologySheaf ℤ ⟨F.proj, F.mdifferentiable_proj.continuous⟩

/-- The rational homology local system `T_ℚ(E) = R¹f_*ℚ` of `E/S`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1)(b).
Catalogue: nt-con-homology-local-system-of-a-family-of-elliptic-curves. -/
def rationalHomologyLocalSystem : (TopCat.of S).Sheaf (ModuleCat.{0} ℚ) :=
  ContinuousMap.cohomologySheaf ℚ ⟨F.proj, F.mdifferentiable_proj.continuous⟩

/-- The `k`-fold fibre power `E ×_S ⋯ ×_S E` of `E/S` (the Kuga–Sato `E^k`; `E⁰ = S`), as points
`(s, x₁, …, x_k)` with every `xᵢ` over `s`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), N° 1, prose.
Catalogue: nt-con-kuga-sato-variety-heuristic-motivation. -/
def fiberPower (k : ℕ) : Set (S × (Fin k → E)) :=
  {p | ∀ i, F.proj (p.2 i) = p.1}

end EllipticFamily

/-- An isomorphism `β : T ≅ ℤ²` (`T` a stalk of `R¹f_*ℤ`, with `t : T × T → ℤ` the cup product
into `R²f_*ℤ ≅ ℤ`) is permitted when it induces `-1` on `⋀²`: `det (β x, β y) = -t(x, y)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1).
Catalogue: nt-def-permitted-permis-isomorphism-with-the-canonical-r-2f-z-z-loc. -/
def LinearEquiv.IsPermittedIso {T : Type} [AddCommGroup T] (t : T →ₗ[ℤ] T →ₗ[ℤ] ℤ)
    (β : T ≃ₗ[ℤ] (Fin 2 → ℤ)) : Prop :=
  ∀ x y, β x 0 * β y 1 - β x 1 * β y 0 = -t x y

namespace UpperHalfPlane

/-- The period domain `h^±(2)`: the pairs `(φ e₁, φ e₂)` of `ℝ`-isomorphisms `φ : ℝ² → ℂ`
reversing the orientations `e₁ ∧ e₂ > 0`, `1 ∧ i > 0`, an open subset of `Hom_ℝ(ℝ², ℂ) = ℂ²`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.1).
Catalogue: nt-con-the-period-domain-h-2. -/
def periodDomain : Opens (ℂ × ℂ) :=
  ⟨{ω | ω.1.re * ω.2.im - ω.1.im * ω.2.re < 0}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The coordinate `z = φ x₁ / φ x₂ ∈ ℍ` of `φ ∈ h^±(2)` in a basis `x₁ = x 0`, `x₂ = x 1` of
`ℝ²` with `x₁ ∧ x₂ > 0`. It is invariant under `ℂ^×` and so a coordinate on `X = h^±(2)/ℂ^×`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.3).
Catalogue: nt-not-standard-coordinate-on-the-upper-half-plane. -/
def coordinate (x : Matrix (Fin 2) (Fin 2) ℝ) (hx : 0 < x.det) (ω : periodDomain) : ℍ :=
  mk ((x 0 0 * ω.1.1 + x 0 1 * ω.1.2) / (x 1 0 * ω.1.1 + x 1 1 * ω.1.2)) <| by
    have hω : ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re < 0 := by
      have h := ω.2; simp only [periodDomain, Opens.mem_mk, Set.mem_ofPred_eq] at h; linarith
    rw [Matrix.det_fin_two] at hx
    have key : (x 0 0 * ω.1.1 + x 0 1 * ω.1.2).im * (x 1 0 * ω.1.1 + x 1 1 * ω.1.2).re -
        (x 0 0 * ω.1.1 + x 0 1 * ω.1.2).re * (x 1 0 * ω.1.1 + x 1 1 * ω.1.2).im =
        (x 0 0 * x 1 1 - x 0 1 * x 1 0) * -(ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re) := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hpos := key ▸ mul_pos hx (neg_pos.mpr hω)
    rw [Complex.div_im, ← sub_div]
    exact div_pos hpos (Complex.normSq_pos.mpr fun h => by
      simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, h, Complex.zero_re, mul_zero, Complex.add_re, Complex.mul_re, sub_zero,
        Complex.zero_im, sub_self, lt_self_iff_false] at hpos)

/-- The right action of `SL(2, ℝ)` on `h^±(2)` by precomposition `φ ↦ φ ∘ γ`:
`(φ ∘ γ) eⱼ = Σᵢ γᵢⱼ φ eᵢ`. It restricts to `SL(2, ℤ)`, the `β ↦ β ∘ γ` of the moduli problem.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, after 2.2.
Catalogue: nt-con-modular-group-action-on-the-upper-half-plane. -/
instance periodDomainSMul : SMul SL(2, ℝ)ᵐᵒᵖ periodDomain where
  smul γ ω := ⟨(ω.1.1 * γ.unop.1 0 0 + ω.1.2 * γ.unop.1 1 0,
    ω.1.1 * γ.unop.1 0 1 + ω.1.2 * γ.unop.1 1 1), by
    have key : ∀ (z w : ℂ) (a b c d : ℝ), (z * a + w * c).re * (z * b + w * d).im -
        (z * a + w * c).im * (z * b + w * d).re =
          (a * d - b * c) * (z.re * w.im - z.im * w.re) := fun z w a b c d => by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hdet := Matrix.det_fin_two γ.unop.1 ▸ γ.unop.2
    simp only [periodDomain, Opens.mem_mk, Set.mem_ofPred_eq]
    rw [key, hdet, one_mul]
    simpa only [periodDomain, Opens.mem_mk, Set.mem_ofPred_eq] using ω.2⟩

/-- The entries of `φ ∘ γ` on `e₁, e₂`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, after 2.2.
Catalogue: nt-con-modular-group-action-on-the-upper-half-plane. -/
@[simp]
theorem coe_periodDomain_smul (γ : SL(2, ℝ)ᵐᵒᵖ) (ω : periodDomain) :
    ((γ • ω : periodDomain) : ℂ × ℂ) =
      (ω.1.1 * γ.unop.1 0 0 + ω.1.2 * γ.unop.1 1 0, ω.1.1 * γ.unop.1 0 1 + ω.1.2 * γ.unop.1 1 1) :=
  rfl

/-- Precomposition is a right action of `SL(2, ℝ)` on `h^±(2)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, after 2.2.
Catalogue: nt-con-modular-group-action-on-the-upper-half-plane. -/
instance periodDomainRightAction : MulAction SL(2, ℝ)ᵐᵒᵖ periodDomain where
  one_smul ω := Subtype.ext <| Prod.ext
    (by simp only [coe_periodDomain_smul, MulOpposite.unop_one, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_one, one_apply_eq, Complex.ofReal_one, mul_one, ne_eq,
      one_ne_zero, not_false_eq_true, one_apply_ne, Complex.ofReal_zero, mul_zero, add_zero,
      zero_ne_one, zero_add, Prod.mk.eta])
    (by simp only [coe_periodDomain_smul, MulOpposite.unop_one, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_one, one_apply_eq, Complex.ofReal_one, mul_one, ne_eq,
      one_ne_zero, not_false_eq_true, one_apply_ne, Complex.ofReal_zero, mul_zero, add_zero,
      zero_ne_one, zero_add, Prod.mk.eta])
  mul_smul γ δ ω := Subtype.ext <| Prod.ext
    (by simp only [coe_periodDomain_smul, MulOpposite.unop_mul, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
      Complex.ofReal_mul]; ring)
    (by simp only [coe_periodDomain_smul, MulOpposite.unop_mul, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
      Complex.ofReal_mul]; ring)

/-- The right action of `SL(2, ℝ)` on `X = ℍ` induced by `periodDomainRightAction` through
`coordinate 1`: `z · γ = γᵀ • z` (by `rfl`) for Mathlib's Möbius action `UpperHalfPlane.SLAction`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, after 2.2.
Catalogue: nt-con-modular-group-action-on-the-upper-half-plane. -/
instance rightAction : MulAction SL(2, ℝ)ᵐᵒᵖ ℍ :=
  MulAction.compHom ℍ
    { toFun := fun γ => SpecialLinearGroup.transpose γ.unop
      map_one' := Subtype.ext (by
        simp only [MulOpposite.unop_one, SpecialLinearGroup.coe_transpose,
          Matrix.SpecialLinearGroup.coe_one, transpose_one])
      map_mul' := fun γ δ => Subtype.ext
        (by simp only [MulOpposite.unop_mul, SpecialLinearGroup.coe_transpose,
          Matrix.SpecialLinearGroup.coe_mul, transpose_mul]) }

/-- The Hodge filtration `F¹ = ω ⊂ H¹(E_τ, ℂ) = Hom(ℤ², ℂ)` at `τ ∈ ℍ` (`ℤ²` the periods
`(τ, 1)`): the line of `dz`, whose periods are `(τ, 1)`; the sequence `0 → F¹ → H¹ → H¹/F¹ → 0`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, after 2.2.
Catalogue: nt-con-hodge-filtration-of-the-de-rham-cohomology-of-an-elliptic-cu. -/
def hodgeFiltration (τ : ℍ) : Submodule ℂ (Fin 2 → ℂ) :=
  ℂ ∙ ![(τ : ℂ), 1]

end UpperHalfPlane
