import Canon.NumberTheory.EllipticCurve.Endomorphism
import Canon.NumberTheory.ModularForms.Lattice
import Canon.NumberTheory.NumberField.Order.ClassGroup
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.CommGrp_

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry NumberField
open scoped PeriodPair nonZeroDivisors Pointwise

/-- `End(E(Λ)) = {α ∈ ℂ | αΛ ⊆ Λ}`, the endomorphisms `z ↦ αz` of the curve `ℂ/Λ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; Achinger,
Fundamental groups in algebraic geometry.
Catalogue: nt-def-complex-multiplication-2. -/
def Submodule.multiplierRing (Λ : Submodule ℤ ℂ) : Subring ℂ where
  carrier := {α | ∀ x ∈ Λ, α * x ∈ Λ}
  mul_mem' ha hb x hx := by rw [mul_assoc]; exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' ha hb x hx := by rw [add_mul]; exact Λ.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by rw [zero_mul]; exact Λ.zero_mem
  neg_mem' ha x hx := by rw [neg_mul]; exact Λ.neg_mem (ha x hx)

/-- `E(Λ)` has complex multiplication by `R ⊆ ℂ`: `End(E(Λ)) = R ≠ ℤ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; Achinger,
Fundamental groups in algebraic geometry.
Catalogue: nt-def-complex-multiplication-2. -/
def PeriodPair.HasComplexMultiplication (R : Subring ℂ) (L : PeriodPair) : Prop :=
  L.lattice.multiplierRing = R ∧ R ≠ ⊥

/-- `Ell(R)`: isomorphism classes of curves over `ℂ` with CM by `R` (homothety classes of `Λ`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; Achinger,
Fundamental groups in algebraic geometry.
Catalogue: nt-def-ell-r-the-set-of-cm-elliptic-curves-over-c-with-cm-by-r. -/
def PeriodPair.cmCurveClasses (R : Subring ℂ) :
    Set (MulAction.orbitRel.Quotient ℂˣ (Submodule ℤ ℂ)) :=
  {x | ∃ L : PeriodPair, L.HasComplexMultiplication R ∧ Quotient.mk _ L.lattice = x}

/-- The `ℤ`-submodule of `ℂ` underlying a fractional ideal `I` of `A` in `F`, through `e : F → ℂ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234.
Catalogue: nt-def-j-for-a-fractional-o-k-ideal. -/
def FractionalIdeal.complexLattice {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    {S : Submonoid A} (e : F →+* ℂ) (I : FractionalIdeal S F) : Submodule ℤ ℂ :=
  ((I : Submodule A F).restrictScalars ℤ).map e.toAddMonoidHom.toIntLinearMap

open Classical in
/-- `j(Λ) = j(E(Λ)) = c₄³/Δ` of a lattice `Λ ⊂ ℂ` (`0` if `Λ` is not a lattice).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234.
Catalogue: nt-def-j-for-a-fractional-o-k-ideal. -/
def Submodule.jInvariant (Λ : Submodule ℤ ℂ) : ℂ :=
  if h : ∃ L : PeriodPair, L.lattice = Λ then
    h.choose.weierstrassCurve.c₄ ^ 3 / h.choose.weierstrassCurve.Δ else 0

/-- `j(𝔞) = j(ℂ/𝔞)` for a fractional `𝒪_K`-ideal `𝔞`, `K ⊆ ℂ` through `algebraMap K ℂ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234.
Catalogue: nt-def-j-for-a-fractional-o-k-ideal. -/
def FractionalIdeal.jInvariant (K : Type*) [Field K] [NumberField K] [Algebra K ℂ]
    (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℂ :=
  (𝔞.complexLattice (algebraMap K ℂ)).jInvariant

namespace AlgebraicGeometry

open MonObj
variable {k : Type*} [Field k]

/-- Complex multiplication by `R` defined over `k` on a commutative group `E` over `k`: a ring
isomorphism `i : R → End(E)` (homomorphisms `E → E`; sum the group law, product composition).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 124.
See more: Achinger, Fundamental groups in algebraic geometry; Darmon, Diamond, Taylor, Fermat's Last
Theorem.
Catalogue: nt-def-complex-multiplication-defined-over-a-field. -/
structure ComplexMultiplication (R : Type*) [CommRing R] (E : Over (Spec (.of k))) [GrpObj E]
    [IsCommMonObj E] where
  toFun : R → (E ⟶ E)
  isMonHom (r : R) : IsMonHom (toFun r)
  map_add (r s : R) : toFun (r + s) = toFun r * toFun s
  map_mul (r s : R) : toFun (r * s) = toFun s ≫ toFun r
  map_one : toFun 1 = 𝟙 E
  injective : Function.Injective toFun
  surjective (α : E ⟶ E) [IsMonHom α] : ∃ r, toFun r = α

attribute [instance] ComplexMultiplication.isMonHom

variable (k) in
/-- `Ell_k(R)`: isomorphism classes of elliptic curves over `k` (proper, smooth of relative
dimension `1`, geometrically connected commutative groups) with complex multiplication by `R`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Sutherland, 18.783 Elliptic Curves (Spring 2022), Lecture 17, 17.4.
Catalogue: nt-def-ell-k-r-elliptic-curves-over-k-with-cm-by-r. -/
def cmCurveClasses (R : Type*) [CommRing R] :
    Set (Quotient (isIsomorphicSetoid (CommGrp (Over (Spec (.of k)))))) :=
  {x | ∃ E : CommGrp (Over (Spec (.of k))), Quotient.mk _ E = x ∧ IsProper E.X.hom ∧
    SmoothOfRelativeDimension 1 E.X.hom ∧ GeometricallyConnected E.X.hom ∧
    Nonempty (ComplexMultiplication R E.X)}

namespace ComplexMultiplication

variable {R : Type*} [CommRing R] {E : Over (Spec (.of k))} [GrpObj E] [IsCommMonObj E]
  (i : ComplexMultiplication R E)

/-- `Ker(𝔞) = ⋂_{a ∈ 𝔞} Ker(a : E → E)` on `T`-points, every `T` over `k` (`T = Spec k̄`: `E(k̄)`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), Definition 17.13.
Catalogue: nt-def-ker-a-the-a-torsion-of-an-elliptic-curve-with-cm-by-r. -/
def ker (𝔞 : Ideal R) (T : Over (Spec (.of k))) : Subgroup (T ⟶ E) where
  carrier := {x | ∀ a ∈ 𝔞, x ≫ i.toFun a = 1}
  mul_mem' hx hy a ha := by rw [MonObj.mul_comp, hx a ha, hy a ha, _root_.mul_one]
  one_mem' a _ := MonObj.one_comp _
  inv_mem' hx a ha := by rw [GrpObj.inv_comp, hx a ha, inv_one]

/-- `x ↦ (a₁x, …, aₙx) : E → Eⁿ` for `𝔞 = (a₁, …, aₙ)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Sutherland, 18.783 Elliptic Curves (Spring 2022), Lecture 17, 17.4.
Catalogue: nt-con-e-in-arbitrary-characteristic-via-the-map-to-e-n. -/
def idealMap {n : ℕ} (a : Fin n → R) : E ⟶ ∏ᶜ fun _ : Fin n => E :=
  Pi.lift fun j => i.toFun (a j)

/-- `𝔞·E`: the scheme-theoretic image of `x ↦ (a₁x, …, aₙx) : E → Eⁿ`, over `k`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Sutherland, 18.783 Elliptic Curves (Spring 2022), Lecture 17, 17.4.
Catalogue: nt-con-e-in-arbitrary-characteristic-via-the-map-to-e-n. -/
def idealTwist {n : ℕ} (a : Fin n → R) : Over (Spec (.of k)) :=
  Over.mk ((i.idealMap a).left.imageι ≫ (∏ᶜ fun _ : Fin n => E).hom)

/-- `φ_𝔞 : E → 𝔞·E`, the map `x ↦ (a₁x, …, aₙx)` onto its image.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Sutherland, 18.783 Elliptic Curves (Spring 2022), Lecture 17, 17.4.
Catalogue: nt-con-e-in-arbitrary-characteristic-via-the-map-to-e-n. -/
def idealIsogeny {n : ℕ} (a : Fin n → R) : E ⟶ i.idealTwist a :=
  Over.homMk (i.idealMap a).left.toImage (by
    simp only [idealTwist, Over.mk_left, Over.mk_hom, Scheme.Hom.toImage_imageι_assoc, Over.w])

/-- `ψ : E → E'` is an `𝔞`-isogeny: an isogeny (a homomorphism of groups `E → E'` over `k`) with
`ψ = u ∘ φ_𝔞`, `𝔞 = (a₁, …, aₙ)`, `u : 𝔞·E ≅ E'` an isomorphism.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Sutherland, 18.783 Elliptic Curves (Spring 2022), Lecture 17, 17.4.
Catalogue: nt-def-a-isogeny-and-its-degree-n. -/
def IsIdealIsogeny (𝔞 : Ideal R) {E' : Over (Spec (.of k))} [GrpObj E'] (ψ : E ⟶ E') : Prop :=
  IsMonHom ψ ∧ ∃ (n : ℕ) (a : Fin n → R), Ideal.span (Set.range a) = 𝔞 ∧
    ∃ u : i.idealTwist a ≅ E', ψ = i.idealIsogeny a ≫ u.hom

/-- `N(𝔞) = (R : 𝔞)`, the degree of an `𝔞`-isogeny (`0` if the index is infinite): Mathlib's
`Submodule.cardQuot`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 126.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), §17 introduction; j(L): Lecture 15,
Definition 15.2; Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234.
Catalogue: nt-def-a-isogeny-and-its-degree-n. -/
abbrev idealDegree (𝔞 : Ideal R) : ℕ := Submodule.cardQuot 𝔞

end ComplexMultiplication

end AlgebraicGeometry

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] [Algebra K ℂ]

/-- `φ : Aut(ℂ/K) → Cl(R)` with `x^σ = x·φ(σ)` on `Ell(R)`: for `E(Λ)` with CM by `R` and `σ`, some
`𝔞` in the class `φ(σ)` has `E(Λ)^σ ≅ E(𝔞⁻¹Λ)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 128.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 20 (2023), Theorem 20.14 (action aE_b = E_{a^-1
b}: Lecture 17, §17.4); Cohen, Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-con-the-homomorphism-g-cl-r-from-the-galois-action-on-ell-r. -/
structure ClassGroupGaloisHom (R : Subring K) where
  toMonoidHom : (ℂ ≃ₐ[K] ℂ) →* ClassGroup R
  conj_iso : ∀ (σ : ℂ ≃ₐ[K] ℂ) (L : PeriodPair),
    L.HasComplexMultiplication (R.map (algebraMap K ℂ)) →
    ∃ 𝔞 : (FractionalIdeal R⁰ (FractionRing R))ˣ, ClassGroup.mk _ 𝔞 = toMonoidHom σ ∧
      ∃ L' : PeriodPair, L'.lattice = FractionalIdeal.complexLattice (S := R⁰)
        (IsFractionRing.lift (K := FractionRing R) (g := (algebraMap K ℂ).comp R.subtype)
          ((algebraMap K ℂ).injective.comp Subtype.val_injective)) ↑𝔞⁻¹ * L.lattice ∧
      ∃ C : WeierstrassCurve.VariableChange ℂ,
        C • L.weierstrassCurve.map σ.toRingEquiv.toRingHom = L'.weierstrassCurve

/-- `K* = ℚ^cyc · K'`, `K' = ⋃_f K(j(E_f))`, `E_f = E(R_f)`, `R_f = ℤ + f𝒪_K`: `K` adjoined all
`j(R_f)` (`f ≥ 1`) and all roots of unity.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 129.
See more: Kopp, Lagarias, Ray class groups and ray class fields for orders of number fields,
arXiv:2212.09177.
Catalogue: nt-def-k-kronecker-s-conjectured-field. -/
def kroneckerField : IntermediateField K ℂ :=
  IntermediateField.adjoin K ({x | ∃ f : ℕ, 0 < f ∧ x = Submodule.jInvariant
      ((orderOfConductor K f).toAddSubgroup.toIntSubmodule.map
        (algebraMap K ℂ).toAddMonoidHom.toIntLinearMap)} ∪ {x | ∃ n : ℕ, 0 < n ∧ x ^ n = 1})

/-- `Aut(ℂ/K) → Cl(m)`, `σ ↦ [𝔞]`: for `E(Λ)` with CM by `𝒪_K`, some `𝔞 ∈ Id(m)` in the class has an
`𝔞`-isogeny `ℂ/Λ → ℂ/𝔞⁻¹Λ ≅ E^σ` equal to `σ` on `E_m`: `(x, y) ↦ (u²x, u³y)` is an isomorphism
`E(𝔞⁻¹Λ) ≅ E(Λ)^σ` (`σ(g₂(Λ)) = u⁴g₂(𝔞⁻¹Λ)`, `σ(g₃(Λ)) = u⁶g₃(𝔞⁻¹Λ)`), and
`σ(℘_Λ(z)) = u²℘_{𝔞⁻¹Λ}(z)`, `σ(℘'_Λ(z)) = u³℘'_{𝔞⁻¹Λ}(z)` for `z ∈ m⁻¹Λ ∖ Λ` (and `z ∉ 𝔞⁻¹Λ`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 130.
See more: Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-con-the-homomorphism-aut-c-k-cl-m-from-torsion-points. -/
structure RayClassTorsionHom (m : ℕ) where
  toMonoidHom : (ℂ ≃ₐ[K] ℂ) →* rayClassGroup K (Ideal.span {(m : 𝓞 K)})
  torsion_eq : ∀ (σ : ℂ ≃ₐ[K] ℂ) (L : PeriodPair),
    L.HasComplexMultiplication ((integralClosure ℤ ℂ).toSubring ⊓ (algebraMap K ℂ).range) →
    ∃ 𝔞 : idealsPrimeTo K (Ideal.span {(m : 𝓞 K)}), QuotientGroup.mk 𝔞 = toMonoidHom σ ∧
      ∃ L' : PeriodPair, L'.lattice = FractionalIdeal.complexLattice (S := (𝓞 K)⁰)
        (algebraMap K ℂ) ↑(𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ * L.lattice ∧ ∃ u : ℂˣ,
        σ L.g₂ = u ^ 4 * L'.g₂ ∧ σ L.g₃ = u ^ 6 * L'.g₃ ∧ ∀ z : ℂ,
        (m : ℂ) * z ∈ L.lattice → z ∉ L.lattice → z ∉ L'.lattice ∧
          σ (℘[L] z) = u ^ 2 * ℘[L'] z ∧ σ (℘'[L] z) = u ^ 3 * ℘'[L'] z

end NumberField
