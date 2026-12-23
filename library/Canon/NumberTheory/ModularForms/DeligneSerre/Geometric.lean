import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {N : ℕ}

/-- `φ : C^sm → C'^sm` over a ring `A` in which `p` is invertible is an isogeny of degree `p`: an
étale surjective homomorphism with `p` points in its kernel over every geometric point of `Spec A`.
See more: deligne-serre-poids-1, §2.3.
Catalogue: nt-def-hecke-operator. -/
def GeneralizedEllipticCurve.IsIsogenyOfDegree (p : ℕ) {A : Type u} [CommRing A]
    {C C' : GeneralizedEllipticCurve (.of A)} (φ : C.smoothLocus ⟶ C'.smoothLocus) : Prop :=
  IsMonHom φ ∧ Etale φ.left ∧ Surjective φ.left ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of A)),
      Nat.card {x : Over.mk s ⟶ C.smoothLocus // x ≫ φ = 1} = p

/-- A test datum for `Γ₁(N)` over `R`: an `R`-algebra `A`, a generalized elliptic curve `C/A`, a
morphism `α : μ_N → C^sm` with `μ_N = Spec A[ℤ/N]`, and a tangent vector `v : Spec A[ε] → C^sm`.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
structure Gamma1Datum (R : Type u) [CommRing R] (N : ℕ) where
  /-- The base ring `A`. -/
  A : Type u
  /-- The commutative ring structure on `A`. -/
  [commRing : CommRing A]
  /-- The `R`-algebra structure on `A`. -/
  [algebra : Algebra R A]
  /-- The generalized elliptic curve `C/A`. -/
  C : GeneralizedEllipticCurve (.of A)
  /-- The morphism `α : μ_N → C^sm` over `Spec A`, with `μ_N = Spec A[ℤ/N]`. -/
  α : (Spec (.of (MonoidAlgebra A (Multiplicative (ZMod N))))).asOver (Spec (.of A)) ⟶ C.smoothLocus
  /-- The tangent vector `v : Spec A[ε] → C^sm` over `Spec A`. -/
  v : (Spec (.of (DualNumber A))).asOver (Spec (.of A)) ⟶ C.smoothLocus

attribute [instance] Gamma1Datum.commRing Gamma1Datum.algebra

namespace Gamma1Datum

/-- Test object: `α` embeds the group scheme `μ_N` in `C^sm`, and `v` is tangent at the origin. An
embedding is a homomorphism that is a closed immersion. `N` need not be invertible in `A`; where it
is, a homomorphism is an embedding as soon as it is injective on geometric points.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
def IsLevel (X : Gamma1Datum R N) : Prop :=
  IsMonHom X.α ∧ IsClosedImmersion X.α.left ∧
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom X.A X.A X.A).toRingHom) ≫ X.v.left =
    (η : 𝟙_ _ ⟶ X.C.smoothLocus).left

/-- `α` meets every component of each geometric fibre: with divisible points it spans `C^sm(K̄)`.
See more: deligne-serre-poids-1, §2.1(c).
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
def MeetsComponents (X : Gamma1Datum R N) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of X.A)),
    Subgroup.closure (Set.range (fun x : Over.mk s ⟶ _ => x ≫ X.α) ∪
      {y | ∀ m : ℕ, 0 < m → ∃ z, z ^ m = y}) = ⊤

/-- A cartesian morphism `X → Y` over `Y.A → X.A` restricting to `C^sm` by a homomorphism of group
laws (on `T`-points) and carrying `α`, `v` of `Y` to those of `X`.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
structure Hom (X Y : Gamma1Datum R N) where
  /-- The `R`-algebra map `Y.A → X.A`. -/
  ring : Y.A →ₐ[R] X.A
  /-- The map of curves `X.C → Y.C`. -/
  map : X.C.curve.left ⟶ Y.C.curve.left
  /-- The map of smooth loci `X.C^sm → Y.C^sm`. -/
  smoothMap : X.C.smoothLocus.left ⟶ Y.C.smoothLocus.left
  /-- The square of curves over `Spec X.A → Spec Y.A` is a pullback. -/
  isPullback : IsPullback map X.C.curve.hom Y.C.curve.hom (Spec.map (CommRingCat.ofHom ring))
  /-- `smoothMap` is the restriction of `map` to the smooth loci. -/
  incl_comp : X.C.incl.left ≫ map = smoothMap ≫ Y.C.incl.left
  /-- `smoothMap` carries the unit section of `X.C^sm` to that of `Y.C^sm`. -/
  one_comp : (η : 𝟙_ _ ⟶ X.C.smoothLocus).left ≫ smoothMap =
    Spec.map (CommRingCat.ofHom ring) ≫ (η : 𝟙_ _ ⟶ Y.C.smoothLocus).left
  /-- `smoothMap` respects the group law on `T`-points. -/
  mul_comp {T : Scheme.{u}} {t : T ⟶ Spec (.of X.A)} {t' : T ⟶ Spec (.of Y.A)}
    (a b : Over.mk t ⟶ X.C.smoothLocus) (a' b' : Over.mk t' ⟶ Y.C.smoothLocus) :
    a.left ≫ smoothMap = a'.left → b.left ≫ smoothMap = b'.left →
      (a * b).left ≫ smoothMap = (a' * b').left
  /-- `smoothMap` carries `α` of `X` to `α` of `Y`. -/
  α_comp : X.α.left ≫ smoothMap = Spec.map (CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom
    (MonoidAlgebra.singleOneRingHom.comp ring.toRingHom) (MonoidAlgebra.of X.A _)
    fun _ _ => Commute.all _ _)) ≫ Y.α.left
  /-- `smoothMap` carries `v` of `X` to `v` of `Y`. -/
  v_comp : X.v.left ≫ smoothMap = Spec.map (CommRingCat.ofHom (DualNumber.lift
    ⟨(((algebraMap X.A (DualNumber X.A)).comp ring.toRingHom).toIntAlgHom, DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩).toRingHom) ≫ Y.v.left

/-- `X` with its tangent vector scaled by `a` (precomposition with `ε ↦ a ε` on `A[ε]`).
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
abbrev smul (X : Gamma1Datum R N) (a : X.A) : Gamma1Datum R N :=
  { X with v := (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map
    (a • LinearMap.id : X.A →ₗ[X.A] X.A)).toRingHom)).asOver (Spec (.of X.A)) ≫ X.v }

/-- `X` with `α` replaced by `n α = α ∘ [n]`, `[n] : μ_N → μ_N` the `n`-th power map.
See more: deligne-serre-poids-1, §2.2 (2.2.1).
Catalogue: nt-def-diamond-operator. -/
abbrev twist (X : Gamma1Datum R N) (n : ℕ) : Gamma1Datum R N :=
  { X with α := (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom X.A X.A
    (powMonoidHom n : Multiplicative (ZMod N) →* _)).toRingHom)).asOver (Spec (.of X.A)) ≫ X.α }

/-- Weight-`k` rules on `P`: zero off `P`, base-change compatible, `F(E, α, a v) = aᵏ F(E, α, v)`.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
def ruleSubmodule (k : ℕ) (P : Gamma1Datum R N → Prop) :
    Submodule R (∀ X : Gamma1Datum R N, X.A) where
  carrier := {F | (∀ X, ¬ P X → F X = 0) ∧
    (∀ X Y (f : Hom X Y), P X → P Y → f.ring (F Y) = F X) ∧
    ∀ X (a : X.A), P X → @Eq X.A (F (X.smul a)) (a ^ k * F X)}
  add_mem' {F G} hF hG := ⟨fun X h => by simp only [Pi.add_apply, hF.1 X h, hG.1 X h, add_zero],
    fun X Y f hX hY => by simp only [Pi.add_apply, map_add, hF.2.1 X Y f hX hY, hG.2.1 X Y f hX hY],
    fun X a h => by simp only [Pi.add_apply, hF.2.2 X a h, hG.2.2 X a h, mul_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ f _ _ => map_zero f.ring,
    fun _ _ _ => by simp only [Pi.zero_apply, mul_zero]⟩
  smul_mem' c F hF := ⟨fun X h => by simp only [Pi.smul_apply, hF.1 X h, smul_zero],
    fun X Y f hX hY => by simp only [Pi.smul_apply, map_smul, hF.2.1 X Y f hX hY],
    fun X a h => by simp only [Pi.smul_apply, hF.2.2 X a h, mul_smul_comm]⟩

/-- `X` is a test object on an elliptic curve: a level structure, and `C^sm → C` an isomorphism.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
def IsEllipticTest (X : Gamma1Datum R N) : Prop := X.IsLevel ∧ IsIso X.C.incl.left

/-- `M_k(Γ₁(N))` over `R`, meromorphic at infinity: weight-`k` rules on elliptic test objects.
See more: deligne-serre-poids-1, §2.1, intro paragraph and (b).
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
def modularForms (R : Type u) [CommRing R] (N k : ℕ) : Submodule R (∀ X : Gamma1Datum R N, X.A) :=
  ruleSubmodule k IsEllipticTest

/-- `F` is holomorphic at infinity: it extends to `(C, α)`, `C` generalized, `α` meeting components.
See more: deligne-serre-poids-1, §2.1(c).
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
def IsHolomorphicAtInfinity (k : ℕ) (F : ∀ X : Gamma1Datum R N, X.A) : Prop :=
  ∃ G ∈ ruleSubmodule k (fun X => X.IsLevel ∧ X.MeetsComponents), ∀ X, X.IsEllipticTest → G X = F X

/-- `F` is parabolic: an extension `F̄` vanishes on degenerate curves over closed fields `K̄ ⊇ R`.
See more: deligne-serre-poids-1, §2.1(c).
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
def IsCuspForm (k : ℕ) (F : ∀ X : Gamma1Datum R N, X.A) : Prop :=
  ∃ G ∈ ruleSubmodule k (fun X => X.IsLevel ∧ X.MeetsComponents),
    (∀ X, X.IsEllipticTest → G X = F X) ∧ ∀ X (h : IsField X.A),
      (letI := h.toField; IsAlgClosed X.A) → ¬ IsIso X.C.incl.left → G X = 0

/-- `S_k^K`: the space, over a field `K`, of cusp forms of weight `k` on `Γ₁(N)` defined over `K`.
See more: deligne-serre-poids-1, §2.6, unnumbered.
Catalogue: nt-def-space-of-cusp-forms. -/
def cuspForms (K : Type u) [Field K] (N k : ℕ) : Submodule K (∀ X : Gamma1Datum K N, X.A) where
  carrier := {F | F ∈ modularForms K N k ∧ IsCuspForm k F}
  add_mem' {F F'} hF hF' := by
    obtain ⟨G, hG, h1, h2⟩ := hF.2
    obtain ⟨G', hG', h1', h2'⟩ := hF'.2
    exact ⟨add_mem hF.1 hF'.1, G + G', add_mem hG hG',
      fun X hX => by simp only [Pi.add_apply, h1 X hX, h1' X hX],
      fun X h hK hC => by simp only [Pi.add_apply, h2 X h hK hC, h2' X h hK hC, add_zero]⟩
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' c F hF := by
    obtain ⟨G, hG, h1, h2⟩ := hF.2
    exact ⟨Submodule.smul_mem _ c hF.1, c • G, Submodule.smul_mem _ c hG,
      fun X hX => by simp only [Pi.smul_apply, h1 X hX],
      fun X h hK hC => by simp only [Pi.smul_apply, h2 X h hK hC, smul_zero]⟩

/-- The diamond operator `R_d`: `(f|R_d)(E, α) = f(E, d α)`, `d ∈ (ℤ/N)ˣ` represented in `[0, N)`.
See more: deligne-serre-poids-1, §2.2 (2.2.1).
Catalogue: nt-def-diamond-operator. -/
def diamond (d : (ZMod N)ˣ) : (∀ X : Gamma1Datum R N, X.A) →ₗ[R] ∀ X : Gamma1Datum R N, X.A where
  toFun F X := F (X.twist (d : ZMod N).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forms of type `(k, ε)` on `Γ₀(N)`: forms `f` of weight `k` with `f|R_d = ε(d) f` for all `d`.
See more: deligne-serre-poids-1, §2.2, unnumbered.
Catalogue: nt-def-modular-form-with-nebentypus-moduli-theoretic-definition. -/
def modularFormsOfType (k : ℕ) (ε : (ZMod N)ˣ →* Rˣ) :
    Submodule R (∀ X : Gamma1Datum R N, X.A) :=
  modularForms R N k ⊓ ⨅ d, LinearMap.ker (diamond d - (ε d : R) • LinearMap.id)

/-- `G = F|T_p`, where `p` is no zero divisor in `R`. Let `p` be invertible in `A`, and let
`φ_j : E → E_j` be isogenies of degree `p` such that in each geometric fibre every subgroup of order
`p` is the kernel of exactly one `φ_j`; then `p G(E, α, v) = Σ_j F(E_j, φ_j α, φ_j v)`. In terms of
`ω^{⊗k}`, `(f|T_p)(E, α) = p⁻¹ Σ_φ φ^* f(E', φ ∘ α)`. The source has algebraically closed fields of
characteristic `≠ p`, where such `φ_j` exist; over other `A` they exist after an étale covering. `p`
prime and `p ∤ N` are not imposed.
See more: deligne-serre-poids-1, §2.3.
Catalogue: nt-def-hecke-operator. -/
def IsHeckeT (p : ℕ) (F G : ∀ X : Gamma1Datum R N, X.A) : Prop :=
  (p : R) ∈ nonZeroDivisors R ∧ ∀ X : Gamma1Datum R N, IsUnit (p : X.A) → X.IsEllipticTest →
    ∀ (J : Type) [Fintype J] (C' : J → GeneralizedEllipticCurve (.of X.A))
      (φ : ∀ j, X.C.smoothLocus ⟶ (C' j).smoothLocus),
      (∀ j, IsIso (C' j).incl.left ∧ GeneralizedEllipticCurve.IsIsogenyOfDegree p (φ j)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of X.A))
        (H : Subgroup (Over.mk s ⟶ X.C.smoothLocus)), Nat.card H = p →
          ∃! j, ∀ x, x ∈ H ↔ x ≫ φ j = 1) →
      (p : X.A) * G X = ∑ j, F (mk X.A (C' j) (X.α ≫ φ j) (X.v ≫ φ j))

end Gamma1Datum

/-- The Tate curve `y² + xy = x³ + a₄ x + a₆`, `a₄ = -5 s₃`, `a₆ = -(5 s₃ + 7 s₅)/12` (exact),
`s_k = Σ σ_k(n) qⁿ`, over `ℤ[[q]]`; elliptic over `ℤ((q))`, the algebraic model of `G_m/q^ℤ`.
See more: deligne-serre-poids-1, §2.5, unnumbered.
Catalogue: nt-con-tate-curve. -/
def _root_.WeierstrassCurve.tateCurve : WeierstrassCurve (PowerSeries ℤ) :=
  ⟨1, 0, 0, PowerSeries.mk fun n => -5 * (ArithmeticFunction.sigma 3 n : ℤ), PowerSeries.mk fun n =>
    -(((5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n) / 12 : ℕ) : ℤ)⟩

end AlgebraicGeometry
