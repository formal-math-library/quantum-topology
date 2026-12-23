import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Nullstellensatz

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

/-- A complex structure on a real vector space `V`: an `ℝ`-linear `J : V → V` with `J² = −1`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5; Jones, Von Neumann Algebras (2009
notes), Definition 18.4.1.
See more: clay-harmonic-analysis-trace-formula, §1, unnumbered
Catalogue: nt-def-complex-structure-on-a-real-vector-space. -/
abbrev LinearComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  {J : Module.End ℝ V // J * J = -1}

namespace LinearComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : LinearComplexStructure V)

/-- The complex vector space structure on `V` defined by `J`: `(a + bi) v = a v + b J v`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5; Jones, Von Neumann Algebras (2009
notes), Definition 18.4.1.
See more: clay-harmonic-analysis-trace-formula, §1, unnumbered
Catalogue: nt-def-complex-structure-on-a-real-vector-space. -/
abbrev toModule : Module ℂ V := Module.compHom V (Complex.lift J).toRingHom

/-- `V⁺ ⊆ ℂ ⊗_ℝ V`, the `+i`-eigenspace of `1 ⊗ J`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5; Jones, Von Neumann Algebras (2009
notes), Definition 18.4.1.
See more: clay-harmonic-analysis-trace-formula, §1, unnumbered
Catalogue: nt-def-complex-structure-on-a-real-vector-space. -/
def eigenspacePlus : Submodule ℂ (TensorProduct ℝ ℂ V) :=
  Module.End.eigenspace ((J : Module.End ℝ V).baseChange ℂ) Complex.I

/-- `V⁻ ⊆ ℂ ⊗_ℝ V`, the `−i`-eigenspace of `1 ⊗ J`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §11.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5; Jones, Von Neumann Algebras (2009
notes), Definition 18.4.1.
See more: clay-harmonic-analysis-trace-formula, §1, unnumbered
Catalogue: nt-def-complex-structure-on-a-real-vector-space. -/
def eigenspaceMinus : Submodule ℂ (TensorProduct ℝ ℂ V) :=
  Module.End.eigenspace ((J : Module.End ℝ V).baseChange ℂ) (-Complex.I)

end LinearComplexStructure

/-- The tangent space at `a` of the hypersurface `F = 0` over a ring `R` (a plane curve for
`σ = Fin 2`): the `R`-module of `v` with `Σ_i (∂F/∂X_i)(a) v_i = 0`, the tangent line translated to
the origin.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 127.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 17 (2013), §17.1, Definition
17.1; Ranganathan, Eight Weeks of Algebraic Geometry.
Catalogue: nt-def-zariski-tangent-space-2. -/
def MvPolynomial.zariskiTangentSpace {R σ : Type*} [CommRing R] [Fintype σ]
    (F : MvPolynomial σ R) (a : σ → R) : Submodule R (σ → R) :=
  LinearMap.ker (∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i F) •
    (LinearMap.proj i : (σ → R) →ₗ[R] R))

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

variable (k) in
/-- `Spec k[ε]` over `k` (`k[ε] = k[X]/(X²)`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28, Definitions 33.16.1, 33.16.3, Lemma 33.16.2.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
abbrev dualNumberPoint : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))

variable (k) in
/-- The closed point `Spec k → Spec k[ε]` (`ε ↦ 0`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28, Definitions 33.16.1, 33.16.3, Lemma 33.16.2.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
def dualNumberPoint.closed : 𝟙_ (Over (Spec (.of k))) ⟶ dualNumberPoint k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
    change _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)

variable (k) in
/-- The scaling `[c] : Spec k[ε] → Spec k[ε]` over `k`, induced by `ε ↦ c ε`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
def dualNumberPoint.scale (c : k) : dualNumberPoint k ⟶ dualNumberPoint k :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (c • LinearMap.id : k →ₗ[k] k)).toRingHom)) (by
    change _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x =>
      TrivSqZeroExt.map_inl (c • LinearMap.id : k →ₗ[k] k) x))

/-- The tangent space `Tgt_0(A)` of a group scheme `A` over `k` at `0`: the `k[ε]`-points of `A`
reducing to the identity at `ε = 0`, a group under the group law of `A`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
def tangentSpace (A : Over (Spec (.of k))) [GrpObj A] : Subgroup (dualNumberPoint k ⟶ A) where
  carrier := {t | dualNumberPoint.closed k ≫ t = 1}
  mul_mem' {s t} (hs : _ = 1) (ht : _ = 1) := by
    change _ ≫ (s * t) = 1; rw [MonObj.comp_mul, hs, ht, _root_.mul_one]
  one_mem' := MonObj.comp_one _
  inv_mem' {t} (ht : _ = 1) := by change _ ≫ t⁻¹ = 1; rw [GrpObj.comp_inv, ht, inv_one]

/-- The `k`-scalar action on `Tgt_0(A)`: `c • t = t ∘ [c]`, `[c]` induced by `ε ↦ c ε`. The
vector-space axioms (in particular `(c + d) • t = c • t + d • t`) are not recorded here.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
instance tangentSpace.instSMul (A : Over (Spec (.of k))) [GrpObj A] : SMul k (tangentSpace A) where
  smul c t := ⟨dualNumberPoint.scale k c ≫ t.1, by
    have h : dualNumberPoint.closed k ≫ dualNumberPoint.scale k c = dualNumberPoint.closed k := by
      ext1
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x =>
        congrArg (fun g : DualNumber k →ₐ[k] k => g x) (TrivSqZeroExt.fstHom_comp_map _))
    change dualNumberPoint.closed k ≫ dualNumberPoint.scale k c ≫ t.1 = 1
    rw [← Category.assoc, h]
    exact t.2⟩

/-- `ρ_W(α) = dα : Tgt_0(A) → Tgt_0(A)`, `t ↦ α ∘ t`, for an endomorphism `α` of `A`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28, Definitions 33.16.1, 33.16.3, Lemma 33.16.2.
Catalogue: nt-con-tangent-space-representation-of-end-e. -/
def tangentRep {A : Over (Spec (.of k))} [GrpObj A] (α : A ⟶ A) [IsMonHom α] :
    tangentSpace A →* tangentSpace A where
  toFun t := ⟨t.1 ≫ α, by
    change dualNumberPoint.closed k ≫ t.1 ≫ α = 1
    rw [← Category.assoc, show dualNumberPoint.closed k ≫ t.1 = 1 from t.2, MonObj.one_comp]⟩
  map_one' := Subtype.ext (MonObj.one_comp α)
  map_mul' s t := Subtype.ext (MonObj.mul_comp _ _ α)

variable (k) in
/-- `Spec k̄ → Spec k` over `k`; morphisms from it to `A` are the points `A(k̄)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tate-module-of-an-elliptic-curve-2. -/
abbrev geometricPoint : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- The Tate module `T_ℓ A = lim_n A[ℓⁿ](k̄)`: sequences `(x_n)` in `A(k̄)` with `x_0 = 0` and
`ℓ x_{n+1} = x_n` (so `x_n ∈ A[ℓⁿ]`), written multiplicatively.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tate-module-of-an-elliptic-curve-2. -/
def tateModule (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] (ℓ : ℕ) :
    Subgroup (ℕ → (geometricPoint k ⟶ A)) where
  carrier := {x | x 0 = 1 ∧ ∀ n, x (n + 1) ^ ℓ = x n}
  mul_mem' {x y} hx hy := ⟨by simp only [Pi.mul_apply, hx.1, hy.1, _root_.mul_one],
    fun n => by simp only [Pi.mul_apply, mul_pow, hx.2, hy.2]⟩
  one_mem' := ⟨rfl, fun n => one_pow ℓ⟩
  inv_mem' {x} hx := ⟨by simp only [Pi.inv_apply, hx.1, inv_one],
    fun n => by simp only [Pi.inv_apply, inv_pow, hx.2]⟩

/-- The `ℤ_ℓ`-module structure on `T_ℓ A` (`ℓ` prime), written additively:
`(a • x)_n = a x_n = x_n^{a mod ℓⁿ}`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tate-module-of-an-elliptic-curve-2. -/
instance tateModule.instModule (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] (ℓ : ℕ)
    [Fact ℓ.Prime] : Module ℤ_[ℓ] (Additive (tateModule A ℓ)) :=
  have hne (n : ℕ) : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have key (x : tateModule A ℓ) (n m m' : ℕ) (h : (m : ZMod (ℓ ^ n)) = m') :
      x.1 n ^ m = x.1 n ^ m' := by
    have hx : x.1 n ^ ℓ ^ n = 1 := by
      clear h
      induction n with
      | zero => rw [pow_zero, pow_one]; exact x.2.1
      | succ n ih => rw [pow_succ', pow_mul, x.2.2 n, ih]
    rw [pow_eq_pow_mod m hx, pow_eq_pow_mod m' hx, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]
  { smul a x := Additive.ofMul ⟨fun n => (Additive.toMul x).1 n ^ (PadicInt.toZModPow n a).val,
      by change (Additive.toMul x).1 0 ^ _ = 1; rw [(Additive.toMul x).2.1, one_pow], fun n => by
        rw [← pow_mul, mul_comm, pow_mul, (Additive.toMul x).2.2 n]
        refine key _ n _ _ ?_
        rw [ZMod.natCast_val, ZMod.natCast_zmod_val,
          PadicInt.cast_toZModPow n (n + 1) n.le_succ]⟩
    one_smul x := Subtype.ext <| funext fun n => by
      refine (key (Additive.toMul x) n _ 1 ?_).trans (pow_one _)
      rw [ZMod.natCast_zmod_val, map_one, Nat.cast_one]
    mul_smul a b x := Subtype.ext <| funext fun n => by
      refine (key (Additive.toMul x) n _ _ ?_).trans (pow_mul _ _ _)
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        map_mul, mul_comm]
    smul_zero a := Subtype.ext <| funext fun _ => one_pow _
    smul_add a x y := Subtype.ext <| funext fun _ => mul_pow _ _ _
    add_smul a b x := Subtype.ext <| funext fun n => by
      refine (key (Additive.toMul x) n _ _ ?_).trans (pow_add _ _ _)
      rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        map_add]
    zero_smul x := Subtype.ext <| funext fun n => by
      change _ ^ (PadicInt.toZModPow n 0).val = 1
      rw [map_zero, ZMod.val_zero, pow_zero] }

/-- `ρ_ℓ(α) : T_ℓ A → T_ℓ A`, `(x_n) ↦ (α ∘ x_n)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-tate-module-of-an-elliptic-curve-2. -/
def tateRep {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A] (ℓ : ℕ) (α : A ⟶ A)
    [IsMonHom α] : tateModule A ℓ →* tateModule A ℓ where
  toFun x := ⟨fun n => x.1 n ≫ α, by change x.1 0 ≫ α = 1; rw [x.2.1, MonObj.one_comp], fun n => by
    change (x.1 (n + 1) ≫ α) ^ ℓ = x.1 n ≫ α; rw [← MonObj.pow_comp, x.2.2]⟩
  map_one' := Subtype.ext (funext fun _ => MonObj.one_comp α)
  map_mul' x y := Subtype.ext (funext fun n => MonObj.mul_comp _ _ α)

/-- The complex points `X(ℂ)` of a `ℂ`-scheme `X`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-betti-singular-homology-representation-of-end-e. -/
def AnalyticPoints (X : Over (Spec (.of ℂ))) : Type := 𝟙_ (Over (Spec (.of ℂ))) ⟶ X

/-- The analytic topology on `X(ℂ)`: generated by `{P ∈ U(ℂ) | f(P) ∈ W}`, `U ⊆ X` open,
`f ∈ Γ(U, O_X)`, `W ⊆ ℂ` open.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-betti-singular-homology-representation-of-end-e. -/
instance (X : Over (Spec (.of ℂ))) : TopologicalSpace (AnalyticPoints X) :=
  .generateFrom {S | ∃ (U : X.left.Opens) (f : Γ(X.left, U)) (W : Set ℂ), IsOpen W ∧
    S = {P | ∃ h : ⊤ ≤ (P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X).left ⁻¹ᵁ U,
      (Scheme.ΓSpecIso (.of ℂ)).hom
        ((P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X).left.appLE U ⊤ h f) ∈ W}}

/-- The continuous map `X(ℂ) → Y(ℂ)`, `P ↦ α ∘ P`, of a `ℂ`-morphism `α : X → Y`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-betti-singular-homology-representation-of-end-e. -/
def AnalyticPoints.map {X Y : Over (Spec (.of ℂ))} (α : X ⟶ Y) :
    C(AnalyticPoints X, AnalyticPoints Y) where
  toFun P := (P ≫ α : 𝟙_ _ ⟶ Y)
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, f, W, hW, rfl⟩
    refine TopologicalSpace.GenerateOpen.basic _ ⟨α.left ⁻¹ᵁ U, α.left.app U f, W, hW, ?_⟩
    ext P
    rfl

/-- `H_1(X(ℂ), ℤ)`, the first singular homology of `X(ℂ)` with the analytic topology.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-betti-singular-homology-representation-of-end-e. -/
def bettiHomology (X : Over (Spec (.of ℂ))) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (AnalyticPoints X))

/-- `ρ_B(α) = α_* : H_1(X(ℂ), ℤ) → H_1(X(ℂ), ℤ)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 112.
See more: Stacks Project, Tag 0B28; Gille, Introduction to reductive group schemes over rings, 8.1.
Catalogue: nt-con-betti-singular-homology-representation-of-end-e. -/
def bettiRep {X : Over (Spec (.of ℂ))} (α : X ⟶ X) : bettiHomology X ⟶ bettiHomology X :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom (AnalyticPoints.map α))

/-- `φ ∈ End(J(X))` is the transpose `α′` of `α : X → X`: the endomorphism induced by the transposed
graph `X ← X → X` (`α`, `𝟙`), i.e. `[D] ↦ [α^* D]`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 113.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 8.1.1 (dual correspondence); §8.3; Darmon, Diamond and Taylor, Fermat's Last Theorem.
Catalogue: nt-def-dual-isogeny. -/
def Scheme.Hom.IsDualIsogeny {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X]
    [IsIntegral X] [IsLocallyNoetherian X] (α : X ⟶ X) [α.IsOver (Spec (.of k))] [IsFinite α]
    [Surjective α] (φ : AddMonoid.End (Scheme.PicZero k X)) : Prop :=
  (Correspondence.ofHom (k := k) α).transpose.IsInducedEndo φ

open Classical in
/-- `deg α = deg α^*[0]` (`0` the identity point); `0` if `α` is not finite (e.g. `α = 0`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 124.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 6 (2025), Lemma 6.16, Definition 6.17, Theorem
6.18.
Catalogue: nt-def-trace-and-characteristic-polynomial-of-an-isogeny. -/
def isogenyDegree {A : Over (Spec (.of k))} [GrpObj A] [CompactSpace A.left] (α : A ⟶ A) : ℤ :=
  if _ : IsFinite α.left then Scheme.degree k A.left (α.left.pullbackCycle
    (Function.locallyFinsuppWithin.single (η[A].left (IsLocalRing.closedPoint k)) 1)) else 0

/-- `Tr(α) = 1 + deg(α) − deg(1 − α)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 124.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 6 (2025), Lemma 6.16, Definition 6.17, Theorem
6.18.
Catalogue: nt-def-trace-and-characteristic-polynomial-of-an-isogeny. -/
def isogenyTrace {A : Over (Spec (.of k))} [GrpObj A] [CompactSpace A.left] (α : A ⟶ A) : ℤ :=
  1 + isogenyDegree α - isogenyDegree (𝟙 A / α)

/-- `f_α(X) = X² − Tr(α) X + deg(α) ∈ ℤ[X]`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 124.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 6 (2025), Lemma 6.16, Definition 6.17, Theorem
6.18.
Catalogue: nt-def-trace-and-characteristic-polynomial-of-an-isogeny. -/
def isogenyCharpoly {A : Over (Spec (.of k))} [GrpObj A] [CompactSpace A.left] (α : A ⟶ A) :
    Polynomial ℤ :=
  .X ^ 2 - .C (isogenyTrace α) * .X + .C (isogenyDegree α)

/-- The twist `F^(q)`, `q = pⁿ`: the coefficients of `F` raised to the `q`-th power; `C^(q)` is cut
out by the twists of the equations of `C`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Stacks Project, Tag 0CC6, Definition 33.36.4; Ciappara and Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791.
Catalogue: nt-def-frobenius-morphism. -/
def frobeniusTwist {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ) (F : MvPolynomial σ k) :
    MvPolynomial σ k :=
  MvPolynomial.map (iterateFrobenius k p n) F

/-- `Π_q : C → C^(q)`, `(a_0 : a_1 : ⋯) ↦ (a_0^q : a_1^q : ⋯)`, `q = pⁿ`, on coordinate vectors.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Stacks Project, Tag 0CC6, Definition 33.36.4; Ciappara and Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791.
Catalogue: nt-def-frobenius-morphism. -/
def frobeniusMap {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ) (a : σ → k) : σ → k :=
  fun i => iterateFrobenius k p n (a i)

/-- The twisted curve `C^(q)`, `q = pⁿ`, for `C` cut out by the equations `S`: the zero locus of the
twists `F^(q)`, `F ∈ S` (on coordinate vectors, i.e. the affine cone when `S` is homogeneous).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Stacks Project, Tag 0CC6, Definition 33.36.4; Ciappara and Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791.
Catalogue: nt-def-frobenius-morphism. -/
def frobeniusTwistLocus {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ) (S : Set (MvPolynomial σ k)) :
    Set (σ → k) :=
  MvPolynomial.zeroLocus k (Ideal.span (frobeniusTwist p n '' S))

/-- `Π_q : C → C^(q)`, `a ↦ a^q`, from the zero locus of the equations `S` of `C` to the zero locus
of their twists (on coordinate vectors).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Stacks Project, Tag 0CC6, Definition 33.36.4; Ciappara and Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791.
Catalogue: nt-def-frobenius-morphism. -/
def frobeniusLocusMap {σ : Type*} (p : ℕ) [ExpChar k p] (n : ℕ) (S : Set (MvPolynomial σ k)) :
    MvPolynomial.zeroLocus k (Ideal.span S) → frobeniusTwistLocus p n S :=
  fun a => ⟨frobeniusMap p n a.1, fun F hF => by
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (frobeniusMap p n a.1)).toRingHom)
      |>.2 ?_ hF)
    rintro _ ⟨G, hG, rfl⟩
    change MvPolynomial.eval _ (MvPolynomial.map _ G) = 0
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ ((iterateFrobenius k p n).comp (RingHom.id k))
      (iterateFrobenius k p n ∘ a.1) G = 0
    rw [← MvPolynomial.eval₂_comp_left]
    change iterateFrobenius k p n (MvPolynomial.eval a.1 G) = 0
    rw [show MvPolynomial.eval a.1 G = 0 from a.2 G (Ideal.subset_span hG), map_zero]⟩

end AlgebraicGeometry
