import Canon.Topology.FiberBundle.Principal
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.Manifold.IntersectionForm
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

open CategoryTheory MulOpposite groupCohomology Simplicial

universe u

noncomputable section

namespace DijkgraafWitten.Tau

variable (F : Type) [Group F]

/-- The coefficients `ℂˣ`, written additively, with trivial `F`-action: Mathlib's `Hⁿ(F; ℂˣ)`
stands for `H^D(BF; ℂ×)` in Teleman, Remark 1.5. -/
abbrev coeff : Rep ℤ F := Rep.trivial ℤ F (Additive ℂˣ)

variable {F} [TopologicalSpace F] {M : Type u} [TopologicalSpace M]

/-- `M` is a closed `n`-manifold: compact, Hausdorff, locally `ℝⁿ` (a `Prop`: no atlas is data).
Moved here from the target file (it is needed without the module). -/
def IsClosedManifold (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  CompactSpace M ∧ T2Space M ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)

/-- A point in every fibre of `P` (a set-theoretic section). -/
def Sect (P : PrincipalBundle.{u} F M) : Type u := {s : M → P.E // ∀ m, P.proj (s m) = m}

/-- A singular `n`-simplex of `M` as a continuous map `Δⁿ → M`. -/
def simplexMap {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), M) :=
  TopCat.toSSetObjEquiv (TopCat.of M) _ σ

/-- `x ⬝ g = y` in the fibre: `g ∈ F` carries `x` to `y` (right action, `op g • x`). -/
def Carries (P : PrincipalBundle.{u} F M) (x y : P.E) (g : F) : Prop := op g • x = y

/-- `g` is the holonomy of `(P, s)` along the edges `vⱼ → vⱼ₊₁` of `σ`: the lift `Λ` of `σ`
through `s(σ vⱼ)` reaches, at `vⱼ₊₁`, the point that `gⱼ` carries to `s(σ vⱼ₊₁)`.
CONVENTION (reader §2): `Λ(vⱼ₊₁) ⬝ gⱼ = s(σ vⱼ₊₁)`, so `g` is the INVERSE of the usual
monodromy (`Λ(1) = s ⬝ g⁻¹`); with it, `γ ↦ g` is a homomorphism for concatenation of paths
(`g₀₂ = g₀₁ g₁₂`, `HolonomyFace`). -/
def HolonomyIs (P : PrincipalBundle.{u} F M) (s : Sect P) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) (g : Fin n → F) : Prop :=
  ∀ j : Fin n, ∃ Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E),
    (∀ t, P.proj (Λ t) = simplexMap σ t) ∧
    Λ (stdSimplex.vertex j.castSucc) = s.1 (simplexMap σ (stdSimplex.vertex j.castSucc)) ∧
    Carries P (Λ (stdSimplex.vertex j.succ)) (s.1 (simplexMap σ (stdSimplex.vertex j.succ))) (g j)

/-- The function of a group cocycle `z ∈ Zⁿ(F; ℂˣ)`. -/
def cochainOf {n : ℕ} (z : cocycles (coeff F) n) : (Fin n → F) → Additive ℂˣ :=
  (iCocycles (coeff F) n).hom z

omit [TopologicalSpace F] in
/-- B0 at degree 1 (PROVED): a 1-cocycle with trivial coefficients has `z(a⁻¹) = −z(a)`. -/
theorem cochainOf_one_inv (z : cocycles (coeff F) 1) (a : F) :
    cochainOf z (fun _ => a⁻¹) = -cochainOf z (fun _ => a) := by
  have hi : ∀ g : F, ((isoCocycles₁ (coeff F)).hom z : F → Additive ℂˣ) g =
      cochainOf z (fun _ => g) := fun g =>
    congrFun (isoCocycles₁_hom_comp_i_apply (coeff F) z) g
  have h := cocycles₁_map_inv ((isoCocycles₁ (coeff F)).hom z) a
  rw [hi, hi] at h
  exact h

/-- The cochain `τ_{P,s}`: `σ ↦ z(holonomy of σ)`, a sum over the (one) holonomy. -/
def holonomyCochain {n : ℕ} (z : (Fin n → F) → Additive ℂˣ) (P : PrincipalBundle.{u} F M)
    (s : Sect P) : (TopCat.of M).SimplexCochain (Additive ℂˣ) n :=
  fun σ => ∑ᶠ (g : Fin n → F) (_ : HolonomyIs P s σ g), z g

/-- `exp ⟨f, c⟩ ∈ ℂˣ`: the library's Kronecker pairing, read multiplicatively. -/
def integral {n : ℕ} (f : (TopCat.of M).SimplexCochain (Additive ℂˣ) n)
    (c : (TopCat.of M).SingularChain n) : ℂˣ :=
  Additive.toMul (AlgebraicTopology.kroneckerPairing (TopCat.of M) (Additive ℂˣ) n c f)

/-- The values `∫_c τ_{P,s}` over every cocycle `z` of the class `τ` and every `s`. -/
def weightValues {n : ℕ} (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n) : Set ℂˣ :=
  {a | ∃ (z : cocycles (coeff F) n) (s : Sect P), (π (coeff F) n).hom z = τ ∧
    a = integral (holonomyCochain (cochainOf z) P s) c}

/-- `w_τ[P] = ∫_c τ_P ∈ ℂˣ`, the one value of `weightValues` (by `WeightSingleton`). -/
def weight {n : ℕ} (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n) : ℂˣ :=
  ∏ᶠ (a : ℂˣ) (_ : a ∈ weightValues τ P c), a

/-- The classes `[τ_{P,s}] ∈ Hⁿ(M; ℂˣ)` over every cocycle `z` of `τ` and every `s`. -/
def bundleClassValues {n : ℕ} (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M) :
    Set ((TopCat.of M).singularCohomology (Additive ℂˣ) n) :=
  {x | ∃ (z : cocycles (coeff F) n) (s : Sect P)
    (h : holonomyCochain (cochainOf z) P s ∈ (TopCat.of M).singularCocycles (Additive ℂˣ) n),
    (π (coeff F) n).hom z = τ ∧ x = QuotientAddGroup.mk ⟨_, h⟩}

/-- The page's `τ_P ∈ Hⁿ(M; ℂ×)`: the one value of `bundleClassValues`. -/
def bundleClass {n : ℕ} (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M) :
    (TopCat.of M).singularCohomology (Additive ℂˣ) n :=
  ∑ᶠ (x) (_ : x ∈ bundleClassValues τ P), x

/-- A sum over the one point of a predicate is the value there. -/
theorem finsum_cond_eq_of_iff {α β : Type*} [AddCommMonoid β] (p : α → Prop) (f : α → β)
    (a : α) (h : ∀ x, p x ↔ x = a) : ∑ᶠ (x : α) (_ : p x), f x = f a := by
  have hs : {x | p x} = {a} := Set.ext h
  change ∑ᶠ (x : α) (_ : x ∈ {x | p x}), f x = f a
  rw [hs, finsum_mem_singleton]

/-- `τ_{P,s}(σ) = z(g)` for the holonomy `g` of `σ`. -/
theorem holonomyCochain_apply {n : ℕ} (z : (Fin n → F) → Additive ℂˣ)
    (P : PrincipalBundle.{u} F M) (s : Sect P) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
    (g : Fin n → F) (h : ∀ g', HolonomyIs P s σ g' ↔ g' = g) :
    holonomyCochain z P s σ = z g :=
  finsum_cond_eq_of_iff _ z g h

/-- `w_τ[P] = a` once `a` is the one value. -/
theorem weight_eq_of {n : ℕ} (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n) (a : ℂˣ) (h : weightValues τ P c = {a}) :
    weight τ P c = a := by
  rw [weight, h, finprod_mem_singleton]

/-- `τ_P = x` once `x` is the one class. -/
theorem bundleClass_eq_of {n : ℕ} (τ : groupCohomology (coeff F) n)
    (P : PrincipalBundle.{u} F M) (x : (TopCat.of M).singularCohomology (Additive ℂˣ) n)
    (h : bundleClassValues τ P = {x}) : bundleClass τ P = x := by
  rw [bundleClass, h, finsum_mem_singleton]

/-- The holonomy of the face `δᵢσ` of an `(n+1)`-simplex with holonomy `g`: `i = 0` drops
`g₀`, `i = n + 1` drops `gₙ`, and `0 < i < n + 1` merges `gᵢ₋₁ gᵢ` (Mathlib's `contractNth`
order, matched to Canon's `singularCoboundary` by F3). -/
def faceTuple {n : ℕ} (i : Fin (n + 2)) (g : Fin (n + 1) → F) (j : Fin n) : F :=
  if (j : ℕ) + 1 < i then g j.castSucc
  else if (j : ℕ) + 1 = i then g j.castSucc * g j.succ
  else g j.succ

omit [TopologicalSpace F] in
/-- `faceTuple 1` on a 2-simplex is the product `g₀ g₁` (the test (f) order). -/
theorem faceTuple_one (g : Fin 2 → F) : faceTuple (1 : Fin 3) g 0 = g 0 * g 1 := by
  rw [faceTuple, if_neg (by decide), if_pos (by decide)]
  rfl

/-- The ladder `(g, g', k)`: horizontal holonomies `g` (bottom), `g'` (top) and vertical steps
`k`, flat on every square: `gⱼ kⱼ₊₁ = kⱼ g'ⱼ`. -/
def Ladder {n : ℕ} (g g' : Fin n → F) (k : Fin (n + 1) → F) : Prop :=
  ∀ j : Fin n, g j * k j.succ = k j.castSucc * g' j

/-- The argument `(g₁…gᵢ, k, g'ᵢ₊₁…g'ₙ)` of `z` on the `i`-th prism simplex. -/
def prismArg {n : ℕ} (i : Fin (n + 1)) (t : (Fin n → F) × (Fin n → F) × F) : Fin (n + 1) → F :=
  Fin.insertNth i t.2.2 fun j => if j.castSucc < i then t.1 j else t.2.1 j

/-- The prism `Δ¹ × σ` on tuples: `Σᵢ (-1)ⁱ y(g₁…gᵢ, kᵢ, g'ᵢ₊₁…g'ₙ)` (Hatcher's
`[v₀…vᵢ, wᵢ…wₙ]`, bottom `g`, top `g'`). -/
def prismSum {A : Type*} [AddCommGroup A] {n : ℕ} (y : (Fin (n + 1) → F) → A)
    (g g' : Fin n → F) (k : Fin (n + 1) → F) : A :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • y (prismArg i (g, g', k i))

/-- The staircase argument `(g₀…gᵢ₋₁, kᵢ, g'ᵢ…g'ⱼ₋₁, lⱼ, g''ⱼ…g''ₙ₋₁)` of the simplex
`[v₀…vᵢ, wᵢ…wⱼ, uⱼ…uₙ]` of `Δ² × σ` (`i ≤ j`). -/
def stairArg {n : ℕ} (i j : Fin (n + 1)) (g g' g'' : Fin n → F) (k l : Fin (n + 1) → F) :
    Fin (n + 2) → F := fun m =>
  if h₁ : (m : ℕ) < i then g ⟨m, by omega⟩
  else if h₂ : (m : ℕ) = i then k i
  else if h₃ : (m : ℕ) ≤ j then g' ⟨m - 1, by omega⟩
  else if h₄ : (m : ℕ) = j + 1 then l j
  else g'' ⟨m - 2, by omega⟩

/-- The prism `Δ² × σ` on tuples: `Σ_{i ≤ j} (-1)^{i+j} y(stairArg i j …)`. -/
def stairSum {A : Type*} [AddCommGroup A] {n : ℕ} (y : (Fin (n + 2) → F) → A)
    (g g' g'' : Fin n → F) (k l : Fin (n + 1) → F) : A :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i ≤ j then ((-1 : ℤ) ^ ((i : ℕ) + j)) • y (stairArg i j g g' g'' k l) else 0

variable (F) in
def PrismTwo : Prop :=
  ∀ (n : ℕ) (y : (Fin (n + 1) → F) → Additive ℂˣ) (g g' : Fin (n + 1) → F)
    (k : Fin (n + 2) → F), Ladder g g' k →
    prismSum ((inhomogeneousCochains.d (coeff F) (n + 1)).hom y) g g' k +
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          prismSum y (faceTuple i g) (faceTuple i g') (k ∘ i.succAbove) =
      y g' - y g

variable (F) in
def PrismThree : Prop :=
  ∀ (n : ℕ) (y : (Fin (n + 1) → F) → Additive ℂˣ) (g g' g'' : Fin n → F)
    (k l : Fin (n + 1) → F), Ladder g g' k → Ladder g' g'' l →
    prismSum y g' g'' l - prismSum y g g'' (k * l) + prismSum y g g' k =
      stairSum ((inhomogeneousCochains.d (coeff F) (n + 1)).hom y) g g' g'' k l -
        ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • (match n, i with
          | 0, _ => 0
          | _ + 1, i => stairSum y (faceTuple i g) (faceTuple i g') (faceTuple i g'')
              (k ∘ i.succAbove) (l ∘ i.succAbove))

variable (F) in
/-- Mathlib has only `H1π_eq_zero_iff`, `H2π_eq_zero_iff`): cocycles have one class
iff they differ by a coboundary, and `π` is injective in degree `0`. -/
def ClassEqIff : Prop :=
  (∀ z z' : cocycles (coeff F) 0, (π (coeff F) 0).hom z = (π (coeff F) 0).hom z' → z = z') ∧
  ∀ (n : ℕ) (z z' : cocycles (coeff F) (n + 1)),
    (π (coeff F) (n + 1)).hom z = (π (coeff F) (n + 1)).hom z' ↔
      ∃ b : (Fin n → F) → Additive ℂˣ,
        cochainOf z' = cochainOf z + (inhomogeneousCochains.d (coeff F) n).hom b

variable (F M) in
/-- H1 (PROVED in `Holonomy.lean`): for DISCRETE `F` (for `F = Circle`,
`M = pt`, `n = 1` every `g` is a holonomy), each simplex has exactly one holonomy. -/
def HolonomyUnique [DiscreteTopology F] : Prop :=
  ∀ (P : PrincipalBundle.{u} F M) (s : Sect P) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌), ∃! g : Fin n → F, HolonomyIs P s σ g

variable (F M) in
def HolonomyFace [DiscreteTopology F] : Prop :=
  ∀ (P : PrincipalBundle.{u} F M) (s : Sect P) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌) (i : Fin (n + 2)) (g : Fin (n + 1) → F),
    HolonomyIs P s σ g → HolonomyIs P s ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) (faceTuple i g)

variable (F M) in
/-- Test (f): the holonomy of the face `δ₁σ` (edge `v₀ → v₂`) of a 2-simplex is
`g₀₁ g₁₂` (right action). A left-action convention fails this for `F = S₃`. -/
def HolonomyFaceOne [DiscreteTopology F] : Prop :=
  ∀ (P : PrincipalBundle.{u} F M) (s : Sect P) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌)
    (g : Fin 2 → F) (g' : Fin 1 → F), HolonomyIs P s σ g →
    HolonomyIs P s ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) g' → g' 0 = g 0 * g 1

variable (F M) in
/-- B2: a group cocycle gives a singular cocycle `τ_{P,s}`. -/
def HolonomyCocycle [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (z : cocycles (coeff F) n) (P : PrincipalBundle.{u} F M) (s : Sect P),
    holonomyCochain (cochainOf z) P s ∈ (TopCat.of M).singularCocycles (Additive ℂˣ) n

variable (F M) in
/-- H2 (B3b): on a cycle `c`, `weightValues` is one point. -/
def WeightSingleton [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n), AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c →
    ∃ a, weightValues τ P c = {a}

variable (F M) in
/-- The weight depends on the cycle only through its homology class. -/
def WeightBoundary [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n) (b : (TopCat.of M).SingularChain (n + 1)),
    AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c →
    weight τ P (c + (TopCat.of M).singularBoundary n b) = weight τ P c

variable (F M) in
/-- H3 (B3b): bundles isomorphic over `M` (an equivariant homeomorphism of total spaces over `M`)
have the same weight (true with no cycle hypothesis: the value SETS agree). -/
def WeightIsoInvariant [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ : groupCohomology (coeff F) n) (P Q : PrincipalBundle.{u} F M) (e : P.E ≃ₜ Q.E),
    (∀ p, Q.proj (e p) = P.proj p) → (∀ (g : Fᵐᵒᵖ) p, e (g • p) = g • e p) →
    ∀ c : (TopCat.of M).SingularChain n, weight τ P c = weight τ Q c

variable (F M) in
/-- `bundleClassValues` is one class. -/
def BundleClassSingleton [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M),
    ∃ x, bundleClassValues τ P = {x}

variable (F M) in
/-- `w_τ[P] = ⟨τ_P, c⟩` for any cocycle representing `τ_P`. -/
def WeightEqPairing [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n), AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c →
    ∀ (f : (TopCat.of M).SimplexCochain (Additive ℂˣ) n)
      (hf : f ∈ (TopCat.of M).singularCocycles (Additive ℂˣ) n),
      (QuotientAddGroup.mk ⟨f, hf⟩ : (TopCat.of M).singularCohomology (Additive ℂˣ) n) =
        bundleClass τ P → weight τ P c = integral f c

variable (F M) in
/-- Tests (c), (d), (e) (B3b): `w(−c) = w(c)⁻¹`, `w_0 = 1`, `w_{τ+τ'} = w_τ w_{τ'}` on cycles. -/
def WeightAlgebra [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (τ τ' : groupCohomology (coeff F) n) (P : PrincipalBundle.{u} F M)
    (c : (TopCat.of M).SingularChain n), AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c →
    weight τ P (-c) = (weight τ P c)⁻¹ ∧ weight 0 P c = 1 ∧
      weight (τ + τ') P c = weight τ P c * weight τ' P c

/-- `φ : P.E → Q.E` is a map of principal bundles over `M` (continuous, over `M`, equivariant).
Stated on bare maps so that this file need not import the module's `PrincipalBundle.Hom`. -/
def IsBundleMap (P Q : PrincipalBundle.{u} F M) (φ : P.E → Q.E) : Prop :=
  Continuous φ ∧ (∀ p, Q.proj (φ p) = P.proj p) ∧ ∀ (g : Fᵐᵒᵖ) (p : P.E), φ (g • p) = g • φ p

/-- The identity is a bundle map. -/
theorem isBundleMap_id (P : PrincipalBundle.{u} F M) : IsBundleMap P P id :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl⟩

/-- Bundle maps compose. -/
theorem IsBundleMap.comp {P Q R : PrincipalBundle.{u} F M} {φ : P.E → Q.E} {ψ : Q.E → R.E}
    (hψ : IsBundleMap Q R ψ) (hφ : IsBundleMap P Q φ) : IsBundleMap P R (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun p => (hψ.2.1 _).trans (hφ.2.1 p),
    fun g p => (congrArg ψ (hφ.2.2 g p)).trans (hψ.2.2 g _)⟩

/-- `φ ∘ s_P` as a point in every fibre of `Q`. -/
def pushSect {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ)
    (sP : Sect P) : Sect Q :=
  ⟨fun m => φ (sP.1 m), fun m => (hφ.2.1 _).trans (sP.2 m)⟩

/-- `k` carries `φ(s_P(σ vᵢ))` to `s_Q(σ vᵢ)`: the vertical step of the prism `Δ¹ × σ`. -/
def VerticalIs {P Q : PrincipalBundle.{u} F M} (φ : P.E → Q.E) (sP : Sect P) (sQ : Sect Q)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) (i : Fin (n + 1)) (k : F) : Prop :=
  Carries Q (φ (sP.1 (simplexMap σ (stdSimplex.vertex i))))
    (sQ.1 (simplexMap σ (stdSimplex.vertex i))) k

/-- Test (h) at the vertical step (the order in `Fᵐᵒᵖ`): steps `k₁` of `φ` and `k₂` of `ψ` give
the step `k₁ k₂` of `ψ ∘ φ`. (`k₂ k₁` would be false at `F = S₃`.) With `VerticalUnique`, this
is `CharacterComp` at `n = 0`, where `z` is a homomorphism. -/
theorem verticalIs_comp {P Q R : PrincipalBundle.{u} F M} {φ : P.E → Q.E} {ψ : Q.E → R.E}
    (hψ : IsBundleMap Q R ψ) {sP : Sect P} {sQ : Sect Q} {sR : Sect R} {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌} {i : Fin (n + 1)} {k₁ k₂ : F}
    (h₁ : VerticalIs φ sP sQ σ i k₁) (h₂ : VerticalIs ψ sQ sR σ i k₂) :
    VerticalIs (ψ ∘ φ) sP sR σ i (k₁ * k₂) := by
  unfold VerticalIs Carries at *
  rw [← h₂, ← h₁, hψ.2.2, ← mul_smul, op_mul, Function.comp_apply]

/-- The data of the `i`-th prism simplex: `t = (g, g', k)` with `g` the holonomy of `φ ∘ s_P`,
`g'` that of `s_Q`, `k` the vertical step at `vᵢ`. -/
def PrismIs {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ)
    (sP : Sect P) (sQ : Sect Q) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
    (i : Fin (n + 1)) (t : (Fin n → F) × (Fin n → F) × F) : Prop :=
  HolonomyIs Q (pushSect hφ sP) σ t.1 ∧ HolonomyIs Q sQ σ t.2.1 ∧ VerticalIs φ sP sQ σ i t.2.2

/-- The transgressed cochain `(ι_φ z)(σ) = Σᵢ (-1)ⁱ z(g₁…gᵢ, kᵢ, g'ᵢ₊₁…g'ₙ)`: the prism
`Δ¹ × σ` of the mapping torus of `φ`. -/
def transgressionCochain {n : ℕ} (z : (Fin (n + 1) → F) → Additive ℂˣ)
    {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ) (sP : Sect P)
    (sQ : Sect Q) : (TopCat.of M).SimplexCochain (Additive ℂˣ) n :=
  fun σ => ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    ∑ᶠ (t : (Fin n → F) × (Fin n → F) × F) (_ : PrismIs hφ sP sQ σ i t), z (prismArg i t)

/-- The prism evaluated at the one datum of each prism simplex. -/
theorem transgressionCochain_apply {n : ℕ} (z : (Fin (n + 1) → F) → Additive ℂˣ)
    {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ) (sP : Sect P)
    (sQ : Sect Q) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
    (t : Fin (n + 1) → (Fin n → F) × (Fin n → F) × F)
    (h : ∀ i t', PrismIs hφ sP sQ σ i t' ↔ t' = t i) :
    transgressionCochain z hφ sP sQ σ =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • z (prismArg i (t i)) :=
  Finset.sum_congr rfl fun i _ => by
    rw [finsum_cond_eq_of_iff _ (fun t' => z (prismArg i t')) (t i) (h i)]

/-- `χ_z(φ; s_P, s_Q) = exp ⟨ι_φ z, c⟩ ∈ ℂˣ`. -/
def character {n : ℕ} (z : (Fin (n + 1) → F) → Additive ℂˣ) {P Q : PrincipalBundle.{u} F M}
    {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ) (sP : Sect P) (sQ : Sect Q)
    (c : (TopCat.of M).SingularChain n) : ℂˣ :=
  integral (transgressionCochain z hφ sP sQ) c

variable (F M) in
/-- H1′ (PROVED in `Holonomy.lean`): each vertical step exists and is unique. -/
def VerticalUnique : Prop :=
  ∀ (P Q : PrincipalBundle.{u} F M) (φ : P.E → Q.E), IsBundleMap P Q φ →
    ∀ (sP : Sect P) (sQ : Sect Q) (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
      (i : Fin (n + 1)), ∃! k : F, VerticalIs φ sP sQ σ i k

variable (F M) in
def LadderOfPrism [DiscreteTopology F] : Prop :=
  ∀ (P Q : PrincipalBundle.{u} F M) (φ : P.E → Q.E) (hφ : IsBundleMap P Q φ) (sP : Sect P)
    (sQ : Sect Q) (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) (g g' : Fin n → F)
    (k : Fin (n + 1) → F), HolonomyIs Q (pushSect hφ sP) σ g → HolonomyIs Q sQ σ g' →
    (∀ i, VerticalIs φ sP sQ σ i (k i)) → Ladder g g' k

variable (M) in
/-- H4 for one `(z, c)`: `χ(ψ ∘ φ; s_P, s_R) = χ(ψ; s_Q, s_R) χ(φ; s_P, s_Q)` (the 3-term prism
identity on `Δ² × σ`). True for cycles `c` only; see `CharacterLaws`. -/
def CharacterComp [DiscreteTopology F] {n : ℕ} (z : cocycles (coeff F) (n + 1))
    (c : (TopCat.of M).SingularChain n) : Prop :=
  ∀ (P Q R : PrincipalBundle.{u} F M) (φ : P.E → Q.E) (ψ : Q.E → R.E)
    (hφ : IsBundleMap P Q φ) (hψ : IsBundleMap Q R ψ) (sP : Sect P) (sQ : Sect Q) (sR : Sect R),
    character (cochainOf z) (hψ.comp hφ) sP sR c =
      character (cochainOf z) hψ sQ sR c * character (cochainOf z) hφ sP sQ c

variable (M) in
/-- H5 for one `(z, c)`: `χ(id; s, s) = 1` (H4 at `φ = ψ = id` gives `χ = χ²`). -/
def CharacterId [DiscreteTopology F] {n : ℕ} (z : cocycles (coeff F) (n + 1))
    (c : (TopCat.of M).SingularChain n) : Prop :=
  ∀ (P : PrincipalBundle.{u} F M) (s : Sect P), character (cochainOf z) (isBundleMap_id P) s s c = 1

variable (F M) in
def CharacterLaws [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (z : cocycles (coeff F) (n + 1)) (c : (TopCat.of M).SingularChain n),
    AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c → CharacterComp M z c ∧ CharacterId M z c

/-- `γ_b(P, s) = exp ⟨b_{P,s}, c⟩`, for a group cochain `b` of degree `n`. -/
def gauge {n : ℕ} (b : (Fin n → F) → Additive ℂˣ) (c : (TopCat.of M).SingularChain n)
    (P : PrincipalBundle.{u} F M) (s : Sect P) : ℂˣ :=
  integral (holonomyCochain b P s) c

variable (F M) in
/-- Stated on bare bundles: no module. -/
def CharacterGauge [DiscreteTopology F] : Prop :=
  ∀ (n : ℕ) (z z' : cocycles (coeff F) (n + 1)) (b : (Fin n → F) → Additive ℂˣ)
    (c : (TopCat.of M).SingularChain n), AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c →
    cochainOf z' = cochainOf z + (inhomogeneousCochains.d (coeff F) n).hom b →
    ∀ (P Q : PrincipalBundle.{u} F M) (φ : P.E → Q.E) (hφ : IsBundleMap P Q φ) (sP : Sect P)
      (sQ : Sect Q), character (cochainOf z') hφ sP sQ c =
        character (cochainOf z) hφ sP sQ c * gauge b c Q sQ * (gauge b c P sP)⁻¹

end DijkgraafWitten.Tau
