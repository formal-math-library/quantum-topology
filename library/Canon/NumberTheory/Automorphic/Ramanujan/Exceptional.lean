import Canon.AlgebraicGeometry.Group.Reductive.Split
import Canon.NumberTheory.Automorphic.LocallySymmetric.Langlands
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Group.Measure

universe u

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]

/-- The dimension of an algebraic group `G`: the Krull dimension of its coordinate ring `K[G]`,
which is `dim G⁰ = trdeg_K K(G⁰)` (all components of `G` are translates of `G⁰`).
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Catalogue: nt-def-dimension-of-an-algebraic-group. -/
def dimension (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    WithBot ℕ∞ :=
  ringKrullDim (G ⋙ forget GrpCat).coreprX

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

set_option quotPrecheck false in
/-- The `K̄`-points `H(K̄) ≤ G(K̄)` of a closed subgroup.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered.
Catalogue: nt-def-the-subgroup-h-containing-a-fixed-maximal-torus-and-its-weyl. -/
local notation "⟪" H "⟫" =>
  ((ClosedSubgroup.ι H).app (CommAlgCat.of K (AlgebraicClosure K))).hom.range

/-- The Weyl group `W_G = N_G(T)(K̄)/T(K̄)` of a (maximal) torus `T ≤ G`.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered.
Catalogue: nt-def-the-subgroup-h-containing-a-fixed-maximal-torus-and-its-weyl. -/
abbrev ClosedSubgroup.weylGroup (T : ClosedSubgroup G) : Type u :=
  Subgroup.normalizer (⟪T⟫ : Set _) ⧸ (⟪T⟫).subgroupOf (Subgroup.normalizer (⟪T⟫ : Set _))

/-- `W_H ≤ W_G` for a connected reductive `H` with `T ≤ H ≤ G` (standing assumptions): the image
of `N_H(T)(K̄) = N_G(T)(K̄) ∩ H(K̄)` in `W_G`.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered.
Catalogue: nt-def-the-subgroup-h-containing-a-fixed-maximal-torus-and-its-weyl. -/
def ClosedSubgroup.weylSubgroup (T H : ClosedSubgroup G) : Subgroup T.weylGroup :=
  ((⟪H⟫).subgroupOf (Subgroup.normalizer (⟪T⟫ : Set _))).map (QuotientGroup.mk' _)

end AlgebraicGeometry.AffineGroupScheme

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SO(n, J, R) = {X ∈ SL_n(R) | XᵗJX = J}` (the source: `F` a field, `J` symmetric, `det J ≠ 0`).
See more: clay-harmonic-analysis-trace-formula, Example 1.2.
Catalogue: nt-def-special-orthogonal-group. -/
def specialOrthogonalGroupOf {R : Type*} [CommRing R] (J : Matrix n n R) :
    Subgroup (SpecialLinearGroup n R) where
  carrier := {g | (g : Matrix n n R)ᵀ * J * g = J}
  one_mem' := by simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, transpose_one,
    Matrix.one_mul, Matrix.mul_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, transpose_mul,
      Matrix.mul_assoc] at hg hh ⊢
    rw [← Matrix.mul_assoc _ (g : Matrix n n R) (h : Matrix n n R),
      ← Matrix.mul_assoc ((g : Matrix n n R)ᵀ), hg, hh]
  inv_mem' {g} hg := by
    set B : Matrix n n R := ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R)
    have h1 : (g : Matrix n n R) * B = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    have := congrArg (fun X => Bᵀ * X * B) hg
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
      ← Matrix.mul_assoc, ← transpose_mul, h1, transpose_one, Matrix.one_mul]

/-- `U(n, J, E/F) = {X ∈ GL_n(E) | X̄ᵗJX = J}`, `X̄ = σ(X)` for the conjugation `σ` of `E/F` (the
source: `E/F` separable quadratic, `J` Hermitian, `det J ≠ 0`).
See more: clay-harmonic-analysis-trace-formula, Example 1.4.
Catalogue: nt-def-unitary-group. -/
def unitaryGroupOf {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (J : Matrix n n E) : Subgroup (GL n E) where
  carrier := {g | ((g : Matrix n n E).map σ)ᵀ * J * g = J}
  one_mem' := by simp only [Set.mem_ofPred_eq, Units.val_one,
    Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, transpose_mul,
      Matrix.mul_assoc] at hg hh ⊢
    rw [← Matrix.mul_assoc _ (g : Matrix n n E) (h : Matrix n n E),
      ← Matrix.mul_assoc (((g : Matrix n n E).map σ)ᵀ), hg, hh]
  inv_mem' {g} hg := by
    set B : Matrix n n E := ((g⁻¹ : GL n E) : Matrix n n E)
    have h1 : (g : Matrix n n E) * B = 1 := Units.mul_inv g
    have h2 : ((g : Matrix n n E).map σ) * B.map σ = 1 := by
      rw [← Matrix.map_mul, h1]; simp only [Matrix.map_one _ (map_zero σ) (map_one σ)]
    have := congrArg (fun X => (B.map σ)ᵀ * X * B) hg
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
      ← Matrix.mul_assoc, ← transpose_mul, h2, transpose_one, Matrix.one_mul]

end Matrix

namespace SplitOctonion

variable {R : Type*} [CommRing R]

/-- Zorn's product on `𝕆 = R⁸ ∋ (a, v, w, b)`, `v, w ∈ R³`:
`(a,v,w,b)(a',v',w',b') = (aa' + v·w', av' + b'v − w×w', a'w + bw' + v×v', bb' + w·v')`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def mul (x y : Fin 8 → R) : Fin 8 → R :=
  let v := ![x 1, x 2, x 3]; let w := ![x 4, x 5, x 6]
  let v' := ![y 1, y 2, y 3]; let w' := ![y 4, y 5, y 6]
  let p := x 0 • v' + y 7 • v - w ⨯₃ w'; let q := y 0 • w + x 7 • w' + v ⨯₃ v'
  ![x 0 * y 0 + v ⬝ᵥ w', p 0, p 1, p 2, q 0, q 1, q 2, x 7 * y 7 + w ⬝ᵥ v']

/-- The norm `n(a, v, w, b) = ab − v·w` of the split octonions (multiplicative, of signature (4,4)).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def norm (x : Fin 8 → R) : R := x 0 * x 7 - ![x 1, x 2, x 3] ⬝ᵥ ![x 4, x 5, x 6]

variable (R) in
/-- The split group `G₂` of type `G₂` by its points `G₂(R) = Aut_R(𝕆 ⊗ R) ≤ GL₈(R)`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def autGroup : Subgroup (GL (Fin 8) R) where
  carrier := {g | ∀ x y, (g : Matrix (Fin 8) (Fin 8) R) *ᵥ mul x y = mul (g *ᵥ x) (g *ᵥ y)}
  one_mem' := by intro x y; simp only [Units.val_one, one_mulVec]
  mul_mem' {g h} hg hh := by
    intro x y
    rw [Units.val_mul, ← mulVec_mulVec, hh x y, hg, mulVec_mulVec, mulVec_mulVec]
  inv_mem' {g} hg := by
    intro x y
    have h1 : ∀ z, (g : Matrix (Fin 8) (Fin 8) R) *ᵥ ((g⁻¹ : GL (Fin 8) R) : Matrix _ _ R) *ᵥ z
        = z := fun z => by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have h2 := hg ((g⁻¹ : GL (Fin 8) R) *ᵥ x) ((g⁻¹ : GL (Fin 8) R) *ᵥ y)
    rw [h1, h1] at h2
    rw [← h2, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- The root system `Δ` of `G₂` in `{a + b + c = 0} ⊆ ℤ³`: `±(eᵢ − eⱼ)`, `±(2eᵢ − eⱼ − eₖ)`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def g2Roots : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1],
    ![2, -1, -1], ![-2, 1, 1], ![-1, 2, -1], ![1, -2, 1], ![-1, -1, 2], ![1, 1, -2]}

/-- The reflection `s_α(β) = β − ⟨β, α^∨⟩ α` of `Δ` in the root `α`, as a permutation of `Δ`, with
the Cartan integer `⟨β, α^∨⟩ = 2(β·α)/(α·α)` (an integer for `α, β ∈ Δ`: the division is exact).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def rootReflection (α : g2Roots) : Equiv.Perm g2Roots :=
  have h : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots, b - (2 * (b ⬝ᵥ a) / (a ⬝ᵥ a)) • a ∈ g2Roots := by
    decide
  have h' : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots, (b - (2 * (b ⬝ᵥ a) / (a ⬝ᵥ a)) • a) -
      (2 * ((b - (2 * (b ⬝ᵥ a) / (a ⬝ᵥ a)) • a) ⬝ᵥ a) / (a ⬝ᵥ a)) • a = b := by
    decide
  { toFun β := ⟨β - (2 * (β.1 ⬝ᵥ α) / (α.1 ⬝ᵥ α)) • α.1, h _ α.2 _ β.2⟩
    invFun β := ⟨β - (2 * (β.1 ⬝ᵥ α) / (α.1 ⬝ᵥ α)) • α.1, h _ α.2 _ β.2⟩
    left_inv β := Subtype.ext (h' _ α.2 _ β.2)
    right_inv β := Subtype.ext (h' _ α.2 _ β.2) }

/-- See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def g2RootPairing : RootPairing g2Roots ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  let r : (Fin 3 → ℤ) → Fin 2 → ℤ := fun a => ![a 0, a 1]
  let c : (Fin 3 → ℤ) → Fin 2 → ℤ := fun a =>
    ![2 * (2 * a 0 + a 1) / (a ⬝ᵥ a), 2 * (a 0 + 2 * a 1) / (a ⬝ᵥ a)]
  have hr : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots, r a = r b → a = b := by decide
  have hc : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots, c a = c b → a = b := by decide
  have h2 : ∀ a ∈ g2Roots, r a ⬝ᵥ c a = 2 := by decide
  have hsr : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots,
      r b - (r b ⬝ᵥ c a) • r a = r (b - (2 * (b ⬝ᵥ a) / (a ⬝ᵥ a)) • a) := by decide
  have hsc : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots,
      c b - (r a ⬝ᵥ c b) • c a = c (b - (2 * (b ⬝ᵥ a) / (a ⬝ᵥ a)) • a) := by decide
  have hdot : ∀ u v : Fin 2 → ℤ, dotProductEquiv ℚ (Fin 2) (fun k => (u k : ℚ))
      (fun k => (v k : ℚ)) = ((u ⬝ᵥ v : ℤ) : ℚ) := fun u v => by
    simp only [dotProductEquiv_apply_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Int.cast_add, Int.cast_mul]
  { toLinearMap := (dotProductEquiv ℚ (Fin 2)).toLinearMap
    root := ⟨fun a k => (r a.1 k : ℚ), fun a b h => Subtype.ext (hr _ a.2 _ b.2
      (funext fun k => Int.cast_injective (congrFun h k)))⟩
    coroot := ⟨fun a k => (c a.1 k : ℚ), fun a b h => Subtype.ext (hc _ a.2 _ b.2
      (funext fun k => Int.cast_injective (congrFun h k)))⟩
    root_coroot_two a := by
      change dotProductEquiv ℚ (Fin 2) (fun k => (r a.1 k : ℚ)) (fun k => (c a.1 k : ℚ)) = 2
      rw [hdot, h2 _ a.2, Int.cast_ofNat]
    reflectionPerm := rootReflection
    reflectionPerm_root a b := by
      ext k
      change (r b.1 k : ℚ) - dotProductEquiv ℚ (Fin 2) (fun k => (r b.1 k : ℚ))
        (fun k => (c a.1 k : ℚ)) * (r a.1 k : ℚ) = (r (rootReflection a b).1 k : ℚ)
      rw [hdot, show (rootReflection a b).1 =
        b.1 - (2 * (b.1 ⬝ᵥ a.1) / (a.1 ⬝ᵥ a.1)) • a.1 from rfl, ← hsr _ a.2 _ b.2]
      push_cast [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    reflectionPerm_coroot a b := by
      ext k
      change (c b.1 k : ℚ) - dotProductEquiv ℚ (Fin 2) (fun k => (r a.1 k : ℚ))
        (fun k => (c b.1 k : ℚ)) * (c a.1 k : ℚ) = (c (rootReflection a b).1 k : ℚ)
      rw [hdot, show (rootReflection a b).1 =
        b.1 - (2 * (b.1 ⬝ᵥ a.1) / (a.1 ⬝ᵥ a.1)) • a.1 from rfl, ← hsc _ a.2 _ b.2]
      push_cast [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rfl }

/-- The Weyl group `W` of `Δ`: the permutations of `Δ` generated by the reflections `s_α`, `α ∈ Δ`
(faithful, as `Δ` spans `V`; of order `12`).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def weylGroup : Subgroup (Equiv.Perm g2Roots) :=
  Subgroup.closure (Set.range rootReflection)

/-- The weights `wt(λ) = (0, a₁, a₂, a₃, −a₁, −a₂, −a₃, 0)` on the coordinates of `𝕆 = R⁸` of the
cocharacter `λ(t) = diag(1, tᵃ¹, tᵃ², tᵃ³, t⁻ᵃ¹, t⁻ᵃ², t⁻ᵃ³, 1)` (`a₁ + a₂ + a₃ = 0`) of the
diagonal torus `T = {diag(1, t₁, t₂, t₃, t₁⁻¹, t₂⁻¹, t₃⁻¹, 1) | t₁t₂t₃ = 1}` of `G₂`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def cocharWeight (a : Fin 3 → ℤ) : Fin 8 → ℤ :=
  ![0, a 0, a 1, a 2, -a 0, -a 1, -a 2, 0]

variable (R) in
/-- The parabolic `P(λ) = {g ∈ G₂(R) | g_ij = 0 whenever wt_i(λ) < wt_j(λ)}` of a cocharacter `λ` of
`T`: the `g` for which `λ(t) g λ(t)⁻¹` has a limit as `t → 0` (`P_{G₂}(λ) = G₂ ∩ P_{GL₈}(λ)`,
Conrad–Gabber–Prasad, Prop. 2.1.8). Regular `λ` give the minimal parabolics (Borel subgroups).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def parabolic (a : Fin 3 → ℤ) : Subgroup (GL (Fin 8) R) where
  carrier := {g | g ∈ autGroup R ∧
    ∀ i j, cocharWeight a i < cocharWeight a j → (g : Matrix (Fin 8) (Fin 8) R) i j = 0}
  one_mem' := ⟨(autGroup R).one_mem, fun i j h => by
    simp only [Units.val_one]
    exact one_apply_ne fun hij => (lt_irrefl _ (hij ▸ h))⟩
  mul_mem' {g h} hg hh := by
    have hb : ∀ M : Matrix (Fin 8) (Fin 8) R, (∀ i j, cocharWeight a i < cocharWeight a j →
        M i j = 0) ↔ M.BlockTriangular fun k => -cocharWeight a k :=
      fun M => ⟨fun h _ _ hij => h _ _ (neg_lt_neg_iff.1 hij),
        fun h _ _ hij => h (neg_lt_neg_iff.2 hij)⟩
    refine ⟨(autGroup R).mul_mem hg.1 hh.1, ?_⟩
    rw [Units.val_mul, hb]
    exact ((hb _).1 hg.2).mul ((hb _).1 hh.2)
  inv_mem' {g} hg := by
    have hb : ∀ M : Matrix (Fin 8) (Fin 8) R, (∀ i j, cocharWeight a i < cocharWeight a j →
        M i j = 0) ↔ M.BlockTriangular fun k => -cocharWeight a k :=
      fun M => ⟨fun h _ _ hij => h _ _ (neg_lt_neg_iff.1 hij),
        fun h _ _ hij => h (neg_lt_neg_iff.2 hij)⟩
    have := g.invertible
    refine ⟨(autGroup R).inv_mem hg.1, ?_⟩
    rw [coe_units_inv, hb]
    exact blockTriangular_inv_of_blockTriangular ((hb _).1 hg.2)

variable (R) in
/-- The Levi factor `L(λ) = P(λ) ∩ P(−λ) = {g ∈ G₂(R) | g_ij = 0 whenever wt_i(λ) ≠ wt_j(λ)}` of
`P(λ)`: the centraliser of `λ` in `G₂`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def levi (a : Fin 3 → ℤ) : Subgroup (GL (Fin 8) R) :=
  parabolic R a ⊓ parabolic R (-a)

/-- The cocharacters `λ₀ = (3, −2, −1)` (regular), `λ₁ = (2, −1, −1)` (`⟨λ₁, β₁⟩ = 0`) and
`λ₂ = (1, −1, 0)` (`⟨λ₂, β₆⟩ = 0`) of the closed Weyl chamber of the base `{β₁, β₆}`, where `Δ` is
identified with the roots of `T` by the length-preserving `e₂ − e₃ ↦ ε₁`, `e₃ − e₁ ↦ ε₂`,
`e₁ − e₂ ↦ ε₃` (`ε_k(t) = t_k`, `⟨λ, ε_k⟩ = a_k`), so `β₁ = 2e₁ − e₂ − e₃ ↦ ε₃ − ε₂` (long) and
`β₆ = −e₁ + e₂ ↦ −ε₃` (short).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def standardCocharacter : Fin 3 → Fin 3 → ℤ :=
  ![![3, -2, -1], ![2, -1, -1], ![1, -1, 0]]

variable (R) in
/-- The standard parabolics `P_j = P(λ_j)` of `G₂(R)`: `P₀` minimal, `P₁` and `P₂` the maximal
parabolics whose Levi factors contain the root groups of `±β₁` (long) and `±β₆` (short).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def standardParabolic (j : Fin 3) : Subgroup (GL (Fin 8) R) :=
  parabolic R (standardCocharacter j)

variable (R) in
/-- The Levi factors `L_j = L(λ_j)` of the standard parabolics (`L₀ = T`, `L₁ ≅ L₂ ≅ GL₂`).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-split-group-of-type-g2. -/
def standardLevi (j : Fin 3) : Subgroup (GL (Fin 8) R) :=
  levi R (standardCocharacter j)

end SplitOctonion

namespace SplitAlbert

variable {R : Type u} [CommRing R]

/-- The cubic norm of `X = (α₁, α₂, α₃; a, b, c) ∈ H₃(𝕆) = R²⁷` (`a, b, c` at `3–10, 11–18, 19–26`):
`N(X) = α₁α₂α₃ − α₁n(a) − α₂n(b) − α₃n(c) + t((ab)c)`, `t(a, v, w, b) = a + b`.
See more: clay-harmonic-analysis-trace-formula, p. 677, prose.
Catalogue: nt-con-split-real-form-of-type-f4. -/
def norm (x : Fin 27 → R) : R :=
  let o : Fin 3 → Fin 8 → R := fun k j => x ⟨8 * k + 3 + j, by have := k.isLt; omega⟩
  let t := SplitOctonion.mul (SplitOctonion.mul (o 0) (o 1)) (o 2)
  x 0 * x 1 * x 2 - x 0 * SplitOctonion.norm (o 0) - x 1 * SplitOctonion.norm (o 1) -
    x 2 * SplitOctonion.norm (o 2) + (t 0 + t 7)

/-- The unit `E = (1, 1, 1; 0, 0, 0)` of the Albert algebra.
See more: clay-harmonic-analysis-trace-formula, p. 677, prose.
Catalogue: nt-con-split-real-form-of-type-f4. -/
def unit : Fin 27 → R := fun i => if (i : ℕ) < 3 then 1 else 0

variable (R) in
/-- The split group of type `F₄`, `F₄(R) = {g ∈ GL₂₇(R) | N ∘ g = N, gE = E}`, where `N ∘ g = N`
is an identity of polynomials (it holds at every point of every commutative `R`-algebra `S`, not
only on `R²⁷`); this is `Aut H₃(𝕆)` when `2` and `3` are invertible in `R` (Jacobson).
`F₄(ℝ) = F_{4,4}(ℝ)`, the split real form, with maximal compact `Sp(3) × Sp(1)`.
See more: clay-harmonic-analysis-trace-formula, p. 677, prose.
Catalogue: nt-con-split-real-form-of-type-f4. -/
def autGroup : Subgroup (GL (Fin 27) R) where
  carrier := {g | (∀ (S : Type u) [CommRing S] [Algebra R S] (x : Fin 27 → S),
      norm (((g : Matrix (Fin 27) (Fin 27) R).map (algebraMap R S)) *ᵥ x) = norm x) ∧
    (g : Matrix (Fin 27) (Fin 27) R) *ᵥ unit = unit}
  one_mem' := ⟨fun S _ _ x => by
      simp only [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec],
    by simp only [Units.val_one, one_mulVec]⟩
  mul_mem' {g h} hg hh := ⟨fun S _ _ x => by
      rw [Units.val_mul, Matrix.map_mul, ← mulVec_mulVec, hg.1, hh.1],
    by rw [Units.val_mul, ← mulVec_mulVec, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨fun S _ _ x => by
      rw [← hg.1 S, mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), one_mulVec],
    by conv_lhs => rw [← hg.2]
       rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩

end SplitAlbert

namespace LinearAlgebraicGroup

/-- A `ℚ`-form of `F_{4,4}(ℝ) × compact`: `G` over `ℚ` with `G(ℝ) ≅ F_{4,4}(ℝ) × C` (`C` compact),
`G(ℚ)\G(𝔸)` compact, and an involution `θ` of `G` over `ℚ` whose fixed group `H = G^θ` has
`H(ℝ) ≅ Spin(5,4) × C'` (an isomorphism of abstract groups), `C'` compact: the image of `C'` in
`H(ℝ) ≤ G(ℝ)` is compact for the topology of `G(ℝ)`.
See more: clay-harmonic-analysis-trace-formula, p. 678, prose.
Catalogue: nt-con-a-q-form-g-of-f4-4-r-x-compact-with-a-spin-5-4-type-symmetri. -/
structure SplitF4Form {N : ℕ} (G : LinearAlgebraicGroup N) where
  /-- The compact factor `C` of `G(ℝ)`. -/
  compactFactor : Type
  [group : Group compactFactor]
  [top : TopologicalSpace compactFactor]
  [compact : CompactSpace compactFactor]
  /-- `G(ℝ) ≅ F_{4,4}(ℝ) × C` as topological groups. -/
  realIso : G.points ℝ ≃ₜ* SplitAlbert.autGroup ℝ × compactFactor
  compact_quotient : CompactSpace (G.AdelicQuotient ⊥ ⊥)
  /-- The involution `θ` of `G`, on `A`-points. -/
  involution : ∀ (A : Type) [CommRing A] [Algebra ℚ A], G.points A ≃* G.points A
  involution_involution : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A),
    involution A (involution A g) = g
  involution_natural : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (g : G.points A),
    G.pointsMap φ (involution A g) = involution B (G.pointsMap φ g)
  /-- The compact factor `C'` of `H(ℝ)`. -/
  spinFactor : Type
  [spinFactorGroup : Group spinFactor]
  /-- `H(ℝ) = G(ℝ)^θ ≅ Spin(5,4) × C'`. -/
  spinIso : (involution ℝ).toMonoidHom.eqLocus (MonoidHom.id _) ≃*
    _root_.spinGroup (QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, 1, 1, -1, -1, -1, (-1 : ℝ)]) ×
      spinFactor
  /-- `C'` is compact: its image `{1} × C'` in `H(ℝ) ≤ G(ℝ)` is compact in `G(ℝ)`. -/
  spinCompact : IsCompact (Set.range fun c : spinFactor => ((spinIso.symm (1, c) : _) : G.points ℝ))

attribute [instance] SplitF4Form.group SplitF4Form.top SplitF4Form.compact
  SplitF4Form.spinFactorGroup

end LinearAlgebraicGroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A Langlands decomposition `P = MAN` of a (parabolic) subgroup `P` of a real group `G` with
maximal compact `K`: unique factorisation, `N ⊴ P`, `[M, A] = 1`, `A ≅ ℝʳ`, `K ∩ P ≤ M`; `N` is
the contracting group `{g | a₀ⁿ g a₀⁻ⁿ → 1}` of some `a₀ ∈ A` and `P = {g | a₀ⁿ g a₀⁻ⁿ converges}`
(the dynamic description `P = P(a₀)`, which excludes `M = P`, `A = N = 1` unless `P = G`); `M`
has no split part (every continuous `M → ℝ_{>0}` is trivial, `M = ⋂ ker |χ|`), so `A` is the
full split component of `MA`; and `ρ_P ∈ 𝔞*` is the character attached to the action of
`A` on `Lie N`, pinned by the Haar scaling `d(ana⁻¹) = e^{2ρ(log a)} dn` on `N` (`e^{2ρ}` is
the modular character of `P` on `A`).
For `G₂(ℝ)`: `M₀ = (ℤ/2)²`, `M₁ ≅ M₂ ≅ SL₂(ℝ)` (these instances are not built here).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties),
p. 674-675, prose.
Catalogue: nt-con-langlands-decomposition-2. -/
structure LanglandsDecomposition (P K : Subgroup G) where
  /-- `M_P`. -/
  anisotropic : Subgroup G
  /-- `A_P`. -/
  vectorPart : Subgroup G
  /-- `N_P`, the unipotent radical. -/
  unipotent : Subgroup G
  le : anisotropic ⊔ vectorPart ⊔ unipotent ≤ P
  factor : ∀ p ∈ P, ∃! x : anisotropic × vectorPart × unipotent, (x.1 : G) * x.2.1 * x.2.2 = p
  normal : ∀ p ∈ P, ∀ n ∈ unipotent, p * n * p⁻¹ ∈ unipotent
  comm : ∀ m ∈ anisotropic, ∀ a ∈ vectorPart, m * a = a * m
  /-- `dim A`. -/
  rank : ℕ
  /-- `exp : 𝔞 = ℝʳ ≅ A`. -/
  vector : Multiplicative (Fin rank → ℝ) ≃* vectorPart
  continuous_vector : Continuous fun v => (vector v : G)
  inf_le : K ⊓ P ≤ anisotropic
  /-- `M` has no split part: every continuous homomorphism `M → ℝ_{>0}` is trivial, so no split
  torus of the Levi `MA` has been moved from `A` into `M`. -/
  anisotropic_hom : ∀ φ : anisotropic →* Multiplicative ℝ, Continuous φ → φ = 1
  /-- `N = {g | a₀ⁿ g a₀⁻ⁿ → 1}` and `P = {g | a₀ⁿ g a₀⁻ⁿ converges}` for some `a₀ ∈ A`. -/
  dynamic : ∃ a ∈ vectorPart,
    (∀ g, g ∈ unipotent ↔ Filter.Tendsto (fun n : ℕ => a ^ n * g * (a ^ n)⁻¹) .atTop (nhds 1)) ∧
      ∀ g, g ∈ P ↔ ∃ h, Filter.Tendsto (fun n : ℕ => a ^ n * g * (a ^ n)⁻¹) .atTop (nhds h)
  /-- `ρ_P`. -/
  rho : Module.Dual ℝ (Fin rank → ℝ)
  /-- `d(ana⁻¹) = e^{2ρ(v)} dn` for `a = exp v`: every Haar measure `μ` of `N` (Borel sets)
  satisfies `μ {n | ana⁻¹ ∈ S} = e^{-2ρ(v)} μ (N ∩ S)`. -/
  rho_haar : ∀ (v : Fin rank → ℝ) (μ : @MeasureTheory.Measure unipotent (borel unipotent)),
    @MeasureTheory.Measure.IsHaarMeasure unipotent _ _ (borel unipotent) μ → ∀ S : Set G,
      μ {n | (vector (.ofAdd v) : G) * n * (vector (.ofAdd v) : G)⁻¹ ∈ S} =
        ENNReal.ofReal (Real.exp (-(2 * rho v))) * μ {n | (n : G) ∈ S}

namespace LanglandsDecomposition

variable [IsTopologicalGroup G] {K P : Subgroup G} (D : P.LanglandsDecomposition K)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `Ind_P^G(σ ⊗ χ)`, normalised: continuous `f : G → V`, `f(man g) = e^{ρ(log a)} χ(a) σ(m) f(g)`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-induced-representations-ip0-chi-and-ipj-sigma-chi-for-g2-r. -/
def inducedSpace (σ : Representation ℂ D.anisotropic V) (χ : D.vectorPart →ₜ* Circle) :
    Submodule ℂ C(G, V) where
  carrier := {f | ∀ (m : D.anisotropic) (a : D.vectorPart) (n : D.unipotent) (g : G),
    f ((m : G) * a * n * g) =
      ((Real.exp (D.rho (Multiplicative.toAdd (D.vector.symm a))) : ℂ) * (χ a : ℂ)) • σ m (f g)}
  add_mem' {f₁ f₂} h₁ h₂ m a n g := by
    simp only [ContinuousMap.add_apply, h₁ m a n g, h₂ m a n g, map_add, smul_add]
  zero_mem' m a n g := by simp only [ContinuousMap.zero_apply, map_zero, smul_zero]
  smul_mem' c f hf m a n g := by
    simp only [ContinuousMap.smul_apply, hf m a n g, map_smul, smul_comm c]

variable (G V) in
/-- The right regular representation `(x · f)(g) = f(gx)` of `G` on `C(G, V)`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-induced-representations-ip0-chi-and-ipj-sigma-chi-for-g2-r. -/
def rightRegular : Representation ℂ G C(G, V) where
  toFun x := { toFun f := f.comp (.mulRight x), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulRight, mul_one, Module.End.one_apply]
  map_mul' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulRight, Module.End.mul_apply, mul_assoc]

/-- The closed `G`-subrepresentation generated by the `K`-fixed vectors of `Ind_P^G(σ ⊗ χ)`.
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-induced-representations-ip0-chi-and-ipj-sigma-chi-for-g2-r. -/
def sphericalSpan (σ : Representation ℂ D.anisotropic V) (χ : D.vectorPart →ₜ* Circle) :
    Submodule ℂ C(G, V) :=
  sInf {U | (∀ g, U ≤ U.comap (rightRegular G V g)) ∧ IsClosed (U : Set C(G, V)) ∧
    ∀ f ∈ D.inducedSpace σ χ, (∀ k ∈ K, rightRegular G V k f = f) → f ∈ U}

/-- The largest closed `G`-subrepresentation of `sphericalSpan` with no nonzero `K`-fixed vector
(`K` compact: the sum of such subspaces again has none, by averaging over `K`).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-induced-representations-ip0-chi-and-ipj-sigma-chi-for-g2-r. -/
def sphericalRadical [CompactSpace K] (σ : Representation ℂ D.anisotropic V)
    (χ : D.vectorPart →ₜ* Circle) :
    Submodule ℂ C(G, V) :=
  sSup {U | U ≤ D.sphericalSpan σ χ ∧ (∀ g, U ≤ U.comap (rightRegular G V g)) ∧
    IsClosed (U : Set C(G, V)) ∧ ∀ f ∈ U, (∀ k ∈ K, rightRegular G V k f = f) → f = 0}

/-- `IP(σ, χ)`: the spherical constituent `sphericalSpan / sphericalRadical` of
`Ind_P^G(σ ⊗ χ)` (`IP₀(χ)` for `P = P₀`, `σ = 1`; `IP_j(σ, χ)` for `P = P_j`).
See more: clay-harmonic-analysis-trace-formula, p. 674, prose.
Catalogue: nt-con-induced-representations-ip0-chi-and-ipj-sigma-chi-for-g2-r. -/
def sphericalInduced [CompactSpace K] (σ : Representation ℂ D.anisotropic V)
    (χ : D.vectorPart →ₜ* Circle) :
    Representation ℂ G ((D.sphericalSpan σ χ).map (D.sphericalRadical σ χ).mkQ) :=
  Representation.subrepresentation ((rightRegular G V).quotient (D.sphericalRadical σ χ) fun g => by
      unfold sphericalRadical
      exact sSup_le fun U hU => (hU.2.1 g).trans (Submodule.comap_mono (le_sSup hU)))
    ((D.sphericalSpan σ χ).map (D.sphericalRadical σ χ).mkQ) fun g x hx => by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨_, Submodule.mem_sInf.2 fun U hU =>
      hU.1 g (Submodule.mem_sInf.1 hv U hU), rfl⟩)

/-- The family `C₀ = {IP₀(χ) : χ continuous unitary}` (`σ = 1` on `ℂ`) at `D = D₀`.
See more: clay-harmonic-analysis-trace-formula, (49)-(51).
Catalogue: nt-def-the-families-c0-c1-c2-of-spherical-representations-of-g2-r. -/
def sphericalPrincipalFamily [CompactSpace K] (χ : D.vectorPart →ₜ* Circle) :
    Representation ℂ G (((D.sphericalSpan (Representation.trivial ℂ D.anisotropic ℂ) χ).map
      (D.sphericalRadical (Representation.trivial ℂ D.anisotropic ℂ) χ).mkQ)) :=
  D.sphericalInduced (Representation.trivial ℂ D.anisotropic ℂ) χ

end LanglandsDecomposition

end Subgroup

namespace LieSubalgebra

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- `q(G) = ½ dim G(ℝ)/K_∞A_∞°`, from the real Lie algebras `𝔨, 𝔞 ≤ 𝔤` of `K_∞, A_∞°`:
`½ dim 𝔤/(𝔨 + 𝔞)` (`0` for infinite-dimensional `𝔤`).
See more: caraiani-scholze-generic-part, p. 76, prose.
Catalogue: nt-def-q-g-half-the-dimension-of-the-real-symmetric-space. -/
def halfSymmetricDim (𝔨 𝔞 : LieSubalgebra ℝ 𝔤) : ℚ :=
  (Module.finrank ℝ (𝔤 ⧸ (𝔨.toSubmodule ⊔ 𝔞.toSubmodule)) : ℚ) / 2

end LieSubalgebra
