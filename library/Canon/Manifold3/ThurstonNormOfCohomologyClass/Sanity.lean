/-
Tests for the Thurston norm of a first cohomology class as a least complexity.
-/
import Canon.Manifold3.ThurstonNormOfCohomologyClass
import Canon.Manifold3.ThurstonNormOfHom.Sanity

/-!
# Tests for `Manifold3.thurstonNormOfCohomologyClass`

The first part is about the shape of the definition: every dual surface bounds the norm from
above, the norm is `⊤` exactly when no dual surface has a complexity, a finite norm is the
complexity of some dual surface, which is two-sided, compact and has empty interior, and the
norm equals `n` exactly when `n` is the least complexity of a dual surface.  It also proves that the norm has the same values as
`Manifold3.thurstonNormOfHom`.

The second part computes values on 3-manifolds: `0` for the trivial class and for the class of
the projection of `S¹ × D²`, `S¹ × S²` and the 3-torus; `2 g - 2` for the class of the
projection of `S¹ × Σ_g`, so `2` and `4` for genus two and three, and `n (2 g - 2)` for its
`n`-th multiple.  On the circle, which is not a 3-manifold and contains no surface, every
nontrivial class has norm `⊤`.

The third part gives first properties: the norm of a fibred class is at most the complexity of
the fibre, `‖-φ‖ = ‖φ‖`, `‖n φ‖ = n ‖φ‖`, and the triangle inequality along a ray and for a
class and its inverse.

The last part compares with `Manifold3.thurstonNorm`, the norm on second homology: in
`S¹ × S²` one sphere carries a class of `H₂` and is dual to the class of the projection, and the
two norms agree.
-/

namespace Manifold3.ThurstonNormOfCohomologyClassSanity

open Surface Bundle Manifold3.ThurstonNormOfHomSanity

universe u

variable {N : Type u} [TopologicalSpace N] {x₀ : N}

/-! ### The shape of the definition -/

/-- Link with `Manifold3.thurstonNormOfHom`.  The least element of the set of complexities of
dual surfaces is the iterated infimum over surfaces, complexities and the two conditions. -/
theorem thurstonNormOfCohomologyClass_eq_thurstonNormOfHom
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfCohomologyClass φ = thurstonNormOfHom φ := by
  unfold thurstonNormOfCohomologyClass thurstonNormOfHom
  apply le_antisymm
  · refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact sInf_le ⟨S, c, hS, hc, rfl⟩
  · refine le_sInf ?_
    rintro m ⟨S, c, hS, hc, rfl⟩
    exact iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le hS (iInf_le _ hc)))

/-- Property.  The complexity of every surface dual to the class is an upper bound for its
norm. -/
theorem thurstonNormOfCohomologyClass_le {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {S : Set N} {c : ℕ} (h : IsDualSurface φ S) (hc : HasChiMinus S c) :
    thurstonNormOfCohomologyClass φ ≤ c :=
  sInf_le ⟨S, c, h, hc, rfl⟩

/-- Property.  The norm is `⊤` exactly when no surface dual to the class has a complexity. -/
theorem thurstonNormOfCohomologyClass_eq_top_iff
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfCohomologyClass φ = ⊤ ↔
      ∀ (S : Set N) (c : ℕ), IsDualSurface φ S → ¬ HasChiMinus S c := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_eq_top_iff]

/-- Property.  The norm is a minimum, as in the sources: when it is finite, some dual surface
has exactly that complexity. -/
theorem exists_eq_thurstonNormOfCohomologyClass
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : thurstonNormOfCohomologyClass φ ≠ ⊤) :
    ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧
      thurstonNormOfCohomologyClass φ = c := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom] at h ⊢
  exact exists_eq_thurstonNormOfHom h

/-- Property.  The norm is `n` exactly when `n` is the least complexity of a surface dual to
the class: some dual surface has complexity `n` and none has a smaller one. -/
theorem thurstonNormOfCohomologyClass_eq_natCast_iff
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    thurstonNormOfCohomologyClass φ = n ↔
      (∃ S : Set N, IsDualSurface φ S ∧ HasChiMinus S n) ∧
        ∀ (S : Set N) (c : ℕ), IsDualSurface φ S → HasChiMinus S c → n ≤ c := by
  constructor
  · intro h
    obtain ⟨S, c, hS, hc, hSc⟩ := exists_eq_thurstonNormOfCohomologyClass
      (φ := φ) (h ▸ ENat.natCast_ne_top n)
    have hcn : c = n := by exact_mod_cast hSc.symm.trans h
    refine ⟨⟨S, hS, hcn ▸ hc⟩, fun S' c' hS' hc' => ?_⟩
    have hle := thurstonNormOfCohomologyClass_le hS' hc'
    rw [h] at hle
    exact_mod_cast hle
  · rintro ⟨⟨S, hS, hc⟩, hmin⟩
    refine le_antisymm (thurstonNormOfCohomologyClass_le hS hc) (le_sInf ?_)
    rintro m ⟨S', c', hS', hc', rfl⟩
    exact_mod_cast hmin S' c' hS' hc'

/-- Property.  The norm is at most `m` exactly when some surface dual to the class has
complexity at most `m`. -/
theorem thurstonNormOfCohomologyClass_le_iff
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (m : ℕ) :
    thurstonNormOfCohomologyClass φ ≤ m ↔
      ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧ c ≤ m := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_le_iff]

/-- Property.  A finite norm is attained by a two-sided surface: some dual surface of exactly
that complexity has an open neighbourhood `W` whose part off the surface is the union of two
disjoint open sets `A` and `B`, and every point of the surface lies in the closure of each. -/
theorem exists_sides_of_thurstonNormOfCohomologyClass_ne_top
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : thurstonNormOfCohomologyClass φ ≠ ⊤) :
    ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ HasChiMinus S c ∧
      thurstonNormOfCohomologyClass φ = c ∧
      ∃ W A B : Set N, IsOpen W ∧ IsOpen A ∧ IsOpen B ∧ S ⊆ W ∧ Disjoint A B ∧
        A ∪ B = W \ S ∧ S ⊆ closure A ∧ S ⊆ closure B := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom] at h ⊢
  exact exists_sides_of_thurstonNormOfHom_ne_top h

/-- Property.  A surface that realises the norm is a compact subset of the space with empty
interior, and no dual surface has smaller complexity. -/
theorem interior_eq_empty_of_thurstonNormOfCohomologyClass_eq
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N} {c : ℕ}
    (h : IsDualSurface φ S) (hc : HasChiMinus S c) (heq : thurstonNormOfCohomologyClass φ = c) :
    IsCompact S ∧ interior S = ∅ ∧
      ∀ (S' : Set N) (c' : ℕ), IsDualSurface φ S' → HasChiMinus S' c' → c ≤ c' := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom] at heq
  exact interior_eq_empty_of_thurstonNormOfHom_eq h hc heq

/-! ### Values -/

/-- Value.  The trivial class of any space has norm `0`: the empty surface is dual to it. -/
theorem thurstonNormOfCohomologyClass_one (N : Type u) [TopologicalSpace N] (x₀ : N) :
    thurstonNormOfCohomologyClass (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) = 0 := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_one]

/-- Value.  On the solid torus `S¹ × D²` the class of the projection to the circle has norm
`0`: a meridian disc is dual to it. -/
theorem thurstonNormOfCohomologyClass_solidTorus (x₀ : Circle × ↥{z : ℂ | ‖z‖ ≤ 1}) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_solidTorus]

/-- Value.  On `S¹ × S²` the class of the projection to the circle has norm `0`: a sphere is
dual to it. -/
theorem thurstonNormOfCohomologyClass_circle_prod_sphere
    (x₀ : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_circle_prod_sphere]

/-- Value.  On the 3-torus the class of the projection to the first circle has norm `0`: a
torus is dual to it. -/
theorem thurstonNormOfCohomologyClass_torus (x₀ : Circle × (Circle × Circle)) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_torus]

/-- Value.  On `S¹ × Σ_g`, with `Σ_g` the closed orientable surface of genus `g`, the class of
the projection to the circle has norm `2 g - 2` for `g ≥ 1` and `0` for `g = 0`: the fibre
`Σ_g` is dual to it and no dual surface is simpler. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard (g : ℕ) (x₀ : Circle × standard g) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) =
        ((2 * g - 2 : ℕ) : ℕ∞) := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_circle_prod_standard]

/-- Value.  On `S¹ × Σ_2` the class of the projection has norm `2`. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard_two (x₀ : Circle × standard 2) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 2 :=
  thurstonNormOfCohomologyClass_circle_prod_standard 2 x₀

/-- Value.  On `S¹ × Σ_3` the class of the projection has norm `4`. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard_three (x₀ : Circle × standard 3) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 4 :=
  thurstonNormOfCohomologyClass_circle_prod_standard 3 x₀

/-- Property.  On `S¹ × Σ_g` the class of the projection has norm zero exactly for the sphere
and the torus. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard_eq_zero_iff (g : ℕ)
    (x₀ : Circle × standard g) :
    thurstonNormOfCohomologyClass
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) = 0 ↔
        g ≤ 1 := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom,
    thurstonNormOfHom_circle_prod_standard_eq_zero_iff]

/-- Non-example.  In `S¹ × Σ_2` no surface of complexity less than `2` is dual to the class of
the projection; a torus or a sphere, for instance, is not. -/
theorem not_isDualSurface_circle_prod_standard_two (x₀ : Circle × standard 2)
    (S : Set (Circle × standard 2)) (c : ℕ) (hc : HasChiMinus S c) (hc2 : c < 2) :
    ¬ IsDualSurface
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) S := by
  intro hS
  have hle := thurstonNormOfCohomologyClass_le hS hc
  rw [thurstonNormOfCohomologyClass_circle_prod_standard_two] at hle
  have h2 : 2 ≤ c := by exact_mod_cast hle
  omega

/-- Value.  On `S¹ × Σ_g` the `n`-th multiple of the class of the projection has norm
`n (2 g - 2)`. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard_pow (g n : ℕ)
    (x₀ : Circle × standard g) :
    thurstonNormOfCohomologyClass
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n) =
        ((n * (2 * g - 2) : ℕ) : ℕ∞) := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom,
    thurstonNormOfHom_circle_prod_standard_pow]

/-- Value.  On `S¹ × Σ_2` twice the class of the projection has norm `4`: two parallel copies
of the surface of genus two. -/
theorem thurstonNormOfCohomologyClass_circle_prod_standard_two_sq (x₀ : Circle × standard 2) :
    thurstonNormOfCohomologyClass
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ 2) = 4 :=
  thurstonNormOfCohomologyClass_circle_prod_standard_pow 2 2 x₀

/-- Value.  On the circle every nontrivial class has norm `⊤`: no subset of the circle is a
compact surface dual to it. -/
theorem thurstonNormOfCohomologyClass_circle_eq_top (z : Circle)
    (φ : FundamentalGroup Circle z →* Multiplicative ℤ) (hφ : φ ≠ 1) :
    thurstonNormOfCohomologyClass φ = ⊤ := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_circle_eq_top z φ hφ]

/-! ### First properties -/

/-- Link with `Topology.FibersOverCircle`.  A fibred class has norm at most the complexity of
the fibre: if `f` is a locally trivial map to the circle inducing `φ` whose fibre over `p` is a
compact surface of complexity `c`, then `‖φ‖ ≤ c`. -/
theorem thurstonNormOfCohomologyClass_le_of_fibration
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (p : Circle) {c : ℕ} (hc : HasChiMinus (f ⁻¹' {p}) c) :
    thurstonNormOfCohomologyClass φ ≤ c := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom]
  exact thurstonNormOfHom_le_of_fibration f hf hφ p hc

/-- Property.  The norm is symmetric: `‖-φ‖ = ‖φ‖`. -/
theorem thurstonNormOfCohomologyClass_inv (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfCohomologyClass φ⁻¹ = thurstonNormOfCohomologyClass φ := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom,
    thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_inv]

/-- Property.  The norm is linear along rays: `‖n φ‖ = n ‖φ‖` on a path-connected and locally
path-connected space. -/
theorem thurstonNormOfCohomologyClass_pow [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    thurstonNormOfCohomologyClass (φ ^ n) = n * thurstonNormOfCohomologyClass φ := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom,
    thurstonNormOfCohomologyClass_eq_thurstonNormOfHom, thurstonNormOfHom_pow]

/-- Property.  The triangle inequality along a ray, where it is an equality:
`‖m φ + n φ‖ = ‖m φ‖ + ‖n φ‖` on a path-connected and locally path-connected space. -/
theorem thurstonNormOfCohomologyClass_pow_mul_pow [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (m n : ℕ) :
    thurstonNormOfCohomologyClass (φ ^ m * φ ^ n) =
      thurstonNormOfCohomologyClass (φ ^ m) + thurstonNormOfCohomologyClass (φ ^ n) := by
  rw [← pow_add, thurstonNormOfCohomologyClass_pow, thurstonNormOfCohomologyClass_pow,
    thurstonNormOfCohomologyClass_pow, Nat.cast_add, add_mul]

/-- Property.  The triangle inequality for a class and its inverse: `‖φ - φ‖ ≤ ‖φ‖ + ‖-φ‖`, the
left side being `0`. -/
theorem thurstonNormOfCohomologyClass_mul_inv_le
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfCohomologyClass (φ * φ⁻¹) ≤
      thurstonNormOfCohomologyClass φ + thurstonNormOfCohomologyClass φ⁻¹ := by
  rw [mul_inv_cancel, thurstonNormOfCohomologyClass_one]
  exact bot_le

/-! ### The norm on second homology -/

/-- Link with `Manifold3.thurstonNorm`, the Thurston norm on the second homology group.  In
`S¹ × S²` the sphere `{1} × S²` carries a class `α` of `H₂` and is dual to the class of the
projection to the circle, and the norms of the two classes agree. -/
theorem exists_thurstonNorm_eq_thurstonNormOfCohomologyClass
    (x₀ : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) :
    ∃ α, AlgebraicTopology.IsSurfaceClass
        {y : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} | y.1 = 1} α ∧
      IsDualSurface
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
        {y : Circle × ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} | y.1 = 1} ∧
      thurstonNorm α = thurstonNormOfCohomologyClass
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
  rw [thurstonNormOfCohomologyClass_eq_thurstonNormOfHom]
  exact exists_thurstonNorm_eq_thurstonNormOfHom x₀

/-- Link with `Manifold3.thurstonNorm`.  A dual surface without boundary that carries a class
`α` of `H₂` is one of the surfaces over which the norm of `α` is minimised, so its complexity
bounds both norms. -/
theorem thurstonNorm_le_and_thurstonNormOfCohomologyClass_le
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N} {c : ℕ}
    {α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)}
    (h : IsDualSurface φ S)
    (hS : ∀ y : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    (hα : AlgebraicTopology.IsSurfaceClass S α) (hc : HasChiMinus S c) :
    thurstonNorm α ≤ c ∧ thurstonNormOfCohomologyClass φ ≤ c :=
  ⟨(thurstonNorm_le_of_isDualSurface h hS hα hc).1, thurstonNormOfCohomologyClass_le h hc⟩

end Manifold3.ThurstonNormOfCohomologyClassSanity
