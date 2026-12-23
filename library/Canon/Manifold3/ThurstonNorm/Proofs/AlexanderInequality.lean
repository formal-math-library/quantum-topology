/-
The Thurston seminorm bounds the spread of the Alexander polynomial when `b₁ ≥ 2`.
-/
import Canon.Lemmas.Alexander.McMullen.Inequality
import Canon.Manifold3.ThurstonNorm.Proofs.CyclicCoverRank
import Canon.Manifold3.ThurstonSeminorm

/-!
# The inequality of McMullen for rank at least two

Let `M` be a compact connected 3-manifold, `pr` a surjection of its group onto a free abelian
group `H` of rank at least two, `Δ` a common divisor of the first elementary ideal of a universal
target of crossed homomorphisms over `pr`, zero with the ideal, and `p` a seminorm extending the
Thurston norm.  Then `v h - v h' ≤ p (v ∘ pr)` for every real class `v` on `H` and all exponents
`h`, `h'` of `Δ`.

* `Manifold3.pullClass pr`: the map of real classes induced by `pr`.
* `Manifold3.sub_le_thurstonSeminorm`: the inequality.
-/

open scoped Manifold ContDiff

universe v

namespace Manifold3

variable {H : Type v} [AddCommGroup H]

/-- The map of real classes induced by a homomorphism of the fundamental group to `H`. -/
noncomputable def pullClass {X : Type*} [TopologicalSpace X] {x₀ : X}
    (pr : FundamentalGroup X x₀ →* Multiplicative H) :
    (H →+ ℝ) →ₗ[ℝ] RealFirstCohomology X x₀ where
  toFun w := w.comp (MonoidHom.toAdditiveLeft pr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The inequality for `b₁ ≥ 2`.** -/
theorem sub_le_thurstonSeminorm {x₀ : M} [Module.Free ℤ H] [Module.Finite ℤ H]
    (hH : 2 ≤ Module.finrank ℤ H) {pr : FundamentalGroup M x₀ →* Multiplicative H}
    (hpr : Function.Surjective pr) {A : Type*} [AddCommGroup A]
    [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : FundamentalGroup M x₀ → A}
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (N : Type) [AddCommGroup N] [_root_.Module (AddMonoidAlgebra ℤ H) N]
      (f : FundamentalGroup M x₀ → N),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] N, ∀ g, L (c g) = f g)
    {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) (AddMonoidAlgebra ℤ H))
    (P : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : B.elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hne : Δ ≠ 0 → B.elementaryIdeal 1 ≠ ⊥)
    {p : Seminorm ℝ (RealFirstCohomology M x₀)} (hp : IsThurstonSeminorm p)
    (v : H →+ ℝ) {h h' : H} (hh : h ∈ Δ.coeff.support) (hh' : h' ∈ Δ.coeff.support) :
    v h - v h' ≤ p (pullClass pr v) := by
  refine Alexander.McMullen.sub_le_seminorm_of_finrank_le hH hpr hc hspan huniv B P hP hker hΔ
    hne (p.comp (pullClass pr)) 2 (fun φ hφ hfin => ?_) v hh hh'
  obtain ⟨m, hm, hpm⟩ := hp (Alexander.McMullen.composite φ pr)
  have h1 := finrank_le_thurstonNormOfHom_add_two
    (Alexander.McMullen.composite_surjective hφ hpr)
  rw [hm] at h1
  have h2 : (p.comp (pullClass pr)) ((Int.castAddHom ℝ).comp φ) = (m : ℝ) := hpm
  rw [h2]
  exact_mod_cast h1

end Manifold3
