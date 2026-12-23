import Canon.Topology.FibersOverCircle
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.ThurstonNormOfHom
import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold.Orientation
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.CircleFibration.Boundary
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.TwistedAlexander.FibredOrder
import Canon.Lemmas.TwistedAlexander.IndexCount
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Surface bundles over the circle have monic twisted Alexander polynomials

Let `N` be a compact connected oriented 3-manifold whose boundary is empty or a union of tori,
other than `S¹ × S²` and `S¹ × D²`, and let `φ : π₁(N) → ℤ` be a non-trivial class induced by a
locally trivial map `f : N → S¹` whose fibre is a compact orientable surface.  Then for every
surjection `α` of `π₁(N)` onto a finite group `G` the twisted Alexander polynomial of
`(N, φ, α)` is monic of breadth `|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`
(`TwistedAlexanderB.isMonic_and_breadth_of_surface_bundle`).

The fibre has `div φ` components, which the monodromy permutes, so they have one type `(g, n)`;
the component `C` of the base point has `π₁(C) = ker φ`.  The Thurston norm of `φ` is
`div φ · χ₋(g, n)`: the fibre is a dual surface, and no dual surface is simpler.  By Shapiro's
lemma the twisted Alexander module is the first homology of the kernel of `α` with coefficients
in `ℤ[t^{±1}]`, which is free over `ℤ` of rank `div φ_α` times the rank of the first homology of
the covering of `C` of degree `|α(ker φ)|`; that rank is given by the Euler characteristic.  The
sphere and the disc are excluded since their bundles are `S¹ × S²` and `S¹ × D²`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Bundle

namespace TwistedAlexanderB

/-- The arithmetic of the degree formula.  Let `m dα = |G| d`, let `(g, n)` be the type of a
surface other than the sphere and the disc, and let `r` be the rank of the first homology of its
connected covering of degree `m`.  Then `dα r = |G| (d χ₋(g, n)) + (1 + b₃) dα`, where `b₃` is `1`
if `n = 0` and `0` otherwise. -/
theorem breadth_arithmetic {m dα cG d g n r : ℕ} (hcount : m * dα = cG * d)
    (h00 : ¬ (g = 0 ∧ n = 0)) (h01 : ¬ (g = 0 ∧ n = 1))
    (hpos : 0 < n → r + 2 * m = m * (2 * g + n) + 1)
    (hzero : n = 0 → r + 2 * m = 2 * g * m + 2) :
    dα * r = cG * (d * Surface.chiMinusOfType g n) + (1 + if n = 0 then 1 else 0) * dα := by
  rw [← mul_assoc, ← hcount, Surface.chiMinusOfType]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hz := hzero hn
    subst hn
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hr : r = m * (2 * g') + 2 := by nlinarith
    rw [hr, if_pos rfl]
    have : 2 * (g' + 1) + 0 - 2 = 2 * g' := by omega
    rw [this]
    ring
  · have hp := hpos hn
    have hgn : 2 ≤ 2 * g + n := by
      by_contra hlt
      exact h01 ⟨by omega, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, 2 * g + n = s + 2 := ⟨2 * g + n - 2, by omega⟩
    have hr : r = m * s + 1 := by rw [hs] at hp; nlinarith
    rw [hr, if_neg hn.ne', hs]
    have : s + 2 - 2 = s := by omega
    rw [this]
    ring

/-- **Surface bundles over the circle have monic twisted Alexander polynomials of the expected
degree** (Friedl–Vidussi).  Let `N` be a compact connected oriented 3-manifold whose boundary is
the union of `k` tori, homeomorphic neither to `S¹ × S²` nor to `S¹ × D²`, and let `φ` be a
non-trivial class induced by a locally trivial map `f : N → S¹` whose fibre over `f x₀` is a
compact orientable surface.  Then for every surjection `α` of `π₁(N, x₀)` onto a finite group `G`
the twisted Alexander polynomial of `(N, φ, α)` has a representative that is monic of breadth
`|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`. -/
theorem isMonic_and_breadth_of_surface_bundle
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (hS2 : ¬ Nonempty (N ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hD2 : ¬ Nonempty (N ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (f : C(N, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hsurf : ∃ c, Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c)
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) :
    ∃ Δ : LaurentPolynomial ℤ,
      IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * Manifold3.thurstonNormOfHom φ +
          ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
            (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  -- the fibre: `div φ` components of one type `(g, n)`, permuted by the monodromy
  obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, hopen, htrans⟩ :=
    Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfφ hφ
  have htrans' : ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}),
      e y ∈ connectedComponent z := fun y z =>
    let ⟨j, hj⟩ := htrans y z
    ⟨h ^ j, hj⟩
  obtain ⟨g, n, hC, hchi⟩ :=
    Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus f hcard htrans' hsurf
  -- the excluded fibres: the sphere and the disc
  have h00 : ¬ (g = 0 ∧ n = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hS2 (Topology.CircleBundle.nonempty_homeomorph_circle_prod_sphere o f hf x₀ hC)
  have h01 : ¬ (g = 0 ∧ n = 1) := by
    rintro ⟨rfl, rfl⟩
    exact hD2 (Topology.CircleBundle.nonempty_homeomorph_circle_prod_closedBall hbd f hf x₀ hC)
  -- the Thurston norm is the complexity of the fibre
  have hnorm : Manifold3.thurstonNormOfHom φ =
      ((φ.divisibility * Surface.chiMinusOfType g n : ℕ) : ℕ∞) := by
    refine le_antisymm
      (Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hfφ hchi) ?_
    refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact_mod_cast Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface
      x₀ φ f hf hfφ hcard hopen htrans'
      hC hS hc
  -- the fundamental group of the component of the base point is the kernel of `φ`
  obtain ⟨hinj, hrange⟩ :=
    Topology.CircleBundle.injective_map_component_and_range_eq_ker f hΦ hfφ
  set ι := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), N))
    ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩ with hι
  obtain ⟨hidx, ⟨e⟩⟩ := index_ker_comp_and_nonempty_mulEquiv φ α ι hinj hrange
  -- the covering of the component that belongs to the kernel of `α`
  have hcardQ : Nat.card ↥(α.comp ι).range = Nat.card ↥(φ.ker.map α) := by
    rw [MonoidHom.range_comp, hrange]
  obtain ⟨r, ⟨a⟩, hpos, hzero⟩ := hC.exists_addEquiv_abelianization_ker _
    (α.comp ι).rangeRestrict (α.comp ι).rangeRestrict_surjective
  rw [hcardQ] at hpos hzero
  let e' : (Fin r → ℤ) ≃ₗ[ℤ] Additive (Abelianization ↥(φ.comp α.ker.subtype).ker) :=
    (a.symm.trans (MulEquiv.toAdditive (((MulEquiv.subgroupCongr
      (α.comp ι).ker_rangeRestrict).trans e).abelianizationCongr))).toIntLinearEquiv
  have : Module.Free ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) :=
    Module.Free.of_equiv e'
  have : Module.Finite ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) :=
    Module.Finite.equiv e'
  have hrank : Module.finrank ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) = r := by
    rw [← e'.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  -- the polynomial
  obtain ⟨Δ, hΔ, hmon, hbr⟩ := exists_isGroupPolynomial_isMonic_breadth φ hφ α hα
  refine ⟨Δ, (isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).2 hΔ, hmon, ?_⟩
  have hcount := card_map_ker_mul_divisibility φ hφ α hα
  have hmap : ∀ t : ℕ, WithBot.map (Nat.cast : ℕ → ℕ∞) (t : WithBot ℕ) = ((t : ℕ∞) : WithBot ℕ∞) :=
    fun t => rfl
  rw [hbr, hnorm, hrank, hmap]
  -- the third Betti number
  have hb : (AlgebraicTopology.bettiNumber 3 N).toNat = if n = 0 then 1 else 0 := by
    split_ifs with hn
    · exact Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty o
        ((Manifold3.boundary_eq_empty_iff_of_isOfType f hf x₀ hC).2 hn)
    · exact Manifold3.toNat_bettiNumber_three_of_boundary_nonempty
        (Set.nonempty_iff_ne_empty.2 fun he =>
          hn ((Manifold3.boundary_eq_empty_iff_of_isOfType f hf x₀ hC).1 he))
  rw [hb]
  exact_mod_cast congrArg (fun t : ℕ => ((t : ℕ∞) : WithBot ℕ∞))
    (breadth_arithmetic hcount h00 h01 hpos hzero)

end TwistedAlexanderB
