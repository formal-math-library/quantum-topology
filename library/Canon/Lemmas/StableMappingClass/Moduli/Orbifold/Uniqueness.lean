/-
Uniqueness of the integral over a compact orbifold.
-/
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# Uniqueness of the integral

At the centre of an open embedding of the ball some cocycle supported at the point is `1` on a
positive simplex.  A compact orbifold has finitely many path components, all open, and such point
classes, one in every component, pair with the classes of degree zero by an invertible diagonal
matrix.  As the pairing is perfect they span the cohomology of top degree, so a functional
vanishing off that degree is the integral as soon as it counts points in every open set like it.

## Main results

* `StableMappingClass.Moduli.exists_cocycle_eq_one`: a chain detected by a cocycle.
* `IsOrbifoldAtlas.exists_pointCocycle`: the cocycle at a point.
* `IsOrbifoldAtlas.eq_integral`: uniqueness.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Local

/-- **A chain detected by a cocycle.**  If no multiple of a chain is homologous to zero relative to
`S`, some cocycle vanishing on `S` has the value `1` on it. -/
theorem exists_cocycle_eq_one {X : Type u} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {z : singularChain X n} (hz : ∀ a : ℤ, HomologousRel S (a • z) 0 → a = 0) :
    ∃ u : singularCochain X ℂ n, singularCoboundary ℂ X ℂ n u = 0 ∧ IsVanishingOn u S ∧
      Finsupp.linearCombination ℤ u z = 1 := by
  let D : singularChain X (n + 1) →ₗ[ℤ] singularChain X n := singularChainBoundary X (n + 1)
  let T : (ℤ × singularChainsIn X S n) × singularChain X (n + 1) →ₗ[ℤ] singularChain X n :=
    ((LinearMap.id.smulRight z).coprod (singularChainsIn X S n).subtype).coprod D
  let F : (ℤ × singularChainsIn X S n) × singularChain X (n + 1) →ₗ[ℤ] ℂ :=
    (Int.castAddHom ℂ).toIntLinearMap.comp ((LinearMap.fst ℤ ℤ _).comp (LinearMap.fst ℤ _ _))
  obtain ⟨l, hl⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℂ) T F (by
      rintro ⟨⟨a, v⟩, w⟩ hw
      rw [LinearMap.mem_ker] at hw
      change a • z + (v : singularChain X n) + D w = 0 at hw
      have ha : a = 0 := hz a ⟨w, v, v.2, by
        change D w = _
        rw [eq_neg_of_add_eq_zero_right hw]
        abel⟩
      simp [LinearMap.mem_ker, F, ha])
  refine ⟨cochainOfLinearMap l, funext fun ρ => ?_, fun ρ hρ => ?_, ?_⟩
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    simpa [T, F, D] using LinearMap.congr_fun hl (0, Finsupp.single ρ 1)
  · simpa [T, F, cochainOfLinearMap] using LinearMap.congr_fun hl
      ((0, ⟨Finsupp.single ρ 1, single_mem_singularChainsIn_of_forall_mem ρ hρ 1⟩), 0)
  · rw [linearCombination_cochainOfLinearMap]
    simpa [T, F] using LinearMap.congr_fun hl ((1, 0), 0)

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]

/-- A positive simplex at the centre of an open embedding of the ball has the value `1` on some
cocycle supported at the centre. -/
theorem exists_cocycle_ballSimplex (hd : d ≠ 0) {φ : Metric.ball (0 : Fin d → ℂ) 1 → X}
    (hφ : IsOpenEmbedding φ) {σ : C(stdSimplex ℝ (Fin (2 * d + 1)), (ballChart φ hφ).source)}
    (hσ : (ballChart φ hφ).orientation (Finsupp.single (SingularSimplex.ofMap σ) 1)
      ⟨0, (ballChart φ hφ).zero_mem⟩) :
    ∃ u : singularCochain X ℂ (2 * d), singularCoboundary ℂ X ℂ (2 * d) u = 0 ∧
      IsVanishingOn u {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ ∧
      u (SingularSimplex.ofMap ((ballChart φ hφ).map.comp σ)) = 1 := by
  let e := ballChart φ hφ
  have he : IsOpenEmbedding e.map :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap e.map.continuous
      (fun a b hab => hφ.injective
        (((ballChart_map hφ a).symm.trans hab).trans (ballChart_map hφ b))) e.isOpenMap_map
  have hy : e.map '' {⟨0, e.zero_mem⟩} = {φ ⟨0, Metric.mem_ball_self one_pos⟩} := by
    rw [image_singleton]
    exact congrArg _ (ballChart_map hφ ⟨0, Metric.mem_ball_self one_pos⟩)
  obtain ⟨u, hu, hu0, hu1⟩ := exists_cocycle_eq_one (S := {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ)
    (z := Finsupp.single (SingularSimplex.ofMap (e.map.comp σ)) (1 : ℤ)) fun a ha =>
      e.isOrientation_orientation.eq_zero_of_homologousRel_zsmul (show 2 * d ≠ 0 by omega) hσ
        (homologousRel_compl_of_singularChainPush he (by rw [hy]; exact isClosed_singleton) (by
          rw [hy, map_zsmul, singularChainPush_single]
          exact ha))
  exact ⟨u, hu, hu0, by rwa [Finsupp.linearCombination_single, one_smul] at hu1⟩

end Local

variable {X : Type u} [TopologicalSpace X]

namespace IsOrbifoldAtlas

variable {d : ℕ} {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- A point is joined to every point of the target of its chart. -/
theorem joined_of_mem_target (h : IsOrbifoldAtlas weight chart) {x y : X}
    (hy : y ∈ (chart x).target) : Joined x y :=
  ((((chart x).convex_source.isPathConnected ⟨0, (chart x).zero_mem⟩).image'
    (chart x).continuousOn).joinedIn x ⟨0, (chart x).zero_mem, h.apply_zero x⟩ y hy).joined

/-- The path components of a compact orbifold are open and finite in number. -/
theorem finite_zerothHomotopy [CompactSpace X] (h : IsOrbifoldAtlas weight chart) :
    Finite (ZerothHomotopy X) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (chart x).target)
    (fun x => (chart x).isOpen_target)
    fun x _ => mem_iUnion.2 ⟨x, 0, (chart x).zero_mem, h.apply_zero x⟩
  refine Finite.of_surjective (fun x : s => ZerothHomotopy.mk (x : X)) fun q => ?_
  induction q with
  | mk y =>
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    exact ⟨⟨x, hx⟩, Quotient.sound (h.joined_of_mem_target hy)⟩

/-- The path components of an orbifold are open. -/
theorem isOpen_pathComponent (h : IsOrbifoldAtlas weight chart) (x : X) :
    IsOpen (pathComponent x) :=
  isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset
    ((chart y).isOpen_target.mem_nhds ⟨0, (chart y).zero_mem, h.apply_zero y⟩)
    fun _ hz => Joined.trans hy (h.joined_of_mem_target hz)

variable [T2Space X] [CompactSpace X]

/-- **The cocycle at a point**: supported at the centre of an open embedding of the ball, with
the value `1` on a positive simplex. -/
theorem exists_pointCocycle (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : IsOpenEmbedding φ)
    {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : ModuliIntersectionData.IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌}
    (hs : ModuliIntersectionData.IsAffineSimplex φ p s) :
    ∃ u : singularCocyclesB ℂ X ℂ (2 * d),
      u.1 ∈ relativeCochains ℂ X ℂ {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ (2 * d) ∧
        u.1 s = 1 := by
  have := h.small
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  have : T2Space (Shrink.{0} X) := e.t2Space
  let E : C(X, Shrink.{0} X) := e
  let φ₀ : Metric.ball (0 : Fin d → ℂ) 1 → Shrink.{0} X := e ∘ φ
  have hφ₀ : IsOpenEmbedding φ₀ := e.isOpenEmbedding.comp hφ
  obtain ⟨σ, hσ, hor⟩ := exists_ballSimplex hφ₀ hp
  obtain ⟨u, hu, hur, hu1⟩ := exists_cocycle_ballSimplex hd _ hor
  refine ⟨⟨singularCochainTransport ℂ E (2 * d) u, singularCochainTransport_mem_singularCocyclesB E
    (mem_singularCocycles_iff.2 hu)⟩,
    mem_relativeCochains_iff_forall.2 fun τ hτ => hur _ fun t => ?_, ?_⟩
  · rw [SingularSimplex.toMap_ofMap]
    exact fun ht => hτ t (e.injective ht)
  · refine Eq.trans (congrArg u ?_) hu1
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    change e (SingularSimplex.toMap s t) = (ballChart φ₀ hφ₀).map (σ t)
    rw [toMap_eq_of_isAffineSimplex hs (fun t => σ t) hσ]
    exact (ballChart_map hφ₀ (σ t)).symm

/-- **Uniqueness of the integral.**  A functional which vanishes off the top degree and in every
non-empty open set counts some point with the same weight as the integral is the integral. -/
theorem eq_integral (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {J : ComplexCohomology X →ₗ[ℂ] ℂ}
    (hJ : ∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ 2 * d →
      J (ComplexCohomology.of k a) = 0)
    (hpts : ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ), IsOpenEmbedding φ ∧
        φ ⟨0, Metric.mem_ball_self one_pos⟩ ∈ O ∧ a ≠ 0 ∧
        ModuliIntersectionData.CountsPoint φ a J ∧
        ModuliIntersectionData.CountsPoint φ a h.integral) :
    J = h.integral := by
  classical
  have := h.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy X)
  -- one positive simplex around a counted point in every component
  have hcomp : ∀ q : ZerothHomotopy X, ∃ (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ),
      IsOpenEmbedding φ ∧ ZerothHomotopy.mk (φ ⟨0, Metric.mem_ball_self one_pos⟩) = q ∧ a ≠ 0 ∧
        ModuliIntersectionData.CountsPoint φ a J ∧
        ModuliIntersectionData.CountsPoint φ a h.integral := fun q => by
    induction q with
    | mk y =>
      obtain ⟨φ, a, hφ, hmem, ha, hcJ, hcI⟩ :=
        hpts _ (h.isOpen_pathComponent y) ⟨y, mem_pathComponent_self y⟩
      exact ⟨φ, a, hφ, Quotient.sound (Joined.symm hmem), ha, hcJ, hcI⟩
  choose φ a hφ hq ha hcJ hcI using hcomp
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero d
  choose s hs using fun q => exists_isAffineSimplex (φ := φ q) (hφ q).continuous hp
  choose u hu hu1 using fun q => h.exists_pointCocycle hd (hφ q) hp (hs q)
  -- the classes of degree zero of the components
  let ψ : ZerothHomotopy X → singularCocyclesB ℂ X ℂ 0 := fun q =>
    (singularCocyclesZeroEquiv ℂ X ℂ).symm (Pi.single q 1)
  have hval : ∀ r q, h.integral (ComplexCohomology.of 0 (Submodule.Quotient.mk (ψ r)) *
      ComplexCohomology.of (2 * d) (Submodule.Quotient.mk (u q))) * a q =
        if r = q then 1 else 0 := fun r q => by
    obtain ⟨w, hw, hmul⟩ := exists_of_mul_of_mk (zero_add (2 * d)) (ψ r) (u q)
    rw [hmul, hcI q p hp (s q) (hs q) w (by
      rw [hw]
      exact mem_relativeCochains_iff_isVanishingOn.2 (IsVanishingOn.cochainCupAux_right
        (LinearMap.mul ℂ ℂ) 0 (2 * d) (ψ r).1 (mem_relativeCochains_iff_isVanishingOn.1 (hu q)))),
      hw]
    have hv : (TopCat.toSSet.obj (TopCat.of X)).map (backFace (2 * d) (2 * d)).op (s q) = s q := by
      rw [show backFace (2 * d) (2 * d) = 𝟙 _ from simplexHom_ext_val _ _ fun i => by
        rw [backFace_val]
        have := i.isLt
        simp
        omega]
      simp
    simp only [cochainCupAux, LinearMap.mk₂_apply, LinearMap.mul_apply', hv, hu1, mul_one]
    have hjoin : ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv (X := TopCat.of X)
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 (2 * d)).op (s q))) = q := by
      refine Eq.trans ?_ (hq q)
      exact Quotient.sound (joined_of_isAffineSimplex (hφ q).continuous hp (hs q) _)
    change (Pi.single r (1 : ℂ) : ZerothHomotopy X → ℂ) (ZerothHomotopy.mk
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X) _)) = _
    rw [hjoin, Pi.single_apply]
    simp only [eq_comm]
  refine DirectSum.linearMap_ext ℂ fun k => LinearMap.ext fun c => ?_
  change J (ComplexCohomology.of k c) = h.integral (ComplexCohomology.of k c)
  by_cases hk : k = 2 * d
  · subst hk
    let lam : ZerothHomotopy X → ℂ := fun q => a q *
      h.integral (ComplexCohomology.of 0 (Submodule.Quotient.mk (ψ q)) *
        ComplexCohomology.of (2 * d) c)
    let P : ZerothHomotopy X → singularCohomologyB ℂ X ℂ (2 * d) := fun q =>
      Submodule.Quotient.mk (u q)
    have hc : c = ∑ q, lam q • P q := by
      rw [← sub_eq_zero]
      refine h.eq_zero_of_forall_integral_mul_eq_zero hd (zero_add (2 * d)) fun b => ?_
      let Λ : (ZerothHomotopy X → ℂ) →ₗ[ℂ] ℂ := h.integral ∘ₗ
        LinearMap.mulRight ℂ (ComplexCohomology.of (2 * d) (c - ∑ q, lam q • P q)) ∘ₗ
          ComplexCohomology.of 0 ∘ₗ (singularCohomologyZeroEquiv ℂ X ℂ).symm.toLinearMap
      suffices hΛ : Λ = 0 by
        have h1 := LinearMap.congr_fun hΛ (singularCohomologyZeroEquiv ℂ X ℂ b)
        simpa [Λ] using h1
      refine LinearMap.pi_ext fun r t => ?_
      rw [show (Pi.single r t : ZerothHomotopy X → ℂ) = t • Pi.single r (1 : ℂ) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, LinearMap.zero_apply]
      congr 1
      change h.integral (ComplexCohomology.of 0 (Submodule.Quotient.mk (ψ r)) *
        ComplexCohomology.of (2 * d) (c - ∑ q, lam q • P q)) = 0
      rw [map_sub, mul_sub, map_sub, map_sum, Finset.mul_sum, map_sum, Finset.sum_eq_single r]
      · rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul]
        have h1 := hval r r
        rw [if_pos rfl] at h1
        simp only [lam, P]
        linear_combination (-(h.integral (ComplexCohomology.of 0 (Submodule.Quotient.mk (ψ r)) *
          ComplexCohomology.of (2 * d) c))) * h1
      · intro q _ hne
        have h1 := hval r q
        rw [if_neg (Ne.symm hne), mul_eq_zero] at h1
        rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul]
        simp only [P]
        rw [h1.resolve_right (Nat.cast_ne_zero.2 (ha q)), mul_zero]
      · exact fun hr => absurd (Finset.mem_univ r) hr
    rw [hc, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, map_smul]
    refine congrArg _ (mul_right_cancel₀ (Nat.cast_ne_zero.2 (ha q) : (a q : ℂ) ≠ 0) ?_)
    exact (hcJ q p hp (s q) (hs q) (u q) (hu q)).trans (hcI q p hp (s q) (hs q) (u q) (hu q)).symm
  · rw [hJ k c hk, h.integral_of_ne hk]

end IsOrbifoldAtlas

end StableMappingClass.Moduli
