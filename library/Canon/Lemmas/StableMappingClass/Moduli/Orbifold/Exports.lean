/-
Integration over a compact complex orbifold.
-/
import Canon.Lemmas.SingularCohomology.RingMap
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Finite

/-!
# Integration over a compact orbifold

The integral over a compact complex orbifold with weights is the value on the fundamental cycle
divided by its multiplicity.  It vanishes off the top degree, counts points with the inverse of
their weights, pairs the cohomology in complementary degrees perfectly, and so has push forwards
of the unit class along continuous maps and integrals over finite products.

## Main definitions

* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral`: the integral.

## Main results

* `IsOrbifoldAtlas.integral_of_ne`, `IsOrbifoldAtlas.countsPoint_integral`: the normalisation.
* `IsOrbifoldAtlas.countsPoint_integral_of_branched`: the normalisation at branched points.
* `IsOrbifoldAtlas.exists_integral_mul_eq`, `IsOrbifoldAtlas.exists_supported_integral_mul_eq`:
  every cycle has a dual class, supported away from a closed set avoided by the cycle.
* `IsOrbifoldAtlas.eq_zero_of_forall_integral_mul_eq_zero`: the pairing is perfect.
* `IsOrbifoldAtlas.exists_isPushforward`: push forwards of the unit class.
* `IsOrbifoldAtlas.exists_integratesCrossProducts_integral`: integrals over products.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product of homogeneous classes is their cup product. -/
theorem of_mul_of_eq {k l : ℕ} (a : singularCohomologyB ℂ X ℂ k)
    (b : singularCohomologyB ℂ X ℂ l) :
    ComplexCohomology.of k a * ComplexCohomology.of l b =
      ComplexCohomology.of (k + l) (cupProductB (LinearMap.mul ℂ ℂ) a b) :=
  DirectSum.of_mul_of _ _

/-- The product of the classes of two cocycles is the class of their cup product. -/
theorem exists_of_mul_of_mk {k l n : ℕ} (hkl : k + l = n) (ψ : singularCocyclesB ℂ X ℂ k)
    (γ : singularCocyclesB ℂ X ℂ l) :
    ∃ w : singularCocyclesB ℂ X ℂ n, w.1 = cochainCupAux (LinearMap.mul ℂ ℂ) k l n ψ.1 γ.1 ∧
      ComplexCohomology.of k (Submodule.Quotient.mk ψ) *
        ComplexCohomology.of l (Submodule.Quotient.mk γ) =
          ComplexCohomology.of n (Submodule.Quotient.mk w) := by
  subst hkl
  exact ⟨⟨_, cochainCup_mem_singularCocycles _ ψ.2 γ.2⟩, rfl, of_mul_of_eq _ _⟩

/-- The value on a cycle of a product of classes of cocycles is that of the cup product. -/
theorem evalCycle_mul_of {n k l : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z = 0) (hkl : k + l = n) (ψ : singularCocyclesB ℂ X ℂ k)
    (γ : singularCocyclesB ℂ X ℂ l) :
    evalCycle z hz (ComplexCohomology.of k (Submodule.Quotient.mk ψ) *
        ComplexCohomology.of l (Submodule.Quotient.mk γ)) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) k l n ψ.1 γ.1) z := by
  subst hkl
  exact (congrArg (evalCycle z hz) (of_mul_of_eq _ _)).trans
    (evalCycle_of_mk z hz ⟨_, cochainCup_mem_singularCocycles _ ψ.2 γ.2⟩)

/-- A product of homogeneous classes of the wrong total degree has the value zero. -/
theorem evalCycle_mul_of_ne {n k l : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z = 0) (hkl : k + l ≠ n) (a : singularCohomologyB ℂ X ℂ k)
    (b : singularCohomologyB ℂ X ℂ l) :
    evalCycle z hz (ComplexCohomology.of k a * ComplexCohomology.of l b) = 0 := by
  rw [of_mul_of_eq, evalCycle_of_ne z hz hkl]

/-- Homogeneous classes commute up to sign. -/
theorem of_mul_of_comm {k l : ℕ} (a : singularCohomologyB ℂ X ℂ k)
    (b : singularCohomologyB ℂ X ℂ l) :
    ComplexCohomology.of k a * ComplexCohomology.of l b =
      (-1 : ℤ) ^ (k * l) • (ComplexCohomology.of l b * ComplexCohomology.of k a) := by
  have hf : (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ :=
    LinearMap.ext₂ fun x y => mul_comm y x
  have key := gradedMonoid_mk_cupProductB_comm (LinearMap.mul ℂ ℂ) a b
  rw [hf] at key
  rw [ComplexCohomology.of, ComplexCohomology.of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
    DirectSum.of_mul_of, DirectSum.of_mul_of, ← map_zsmul]
  exact DirectSum.of_eq_of_gradedMonoid_eq key

namespace IsOrbifoldAtlas

variable {d d' : ℕ} {weight : X → ℕ} {chart : X → OrbifoldChart d X} {weight' : Y → ℕ}
  {chart' : Y → OrbifoldChart d' Y} [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

/-- The **fundamental cycle** of a compact orbifold atlas, with its multiplicity. -/
def fundamentalCycle (h : IsOrbifoldAtlas weight chart) : singularChain X (2 * d) × ℤ :=
  h.exists_isIntegrationCycle.choose

/-- The fundamental cycle is an integration cycle. -/
theorem isIntegrationCycle (h : IsOrbifoldAtlas weight chart) :
    IsIntegrationCycle weight chart h.fundamentalCycle.1 h.fundamentalCycle.2 :=
  h.exists_isIntegrationCycle.choose_spec

/-- **Integration over a compact orbifold.** -/
def integral (h : IsOrbifoldAtlas weight chart) : ComplexCohomology X →ₗ[ℂ] ℂ :=
  (h.fundamentalCycle.2 : ℂ)⁻¹ • evalCycle h.fundamentalCycle.1
    h.isIntegrationCycle.boundary_eq_zero

/-- The integral vanishes off the top degree. -/
theorem integral_of_ne (h : IsOrbifoldAtlas weight chart) {k : ℕ} (hk : k ≠ 2 * d)
    (a : singularCohomologyB ℂ X ℂ k) : h.integral (ComplexCohomology.of k a) = 0 := by
  rw [integral, LinearMap.smul_apply, evalCycle_of_ne _ _ hk, smul_zero]

/-- The integral of a product of classes of complementary degrees. -/
theorem integral_mul_of (h : IsOrbifoldAtlas weight chart) {k l : ℕ} (hkl : k + l = 2 * d)
    (ψ : singularCocyclesB ℂ X ℂ k) (γ : singularCocyclesB ℂ X ℂ l) :
    h.integral (ComplexCohomology.of k (Submodule.Quotient.mk ψ) *
        ComplexCohomology.of l (Submodule.Quotient.mk γ)) =
      (h.fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℂ ℂ) k l (2 * d) ψ.1 γ.1) h.fundamentalCycle.1 := by
  rw [integral, LinearMap.smul_apply, evalCycle_mul_of _ _ hkl, smul_eq_mul]

/-- **The integral counts points with the inverse of their weights**, at the open embeddings of
the ball with a holomorphic lift into the chart at their centre. -/
theorem countsPoint_integral (h : IsOrbifoldAtlas weight chart)
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : IsOpenEmbedding φ) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (h0 : (0 : Fin d → ℂ) ∈ U) (hUb : U ⊆ Metric.ball 0 1)
    {f : (Fin d → ℂ) → (Fin d → ℂ)} (hf : DifferentiableOn ℂ f U)
    (hfs : MapsTo f U (chart (φ ⟨0, Metric.mem_ball_self one_pos⟩)).source)
    (heq : ∀ b (hb : b ∈ U),
      (chart (φ ⟨0, Metric.mem_ball_self one_pos⟩)).toFun (f b) = φ ⟨b, hUb hb⟩) :
    ModuliIntersectionData.CountsPoint φ (weight (φ ⟨0, Metric.mem_ball_self one_pos⟩))
      h.integral := fun p hp s hs u hu => by
  have h1 := h.isIntegrationCycle.counts_point φ hφ U hUb hU h0 f hf hfs heq p hp s hs u.1 u.2 hu
  have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
  rw [integral, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul, mul_comm _ (weight _ : ℂ),
    mul_left_comm, h1, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

/-- **The integral counts branched points**: a map of the ball taking the value at `0` only there,
with sheets of total multiplicity `a` near that value, counts the point with the inverse of `a`.
-/
theorem countsPoint_integral_of_branched (h : IsOrbifoldAtlas weight chart)
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : Continuous φ)
    (hfib : ∀ b, φ b = φ ⟨0, Metric.mem_ball_self one_pos⟩ → (b : Fin d → ℂ) = 0) {a : ℕ}
    (ha : HasSheets weight chart φ a) :
    ModuliIntersectionData.CountsPoint φ a h.integral := fun p hp s hs u hu => by
  have h1 := h.isIntegrationCycle.counts_branched ⟨φ, hφ⟩ hfib a ha p hp s hs u.1 u.2 hu
  have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
  rw [integral, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul, mul_comm _ (a : ℂ),
    mul_left_comm, h1, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

/-- **Duality with supports**: a cycle avoiding a closed set `S` has a dual cocycle which
vanishes near `S`. -/
theorem exists_supported_integral_mul_eq (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) {k l : ℕ}
    (hkl : k + l = 2 * d) {S : Set X} (hS : IsClosed S) {w : singularChain X l}
    (hwS : w ∈ singularChainsIn X Sᶜ l) (hw : singularChainBoundary X l w = 0) :
    ∃ ψ : singularCocyclesB ℂ X ℂ k, (∃ V, IsOpen V ∧ S ⊆ V ∧ IsVanishingOn ψ.1 V) ∧
      ∀ γ : singularCocyclesB ℂ X ℂ l,
        h.integral (ComplexCohomology.of k (Submodule.Quotient.mk ψ) *
            ComplexCohomology.of l (Submodule.Quotient.mk γ)) =
          Finsupp.linearCombination ℤ γ.1 w := by
  obtain ⟨ψ, hψ, ⟨V, hV, hSV, hψV⟩, hdual⟩ :=
    h.isIntegrationCycle.exists_dual hd k l (by omega) S hS w hwS hw
  have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
  refine ⟨((-1 : ℂ) ^ (k * l) * h.fundamentalCycle.2) • ⟨ψ, hψ⟩,
    ⟨V, hV, hSV, hψV.smul _⟩, fun γ => ?_⟩
  refine (congrArg h.integral (of_mul_of_comm _ _)).trans ?_
  rw [map_zsmul, h.integral_mul_of (by omega), Submodule.coe_smul, map_smul,
    linearCombination_smul_cochain, hdual _ γ.2, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, smul_eq_mul]
  rcases neg_one_pow_eq_or ℂ (k * l) with h1 | h1 <;> rw [h1] <;> field_simp

/-- **Duality**: every cycle has a dual class. -/
theorem exists_integral_mul_eq (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) {k l : ℕ}
    (hkl : k + l = 2 * d) {w : singularChain X l} (hw : singularChainBoundary X l w = 0) :
    ∃ c : singularCohomologyB ℂ X ℂ k, ∀ γ : singularCocyclesB ℂ X ℂ l,
      h.integral (ComplexCohomology.of k c * ComplexCohomology.of l (Submodule.Quotient.mk γ)) =
        Finsupp.linearCombination ℤ γ.1 w := by
  obtain ⟨ψ, -, hψ⟩ := h.exists_supported_integral_mul_eq hd hkl isClosed_empty
    ((mem_singularChainsIn_iff w).2 fun _ _ _ => by simp) hw
  exact ⟨_, hψ⟩

/-- **The pairing is perfect**: a class orthogonal to the complementary degree vanishes. -/
theorem eq_zero_of_forall_integral_mul_eq_zero (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {k l : ℕ} (hkl : k + l = 2 * d) {b : singularCohomologyB ℂ X ℂ l}
    (hb : ∀ a : singularCohomologyB ℂ X ℂ k,
      h.integral (ComplexCohomology.of k a * ComplexCohomology.of l b) = 0) : b = 0 := by
  obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundariesB_of_forall fun w hw => ?_)
  obtain ⟨c, hc⟩ := h.exists_integral_mul_eq hd hkl hw
  exact (hc γ).symm.trans (hb c)

/-- The pairing is perfect, in the other variable. -/
theorem eq_zero_of_forall_integral_mul_eq_zero' (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {k l : ℕ} (hkl : k + l = 2 * d) {b : singularCohomologyB ℂ X ℂ k}
    (hb : ∀ a : singularCohomologyB ℂ X ℂ l,
      h.integral (ComplexCohomology.of k b * ComplexCohomology.of l a) = 0) : b = 0 :=
  h.eq_zero_of_forall_integral_mul_eq_zero hd (add_comm l k ▸ hkl) fun a => by
    rw [of_mul_of_comm, map_zsmul, hb a, smul_zero]

/-- **Push forwards of the unit class** along continuous maps of compact orbifolds. -/
theorem exists_isPushforward (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') (s : C(X, Y)) {k : ℕ} (hk : 2 * d + k = 2 * d')
    (hd' : d' ≠ 0) :
    ∃ c : singularCohomologyB ℂ Y ℂ k, ModuliIntersectionData.IsPushforward s h.integral
      h'.integral 1 (ComplexCohomology.of k c) := by
  obtain ⟨c, hc⟩ := h'.exists_integral_mul_eq hd' (add_comm (2 * d) k ▸ hk)
    (w := singularChainPush (2 * d) s h.fundamentalCycle.1)
    (singularChainBoundary_push_eq_zero s h.isIntegrationCycle.boundary_eq_zero)
  refine ⟨(h.fundamentalCycle.2 : ℂ)⁻¹ • c, fun γ => ?_⟩
  rw [one_mul]
  conv_rhs => rw [integral, LinearMap.smul_apply, evalCycle_pullback]
  rw [map_smul, smul_mul_assoc, map_smul]
  congr 1
  induction γ using DirectSum.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | of l a =>
    rw [← DirectSum.lof_eq_of ℂ]
    by_cases hl : l = 2 * d
    · subst hl
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      exact (hc φ).trans (evalCycle_of_mk _ _ φ).symm
    · refine Eq.trans ?_ (evalCycle_of_ne _ _ hl a).symm
      rw [integral, LinearMap.smul_apply, evalCycle_mul_of_ne _ _ (by omega), smul_zero]

/-- **Integrals over finite products.** -/
theorem exists_integratesCrossProducts_integral {N : ℕ} {Z : Fin N → Type u}
    [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)] [∀ i, CompactSpace (Z i)] {e : Fin N → ℕ}
    {w : ∀ i, Z i → ℕ} {ch : ∀ i, Z i → OrbifoldChart (e i) (Z i)}
    (h : ∀ i, IsOrbifoldAtlas (w i) (ch i)) :
    ∃ P : ComplexCohomology (∀ i, Z i) →ₗ[ℂ] ℂ,
      ModuliIntersectionData.IntegratesCrossProducts (fun i => (h i).integral) P :=
  exists_integratesCrossProducts _ _ _ _

end IsOrbifoldAtlas

end StableMappingClass.Moduli
