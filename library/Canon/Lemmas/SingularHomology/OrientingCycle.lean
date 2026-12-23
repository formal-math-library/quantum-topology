import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SpherePointCocycle

/-!
# Fundamental cycles as orienting cycles

The real chain of a fundamental cycle of an oriented manifold, which may have a boundary, is an
orienting cycle of the manifold modulo its boundary.

## Main results

* `OrientingCycles.exists_orientingCycle_of_isFundamentalCycle`
-/

open AlgebraicTopology Manifold TopCat Module
open scoped Manifold

noncomputable section

namespace OrientingCycles

section Chains

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The real chain of an integral chain. -/
def realChain (z : singularChain X n) : (TopCat.of X).RealSingularChain n :=
  Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero z

/-- `realChain` is additive. -/
theorem realChain_add (z z' : singularChain X n) :
    realChain (z + z') = realChain z + realChain z' :=
  Finsupp.mapRange_add Int.cast_add z z'

/-- `realChain` commutes with integral multiples. -/
theorem realChain_zsmul (m : ℤ) (z : singularChain X n) :
    realChain (m • z) = m • realChain z := by
  ext σ
  simp [realChain]

/-- `realChain` is injective. -/
theorem realChain_injective : Function.Injective (realChain : singularChain X n → _) :=
  Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective

/-- An integral real chain is the real chain of an integral chain. -/
theorem exists_realChain_eq {c : (TopCat.of X).RealSingularChain n} (hc : IsIntegralChain c) :
    ∃ z : singularChain X n, realChain z = c := by
  choose m hm using hc
  refine ⟨Finsupp.onFinset c.support m fun σ h => ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, hm]
    exact_mod_cast h
  · ext σ
    simp [realChain, hm]

/-- The real chain of an integral chain is integral. -/
theorem isIntegralChain_realChain (z : singularChain X n) : IsIntegralChain (realChain z) :=
  fun σ => ⟨z σ, rfl⟩

/-- The boundary of the real chain is the real chain of the boundary. -/
theorem realSingularBoundary_realChain (b : singularChain X (n + 1)) :
    (TopCat.of X).realSingularBoundary n (realChain b) =
      realChain (singularChainBoundary X (n + 1) b) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    simp [realChain]
  | add f g hf hg => rw [realChain_add, map_add, map_add, realChain_add, hf, hg]
  | single σ m =>
    rw [realSingularBoundary, realChain, Finsupp.mapRange_single, Finsupp.linearCombination_single,
      singularChainBoundary]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finset.smul_sum]
    rw [show realChain _ = _ from map_sum (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    classical
    ext τ
    by_cases h : (TopCat.toSSet.obj (TopCat.of X)).δ i σ = τ
    · subst h
      simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne' h]

/-- The real chain of a chain carried by a subset. -/
theorem realChain_mem_chainsIn {S : Set X} {z : singularChain X n} :
    realChain z ∈ (TopCat.of X).chainsIn S n ↔ z ∈ singularChainsIn X S n := by
  rw [mem_singularChainsIn_iff, chainsIn, Finsupp.mem_supported]
  have h (σ) : σ ∈ (realChain z).support ↔ σ ∈ z.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact Int.cast_ne_zero
  constructor
  · intro H σ hσ t
    exact H ((h σ).2 hσ) ⟨t, rfl⟩
  · rintro H σ hσ _ ⟨t, rfl⟩
    exact H σ ((h σ).1 hσ) t

/-- A chain is carried by a subset if a non-zero multiple is. -/
theorem mem_singularChainsIn_of_zsmul_mem {S : Set X} {m : ℤ} (hm : m ≠ 0) {c : singularChain X n}
    (h : m • c ∈ singularChainsIn X S n) : c ∈ singularChainsIn X S n := by
  rw [mem_singularChainsIn_iff] at h ⊢
  refine fun σ hσ => h σ ?_
  rw [Finsupp.mem_support_iff] at hσ ⊢
  exact smul_ne_zero hm hσ

/-- The image of the real chain under a map. -/
theorem pushRealChain_realChain {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (z : singularChain X n) :
    TopCat.pushRealChain (TopCat.ofHom f) n (realChain z) = realChain (singularChainPush n f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [realChain]
  | add z z' h h' => rw [realChain_add, map_add, map_add, realChain_add, h, h']
  | single σ m =>
    rw [singularChainPush_single, realChain, realChain, Finsupp.mapRange_single,
      Finsupp.mapRange_single]
    exact Finsupp.mapDomain_single

/-- The value of a real cochain on the real chain of an integral chain. -/
theorem linearCombination_realChain (ρ : singularCochain X ℝ n) (z : singularChain X n) :
    Finsupp.linearCombination ℝ ρ (realChain z) = Finsupp.linearCombination ℤ ρ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp [realChain]
  | add f g hf hg => rw [realChain_add, map_add, map_add, hf, hg]
  | single σ m =>
    rw [realChain, Finsupp.mapRange_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, zsmul_eq_mul, smul_eq_mul]

/-- A real cocycle vanishes on the boundaries. -/
theorem linearCombination_realSingularBoundary {ρ : singularCochain X ℝ n}
    (hρ : singularCoboundary ℝ X ℝ n ρ = 0) (b : (TopCat.of X).RealSingularChain (n + 1)) :
    Finsupp.linearCombination ℝ ρ ((TopCat.of X).realSingularBoundary n b) = 0 := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single σ a =>
    have h : (Finsupp.single σ a : (TopCat.of X).RealSingularChain (n + 1)) =
        a • realChain (Finsupp.single σ 1 : singularChain X (n + 1)) := by
      rw [realChain, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, Int.cast_one,
        mul_one]
    rw [h, map_smul, map_smul, realSingularBoundary_realChain, linearCombination_realChain,
      IntersectionForm.linearCombination_singularChainBoundary_real, hρ]
    simp

end Chains

section FundamentalCycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Manifold.Orientation I M} {d : ℕ} {z : singularChain M (d + 1)}

/-- A chain that represents the orientation at an interior point is primitive there. -/
theorem ne_zsmul_add_of_isLocalCycleAt (hE : finrank ℝ E = d + 1) {x : M}
    (hx : I.IsInteriorPoint x) (hzx : IsLocalCycleAt o z x)
    (hz : singularChainBoundary M (d + 1) z ∈ singularChainsIn M {x}ᶜ d) {m : ℤ} (hm : 2 ≤ m)
    (w : singularChain M (d + 1)) (b : singularChain M (d + 1 + 1)) {e : singularChain M (d + 1)}
    (he : e ∈ singularChainsIn M {x}ᶜ (d + 1)) :
    singularChainBoundary M (d + 1 + 1) b ≠ z - m • w - e := by
  intro heq
  -- the boundary of `w` avoids `x`, so `w` is a multiple of the cycle at `x`
  have hw : singularChainBoundary M (d + 1) w ∈ singularChainsIn M {x}ᶜ d := by
    have hD : singularChainBoundary M (d + 1) e ∈ singularChainsIn M {x}ᶜ d :=
      singularChainBoundary_mem_singularChainsIn (n := d + 1) he
    have hb : singularChainBoundary M (d + 1) (z - m • w - e) = 0 :=
      heq ▸ singularChainBoundary_singularChainBoundary d b
    rw [map_sub, map_sub, map_zsmul, sub_eq_zero, sub_eq_iff_eq_add] at hb
    refine mem_singularChainsIn_of_zsmul_mem (m := m) (by omega) ?_
    rw [← sub_eq_iff_eq_add'.2 hb]
    exact Submodule.sub_mem _ hz hD
  obtain ⟨k, hk⟩ := IsLocalCycleAt.exists_homologousRel_zsmul hE hx hzx hw
  have h2 : HomologousRel {x}ᶜ ((m * k - 1) • z) 0 := by
    have h3 : HomologousRel {x}ᶜ (m • w) z := ⟨b, e, he, heq⟩
    have h4 := ((hk.zsmul m).trans h3).add (.refl {x}ᶜ (-z))
    rwa [add_neg_cancel, smul_smul, ← sub_eq_add_neg, show (m * k) • z - z = (m * k - 1) • z by
      rw [sub_smul, one_smul]] at h4
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hE hx hzx (fun h3 => ?_) h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : m * k = 1) with h4 | h4 <;> omega

/-- The real chain of a fundamental cycle is an orienting cycle. -/
theorem exists_orientingCycle_of_isFundamentalCycle (hz : IsFundamentalCycle o z) :
    ∃ F : (TopCat.of M).OrientingCycle (I.boundary M) (d + 1), F.cycle = realChain z := by
  have hint (x : M) (hx : x ∉ I.boundary M) : I.IsInteriorPoint x :=
    (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  refine ⟨{ cycle := realChain z
            mem_relativeCycles := ?_
            isIntegral := isIntegralChain_realChain z
            local_ne_zero := fun x hx hmem => ?_
            local_primitive := fun x hx m hm w e b hw hb he hex heq => ?_ }, rfl⟩
  · rw [TopCat.relativeCycles, Submodule.mem_comap, realSingularBoundary_realChain,
      realChain_mem_chainsIn]
    exact hz.2.1
  · obtain ⟨ρ, hρ, hv, h1⟩ := IsLocalCycleAt.exists_cocycle_isVanishingOn_compl_singleton hz.1
      (hint x hx) (hz.2.2 x (hint x hx))
    obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 hmem
    have h2 := congrArg (Finsupp.linearCombination ℝ ρ) hbe
    rw [map_add, linearCombination_realSingularBoundary hρ, linearCombination_realChain, h1,
      zero_add] at h2
    refine zero_ne_one (Eq.trans ?_ h2)
    rw [Finsupp.linearCombination_apply]
    exact (Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _
      (hv σ fun t => (Finsupp.mem_supported _ _).1 he hσ ⟨t, rfl⟩)).symm
  · obtain ⟨w, rfl⟩ := exists_realChain_eq hw
    obtain ⟨b, rfl⟩ := exists_realChain_eq hb
    obtain ⟨e, rfl⟩ := exists_realChain_eq he
    rw [realSingularBoundary_realChain, ← realChain_zsmul, ← realChain_add, ← realChain_add] at heq
    refine ne_zsmul_add_of_isLocalCycleAt hz.1 (hint x hx) (hz.2.2 x (hint x hx)) ?_ hm w b
      (realChain_mem_chainsIn.1 hex) ?_
    swap
    · rw [realChain_injective heq]
      abel
    refine singularChainsIn_mono ?_ _ hz.2.1
    rintro y hy rfl
    exact hx hy

end FundamentalCycle

end OrientingCycles
