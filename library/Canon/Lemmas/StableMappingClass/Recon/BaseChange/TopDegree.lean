/-
Cocycles of the top degree with compact support in a connected open part of an orbifold.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The top degree with compact support

On a compact orbifold of dimension `d` a cocycle of degree `2 d` vanishing off a compact subset of
a path connected open set is, when its value on the fundamental cycle is zero, null relative to
the complement of that set: by duality on the open set each of its rational components pairs to
zero with the cocycles of degree zero, which are constants.

## Main results

* `StableMappingClass.Recon.exists_isOpen_joinedIn`: orbifolds are locally path connected.
* `StableMappingClass.Recon.killsRelCycles_of_joinedIn`: the detection.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {Z : Type u} [TopologicalSpace Z] {d : ℕ} {weight : Z → ℕ}
  {chart : Z → OrbifoldChart d Z}

/-- **Orbifolds are locally path connected**: a point of an open set has a neighbourhood whose
points are joined to it within the set. -/
theorem exists_isOpen_joinedIn (h : IsOrbifoldAtlas weight chart) {U : Set Z} (hU : IsOpen U)
    {x : Z} (hx : x ∈ U) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, JoinedIn U x y := by
  set c := chart x
  have hc0 : c.toFun 0 = x := h.apply_zero x
  have hpre : IsOpen (c.source ∩ c.toFun ⁻¹' U) :=
    c.continuousOn.isOpen_inter_preimage c.isOpen_source hU
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 hpre 0 ⟨c.zero_mem, by rw [mem_preimage, hc0]; exact hx⟩
  refine ⟨c.toFun '' Metric.ball 0 r,
    c.isOpen_image _ (fun v hv => (hball hv).1) Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self hr, hc0⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hp : IsPathConnected (c.toFun '' Metric.ball 0 r) :=
    ((convex_ball (0 : Fin d → ℂ) r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩).image'
      (c.continuousOn.mono fun v hv => (hball hv).1)
  exact (hp.joinedIn x ⟨0, Metric.mem_ball_self hr, hc0⟩ _ (mem_image_of_mem _ hv)).mono
    (image_subset_iff.2 fun v hv => (hball hv).2)

/-- The points joined to a point within an open set form an open set. -/
theorem isOpen_pathComponentIn (h : IsOrbifoldAtlas weight chart) {U : Set Z} (hU : IsOpen U)
    (x : Z) : IsOpen (pathComponentIn U x) :=
  isOpen_iff_mem_nhds.2 fun y (hy : JoinedIn U x y) => by
    obtain ⟨V, hV, hyV, hj⟩ := exists_isOpen_joinedIn h hU hy.target_mem
    exact Filter.mem_of_superset (hV.mem_nhds hyV) fun z hz => hy.trans (hj z hz)

/-- A cocycle of degree zero on an open set takes one value on points joined within it. -/
theorem apply_vertexAt_eq_of_joinedIn {W : Set Z} {ψ : singularCochain Z ℚ 0}
    (hψ : ψ ∈ cocyclesOn W 0) {x y : Z} (hxy : JoinedIn W x y) :
    ψ (SingularSimplex.vertexAt x) = ψ (SingularSimplex.vertexAt y) := by
  obtain ⟨p, hp⟩ := hxy
  have := mem_cocyclesOn.1 hψ (SingularSimplex.ofPath p) fun t => by
    rw [SingularSimplex.toMap_ofPath]
    exact hp _
  rw [singularCoboundary_zero_ofPath, sub_eq_zero] at this
  exact this.symm

/-- A coboundary with compact support in a set is zero on the chains with boundary off the set. -/
theorem linearCombination_eq_zero_of_mem_compactSupportCoboundaries {O : Set Z} {n : ℕ}
    {ψ : singularCochain Z ℚ n} (hψ : ψ ∈ compactSupportCoboundaries O n) {w : singularChain Z n}
    (hdw : singularChainBoundary Z n w ∈ singularChainsIn Z (univ \ O) (n - 1)) :
    Finsupp.linearCombination ℤ ψ w = 0 := by
  cases n with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero.1 hψ]
    simp
  | succ m =>
    obtain ⟨γ, hγ, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hψ
    obtain ⟨K, _, hKO, hγK⟩ := hγ
    rw [linearCombination_singularCoboundary_eq]
    rw [mem_singularChainsIn_iff] at hdw
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [hγK σ fun t ht => (hdw σ hσ t).2 (hKO ht), smul_zero]

variable [T2Space Z] [CompactSpace Z]

/-- **Detection of the top degree with compact support.** -/
theorem killsRelCycles_of_joinedIn (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {O : Set Z} (hO : IsOpen O) {x₀ : Z} (hjoin : ∀ y ∈ O, JoinedIn O x₀ y) {K : Set Z}
    (hK : IsCompact K) (hKO : K ⊆ O)
    {φ : singularCochain Z ℂ (2 * d)} (hφ : IsRelCocycleOn K univ φ)
    (h0 : Finsupp.linearCombination ℤ φ h.fundamentalCycle.1 = 0) :
    KillsRelCycles O univ φ := by
  set z := h.fundamentalCycle.1
  have hz : singularChainBoundary Z (2 * d) z = 0 := h.isIntegrationCycle.boundary_eq_zero
  have hdual := h.isIntegrationCycle.isCycleDualityOn hd O hO
  intro w hw hdw
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  rw [← linearCombination_comp_linearMap]
  set φf : singularCochain Z ℚ (2 * d) := f ∘ φ
  have hδ : singularCoboundary ℚ Z ℚ (2 * d) φf = 0 := by
    rw [singularCoboundary_comp_linearMap]
    funext σ
    rw [Function.comp_apply, hφ.2 σ fun _ => mem_univ _, map_zero]
    rfl
  have hsupp : φf ∈ compactSupportCocycles O (2 * d) :=
    mem_compactSupportCocycles.2 ⟨⟨K, hK, hKO, fun σ hσ => by
      show f (φ σ) = 0
      rw [hφ.1 σ fun t => ⟨mem_univ _, hσ t⟩, map_zero]⟩, hδ⟩
  have hmem : φf ∈ compactSupportCoboundaries O (2 * d) := by
    by_contra hne
    obtain ⟨l, hl, hl0⟩ := Submodule.exists_le_ker_of_notMem hne
    obtain ⟨ψ, hψ, hψl⟩ := hdual.exists_cyclePairing_eq (j := 0) (Nat.zero_add _) l hl0
    set t : ℚ := ψ (SingularSimplex.vertexAt x₀)
    have hconst : (constantCocycle ℚ Z t : singularCochain Z ℚ 0) ∈ cocyclesOn univ 0 :=
      mem_cocyclesOn.2 fun σ _ =>
        congrFun (mem_singularCocycles_iff.1 (constantCocycle ℚ Z t).2) σ
    have hcob : ψ - (constantCocycle ℚ Z t : singularCochain Z ℚ 0) ∈ coboundariesOn O 0 :=
      mem_coboundariesOn_zero.2 fun σ hσ => by
        obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
        rw [Pi.sub_apply, constantCocycle_apply, sub_eq_zero]
        exact (apply_vertexAt_eq_of_joinedIn hψ
          (hjoin y (by
            have hy := hσ default
            rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at hy))).symm
    have h1 := cyclePairing_sub_left hz hO (Nat.zero_add _) hψ
      (cocyclesOn_anti (subset_univ O) 0 hconst) hsupp
    rw [cyclePairing_eq_zero_of_mem_coboundariesOn hz hO (Nat.zero_add _) hcob hsupp, hψl _ hsupp,
      cyclePairing_eq_of_subset hz (Nat.zero_add _) hO isOpen_univ (subset_univ O) hconst hsupp,
      cyclePairing_univ hz (Nat.zero_add _) (constantCocycle ℚ Z t).2
        (mem_singularCocycles_iff.2 hδ)] at h1
    refine hl ?_
    have hval : Finsupp.linearCombination ℤ φf z = 0 := by
      rw [linearCombination_comp_linearMap, h0, map_zero]
    have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) 0 (2 * d) (2 * d)
        (constantCocycle ℚ Z t : singularCochain Z ℚ 0) φf = t • φf := funext fun σ => by
      rw [cochainCupAux_apply, constantCocycle_apply, LinearMap.mul_apply', Pi.smul_apply,
        smul_eq_mul, map_backFace_self _ _ _ rfl]
      rfl
    rw [hcup, linearCombination_smul_cochain, hval, smul_zero, sub_zero] at h1
    exact h1.symm
  exact linearCombination_eq_zero_of_mem_compactSupportCoboundaries hmem hdw

end StableMappingClass.Recon
