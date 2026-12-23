/-
The boundary of a relative fundamental cycle as a fundamental cycle of the boundary manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Combination.BoundaryNonvanishing
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Generation
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# The fundamental cycle of the boundary

The boundary of a relative fundamental cycle `z` of a compact four-manifold comes from a cycle
of the boundary three-manifold.  Near a point it is a multiple `m` of a generator `c`, and the
prism over `c` along a collar is then a chain of which `z` is a multiple by `-m` at a nearby
interior point, so `m` is a unit.  Hence the cycle orients the boundary and is fundamental.

## Main results

* `FarTopology.Rank.exists_boundaryCycle`: the cycle and its generation at every point.
* `FarTopology.Rank.exists_orientation_boundaryCycle`: the orientation it carries.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Topology
open TopManifold TopManifold.IsRhoInvariant FarTopology.Rho
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P]

/-- The points of the boundary of a manifold of dimension four have charts in space. -/
theorem exists_chart_of_range_eq_boundary {i : C(M, P)} (hi : IsEmbedding i)
    (hrange : range i = boundary 4 P) (y : M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ e.source := by
  let h : M ≃ₜ boundary 4 P := hi.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary (n := 3) (h y)
  exact ⟨h.toOpenPartialHomeomorph.trans Ψ, by simpa using hΨ⟩

/-- A chain homologous to zero relative to `S` is a cycle relative to `S`. -/
theorem boundary_mem_of_homologousRel_zero {S : Set P} {n : ℕ} {d : singularChain P (n + 1)}
    (h : HomologousRel S d 0) :
    singularChainBoundary P (n + 1) d ∈ singularChainsIn P S n := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 := singularChainBoundary_singularChainBoundary n w
  rw [hw, zero_sub, map_sub, map_neg, sub_eq_zero] at h0
  have h1 : singularChainBoundary P (n + 1) u ∈ singularChainsIn P S n :=
    singularChainBoundary_mem_singularChainsIn (n := n + 1) hu
  rw [← h0] at h1
  exact neg_neg (singularChainBoundary P (n + 1) d) ▸ (singularChainsIn P S n).neg_mem h1

/-- A chain is a cycle relative to `S` if its sum with a cycle and a nonzero multiple is. -/
theorem boundary_mem_of_zsmul {S : Set P} {n : ℕ} {m : ℤ} (hm : m ≠ 0)
    {z c : singularChain P (n + 1)}
    (h : singularChainBoundary P (n + 1) (z + m • c) ∈ singularChainsIn P S n)
    (hz : singularChainBoundary P (n + 1) z ∈ singularChainsIn P S n) :
    singularChainBoundary P (n + 1) c ∈ singularChainsIn P S n := by
  classical
  have h' := Submodule.sub_mem _ h hz
  rw [map_add, map_zsmul, add_sub_cancel_left] at h'
  refine (mem_singularChainsIn_iff _).2 fun τ hτ => (mem_singularChainsIn_iff _).1 h' τ ?_
  rw [Finsupp.mem_support_iff] at hτ ⊢
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_ne_zero hm hτ

/-- A relative fundamental cycle that is a multiple of a chain at an interior point is the
multiple by a unit. -/
theorem isUnit_of_add_zsmul_homologousRel (hP : IsTopologicalManifold 4 P)
    {zP : singularChain P 4} (hz : IsRelativeFundamentalCycle zP) {x : P}
    (hx : x ∉ boundary 4 P) {m : ℤ} {C : singularChain P 4}
    (hzC : HomologousRel {x}ᶜ (zP + m • C) 0) : IsUnit m := by
  classical
  have hsub : boundary 4 P ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hzC
    exact one_ne_zero (eq_zero_of_zsmul_homologousRel hP hz hx (m := 1) (by rwa [one_smul]))
  -- the prism has boundary off `x`, so it is a multiple of `zP` there
  have hCx : singularChainBoundary P 4 C ∈ singularChainsIn P {x}ᶜ 3 :=
    boundary_mem_of_zsmul (n := 3) hm (boundary_mem_of_homologousRel_zero (n := 3) hzC)
      (singularChainsIn_mono hsub 3 hz.1)
  obtain ⟨l, w', u', hu'', hw'⟩ := hz.2 x hx C hCx
  have hlC : HomologousRel {x}ᶜ (l • zP) C := ⟨w', u', hu'', hw'⟩
  have h0 : HomologousRel {x}ᶜ ((1 + m * l) • zP) 0 := by
    rw [add_smul, one_smul, mul_smul]
    exact ((HomologousRel.refl _ zP).add (hlC.zsmul m)).trans hzC
  have := eq_zero_of_zsmul_homologousRel hP hz hx h0
  exact IsUnit.of_mul_eq_one (-l) (by linarith)

/-- The boundary of a relative fundamental cycle comes from a cycle of the boundary manifold,
which generates the local homology everywhere. -/
theorem exists_boundaryCycle [CompactSpace P] (hP : IsTopologicalManifold 4 P) {i : C(M, P)}
    (hi : IsEmbedding i) (hrange : range i = boundary 4 P) {zP : singularChain P 4}
    (hz : IsRelativeFundamentalCycle zP) :
    ∃ zM : singularChain M 3, singularChainPush 3 i zM = singularChainBoundary P 4 zP ∧
      singularChainBoundary M 3 zM = 0 ∧ ∀ y, GeneratesAt zM y := by
  classical
  have := hP.2.1
  have : T2Space M := hi.t2Space
  -- the cycle
  obtain ⟨zM, hzM⟩ : ∃ zM : singularChain M 3,
      singularChainPush 3 i zM = singularChainBoundary P 4 zP := by
    have h : singularChainBoundary P 4 zP ∈ singularChainsIn P (range i) 3 := by
      rw [hrange]
      exact hz.1
    exact exists_singularChainPush_eq_of_isEmbedding hi h
  have hb : singularChainBoundary M 3 zM = 0 := by
    refine Finsupp.mapDomain_injective (map_simplex_injective hi) ?_
    rw [Finsupp.mapDomain_zero]
    refine (singularChainBoundary_singularChainPush (n := 3) i zM).symm.trans ?_
    rw [hzM]
    exact singularChainBoundary_singularChainBoundary 2 zP
  refine ⟨zM, hzM, hb, fun y => ?_⟩
  have hbd : ∀ z, singularChainBoundary M 3 zM ∈ singularChainsIn M {z}ᶜ 2 := fun z => by
    rw [hb]
    exact Submodule.zero_mem _
  obtain ⟨N, hN, c, m, hc⟩ := exists_nhds_generator
    (exists_chart_of_range_eq_boundary hi hrange y) zM (hbd y)
  obtain ⟨hgen, hfree, -, hzc⟩ := hc y (mem_of_mem_nhds hN)
  refine (generatesAt_iff_isUnit hgen hfree (hbd y) hzc).2 ?_
  obtain ⟨w, u, hu, hw⟩ := hzc
  -- the prism over the generator along a collar
  have hy : i y ∈ boundary 4 P := hrange ▸ mem_range_self y
  obtain ⟨k, hk, hk0, -, -⟩ := exists_boundaryCollar hP
  let H : C(I × M, P) := ⟨fun p => k (⟨i p.2, hrange ▸ mem_range_self p.2⟩, p.1), by fun_prop⟩
  have hH0 : homotopySlice H 0 = i := ContinuousMap.ext fun q => hk0 _
  set C := prismOperator H 3 c with hC
  obtain ⟨r, hr, -, hrmem⟩ := exists_singularChainBoundary_prismOperator H 3 c
  have hr' : r ∈ singularChainsIn P {i y}ᶜ 3 := hrmem {y}ᶜ _ (fun q hq t h => hq (hi.injective
    (congrArg (fun p : boundary 4 P × I => (p.1 : P))
      (hk.injective (a₁ := (⟨i q, hrange ▸ mem_range_self q⟩, t))
        (a₂ := (⟨i y, hy⟩, 0)) (Eq.trans h (hk0 ⟨i y, hy⟩).symm))))) hgen.1
  have h1 : singularChainPush 3 (homotopySlice H 1) c ∈ singularChainsIn P {i y}ᶜ 3 := by
    refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun q h => ?_) _
    exact one_ne_zero (congrArg Prod.snd (hk.injective (a₁ := (⟨i q, _⟩, 1))
      (a₂ := (⟨i y, hy⟩, 0)) (Eq.trans h (hk0 ⟨i y, hy⟩).symm)))
  set d := zP + m • C + singularChainPush 4 i w with hd
  have hdb : singularChainBoundary P 4 d ∈ singularChainsIn P {i y}ᶜ 3 := by
    have hu' := singularChainPush_mem_singularChainsIn 3 i (T := {i y}ᶜ)
      (fun q (hq : q ∈ ({y}ᶜ : Set M)) h => hq (hi.injective h)) hu
    have h : singularChainBoundary P 4 d =
        m • (singularChainPush 3 (homotopySlice H 1) c - r) - singularChainPush 3 i u := by
      rw [hd, map_add, map_add, map_zsmul, singularChainBoundary_singularChainPush, hw, hr, hH0,
        map_sub, map_sub, map_zsmul, hzM, smul_sub, smul_sub, smul_sub]
      abel
    rw [h]
    exact sub_mem (zsmul_mem (sub_mem h1 hr') m) hu'
  obtain ⟨x, hx, hx0⟩ := exists_interior_homologousRel_zero hP hy hdb
  have hsub : boundary 4 P ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
  have hv : singularChainPush 4 i w ∈ singularChainsIn P (boundary 4 P) 4 :=
    singularChainPush_mem_singularChainsIn_of_forall _ _ (fun q => hrange ▸ mem_range_self q) _
  have hzC : HomologousRel {x}ᶜ (zP + m • C) 0 := by
    have h := hx0.add (HomologousRel.of_mem (neg_mem (singularChainsIn_mono hsub 4 hv)))
    rwa [hd, add_neg_cancel_right, add_zero] at h
  exact isUnit_of_add_zsmul_homologousRel hP hz hx hzC

/-- The class of a generating chain spans the local homology. -/
theorem span_relChainClass_eq_top {d : ℕ} {z : singularChain M (d + 1)} {y : M}
    (hz : GeneratesAt z y) :
    Submodule.span ℤ {relChainClass {y}ᶜ (d + 1) z} = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({y}ᶜ : Set M) d κ
  obtain ⟨m, hm⟩ := hz.2 c hc
  have h1 := relChainClass_eq_of_homologousRel (n := d + 1) hc hm
  have h2 := relChainClass_zsmul (n := d + 1) hz.1 m
  rw [h1, h2]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) m

/-- The cycle of the boundary orients it and is then its fundamental chain. -/
theorem exists_orientation_boundaryCycle {i : C(M, P)} [T2Space M] (hi : IsEmbedding i)
    (hrange : range i = boundary 4 P) {zM : singularChain M 3}
    (hb : singularChainBoundary M 3 zM = 0) (hgen : ∀ y, GeneratesAt zM y) :
    ∃ O : singularChain M 3 → M → Prop,
      IsOrientation O ∧ IsOrientedFundamentalChain O univ zM := by
  have hbd : ∀ S : Set M, singularChainBoundary M 3 zM ∈ singularChainsIn M S 2 := fun S => by
    rw [hb]
    exact Submodule.zero_mem _
  let μ : ∀ y : M, homologyAlong ℤ ({y} : Set M) 3 := fun y => relChainClass {y}ᶜ 3 zM
  have hspan : ∀ y, Submodule.span ℤ {μ y} = ⊤ := fun y =>
    span_relChainClass_eq_top (d := 2) (hgen y)
  have hμ : IsLocallyConsistent ℤ 3 μ := fun x => ⟨univ, isOpen_univ, mem_univ x,
    relChainClass univᶜ 3 zM, fun y hy =>
      restrict_relChainClass (A := univ) (singleton_subset_iff.2 hy) (hbd univᶜ)⟩
  obtain ⟨O, hO, hOiff⟩ := exists_isOrientation_of_isLocallyConsistent
    (d := 2) (exists_chart_of_range_eq_boundary hi hrange) hspan hμ
  exact ⟨O, hO, hbd _, fun y _ => (hOiff zM y).2 ⟨hbd _, rfl⟩⟩

end FarTopology.Rank

end
