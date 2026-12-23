/-
The dual class of a sphere of a stage.
-/
import Canon.Lemmas.Manifold3.EightResolution.LocalCube
import Canon.Lemmas.Manifold3.EightResolution.Stage
import Canon.Lemmas.Manifold.SpherePointCocycle
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision

/-!
# The dual class of a sphere

The pull-back of the class of the antidiagonal to the neighbourhood of a sphere of a stage
extends to a cocycle `κ` of the stage vanishing away from the sphere.  For a chain `z` which
represents the orientation at a point of the sphere and has its boundary away from it,
`⟨κ ∪ κ, z⟩ = -2 w`, and `⟨φ ∪ κ, z⟩ = ⟨κ ∪ φ, z⟩ = φ(σ) w` for every cocycle `φ`, where `σ` is
the cycle of the sphere and `w` is one sign for all stages and spheres.

* `Manifold3.EightResolution.Calibration`, `exists_calibration`: the constants.
* `Manifold3.EightResolution.Stage.exists_coreClass`: the class.
-/

open CategoryTheory Simplicial Opposite Set Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- A fundamental cycle of the sphere, the class of the antidiagonal, the first point class and
the local cycle of `O(-2)` at the origin, with their properties. -/
structure Calibration where
  /-- An orientation of the sphere. -/
  o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- Its fundamental cycle. -/
  μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2
  isFundamentalCycle : Manifold.IsFundamentalCycle o μ
  /-- The class of the antidiagonal. -/
  θ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2
  /-- The first point class. -/
  a : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2
  /-- The local cycle. -/
  c₀ : singularChain Ruled 4
  /-- The value of the cross term. -/
  w : ℝ
  w_eq : w = 1 ∨ w = -1
  coboundary_θ : singularCoboundary ℝ _ ℝ 2 θ = 0
  coboundary_a : singularCoboundary ℝ _ ℝ 2 a = 0
  vanishing_θ : IsVanishingOn θ Manifold.antidiagonalCompl
  θ_vertical : ∀ x, Finsupp.linearCombination ℤ θ (singularChainPush 2 (verticalSphere x) μ) = 1
  a_graph : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    Finsupp.linearCombination ℤ a (singularChainPush 2 ((ContinuousMap.id _).prodMk f) μ) = 1
  isLocalCycleAt_c₀ : Manifold.IsLocalCycleAt Ruled.orientation c₀ (Ruled.inr 0)
  cup_values : ∀ c : singularChain Ruled 4,
    singularChainBoundary Ruled 4 c ∈ singularChainsIn Ruled Ruled.zeroSectionᶜ 3 →
    HomologousRel {Ruled.inr 0}ᶜ c c₀ →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ θ)
          (singularChainPush 4 Ruled.pairMap c) = -2 * w ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a θ)
          (singularChainPush 4 Ruled.pairMap c) = w ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ a)
          (singularChainPush 4 Ruled.pairMap c) = w

/-- A calibration exists. -/
theorem exists_calibration : Nonempty Calibration := by
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace (Manifold.sphereOrientation 2)
    (n := 2) finrank_euclideanSpace_fin
  obtain ⟨θ, a, v, hv, hθ, ha, hθC, hvert, hgraph, hval⟩ := exists_pairClass hμ
  obtain ⟨ε, c₀, hε, hc₀, hcube⟩ := exists_localCube
  refine ⟨⟨_, μ, hμ, θ, a, c₀, ε * v, ?_, hθ, ha, hθC, hvert, hgraph, hc₀, fun c hc h => ?_⟩⟩
  · rcases hε with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
  · refine hval ε _ ?_ ((homologousRel_pairMap h).trans hcube)
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 Ruled.pairMap
      (fun x hx => Ruled.pairMap_mem_antidiagonalCompl_iff.2 hx) hc

/-- A `2`-cycle of `O(-2)` is rationally a multiple of the zero section up to a boundary, so two
cocycles with the same value on the zero section differ by a coboundary. -/
theorem exists_coboundary_eq_of_zeroSection (C : Calibration) {φ : singularCochain Ruled ℝ 2}
    (hφ : singularCoboundary ℝ Ruled ℝ 2 φ = 0)
    (h : Finsupp.linearCombination ℤ φ (singularChainPush 2 Ruled.sectionMap C.μ) = 0) :
    ∃ χ : singularCochain Ruled ℝ 1, φ = singularCoboundary ℝ Ruled ℝ 1 χ := by
  have hbd : ∀ w : singularChain Ruled 3,
      Finsupp.linearCombination ℤ φ (singularChainBoundary Ruled 3 w) = 0 := fun w => by
    rw [← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  obtain ⟨χ, hχ⟩ := exists_isVanishingOn_sub_coboundary (U := univ) (ρ := φ) fun e _ he => by
    obtain ⟨b, hb⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy Ruled.sectionHomotopy e he
    have hb' : singularChainBoundary Ruled 3 b =
        singularChainPush 2 (ContinuousMap.id Ruled) e -
          singularChainPush 2 (Ruled.sectionMap.comp Ruled.baseMap) e := hb
    have hid : singularChainPush 2 (ContinuousMap.id Ruled) e = e := Finsupp.mapDomain_id
    obtain ⟨n, k, w, hn, hw⟩ := Manifold.exists_boundary_eq_zsmul_sub_zsmul_sphere
      C.isFundamentalCycle (e := singularChainPush 2 Ruled.baseMap e)
      (by rw [singularChainBoundary_singularChainPush, he, map_zero])
    have h1 := hbd b
    rw [hb', hid, map_sub, singularChainPush_comp, sub_eq_zero] at h1
    have h2 := hbd (singularChainPush 3 Ruled.sectionMap w)
    rw [singularChainBoundary_singularChainPush, hw, map_sub, map_zsmul, map_zsmul, map_sub,
      map_zsmul, map_zsmul, h, smul_zero, sub_zero, ← h1] at h2
    exact (smul_eq_zero.1 h2).resolve_left hn
  exact ⟨χ, funext fun σ => sub_eq_zero.1 (hχ σ fun _ => mem_univ _)⟩

namespace Stage

variable (S : Stage) (n : Node)

/-- The neighbourhood of a sphere as a continuous map. -/
def sphereMap : C(Ruled, S.carrier) := ⟨S.sphere n, (S.isOpenEmbedding_sphere n).continuous⟩

/-- A sphere of a stage as a map of the two-sphere. -/
def coreMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S.carrier) :=
  (S.sphereMap n).comp Ruled.sectionMap

/-- The cycle of a sphere. -/
def coreCycle (C : Calibration) : singularChain S.carrier 2 :=
  singularChainPush 2 (S.coreMap n) C.μ

/-- **The dual class of a sphere.** -/
theorem exists_coreClass (C : Calibration) :
    ∃ κ : singularCochain S.carrier ℝ 2, singularCoboundary ℝ S.carrier ℝ 2 κ = 0 ∧
      IsVanishingOn κ (S.core n)ᶜ ∧
      singularCochainMap ℝ ℝ 2 (S.sphereMap n) κ =
        singularCochainMap ℝ ℝ 2 Ruled.pairMap C.θ ∧
      ∀ z : singularChain S.carrier 4,
        singularChainBoundary S.carrier 4 z ∈ singularChainsIn S.carrier (S.core n)ᶜ 3 →
        Manifold.IsLocalCycleAt S.orientation z (S.sphere n (Ruled.inr 0)) →
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ κ) z = -2 * C.w ∧
          ∀ φ : singularCochain S.carrier ℝ 2, singularCoboundary ℝ S.carrier ℝ 2 φ = 0 →
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ κ) z =
                Finsupp.linearCombination ℤ φ (S.coreCycle n C) * C.w ∧
              Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ φ) z =
                Finsupp.linearCombination ℤ φ (S.coreCycle n C) * C.w := by
  let ι := S.sphereMap n
  have hι : IsOpenEmbedding ι := S.isOpenEmbedding_sphere n
  have hK : IsClosed (ι '' Ruled.zeroSection) := (S.isCompact_core n).isClosed
  set θR := singularCochainMap ℝ ℝ 2 Ruled.pairMap C.θ with hθR
  have hθR0 : singularCoboundary ℝ Ruled ℝ 2 θR = 0 := by
    rw [hθR, ← singularCochainMap_singularCoboundary, C.coboundary_θ, map_zero]
  have hθRv : IsVanishingOn θR Ruled.zeroSectionᶜ :=
    (C.vanishing_θ.singularCochainMap ℝ Ruled.pairMap).mono
      fun x hx => Ruled.pairMap_mem_antidiagonalCompl_iff.2 hx
  -- the extension
  let P := ((singularChainsIn S.carrier (S.core n)ᶜ 2) × singularChain Ruled 2) ×
    singularChain S.carrier 3
  let g : P →ₗ[ℤ] singularChain S.carrier 2 :=
    ((singularChainsIn S.carrier (S.core n)ᶜ 2).subtype.coprod
      (singularChainPush 2 ι)).coprod (singularChainBoundary S.carrier 3)
  let f : P →ₗ[ℤ] ℝ :=
    (Finsupp.linearCombination ℤ θR).comp ((LinearMap.snd ℤ _ _).comp (LinearMap.fst ℤ _ _))
  have hker : LinearMap.ker g ≤ LinearMap.ker f := by
    rintro ⟨⟨⟨u, hu⟩, c⟩, w⟩ hp
    rw [LinearMap.mem_ker] at hp ⊢
    change u + singularChainPush 2 ι c + singularChainBoundary S.carrier 3 w = 0 at hp
    change Finsupp.linearCombination ℤ θR c = 0
    have hrel : HomologousRel (ι '' Ruled.zeroSection)ᶜ (singularChainPush 2 ι c) 0 :=
      ⟨w, u, hu, by linear_combination (norm := module) hp⟩
    have h1 := (homologousRel_compl_of_singularChainPush hι hK hrel).linearCombination_eq
      (R := ℝ) hθRv hθR0
    rwa [map_zero] at h1
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ) g f hker
  have hval : ∀ p : P, e (g p) = f p := fun p => LinearMap.congr_fun he p
  set κ := cochainOfLinearMap e with hκ
  have hκ0 : singularCoboundary ℝ S.carrier ℝ 2 κ = 0 := funext fun τ => by
    rw [hκ, singularCoboundary_cochainOfLinearMap_apply, Pi.zero_apply]
    have h : e (0 + singularChainPush 2 ι 0 + singularChainBoundary S.carrier 3
        (Finsupp.single τ 1)) = Finsupp.linearCombination ℤ θR 0 :=
      hval ((0, 0), Finsupp.single τ 1)
    simpa using h
  have hκv : IsVanishingOn κ (S.core n)ᶜ := fun σ hσ => by
    have h : e (Finsupp.single σ 1 + singularChainPush 2 ι 0 +
        singularChainBoundary S.carrier 3 0) = Finsupp.linearCombination ℤ θR 0 :=
      hval ((⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩, 0), 0)
    simpa [κ, cochainOfLinearMap] using h
  have hpull : singularCochainMap ℝ ℝ 2 ι κ = θR := funext fun σ => by
    have h : e (0 + singularChainPush 2 ι (Finsupp.single σ 1) +
        singularChainBoundary S.carrier 3 0) =
          Finsupp.linearCombination ℤ θR (Finsupp.single σ 1) :=
      hval ((0, Finsupp.single σ 1), 0)
    have h1 : Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 2 ι κ) (Finsupp.single σ 1) =
        Finsupp.linearCombination ℤ θR (Finsupp.single σ 1) := by
      rw [linearCombination_singularCochainMap_eq, hκ, linearCombination_cochainOfLinearMap, ← h]
      simp
    simpa using h1
  refine ⟨κ, hκ0, hκv, hpull, fun z hz hloc => ?_⟩
  -- a chain of the neighbourhood with the same values
  obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hι hK z hz
  have hcup : ∀ φ : singularCochain S.carrier ℝ 2, singularCoboundary ℝ S.carrier ℝ 2 φ = 0 →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ κ) z =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
            (singularCochainMap ℝ ℝ 2 ι φ) θR) c ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ φ) z =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
            θR (singularCochainMap ℝ ℝ 2 ι φ)) c := by
    intro φ hφ
    have h1 : singularCoboundary ℝ S.carrier ℝ (2 + 2)
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ κ) = 0 :=
      LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
        (LinearMap.mem_ker.2 hφ) (LinearMap.mem_ker.2 hκ0))
    have h2 : singularCoboundary ℝ S.carrier ℝ (2 + 2)
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ φ) = 0 :=
      LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
        (LinearMap.mem_ker.2 hκ0) (LinearMap.mem_ker.2 hφ))
    refine ⟨?_, ?_⟩
    · refine (HomologousRel.linearCombination_eq (R := ℝ) (k := 2 + 2)
        (hκv.cochainCupAux_right (LinearMap.mul ℝ ℝ) 2 (2 + 2) φ) h1 hzc).trans ?_
      rw [← linearCombination_singularCochainMap_eq (R := ℝ)]
      change Finsupp.linearCombination ℤ
        (singularCochainMap ℝ ℝ (2 + 2) ι (cochainCup (LinearMap.mul ℝ ℝ) 2 2 _ _)) c = _
      rw [singularCochainMap_cochainCup, hpull]
    · refine (HomologousRel.linearCombination_eq (R := ℝ) (k := 2 + 2)
        (hκv.cochainCupAux_left (LinearMap.mul ℝ ℝ) 2 (2 + 2) φ) h2 hzc).trans ?_
      rw [← linearCombination_singularCochainMap_eq (R := ℝ)]
      change Finsupp.linearCombination ℤ
        (singularCochainMap ℝ ℝ (2 + 2) ι (cochainCup (LinearMap.mul ℝ ℝ) 2 2 _ _)) c = _
      rw [singularCochainMap_cochainCup, hpull]
  -- the chain represents the orientation at the origin
  have hx₀ : (Ruled.inr 0) ∈ Ruled.zeroSection := Ruled.inr_mem_zeroSection.2 rfl
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : IsManifold (𝓡∂ 4) 1 Ruled := IsManifold.of_le (n := ∞) (by simp)
  have hint : (𝓡∂ 4).IsInteriorPoint (Ruled.inr 0 : Ruled) :=
    baseStage.isInteriorPoint (Ruled.inr 0)
  have hc₀ : Manifold.IsLocalCycleAt S.orientation (singularChainPush 4 ι C.c₀) (ι (Ruled.inr 0)) :=
    Manifold.IsLocalCycleAt.push hfin ι hint
      (S.isInteriorPoint _) ((S.isLocalDiffeomorph_sphere n _).mdifferentiableAt (by simp))
      (S.preserves_sphere n _) (fun y hy => S.injective_sphere n hy) C.isLocalCycleAt_c₀
  have hsub : (ι '' Ruled.zeroSection)ᶜ ⊆ (ι '' {Ruled.inr 0})ᶜ :=
    compl_subset_compl.2 (image_mono (singleton_subset_iff.2 hx₀))
  have hcc₀ : HomologousRel {Ruled.inr 0}ᶜ c C.c₀ := by
    obtain ⟨w, u, hu, hw⟩ := hzc
    have h1 : HomologousRel (ι '' {Ruled.inr 0})ᶜ z (singularChainPush 4 ι c) :=
      ⟨w, u, singularChainsIn_mono hsub 4 hu, hw⟩
    have h2 : HomologousRel (ι '' {Ruled.inr 0})ᶜ z (singularChainPush 4 ι C.c₀) := by
      rw [image_singleton]
      exact Manifold.IsLocalCycleAt.homologousRel hfin (S.isInteriorPoint _) hloc hc₀
    have h3 : HomologousRel (ι '' {Ruled.inr 0})ᶜ (singularChainPush 4 ι (c - C.c₀)) 0 := by
      rw [map_sub]
      have h4 := (h1.symm.trans h2).add (HomologousRel.refl _ (-singularChainPush 4 ι C.c₀))
      simpa [sub_eq_add_neg] using h4
    refine (HomologousRel.of_sub ?_).symm
    exact homologousRel_compl_of_singularChainPush hι
      (by rw [image_singleton]; exact isClosed_singleton) h3
  obtain ⟨hθθ, haθ, hθa⟩ := C.cup_values c hc hcc₀
  refine ⟨?_, fun φ hφ => ?_⟩
  · rw [(hcup κ hκ0).1, hpull, hθR, ← singularCochainMap_cochainCup,
      linearCombination_singularCochainMap_eq, hθθ]
  obtain ⟨hl, hr⟩ := hcup φ hφ
  set r : ℝ := Finsupp.linearCombination ℤ φ (S.coreCycle n C) with hrdef
  set aR := singularCochainMap ℝ ℝ 2 Ruled.pairMap C.a with haR
  set φR := singularCochainMap ℝ ℝ 2 ι φ with hφR
  obtain ⟨χ, hχ⟩ := exists_coboundary_eq_of_zeroSection C (φ := φR - r • aR) (by
      rw [map_sub, map_smul, hφR, haR, ← singularCochainMap_singularCoboundary, hφ, map_zero,
        ← singularCochainMap_singularCoboundary, C.coboundary_a, map_zero, smul_zero, sub_zero])
    (by
      have he : Ruled.pairMap.comp Ruled.sectionMap = (ContinuousMap.id _).prodMk
          (Ruled.tiltMap.comp Ruled.sectionMap) :=
        ContinuousMap.ext fun y => Prod.ext (Ruled.baseMap_sectionMap y) rfl
      rw [linearCombination_sub_cochain, linearCombination_smul_cochain, hφR, haR,
        linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
        ← singularChainPush_comp, ← singularChainPush_comp, he, C.a_graph, smul_eq_mul, mul_one,
        hrdef]
      exact sub_self _)
  have hφeq : φR = r • aR + singularCoboundary ℝ Ruled ℝ 1 χ := by
    rw [← hχ, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ Ruled ℝ 1 χ) θR) c = 0 :=
      Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left
        (S := Ruled.zeroSectionᶜ) (p := 1) (q := 2) (N := 4) rfl hc χ hθR0
        (hθRv.cochainCupAux_right (LinearMap.mul ℝ ℝ) 1 (1 + 2) χ)
    rw [hl, hφeq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      linearCombination_add_cochain, linearCombination_smul_cochain, h0, add_zero, haR, hθR,
      ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, haθ, smul_eq_mul]
  · have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        θR (singularCoboundary ℝ Ruled ℝ 1 χ)) c = 0 :=
      Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_right
        (S := Ruled.zeroSectionᶜ) (p := 2) (q := 1) (N := 4) rfl hc χ hθR0
        (hθRv.cochainCupAux_left (LinearMap.mul ℝ ℝ) 1 (2 + 1) χ)
    rw [hr, hφeq, map_add, map_smul,
      linearCombination_add_cochain, linearCombination_smul_cochain, h0, add_zero, haR, hθR,
      ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, hθa, smul_eq_mul]

end Stage

end EightResolution

end Manifold3
