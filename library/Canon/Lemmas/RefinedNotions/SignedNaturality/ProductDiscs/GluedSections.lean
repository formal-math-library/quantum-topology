/-
Frames along maps that are given over a disc by data in the plane.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.SectionFrames

/-!
# Gluing frames over a disc

A disc in a complex manifold is parametrised by the plane, and lies in complex coordinates.  A frame
along a map of the manifold, read in these, is a frame field over the plane.  Conversely a frame off
the disc and one over the plane that agree near the boundary make a frame of the whole manifold.

## Main definitions

* `RefinedNotions.SignedNaturality.coordDeriv`, `RefinedNotions.SignedNaturality.symmDeriv`: the
  derivatives of coordinates and of their inverse.
* `RefinedNotions.SignedNaturality.planeFrame`: a frame read in the plane.

## Main results

* `RefinedNotions.SignedNaturality.isFrameAt_planeFrame`: it is a frame field.
* `RefinedNotions.SignedNaturality.exists_gluedFrame`: gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The differential of a map that is smooth on an open set is smooth over it. -/
theorem contMDiffAt_tangentMap {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    {f : M → N} {O : Set M} (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f O)
    {a : TangentBundle 𝓘(ℝ, E) M} (ha : a.1 ∈ O) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E').tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') f) a := by
  have hn : Bundle.TotalSpace.proj ⁻¹' O ∈ 𝓝 a :=
    (hO.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).mem_nhds ha
  refine ((hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn).contMDiffAt
    hn).congr_of_eventuallyEq ?_
  filter_upwards [hn] with b hb
  exact (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ hb)
    ((hf.contMDiffAt (hO.mem_nhds hb)).mdifferentiableAt (by simp))).symm

section Chart

variable {d : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]

/-- The derivative of coordinates of a manifold. -/
def coordDeriv (K : OpenPartialHomeomorph Z (Fin d → ℂ)) (z : Z) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) K z

/-- The derivative of the inverse of coordinates of a manifold. -/
def symmDeriv (K : OpenPartialHomeomorph Z (Fin d → ℂ)) (w : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) K.symm w

variable {K : OpenPartialHomeomorph Z (Fin d → ℂ)}
  (hK : K ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω Z)
include hK

/-- Complex coordinates are smooth. -/
theorem contMDiffOn_coord : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ K K.source :=
  fun z hz => ⟨(contMDiffOn_of_mem_maximalAtlas hK z hz).1,
    ((contMDiffOn_of_mem_maximalAtlas hK z hz).2.restrict_scalars ℝ).of_le le_top⟩

/-- Their inverse is smooth. -/
theorem contMDiffOn_coord_symm :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ K.symm K.target :=
  fun w hw => ⟨(contMDiffOn_symm_of_mem_maximalAtlas hK w hw).1,
    ((contMDiffOn_symm_of_mem_maximalAtlas hK w hw).2.restrict_scalars ℝ).of_le le_top⟩

/-- Complex coordinates are differentiable both ways. -/
theorem mdifferentiable_coord : K.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
  ⟨(contMDiffOn_coord hK).mdifferentiableOn (by simp),
    (contMDiffOn_coord_symm hK).mdifferentiableOn (by simp)⟩

/-- The two derivatives are inverse to each other. -/
theorem symmDeriv_mul_coordDeriv {z : Z} (hz : z ∈ K.source) :
    symmDeriv K (K z) * coordDeriv K z = 1 :=
  (mdifferentiable_coord hK).symm_comp_deriv hz

/-- The derivative of the coordinates is invertible. -/
theorem isUnit_coordDeriv {z : Z} (hz : z ∈ K.source) : IsUnit (coordDeriv K z) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 ((mdifferentiable_coord hK).mfderiv_bijective hz)

/-- That of their inverse is invertible. -/
theorem isUnit_symmDeriv {w : Fin d → ℂ} (hw : w ∈ K.target) : IsUnit (symmDeriv K w) :=
  ContinuousLinearMap.isUnit_iff_bijective.2
    ((mdifferentiable_coord hK).symm.mfderiv_bijective hw)

/-- The derivative of the coordinates is complex linear. -/
theorem commute_coordDeriv {z : Z} (hz : z ∈ K.source) :
    Commute (coordDeriv K z) (Gauge.mulI d) :=
  commute_mulI_iff.2 fun w => Stab.mfderiv_smul_I_of_mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas hK hz).mdifferentiableAt (by simp)) w

/-- That of their inverse is complex linear. -/
theorem commute_symmDeriv {w : Fin d → ℂ} (hw : w ∈ K.target) :
    Commute (symmDeriv K w) (Gauge.mulI d) :=
  commute_mulI_iff.2 fun u => Stab.mfderiv_smul_I_of_mdifferentiableAt
    ((contMDiffAt_symm_of_mem_maximalAtlas hK hw).mdifferentiableAt (by simp)) u

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]

/-- The derivative of the coordinates is smooth. -/
theorem contMDiffAt_coordDeriv {z : Z} (hz : z ∈ K.source) (u : Fin d → ℂ) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ).tangent 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z => coordDeriv K a.1 a.2)
      (⟨z, u⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z) :=
  (contMDiff_snd_tangentBundle_modelSpace (Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)).contMDiffAt.comp
    (⟨z, u⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z)
    (contMDiffAt_tangentMap K.open_source (contMDiffOn_coord hK) hz)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of the inverse of the coordinates is smooth along a smooth map. -/
theorem contMDiffAt_symmDeriv {σ : V → Z} {p : V}
    (hσ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Fin d → ℂ) ∞ σ p) (hp : σ p ∈ K.source) (u : Fin d → ℂ) :
    ContMDiffAt 𝓘(ℝ, V × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : V × (Fin d → ℂ) => (⟨σ a.1, symmDeriv K (K (σ a.1)) a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) Z)) (p, u) := by
  have h1 : ContMDiffAt 𝓘(ℝ, V × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun a => K (σ a.1)) (p, u) :=
    ContMDiffAt.comp (p, u) (g := fun q => K (σ q))
      (((contMDiffOn_coord hK).contMDiffAt (K.open_source.mem_nhds hp)).comp p hσ)
      contDiffAt_fst.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, V × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : V × (Fin d → ℂ) => (⟨K (σ a.1), a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) (p, u) :=
    Bundle.contMDiffAt_totalSpace.2 ⟨h1, by simpa using contDiffAt_snd.contMDiffAt⟩
  refine ((contMDiffAt_tangentMap K.open_target (contMDiffOn_coord_symm hK)
    (K.map_source hp)).comp (p, u) h2).congr_of_eventuallyEq ?_
  filter_upwards [(hσ.continuousAt.comp continuousAt_fst).eventually_mem
    (K.open_source.mem_nhds hp)] with a ha
  exact congrArg (fun z => (⟨z, symmDeriv K (K (σ a.1)) a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z))
    (K.left_inv ha).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (d + 1) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X] {j : Z → X}
  {E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {P : OpenPartialHomeomorph Z V} {r s : ℝ}

/-- A frame along a map of a manifold, read in a disc that is parametrised by the plane. -/
def planeFrame (K : OpenPartialHomeomorph Z (Fin d → ℂ)) (P : OpenPartialHomeomorph Z V)
    (E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) (p : V) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  E (P.symm p) * blockMap (lastSplitting d) (symmDeriv K (K (P.symm p))) 1

/-- **A frame off a disc, read in the plane**, is one. -/
theorem isFrameAt_planeFrame (hPK : P.source ⊆ K.source) (ht : P.target = univ)
    (hP : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin d → ℂ) ∞ P.symm)
    (h : ∀ p, r < ‖p‖ → IsSectionFrameAt j E (P.symm p)) {p : V} (hp : r < ‖p‖) :
    IsFrameAt (fun p => j (P.symm p)) (planeFrame K P E) p := by
  have hs : ∀ p, P.symm p ∈ K.source := fun p => hPK (P.map_target (ht ▸ mem_univ p))
  exact isFrameAt_of_isSectionFrameAt (U := {p | r < ‖p‖})
    (isOpen_lt continuous_const continuous_norm) h
    (fun q _ u => contMDiffAt_symmDeriv hK (hP q) (hs q) u) hp
    (isUnit_symmDeriv hK (K.map_source (hs p))) (commute_symmDeriv hK (K.map_source (hs p)))

/-- **Gluing.**  A frame off a disc and one over the plane that agree on a ring make a frame. -/
theorem exists_gluedFrame [T2Space Z] [ProperSpace V] (hPK : P.source ⊆ K.source)
    (ht : P.target = univ) (hP : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ P P.source)
    (h : ∀ z ∉ P.source, IsSectionFrameAt j E z) {G : V → X}
    {F : V → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} (hG : ∀ p, IsFrameAt G F p)
    (e : ∀ p, s ≤ ‖p‖ → G p = j (P.symm p) ∧ F p = planeFrame K P E p) :
    ∃ (j' : Z → X) (E' : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)),
      (∀ z, IsSectionFrameAt j' E' z) ∧
        ∀ z, (z ∈ P.source → s ≤ ‖P z‖) → j' z = j z ∧ E' z = E z := by
  classical
  have hout : ∀ z, (z ∈ P.source → s ≤ ‖P z‖) →
      (if z ∈ P.source then G (P z) else j z) = j z ∧
      (if z ∈ P.source then F (P z) * blockMap (lastSplitting d) (coordDeriv K z) 1 else E z) =
        E z := fun z hz => by
    split_ifs with h1
    · obtain ⟨e1, e2⟩ := e _ (hz h1)
      rw [e1, e2, planeFrame, P.left_inv h1, mul_assoc, blockMap_mul,
        symmDeriv_mul_coordDeriv hK (hPK h1), one_mul, blockMap_one, mul_one]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨_, _, fun z => ?_, hout⟩
  by_cases hz : z ∈ P.source
  · refine (isSectionFrameAt_of_isFrameAt (D := coordDeriv K) (hG (P z))
      (hP.contMDiffAt (P.open_source.mem_nhds hz)) (contMDiffAt_coordDeriv hK (hPK hz))
      (isUnit_coordDeriv hK (hPK hz)) (commute_coordDeriv hK (hPK hz))).congr ?_
    filter_upwards [P.open_source.mem_nhds hz] with y hy
    exact ⟨if_pos hy, if_pos hy⟩
  · have hC : IsClosed (P.symm '' closedBall 0 s) :=
      ((isCompact_closedBall 0 s).image_of_continuousOn
        (P.continuousOn_symm.mono (ht ▸ subset_univ _))).isClosed
    refine (h z hz).congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds (show z ∉ P.symm '' closedBall 0 s from
      fun ⟨p, _, hp⟩ => hz (hp ▸ P.map_target (ht ▸ mem_univ p)))] with y hy
    refine hout y fun h1 => le_of_not_gt fun h2 => hy ⟨P y, ?_, P.left_inv h1⟩
    exact mem_closedBall_zero_iff.2 h2.le

end Chart

end RefinedNotions.SignedNaturality
