import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window

/-!
# Windows of the inverse surgery pair

Exchanging the two knots exchanges the two intervals of a window, turns the arcs trivial on the
level of the knot into arcs trivial on the level of the dual knot and keeps pairs regular. So
facts about the kinds of the knot give those about the dual knot.

## Main definitions

* `Canon.GordonLuecke.LevelWindow.symm`

## Main results

* `Canon.GordonLuecke.LevelWindow.hasDualArc_iff`
* `Canon.GordonLuecke.SurgeryPair.IsRegularPair.symm`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

variable {S : SurgeryPair}

namespace SurgeryPair

theorem map_notMem {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    S.map x ∉ coreCircle S.dualTube :=
  S.image_map.subset (mem_image_of_mem S.map hx)

/-- The inverse of the inverse agrees with the map off the knot. -/
theorem symm_symm_map {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    S.symm.symm.map x = S.map x := by
  have h := S.symm.invMap_map (p := S.map x) (S.map_notMem hx)
  rwa [show S.symm.map (S.map x) = x from S.invMap_map hx] at h

theorem LowDiscsAvoid.symm_symm {η a : ℝ} (h : S.LowDiscsAvoid η a) :
    S.symm.symm.LowDiscsAvoid η a := fun b => (h b).imp fun _ ⟨hD, hoff⟩ =>
  ⟨hD, fun x hx hc => by rw [S.symm_symm_map hc]; exact hoff x hx hc⟩

theorem HighDiscsAvoid.symm_symm {η a : ℝ} (h : S.HighDiscsAvoid η a) :
    S.symm.symm.HighDiscsAvoid η a := fun b => (h b).imp fun _ ⟨hD, hoff⟩ =>
  ⟨hD, fun x hx hc => by rw [S.symm_symm_map hc]; exact hoff x hx hc⟩

/-- The zeros of a function on the dual sphere, carried back off the knot. -/
theorem symm_map_image_zeros (f : SphereThree → ℝ) :
    S.symm.map '' ((coreCircle S.symm.tube)ᶜ ∩ {y | f y = 0}) =
      (coreCircle S.tube)ᶜ ∩ {x | f (S.map x) = 0} := by
  refine Subset.antisymm ?_ fun x hx =>
    ⟨S.map x, ⟨S.map_notMem hx.1, hx.2⟩, S.invMap_map hx.1⟩
  rintro _ ⟨y, ⟨hy, hf⟩, rfl⟩
  refine ⟨S.invMap_notMem hy, ?_⟩
  show f (S.map (S.invMap y)) = 0
  rwa [S.map_invMap hy]

/-- Where the heights are independent, so are those of the inverse surgery pair at the image. -/
theorem surjective_mfderiv_heights_symm {x : SphereThree} (hx : x ∉ coreCircle S.tube)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.symm.heights (S.map x)) := by
  have hy := S.map_notMem hx
  have hev : S.symm.heights ∘ S.map =ᶠ[𝓝 x] Prod.swap ∘ S.heights := by
    filter_upwards [S.isReciprocalGluing.isOpen_compl.mem_nhds hx] with z hz
    exact Prod.ext rfl (congrArg (fun q : SphereThree => q.1 3) (S.invMap_map hz))
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.symm.heights (S.map x) :=
    (SurgeryPair.contMDiffOn_heights.contMDiffAt
      (S.symm.isReciprocalGluing.isOpen_compl.mem_nhds hy)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 3) (𝓡 3) S.map x :=
    (S.contMDiffOn_map.contMDiffAt
      (S.isReciprocalGluing.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x :=
    (SurgeryPair.contMDiffOn_heights.contMDiffAt
      (S.isReciprocalGluing.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 := (hH.hasMFDerivAt.comp x hF.hasMFDerivAt).congr_of_eventuallyEq hev.symm
  have h2 := ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasMFDerivAt
    (x := S.heights x)).comp x hG.hasMFDerivAt
  have he' := hasMFDerivAt_unique h1 h2
  intro v
  obtain ⟨u, hu⟩ := h (v.2, v.1)
  refine ⟨mfderiv (𝓡 3) (𝓡 3) S.map x u, ?_⟩
  refine (DFunLike.congr_fun he' u).trans ?_
  show Prod.swap (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x u) = v
  rw [hu]
  rfl

/-- The tangencies of the inverse surgery pair come from those of the pair. -/
theorem mem_tangencies_of_map_mem {x : SphereThree} (hx : x ∉ coreCircle S.tube)
    (h : S.map x ∈ S.symm.tangencies) : x ∈ S.tangencies :=
  ⟨hx, fun h' => h.2 (S.surjective_mfderiv_heights_symm hx h')⟩

/-- A regular pair is regular for the inverse surgery pair with its entries exchanged. -/
theorem IsRegularPair.symm {p : ℝ × ℝ} (h : S.IsRegularPair p) :
    S.symm.IsRegularPair p.swap := by
  intro y hy he
  obtain ⟨x, hx, rfl⟩ := S.exists_map_eq hy
  refine S.surjective_mfderiv_heights_symm hx (h x hx (Prod.ext ?_ (congrArg Prod.fst he :)))
  have h2 : (S.symm.map (S.map x)).1 3 = p.1 := congrArg Prod.snd he
  rwa [show S.symm.map (S.map x) = x from S.invMap_map hx] at h2

end SurgeryPair

namespace LevelWindow

variable (W : LevelWindow S)

/-- The window of the inverse surgery pair. -/
def symm : LevelWindow S.symm where
  lo := W.dualLo
  hi := W.dualHi
  dualLo := W.lo
  dualHi := W.hi
  knot_interval := W.dual_interval
  dual_interval := W.knot_interval
  lowDiscs_at_lo := W.lowDiscs_at_dualLo
  highDiscs_at_hi := W.highDiscs_at_dualHi
  lowDiscs_at_dualLo := W.lowDiscs_at_lo.imp fun _ ⟨hη, h⟩ =>
    ⟨hη, h.mono fun _ h => h.symm_symm⟩
  highDiscs_at_dualHi := W.highDiscs_at_hi.imp fun _ ⟨hη, h⟩ =>
    ⟨hη, h.mono fun _ h => h.symm_symm⟩

theorem swap_mem_pairs {p : ℝ × ℝ} (hp : p ∈ W.pairs) : p.swap ∈ W.symm.pairs :=
  ⟨hp.2, hp.1⟩

/-- An arc trivial on the level of the knot is one trivial on the dual level of the inverse
pair. -/
theorem hasDualArc_iff {p : ℝ × ℝ} : W.HasDualArc p ↔ W.symm.HasKnotArc p.swap := by
  constructor
  · rintro ⟨ha, hb, D, hD⟩
    exact ⟨hb, ha, D, (S.symm_map_image_zeros _).symm ▸ hD⟩
  · rintro ⟨hb, ha, D, hD⟩
    exact ⟨ha, hb, D, S.symm_map_image_zeros _ ▸ hD⟩

end LevelWindow

end Canon.GordonLuecke

end
