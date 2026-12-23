/-
Bends and isotopies off the tube of a knot, in the surgered manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.BasedIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube

/-!
# Steps off a tube in the surgered manifold

Surgery on a knot changes a based three-manifold in a tube only.  So a bend in a chart off the
closed tube is one of the surgered manifold, and so is an isotopy which moves nothing in the closed
tube.

## Main results

* `RefinedNotions.DualTube.exists_bend`: bends.
* `RefinedNotions.DualTube.exists_isotopy`: isotopies.
-/

noncomputable section

open Set Filter Function FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

namespace RefinedNotions.DualTube

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- The core of a tube lies in the closed tube. -/
theorem range_subset_closedTube (T : Knot.Tube K) : range (K 0) ⊆ T.closedTube := by
  rintro _ ⟨t, rfl⟩
  exact T.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, T.core 0 t⟩

variable (E : DualTube X X₀ T)

/-- The new core lies over the old one. -/
theorem notMem_core {y : X₀.carrier} (hy : E.toBase y ∉ T.closedTube) : y ∉ range (E.knot 0) :=
  fun h => hy (range_subset_closedTube T ((E.toBase_mem_core_iff y).2 h))

/-- The identification backwards is smooth off the core. -/
theorem contMDiffAt_symm {x : X.carrier} (hx : x ∉ range (K 0)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ E.toBase.symm x :=
  DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (E.isLocalDiffeomorphAt_toBase fun h => hx (by
    rwa [← E.toBase_mem_core_iff, E.toBase.apply_symm_apply] at h))

/-- **Bends off the closed tube** are bends of the surgered manifold. -/
theorem exists_bend {U V : Set X.carrier} {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ U V) (hd : Disjoint ψ.source T.closedTube) :
    ∃ ψ₀ : OpenPartialHomeomorph X₀.carrier E3, ψ₀.source = E.toBase ⁻¹' ψ.source ∧
      (∀ y, ψ₀ y = ψ (E.toBase y)) ∧ IsBendIn ψ₀ (E.toBase ⁻¹' U) (E.toBase ⁻¹' V) := by
  have hsrc : ∀ y, E.toBase y ∈ ψ.source → y ∉ range (E.knot 0) := fun y hy =>
    notMem_core E fun h => disjoint_left.1 hd hy h
  have hK : ∀ x ∈ ψ.source, x ∉ range (K 0) := fun x hx h =>
    disjoint_left.1 hd hx (range_subset_closedTube T h)
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun y => ψ (E.toBase y)) (E.toBase ⁻¹' ψ.source) :=
    fun y hy => ((contMDiffAt_of_mem_maximalAtlas hψ.mem_maximalAtlas hy).comp y
      (E.contMDiffAt_toBase y (hsrc y hy))).contMDiffWithinAt
  have hsymm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun z => E.toBase.symm (ψ.symm z)) ψ.target :=
    fun z hz => ((contMDiffAt_symm E (hK _ (ψ.map_target hz))).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hψ.mem_maximalAtlas hz)).contMDiffWithinAt
  let ψ₀ : OpenPartialHomeomorph X₀.carrier E3 :=
    { toFun := fun y => ψ (E.toBase y)
      invFun := fun z => E.toBase.symm (ψ.symm z)
      source := E.toBase ⁻¹' ψ.source
      target := ψ.target
      map_source' := fun y hy => ψ.map_source hy
      map_target' := fun z hz => by
        rw [mem_preimage, E.toBase.apply_symm_apply]
        exact ψ.map_target hz
      left_inv' := fun y hy => by rw [ψ.left_inv hy, E.toBase.symm_apply_apply]
      right_inv' := fun z hz => by rw [E.toBase.apply_symm_apply, ψ.right_inv hz]
      open_source := isOpen_iff_mem_nhds.2 fun y hy =>
        (E.contMDiffAt_toBase y (hsrc y hy)).continuousAt (ψ.open_source.mem_nhds hy)
      open_target := ψ.open_target
      continuousOn_toFun := hsmooth.continuousOn
      continuousOn_invFun := hsymm.continuousOn }
  exact ⟨ψ₀, rfl, fun y => rfl, ψ₀.mem_maximalAtlas_of_contMDiffOn hsmooth hsymm,
    hψ.closedBall_subset, fun y hy => hψ.mem_iff _ hy, fun y hy => hψ.mem_iff_of_notMem _ hy⟩

/-- A family of smooth maps which is at rest on the closed tube is one of the surgered manifold. -/
theorem contMDiff_conj {F : ℝ × X.carrier → X.carrier}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F) (hT : ∀ t, ∀ x ∈ T.closedTube, F (t, x) = x)
    (hinj : ∀ t, Injective fun x => F (t, x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X₀.carrier =>
      E.toBase.symm (F (p.1, E.toBase p.2)) := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ range (E.knot 0)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    obtain ⟨s, rfl⟩ := hy
    have h1 : ∀ᶠ z in 𝓝 (E.knot 0 s), z ∈ E.tube.openTube :=
      E.tube.isOpen_openTube.mem_nhds (E.tube.core 0 s ▸ E.tube.apply_mem_openTube_iff.2 (by simp))
    filter_upwards [continuousAt_snd.eventually h1] with p hp
    rw [hT _ _ ((E.toBase_mem_closedTube_iff _).2 (E.tube.closedTube_eq ▸ .inl hp)),
      E.toBase.symm_apply_apply]
  · have h1 : F (t, E.toBase y) ∉ range (K 0) := fun h => by
      have h2 : F (t, F (t, E.toBase y)) = F (t, E.toBase y) :=
        hT t _ (range_subset_closedTube T h)
      rw [hinj t h2] at h
      exact hy ((E.toBase_mem_core_iff y).1 h)
    exact (contMDiffAt_symm E h1).comp (t, y) ((hF _).comp (t, y)
      (contMDiffAt_fst.prodMk ((E.contMDiffAt_toBase y hy).comp (t, y) contMDiffAt_snd)))

/-- **Isotopies at rest on the closed tube** are isotopies of the surgered manifold. -/
theorem exists_isotopy {L : Set X.carrier} {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hd : Disjoint L T.closedTube) (hΨ : IsIsotopyOn L {X.basepoint} Ψ) :
    ∃ Ψ₀ : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier,
      IsIsotopyOn (E.toBase ⁻¹' L) {X₀.basepoint} Ψ₀ ∧
        ∀ t y, E.toBase (Ψ₀ t y) = Ψ t (E.toBase y) := by
  have hT : ∀ t, ∀ x ∈ T.closedTube, Ψ t x = x := fun t x hx =>
    hΨ.eq_of_notMem t x fun h => disjoint_left.1 hd h hx
  have hsm := contMDiff_conj E hΨ.contMDiff hT fun t => (Ψ t).injective
  have hinv : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => E.toBase.symm ((Ψ t).symm (E.toBase y)) :=
    fun t => (contMDiff_conj E (F := fun p => (Ψ t).symm p.2)
      ((Ψ t).symm.contMDiff.comp contMDiff_snd)
      (fun _ x hx => ((Ψ t).symm_apply_eq).2 (hT t x hx).symm) fun _ => (Ψ t).symm.injective).comp
        (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          fun y : X₀.carrier => ((0 : ℝ), y))
  let Ψ₀ : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier := fun t =>
    { toEquiv := E.toBase.trans ((Ψ t).toEquiv.trans E.toBase.symm)
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hinv t }
  have hb : ∀ t y, E.toBase (Ψ₀ t y) = Ψ t (E.toBase y) := fun t y => E.toBase.apply_symm_apply _
  refine ⟨Ψ₀, ⟨hsm, fun y => E.toBase.injective ?_, fun t y hy => E.toBase.injective ?_,
    fun t y hy => E.toBase.injective ?_⟩, hb⟩
  · rw [hb, hΨ.apply_zero]
  · rw [hb, hΨ.eq_of_notMem t _ hy]
  · rw [mem_singleton_iff] at hy
    rw [hb, hy, E.toBase_basepoint, hΨ.eq_of_mem t _ rfl]

end RefinedNotions.DualTube

end
