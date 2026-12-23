/-
The model curve at the parameter zero.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.ModelNearlyWithin

/-!
# The model curve at zero

At the parameter `0` every model is the disc it replaces, so the normalisation of the model curve
is the curve itself: the identity of the core and the inverse coordinates on the models fit to a
biholomorphism, which makes `C` a model curve at `0`.

## Main definitions

* `CoverDiscs.baseHomeomorph`: the normalisation of the model curve at `0` onto `C`.
* `CoverDiscs.baseNodes`: every node is kept at `0`.

## Main results

* `CoverDiscs.isModelCurve_base`: `C` is a model curve at `0`.
* `CoverDiscs.baseHomeomorph_ofCore`: on the core the biholomorphism is the identity.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The parameter zero is small. -/
theorem norm_zero_lt : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 8 := by
  simp

/-- At zero every cut disc is its own model. -/
theorem pieceSource_zero (s : Cut F.crit C.nodes) :
    pieceSource (0 : Param F.crit C.nodes n) s = s := by
  rcases s with j | ⟨k, b⟩ <;> simp [pieceSource]

/-- At zero the annuli are glued by the identity. -/
theorem toPiece_zero (s : Cut F.crit C.nodes) (z : ℂ) :
    toPiece (0 : Param F.crit C.nodes n) s z = z := by
  rcases s with j | ⟨k, b⟩ <;> simp [toPiece, critRoot]

/-- At zero the models are the discs. -/
theorem pieceDom_zero (q : Cut F.crit C.nodes) :
    pieceDom (0 : Param F.crit C.nodes n) q = ball 0 2 := by
  ext u
  rcases q with j | ⟨k, b⟩ <;> simp [pieceDom, pieceRoom, pieceRadius]

variable {hw : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 8}

open scoped Classical in
/-- The identity of the core and the inverse coordinates on the models. -/
def baseMap (hw : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 8) : F.Carrier 0 hw → C.carrier :=
  (F.model 0 hw).desc (fun x => x) fun y =>
    (F.coord (.inl (mem_iUnion.1 y.2).choose)).symm ((y : ℂ) - F.shift (mem_iUnion.1 y.2).choose)

/-- On the core the map is the identity. -/
theorem baseMap_ofCore (x : F.core) : F.baseMap hw (F.ofCore 0 hw x) = x :=
  Manifold.OpenGluing.desc_inl _ _ _ x

/-- On a model the map is the inverse coordinate. -/
theorem baseMap_piecePatch {q : Cut F.crit C.nodes} {u : ℂ}
    (hu : u ∈ pieceDom (0 : Param F.crit C.nodes n) q) :
    F.baseMap hw (F.piecePatch 0 hw q u) = (F.coord (.inl q)).symm u := by
  have hkey : ∀ (y : F.pieces 0) (q : Cut F.crit C.nodes),
      (y : ℂ) - F.shift q ∈ pieceDom (0 : Param F.crit C.nodes n) q →
        (mem_iUnion.1 y.2).choose = q := fun y q hq =>
    piece_unique hw (mem_iUnion.1 y.2).choose_spec hq
  rw [F.piecePatch_apply 0 hw hu, baseMap]
  refine ((F.model 0 hw).desc_inr ?_ _).trans ?_
  · rintro x ⟨s, hs⟩
    have he : (F.gluingMap 0 hw x : ℂ) = F.shift s + F.coord (.inl s) x := by
      rw [F.gluingMap_eq 0 hw hs, pieceSource_zero, toPiece_zero]
    obtain ⟨-, -, h₂, h₄⟩ := F.mem_collar hs
    have hs' := hkey ((F.model 0 hw).σ x) s (by
      change (F.gluingMap 0 hw x : ℂ) - _ ∈ _
      rw [he, add_sub_cancel_left, pieceDom_zero]
      exact mem_ball_zero_iff.2 h₂)
    refine h₄.symm.trans ?_
    rw [hs']
    change _ = (F.coord (.inl s)).symm ((F.gluingMap 0 hw x : ℂ) - _)
    rw [he, add_sub_cancel_left]
  · rw [hkey _ q (by rwa [add_sub_cancel_left]), add_sub_cancel_left]

/-- On the patch of the core the map is the identity. -/
theorem baseMap_corePatch {x : C.carrier} (hx : x ∈ F.core) :
    F.baseMap hw (F.corePatch 0 hw x) = x := by
  rw [F.corePatch_apply 0 hw hx, baseMap_ofCore]

/-- The map is bijective. -/
theorem bijective_baseMap : Bijective (F.baseMap hw) := by
  have hcase : ∀ {q : Cut F.crit C.nodes} {u : ℂ}, u ∈ pieceDom (0 : Param F.crit C.nodes n) q →
      ‖u‖ < 2 := fun {q u} hu => by rwa [pieceDom_zero, mem_ball_zero_iff] at hu
  have hmix : ∀ {q : Cut F.crit C.nodes} {u : ℂ} {x : C.carrier}, ‖u‖ < 2 → x ∈ F.core →
      (∀ s, x ∉ F.collar s) → (F.coord (.inl q)).symm u ≠ x := fun {q u x} hu hx hs he =>
    hs q (he ▸ F.symm_mem_collar ((F.symm_mem_core_iff hu.le).1 (he ▸ hx) rfl) hu)
  constructor
  · intro y y' h
    rcases F.exists_patch 0 hw y with ⟨q, u, hu, rfl⟩ | ⟨x, hx, hxs, rfl⟩ <;>
      rcases F.exists_patch 0 hw y' with ⟨q', u', hu', rfl⟩ | ⟨x', hx', hxs', rfl⟩
    · rw [F.baseMap_piecePatch hu, F.baseMap_piecePatch hu'] at h
      obtain ⟨hq, rfl⟩ := F.eq_of_symm_eq (hcase hu).le (hcase hu').le h
      rw [Sum.inl_injective hq]
    · rw [F.baseMap_piecePatch hu, F.baseMap_corePatch hx'] at h
      exact absurd h (hmix (hcase hu) hx' hxs')
    · rw [F.baseMap_piecePatch hu', F.baseMap_corePatch hx] at h
      exact absurd h.symm (hmix (hcase hu') hx hxs)
    · rw [F.baseMap_corePatch hx, F.baseMap_corePatch hx'] at h
      rw [h]
  · intro x
    by_cases hx : x ∈ F.core
    · exact ⟨_, F.baseMap_corePatch hx⟩
    obtain ⟨s, z, hz, rfl⟩ : ∃ s, x ∈ (F.coord (.inl s)).symm '' closedBall 0 1 :=
      mem_iUnion.1 (not_not.1 hx)
    have hu : z ∈ pieceDom (0 : Param F.crit C.nodes n) s := by
      rw [pieceDom_zero]
      exact closedBall_subset_ball one_lt_two hz
    exact ⟨_, F.baseMap_piecePatch hu⟩

/-- The map is holomorphic. -/
theorem mdifferentiable_baseMap : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F.baseMap hw) := by
  have := F.riemannSurface_carrier 0 hw
  obtain ⟨hP, hK⟩ := F.mdifferentiableOn_patches 0 hw
  intro y
  rcases F.exists_patch 0 hw y with ⟨q, u, hu, rfl⟩ | ⟨x, hx, -, rfl⟩
  · have husrc : u ∈ (F.piecePatch 0 hw q).source := by rwa [source_piecePatch]
    have hz : u ∈ (F.coord (.inl q)).target := F.closedBall_subset _ <| by
      rw [pieceDom_zero] at hu
      exact ball_subset_closedBall hu
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.coord (.inl q)).symm u :=
      ((F.contMDiffOn_coord_symm (.inl q)).contMDiffAt
        ((F.coord _).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.piecePatch 0 hw q).symm (F.piecePatch 0 hw q u) :=
      (mdifferentiableOn_symm_of_holomorphic (hP q)).mdifferentiableAt
        ((F.piecePatch 0 hw q).open_target.mem_nhds ((F.piecePatch 0 hw q).map_source husrc))
    refine (MDifferentiableAt.comp_of_eq (F.piecePatch 0 hw q u) h1 h2
      ((F.piecePatch 0 hw q).left_inv husrc)).congr_of_eventuallyEq ?_
    filter_upwards [(F.piecePatch 0 hw q).open_target.mem_nhds
      ((F.piecePatch 0 hw q).map_source husrc)] with y' hy'
    have hu' := (F.piecePatch 0 hw q).map_target hy'
    rw [source_piecePatch] at hu'
    conv_lhs => rw [← (F.piecePatch 0 hw q).right_inv hy', F.baseMap_piecePatch hu']
    rfl
  · have hxsrc : x ∈ (F.corePatch 0 hw).source := by rwa [source_corePatch]
    refine ((mdifferentiableOn_symm_of_holomorphic hK).mdifferentiableAt
      ((F.corePatch 0 hw).open_target.mem_nhds
        ((F.corePatch 0 hw).map_source hxsrc))).congr_of_eventuallyEq ?_
    filter_upwards [(F.corePatch 0 hw).open_target.mem_nhds
      ((F.corePatch 0 hw).map_source hxsrc)] with y' hy'
    have hx' := (F.corePatch 0 hw).map_target hy'
    rw [source_corePatch] at hx'
    conv_lhs => rw [← (F.corePatch 0 hw).right_inv hy', F.baseMap_corePatch hx']

/-- The normalisation of the model curve at zero is `C`. -/
def baseHomeomorph : F.Carrier 0 F.norm_zero_lt ≃ₜ C.carrier :=
  haveI := F.compactSpace_carrier 0 F.norm_zero_lt
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (F.bijective_baseMap (hw := F.norm_zero_lt)))
    F.mdifferentiable_baseMap.continuous

/-- On the core it is the identity. -/
theorem baseHomeomorph_ofCore (x : F.core) :
    F.baseHomeomorph (F.ofCore 0 F.norm_zero_lt x) = x :=
  F.baseMap_ofCore (hw := F.norm_zero_lt) x

/-- Every node is kept at zero. -/
def baseNodes : Fin C.nodes ≃ F.keptNode 0 :=
  (Equiv.subtypeUnivEquiv fun _ => rfl).symm

/-- **The curve is a model curve at zero.** -/
theorem isModelCurve_base :
    F.IsModelCurve 0 F.norm_zero_lt C F.baseHomeomorph F.baseNodes where
  holomorphic := F.mdifferentiable_baseMap
  node_eq l := by
    have hv : ∀ b : Bool, F.baseHomeomorph (F.specialPoint 0 F.norm_zero_lt (.inr (l, b))) =
        if b then (C.node l).2 else (C.node l).1 := fun b => by
      have h0 : F.specialValue 0 (.inr (l, b)) = 0 := by simp [specialValue, halfPow]
      rw [(F.specialPoint_markPoint_eq 0 F.norm_zero_lt).1, pieceSource_zero, h0]
      refine (F.baseMap_piecePatch ?_).trans (F.coord_branch l b)
      rw [pieceDom_zero]
      simp
    exact Prod.ext ((hv false).symm) ((hv true).symm)
  mark_eq i := by
    have hx : (F.coord (.inr i)).symm 0 ∈ F.core :=
      (F.symm_mem_core_iff (by simp)).2 fun h => absurd h (by simp)
    refine (F.coord_mark i).symm.trans ?_
    rw [(F.specialPoint_markPoint_eq 0 F.norm_zero_lt).2]
    exact (F.baseMap_corePatch hx).symm

end StableMappingClass.Moduli.CoverDiscs
