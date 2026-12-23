/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Colours

/-!
# Ends of a part are ends of the glued graph

A coloured `G`-graph is a part of another one, and its incoming or its outgoing surface is carried
onto that of the larger one.  Then a coloured surface that is this end of the part is this end of
the larger graph.

## Main results

* `Supplements.GraphHQFT.exists_endIso_of_part`: the isomorphism onto the end.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} (F : P.Part Q h j)

/-- The colours of the arcs of a part. -/
def ofPart : Restricts Q.colouring.toPrecolouring P.colouring.toPrecolouring h F.map F.arc where
  iso := F.colourIso
  iso_left β γ' γ'' hγ p r γ hr a b c hb ha hc h := by
    subst h
    rw [S.action.compIso_rfl]
    exact (F.colourIso_detour β γ' γ'' hγ γ hr a b hb ha hc).symm
  iso_right γ' p p' r β γ γ'' hγ hr a b c hb ha hc h := by
    subst h
    rw [S.action.compIso_rfl]
    exact (F.colourIso_detour' γ' β γ γ'' hγ hr a b hb ha hc).symm

variable {M : ColouredSurface S φ} {o : Bool} (r : M.EndIso P o)

/-- The direction of a marked point is that of the framing of the arc in the larger graph. -/
theorem sameRay_direction_of_part {a : M.marks}
    (H : j (r.toFun a) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W) : SameRay ℝ
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j ∘ r.toFun) (a : M.M) (M.direction a).someVector)
    (velocity (Q.graph.rise (.inl (F.arc (r.tip a).1)) (1 / 2, level (r.tip a).2))) := by
  let c : ℝ → P.space.W := P.graph.rise (.inl (r.tip a).1) (1 / 2, level (r.tip a).2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : M.M)
  let E : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (r.toFun a)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 := by
    by_contra h
    exact P.graph.velocity_end_ne_zero (r.tip_notMem a)
      (by rw [velocity, mfderiv_zero_of_not_mdifferentiableAt h]; rfl)
  have h₁ := congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => B 1)
    (mfderiv_comp (0 : ℝ) (F.contMDiff.mdifferentiable (by simp) (c 0)) hc)
  rw [show c 0 = r.toFun a from (r.apply_mark a).symm] at h₁
  have h₂ : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j ∘ r.toFun) (a : M.M) = E.comp A :=
    mfderiv_comp (a : M.M) (F.contMDiff.mdifferentiable (by simp) (r.toFun a))
      (r.contMDiff.mdifferentiable (by simp) (a : M.M))
  refine (congrArg₂ (SameRay ℝ (M := EuclideanSpace ℝ (Fin (2 + 1)))) (congrArg
    (fun B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      B (M.direction a).someVector) h₂) ((velocity_congr fun z hz => ?_).trans h₁)).mpr
        ((r.direction_eq a).map E.toLinearMap)
  exact arc_eq_of_end F H ⟨by norm_num, RibbonGraph.level_mem _, hz⟩ (by norm_num)

variable {s : M.M → Q.space.W} (hs : ∀ m, s m = j (r.toFun m)) {p : M.Point} {a : M.marks}
  {q : Q.Point}

/-- The isomorphism of the colours of a marked point and of the arc of the larger graph there. -/
def partEndIso (γ : M.Track p a) (τ : Q.Track q (.inl (F.arc (r.tip a).1)))
    (H : MarkedSurface.MapsTrack s γ τ) : M.colour γ ≅ Q.colouring.colour τ :=
  r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫
    (F.colourIso τ (r.track γ) rfl 1 (differsBy_track F hs rfl H) ≪≫ S.action.unitIso.app _).symm

/-- These isomorphisms agree with those for loops. -/
theorem partEndIso_comp (β : M.Loop p) (β' : Q.Detour q q) {γ γ' : M.Track p a}
    {τ τ' : Q.Track q (.inl (F.arc (r.tip a).1))} (hγ : γ.comp β = γ') (hτ : β'.trans τ = τ')
    (H : MarkedSurface.MapsTrack s γ τ) (H' : MarkedSurface.MapsTrack s γ' τ') (b : G)
    (hb : MarkedSurface.elem φ β = b) (hb' : GGraph.elem φ β' = b) :
    partEndIso F r hs γ' τ' H' ≪≫ Q.colouring.iso β' τ τ' hτ b hb' =
      M.iso β γ γ' hγ b hb ≪≫ (S.action.F b).mapIso (partEndIso F r hs γ τ H) := by
  have hl : (r.loop β).trans (r.track γ) = r.track γ' := by rw [← r.track_comp, hγ]
  have hd : GGraph.DiffersBy φ h F.map τ' (r.track γ) b := by
    have h := differsBy_elem_mul (differsBy_track F hs rfl H) β'
    rwa [hτ, hb', mul_one] at h
  have h₁ := (ofPart F).iso_left β' τ τ' hτ (r.track γ) rfl hb' (differsBy_track F hs rfl H) hd
    (mul_one b)
  have h₂ := (ofPart F).iso_right τ' (r.loop β) (r.track γ) (r.track γ') hl rfl
    ((r.elem_loop β).trans hb) (differsBy_track F hs rfl H') hd (one_mul b)
  rw [S.action.compIso_one] at h₁
  rw [S.action.one_compIso] at h₂
  refine (comp_symm_comp (r.colourIso_comp β (r.loop β) (r.mapsLoop_iff.2 rfl) γ γ' _ _ hγ hl
    (r.mapsTrack_iff.2 rfl) (r.mapsTrack_iff.2 rfl) b hb ((r.elem_loop β).trans hb))
      (h₂.trans h₁.symm)).trans ?_
  exact congrArg (M.iso β γ γ' hγ b hb ≪≫ ·) (Iso.ext ((S.action.F b).map_comp _ _).symm)

/-- **The ends of a part** that are ends of the larger graph: a coloured surface that is such an end
of the part is this end of the larger graph. -/
theorem exists_endIso_of_part
    (f : (endSurface P.space o).M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface Q.space o).M)
    (ho : (endSurface P.space o).orientation.IsPreserving (endSurface Q.space o).orientation f)
    (hp : f '' (endSurface P.space o).basepoints = (endSurface Q.space o).basepoints)
    (hf : ∀ m, endIncl Q.space o (f m) = j (endIncl P.space o m))
    (hs : ∀ m, j (r.toFun m) ∈ Q.graph.support ↔ r.toFun m ∈ P.graph.support) :
    ∃ s : M.EndIso Q o, s.toDiffeomorph = r.toDiffeomorph.trans f ∧
      r.Carries s (.refl M rfl) j F.Keeps := by
  have hj : ∀ m, endIncl Q.space o (f (r.toDiffeomorph m)) = j (r.toFun m) := fun m => hf _
  have hb : ∀ m, j (r.toFun m) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W := fun m =>
    hj m ▸ endIncl_mem Q.space o _
  have hm : ∀ m, endIncl Q.space o (f (r.toDiffeomorph m)) ∈ Q.graph.support ↔ m ∈ M.marks :=
    fun m => by rw [hj, hs]; exact r.mem_marks m
  let g : C(↥M.marksᶜ, ↥Q.graph.supportᶜ) :=
    ⟨fun m => ⟨j (r.toFun m), fun h => m.2 ((r.mem_marks m).1 ((hs m).1 h))⟩,
      (F.contMDiff.continuous.comp (r.contMDiff.continuous.comp
        continuous_subtype_val)).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' M.basepoints)
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) := fun m hm => by
    have h := hp.subset (mem_image_of_mem f (r.image_basepoints.subset (mem_image_of_mem _ hm)))
    cases o
    exacts [.inl (.inl ⟨_, h, hj m⟩), .inl (.inr ⟨_, h, hj m⟩)]
  let s : M.EndIso Q o :=
    { toDiffeomorph := r.toDiffeomorph.trans f
      isPreserving := ho.comp r.isPreserving (f.mdifferentiable (by simp))
        (r.toDiffeomorph.mdifferentiable (by simp))
      image_basepoints := by
        rw [← hp, ← r.image_basepoints, ← image_comp]
        rfl
      mem_marks := hm
      tip := fun a => (F.arc (r.tip a).1, (r.tip a).2)
      apply_mark := fun a => (hj a).trans ((congrArg j (r.apply_mark a)).trans
        (arc_eq_of_end F (hb a) ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
          (by norm_num)).symm)
      direction_eq := fun a => by
        have h := sameRay_direction_of_part F r (hb a)
        rwa [show j ∘ r.toFun = _ from funext fun m => (hj m).symm] at h
      sign_eq := r.sign_eq
      mapClass_eq := by
        refine ⟨⟨h.1.comap g hg, ?_⟩, h, fun m w hw => congrArg h.1.1 (Subtype.ext ?_)⟩
        · rw [← r.comap_mapClass, ← F.map.2]
          exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun m =>
            F.isPart.2.2.2 _ _ rfl))
        · exact ((hj m).symm.trans hw.symm)
      colourIso := partEndIso F r hj
      colourIso_comp := fun β β' _ γ γ' τ τ' hγ hτ H H' b hb hb' =>
        partEndIso_comp F r hj β β' hγ hτ H H' b hb hb' }
  refine ⟨s, rfl, ColouredSurface.EndIso.carries_refl_iff.2 ⟨hj, fun γ f' ⟨hr, ha, hf'⟩ => ?_⟩⟩
  exact congrArg (r.colourIso γ _ _ ≪≫ ·) (congrArg Iso.symm hf')

end Supplements.GraphHQFT
