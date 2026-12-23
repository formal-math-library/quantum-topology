/-
Maps of the interior of a handlebody from maps of the ball and of the 2-handles.
-/
import Canon.Models.Published5.OpenHandlebody.Basic

/-!
# Gluing maps of the ball and of the 2-handles

* `Published5.toUnitBall`: the radial retraction onto the closed unit ball.
* `Published5.StandardDiagram.isOpen_openHandlebody`: the interior of the handlebody is open.
* `Published5.StandardDiagram.isOpenHandlebodyEmbedding_of_inverse`: continuous maps of the ball and
  of the 2-handles that agree on the attaching regions and have a common continuous inverse on an
  open set exhibit the interior of the handlebody.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5

section Retraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial retraction of a normed space onto its closed unit ball. -/
def toUnitBall (x : F) : closedBall (0 : F) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩

/-- The retraction is continuous. -/
theorem continuous_toUnitBall : Continuous (toUnitBall : F → closedBall (0 : F) 1) :=
  (((continuous_const.max continuous_norm).inv₀ fun x => by positivity).smul
    continuous_id).subtype_mk _

/-- The retraction fixes the points of the ball. -/
theorem toUnitBall_coe (x : closedBall (0 : F) 1) : toUnitBall (x : F) = x := by
  refine Subtype.ext ?_
  show (max 1 ‖(x : F)‖)⁻¹ • (x : F) = x
  rw [max_eq_left (mem_closedBall_zero_iff.1 x.2), inv_one, one_smul]

end Retraction

namespace StandardDiagram

variable (X : StandardDiagram)

/-- The open attaching region of a 2-handle is open in the sphere. -/
theorem isOpen_attachingRegion (j : Fin X.numHandles) :
    IsOpen {x | ∃ (a : Circle) (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 ∧
      X.attachingMap j (a, b) = x} := by
  convert X.tube.isOpenMap (X.component j) (univ ×ˢ ball (0 : ℂ) 1) (isOpen_univ.prod isOpen_ball)
    using 1
  ext x
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨(Complex.arg a, b), ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw' := mem_ball_zero_iff.1 hw
    refine ⟨Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, hw', ?_⟩
    have h := X.tube.apply_arg_exp (X.component j) t w
    rw [attachingMap, Kirby.attachingMap, Circle.coe_exp]
    exact h

/-- The interior of the handlebody is open in the trace. -/
theorem isOpen_openHandlebody : IsOpen X.openHandlebody := by
  rw [← (Kirby.Trace.isQuotientMap_mk X.attachingMap).isOpen_preimage, isOpen_sum_iff]
  constructor
  · have h1 : IsClosed {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          x ∈ Kirby.Trace.exterior X.attachingMap ∧ x.1 = p.1} := by
      have hE : IsClosed (Kirby.Trace.exterior X.attachingMap) := by
        have : Kirby.Trace.exterior X.attachingMap = (⋃ j, {x | ∃ (a : Circle)
            (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 ∧ X.attachingMap j (a, b) = x})ᶜ := by
          ext x
          simp only [Kirby.Trace.exterior, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists,
            not_and]
        rw [this, isClosed_compl_iff]
        exact isOpen_iUnion X.isOpen_attachingRegion
      have : {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            x ∈ Kirby.Trace.exterior X.attachingMap ∧ x.1 = p.1} =
          Subtype.val ⁻¹' (Subtype.val '' Kirby.Trace.exterior X.attachingMap) := rfl
      rw [this]
      exact (isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _ hE).preimage
        continuous_subtype_val
    have h2 : IsOpen {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∀ a ∈ range X.centre,
          X.radius < ‖Kirby.secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖} := by
      have : {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∀ a ∈ range X.centre,
          X.radius < ‖Kirby.secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖} =
          ⋂ a ∈ range X.centre, {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            X.radius < ‖Kirby.secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖} := by
        ext p; simp
      rw [this]
      exact X.isDotConfiguration.1.isOpen_biInter fun a _ => isOpen_lt continuous_const
        ((Kirby.continuous_secondCoord.comp continuous_subtype_val).sub continuous_const).norm
    convert h2.inter h1.isOpen_compl using 1
    ext p
    rw [mem_preimage, mem_preimage, Kirby.Trace.mk_inl, X.ball_mem_openHandlebody_iff, mem_inter_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (h | ⟨j, a, b, hb, h⟩) ⟨x, hx, hxp⟩
      · rw [← hxp, mem_sphere_zero_iff_norm.1 x.2] at h
        exact lt_irrefl _ h
      · exact hx j a b hb (Subtype.ext (h.trans hxp.symm))
    · intro h
      by_contra! hcon
      have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 p.2) hcon.1
      exact h ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩,
        fun j a b hb e => hcon.2 j a b hb (congrArg Subtype.val e), rfl⟩
  · have : Sum.inr ⁻¹' (Kirby.Trace.mk X.attachingMap ⁻¹' X.openHandlebody) =
        {q : Fin X.numHandles × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 |
          ‖(q.2.2 : ℂ)‖ < 1} := by
      ext ⟨j, q⟩
      exact X.handle_mem_openHandlebody_iff j q
    rw [this]
    exact isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm
      continuous_const

variable {W : Type*} [TopologicalSpace W] {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W}

/-- Continuous maps of the ball and of the 2-handles that agree on the attaching regions and have a
common continuous inverse on an open set exhibit the interior of the handlebody there. -/
theorem isOpenHandlebodyEmbedding_of_inverse {V : Set W} (hV : IsOpen V)
    (hg : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody →
        ContinuousWithinAt g (closedBall 0 1) p)
    (hη : ∀ (j : Fin X.numHandles) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      ‖(q.2 : ℂ)‖ < 1 → ContinuousWithinAt (η j) (closedBall 0 1 ×ˢ closedBall 0 1) (q.1, q.2))
    (hglue : ∀ (j : Fin X.numHandles) (a : Circle) (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 →
      g (X.attachingMap j (a, b)) = η j (a, b))
    {ψ : W → Kirby.Trace X.attachingMap} (hψ : ContinuousOn ψ V)
    (hψg : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody →
        g p ∈ V ∧ ψ (g p) = Kirby.Trace.ball X.attachingMap p)
    (hψη : ∀ (j : Fin X.numHandles) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      ‖(q.2 : ℂ)‖ < 1 → η j (q.1, q.2) ∈ V ∧
        ψ (η j (q.1, q.2)) = Kirby.Trace.handle X.attachingMap j q)
    (hmem : V ⊆ X.handlebodyImage g η) :
    X.IsOpenHandlebodyEmbedding g η ∧ X.handlebodyImage g η = V := by
  have himg : X.handlebodyImage g η = V := by
    refine subset_antisymm ?_ hmem
    rintro y (⟨p, hp, rfl⟩ | ⟨j, q, hq, rfl⟩)
    · exact (hψg p hp).1
    · exact (hψη j q ((X.handle_mem_openHandlebody_iff j q).1 hq)).1
  refine ⟨?_, himg⟩
  -- the common map on representatives
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin X.numHandles × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → W :=
    Sum.elim (fun p => g p) fun q => η q.1 (q.2.1, q.2.2)
  have hF : ∀ x, Kirby.Trace.mk X.attachingMap x ∈ X.openHandlebody →
      F x ∈ V ∧ ψ (F x) = Kirby.Trace.mk X.attachingMap x := by
    rintro (p | ⟨j, q⟩) hx
    · exact hψg p hx
    · exact hψη j q ((X.handle_mem_openHandlebody_iff j q).1 hx)
  have hcompat : ∀ x y, Kirby.traceRel X.attachingMap x y →
      Kirby.Trace.mk X.attachingMap x ∈ X.openHandlebody → F x = F y := by
    rintro x y ⟨j, a, b, rfl, rfl⟩ hx
    refine hglue j a b ?_
    rw [Kirby.Trace.mk_inl, Kirby.Trace.ball_tube] at hx
    exact (X.handle_mem_openHandlebody_iff j _).1 hx
  have hFeq : ∀ x y, Kirby.Trace.mk X.attachingMap x = Kirby.Trace.mk X.attachingMap y →
      Kirby.Trace.mk X.attachingMap x ∈ X.openHandlebody → F x = F y := by
    intro x y hxy hx
    have h := Quot.eqvGen_exact (r := Kirby.traceRel X.attachingMap) hxy
    induction h with
    | rel x y h => exact hcompat x y h hx
    | refl x => rfl
    | symm x y h ih =>
      exact (ih hxy.symm (hxy ▸ hx)).symm
    | trans x y z h1 h2 ih1 ih2 =>
      have e1 : Kirby.Trace.mk X.attachingMap x = Kirby.Trace.mk X.attachingMap y := Quot.eqvGen_sound h1
      have e2 : Kirby.Trace.mk X.attachingMap y = Kirby.Trace.mk X.attachingMap z := Quot.eqvGen_sound h2
      exact (ih1 e1 hx).trans (ih2 e2 (e1 ▸ hx))
  let φ : Kirby.Trace X.attachingMap → W := fun x =>
    F (Function.surjInv (Kirby.Trace.surjective_mk X.attachingMap) x)
  have hφ : ∀ y, Kirby.Trace.mk X.attachingMap y ∈ X.openHandlebody →
      φ (Kirby.Trace.mk X.attachingMap y) = F y := by
    intro y hy
    have h := Function.surjInv_eq (Kirby.Trace.surjective_mk X.attachingMap)
      (Kirby.Trace.mk X.attachingMap y)
    refine hFeq _ _ h ?_
    rwa [h]
  have hφψ : ∀ x ∈ X.openHandlebody, φ x ∈ V ∧ ψ (φ x) = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := Kirby.Trace.surjective_mk X.attachingMap x
    rw [hφ y hx]
    exact hF y hx
  have hcont : ContinuousOn φ X.openHandlebody := by
    rw [(Kirby.Trace.isQuotientMap_mk X.attachingMap).continuousOn_isOpen_iff
      X.isOpen_openHandlebody]
    refine ContinuousOn.congr (f := F) (fun x hx => ContinuousAt.continuousWithinAt ?_)
      fun y hy => hφ y hy
    rcases x with p | ⟨j, q⟩
    · rw [← IsOpenEmbedding.inl.continuousAt_iff]
      exact (continuousWithinAt_iff_continuousAt_domRestrict g p.2).1 (hg p hx)
    · rw [← IsOpenEmbedding.inr.continuousAt_iff, ContinuousAt, nhds_prod_eq, nhds_discrete,
        Filter.pure_prod, Filter.tendsto_map'_iff]
      have h := hη j q ((X.handle_mem_openHandlebody_iff j q).1 hx)
      exact h.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).tendsto q,
          Filter.Eventually.of_forall fun r => ⟨r.1.2, r.2.2⟩⟩)
  have hr : range (fun x : X.openHandlebody => φ x) = V := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hφψ x x.2).1
    · intro hy
      rcases hmem hy with ⟨p, hp, rfl⟩ | ⟨j, q, hq, rfl⟩
      · exact ⟨⟨_, hp⟩, hφ (Sum.inl p) hp⟩
      · exact ⟨⟨_, hq⟩, hφ (Sum.inr (j, q)) hq⟩
  refine ⟨fun x => φ x, ⟨?_, hr ▸ hV⟩, ?_, ?_⟩
  · let f : X.openHandlebody → V := fun x => ⟨φ x, (hφψ x x.2).1⟩
    have hback : ∀ y : V, ψ y ∈ X.openHandlebody := fun y => by
      obtain ⟨x, hx⟩ := hr.symm.subset y.2
      rw [← hx]
      exact (hφψ x x.2).2.symm ▸ x.2
    have hf : IsEmbedding f := Function.LeftInverse.isEmbedding
      (f := fun y : V => (⟨ψ y, hback y⟩ : X.openHandlebody))
      (fun x => Subtype.ext (hφψ x x.2).2)
      ((continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _)
      ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _)
    exact IsEmbedding.subtypeVal.comp hf
  · rintro ⟨_, hx⟩ p rfl
    exact (hφ (Sum.inl p) hx).symm
  · rintro ⟨_, hx⟩ j q rfl
    exact (hφ (Sum.inr (j, q)) hx).symm

end StandardDiagram

end Published5

end
