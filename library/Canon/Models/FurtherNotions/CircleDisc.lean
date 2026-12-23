/-
A disc with one incoming closed boundary.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.HolomorphicMaps
import Mathlib.Analysis.Convex.Contractible

/-!
# The disc with one incoming closed boundary

## Main definitions

* `FurtherNotions.OpenClosedModuli.CircleDisc.family`: a disc whose boundary circle is an incoming
  closed boundary.
-/

open Set Filter Topology TopologicalSpace Manifold StatementNotions.OpenModuli
open StatementNotions.OpenModuli.ThinAnnulus (fullAnnulus isEmpty_boundary continuous_radius)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.CircleDisc

/-- The disc of radius `1` about `9 i`. -/
def disc : Opens (EuclideanHalfSpace 2) where
  carrier := {x | ‖x.1 - !₂[9, 0]‖ < 1}
  is_open' := isOpen_lt (by fun_prop) continuous_const

theorem norm_centred_lt_one (x : disc) : ‖centred x.1‖ < 1 := (norm_centred x.1).trans_lt x.2

/-- The point of the disc with a given position relative to `9 i`. -/
def point (w : ℂ) (hw : ‖w‖ < 1) : disc :=
  ⟨ofCentred w, by
    rw [← centred_ofCentred (hw.le.trans (by norm_num)), norm_centred] at hw
    exact hw⟩

theorem centred_point {w : ℂ} (hw : ‖w‖ < 1) : centred (point w hw).1 = w :=
  centred_ofCentred (hw.le.trans (by norm_num))

/-- The collar of the boundary: `w ↦ 1 / w`, where `w` is the position relative to `9 i`. -/
def incoming (z : fullAnnulus) : disc := point (centred z.1)⁻¹
  ((norm_inv _).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_norm_centred z)))

theorem centred_incoming (z : fullAnnulus) : centred (incoming z).1 = (centred z.1)⁻¹ :=
  centred_point _

theorem norm_incoming (z : fullAnnulus) :
    ‖(incoming z).1.1 - !₂[9, 0]‖ = (ThinAnnulus.radius z)⁻¹ := by
  rw [← norm_centred, centred_incoming, norm_inv, norm_centred]
  rfl

theorem centred_ne_zero (z : fullAnnulus) : centred z.1 ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans (one_lt_norm_centred z))

theorem injective_incoming : Function.Injective incoming := fun z w h =>
  Subtype.ext (centred_injective (inv_injective (((centred_incoming z).symm.trans
    (congrArg (fun x : disc => centred x.1) h)).trans (centred_incoming w))))

theorem isCollar_incoming (n : ℕ) (E : Set fullAnnulus) :
    IsCollar (n := n) (fun _ (x : disc) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _))
      (fun _ => incoming) E :=
  isCollar_of_analyticAt centred_incoming (fun z => analyticAt_inv (centred_ne_zero z))
    (fun z => by
      rw [deriv_inv]
      exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (centred_ne_zero z)))) injective_incoming n E

theorem nonneg_of_mem_ball {x : Plane} (hx : x ∈ Metric.ball !₂[9, 0] 1) : 0 ≤ x 0 := by
  have h := (PiLp.norm_apply_le (x - !₂[9, 0]) 0).trans_lt (mem_ball_iff_norm.1 hx)
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  have h9 : (!₂[9, 0] : Plane) 0 = 9 := rfl
  linarith [(abs_lt.1 h).1]

/-- The disc as a disc in the plane. -/
def toBall : disc ≃ₜ Metric.ball (!₂[9, 0] : Plane) 1 where
  toFun x := ⟨x.1.1, mem_ball_iff_norm.2 x.2⟩
  invFun x := ⟨⟨x.1, nonneg_of_mem_ball x.2⟩, mem_ball_iff_norm.1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk fun x => nonneg_of_mem_ball x.2).subtype_mk
      fun x => mem_ball_iff_norm.1 x.2

instance : ContractibleSpace disc :=
  have h : Convex ℝ (Metric.ball (!₂[9, 0] : Plane) 1) := convex_ball _ _
  have := h.contractibleSpace ⟨_, Metric.mem_ball_self one_pos⟩
  toBall.toHomotopyEquiv.contractibleSpace

theorem exists_incoming_eq {x : disc} (hx : 2⁻¹ < ‖x.1.1 - !₂[9, 0]‖) :
    ∃ z, ThinAnnulus.radius z < 2 ∧ incoming z = x := by
  rw [← norm_centred] at hx
  have h0 : 0 < ‖centred x.1‖ := lt_trans (by norm_num) hx
  have h1 : 1 < ‖(centred x.1)⁻¹‖ := norm_inv (centred x.1) ▸
    (one_lt_inv₀ h0).2 (norm_centred_lt_one x)
  have h2 : ‖(centred x.1)⁻¹‖ < 2 := norm_inv (centred x.1) ▸ inv_lt_of_inv_lt₀ two_pos hx
  obtain ⟨z, hz⟩ := exists_centred_eq h1 (h2.trans (by norm_num))
  rw [← hz, norm_centred] at h2
  refine ⟨z, h2, Subtype.ext (centred_injective ?_)⟩
  rw [centred_incoming, hz, inv_inv]

theorem isCompact_core : IsCompact (incoming '' {z | ThinAnnulus.radius z < 2})ᶜ := by
  let K : Set Plane := Metric.closedBall !₂[9, 0] 2⁻¹
  have hι : IsInducing fun x : disc => x.1.1 := .comp .subtypeVal .subtypeVal
  refine ((hι.isCompact_preimage_iff fun x hx => ?_).2 (isCompact_closedBall _ _ : IsCompact K))
    |>.of_isClosed_subset ((((isCollar_incoming 0 ∅).1.isOpenEmbedding
      (Classical.arbitrary _)).isOpenMap _
      (isOpen_lt continuous_radius continuous_const)).isClosed_compl) fun x hx => ?_
  · have h := Metric.closedBall_subset_ball (by norm_num : (2⁻¹ : ℝ) < 1) hx
    exact ⟨⟨⟨x, nonneg_of_mem_ball h⟩, mem_ball_iff_norm.1 h⟩, rfl⟩
  · refine mem_closedBall_iff_norm.2 (not_lt.1 fun h => hx ?_)
    obtain ⟨z, hz, rfl⟩ := exists_incoming_eq h
    exact ⟨z, hz, rfl⟩

theorem tendsto_incoming :
    Tendsto incoming (comap ThinAnnulus.radius (𝓝[>] 1)) (cocompact disc) := by
  refine HalfDiscs.tendsto_cocompact_of_comp (F := fun x => (max ‖x.1.1 - !₂[9, 0]‖ 8⁻¹)⁻¹) _
    (Continuous.inv₀ (by fun_prop) fun x => (lt_max_of_lt_right (by norm_num)).ne')
    (fun x => ?_) fun z => ?_
  · exact inv_eq_one.not.2 (max_lt x.2 (by norm_num)).ne
  · rw [norm_incoming, max_eq_left (inv_anti₀ (one_pos.trans z.2.1) z.2.2.le), inv_inv]

theorem iUnion_union_iUnion (f : Fin 1 ⊕ Fin 0 → Set disc) (g : Fin 0 ⊕ Fin 0 → Set disc) :
    (⋃ i, f i) ∪ ⋃ j, g j = f (.inl 0) := by
  rw [iUnion_of_empty g, union_empty, iUnion_sum, iUnion_of_empty fun i : Fin 0 => f (.inr i),
    union_empty]
  exact iSup_unique (ι := Fin 1) (f := fun i => f (.inl i))

theorem isEmpty_boundary_disc : IsEmpty ((𝓡∂ 2).boundary disc) := ⟨fun x => by
  have h0 := HalfDiscs.mem_boundary_iff.1 x.2
  have h := (PiLp.norm_apply_le (x.1.1.1 - !₂[9, 0]) 0).trans_lt x.1.2
  rw [PiLp.sub_apply, h0] at h
  norm_num at h⟩

/-- The disc whose boundary circle is an incoming closed boundary. -/
def family (L : Type u) (n : ℕ) :
    OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
      ⟨0, 0, Fin.elim0, Fin.elim0⟩ n :=
  have := borderedRiemannSurface_opens disc
  have := isEmpty_boundary_disc
  { carrier := disc
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface _ n
    incoming := fun
      | .inl _, _, z => incoming z
      | .inr i, _, _ => i.elim0
    isCollar_incoming := fun
      | .inl _ => isCollar_incoming n _
      | .inr i => i.elim0
    tendsto_incoming := fun
      | .inl _, _ => tendsto_incoming
      | .inr i, _ => i.elim0
    incoming_ne := fun
      | .inl i, .inl i', h => absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i i')) h
      | .inr i, _, _ => i.elim0
      | .inl _, .inr i, _ => i.elim0
    outgoing := fun
      | .inl i, _, _ => i.elim0
      | .inr i, _, _ => i.elim0
    isCollar_outgoing := fun
      | .inl i => i.elim0
      | .inr i => i.elim0
    tendsto_outgoing := fun
      | .inl i, _ => i.elim0
      | .inr i, _ => i.elim0
    outgoing_ne := fun
      | .inl i, _, _ => i.elim0
      | .inr i, _, _ => i.elim0
    radius_le_radius := fun
      | _, .inl i, _, _, _, _ => i.elim0
      | _, .inr i, _, _, _, _ => i.elim0
    isCompact_core := fun _ =>
      (congrArg (fun s => IsCompact sᶜ) (iUnion_union_iUnion _ _)).mpr isCompact_core
    nonempty_boundary := fun _ x => .inr ⟨(0 : Fin 1), (nonempty_collar 0).some,
      PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _⟩
    label := isEmptyElim
    isLocallyConstant_label := IsLocallyConstant.of_discrete _
    label_incoming := fun i => i.elim0
    label_outgoing := fun i => i.elim0 }

end FurtherNotions.OpenClosedModuli.CircleDisc

end
