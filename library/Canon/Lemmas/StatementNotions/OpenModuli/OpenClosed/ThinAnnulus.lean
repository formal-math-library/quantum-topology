/-
The annulus that is a single collar.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# The thin annulus

## Main definitions

* `StatementNotions.OpenModuli.ThinAnnulus.family`: the annulus that is a single collar, incoming and
  outgoing at once.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace ThinAnnulus

/-- The model of the collar of a closed boundary. -/
abbrev fullAnnulus : Opens (EuclideanHalfSpace 2) := collar (.inl 0 : Fin 1 ⊕ Fin 0)

/-- The distance from the centre of the annulus. -/
abbrev radius (z : fullAnnulus) : ℝ := collarRadius (.inl 0 : Fin 1 ⊕ Fin 0) z

theorem continuous_radius : Continuous radius :=
  ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm

theorem isEmpty_boundary : IsEmpty ((𝓡∂ 2).boundary fullAnnulus) := ⟨fun x => by
  have h0 := HalfDiscs.mem_boundary_iff.1 x.2
  have h := PiLp.norm_apply_le (x.1.1.1 - !₂[9, 0]) 0
  rw [PiLp.sub_apply, h0] at h
  have h8 : ‖x.1.1.1 - !₂[9, 0]‖ < 8 := x.1.2.2
  norm_num at h
  linarith⟩

theorem isCollar (n : ℕ) (E : Set fullAnnulus) :
    IsCollar (n := n) (fun _ (x : fullAnnulus) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _))
      (fun _ z => z) E :=
  have h (z : fullAnnulus) : z.1 = affineMap 0 1 zero_le_one z.1 := (affineMap_zero_one z.1).symm
  ⟨isEmbeddingFamily_of_coe_eq_affineMap one_pos h n,
    fun _ => mfderiv_planeI_of_coe_eq_affineMap one_pos h, fun _ _ _ _ => rfl⟩

theorem isCompact_core : IsCompact ({z | radius z < 2} ∪ {z | 4 < radius z})ᶜ := by
  let K : Set Plane := {x | 0 ≤ x 0} ∩ {x | 2 ≤ ‖x - !₂[9, 0]‖} ∩ Metric.closedBall !₂[9, 0] 4
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left <|
    (isClosed_le continuous_const (by fun_prop)).inter <|
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hι : IsInducing fun x : fullAnnulus => x.1.1 := .comp .subtypeVal .subtypeVal
  refine ((hι.isCompact_preimage_iff fun x hx => ?_).2 hK).of_isClosed_subset
    ((isOpen_lt continuous_radius continuous_const).union
      (isOpen_lt continuous_const continuous_radius)).isClosed_compl fun x hx => ?_
  · have h4 : ‖x - !₂[9, 0]‖ ≤ 4 := mem_closedBall_iff_norm.1 hx.2
    have h2 : 2 ≤ ‖x - !₂[9, 0]‖ := hx.1.2
    exact ⟨⟨⟨x, hx.1.1⟩, one_lt_two.trans_le h2, h4.trans_lt (by norm_num)⟩, rfl⟩
  · have h2 : 2 ≤ radius x := not_lt.1 fun h => hx (.inl h)
    have h4 : radius x ≤ 4 := not_lt.1 fun h => hx (.inr h)
    exact ⟨⟨x.1.2, h2⟩, mem_closedBall_iff_norm.2 h4⟩

theorem iUnion_eq (f : Fin 1 ⊕ Fin 0 → Set fullAnnulus) : ⋃ i, f i = f (.inl 0) := by
  rw [iUnion_sum, iUnion_of_empty (fun i : Fin 0 => f (.inr i)), union_empty]
  exact iSup_unique (ι := Fin 1) (f := fun i => f (.inl i))

/-- The annulus that is a single collar, incoming and outgoing at once. -/
def family (L : Type u) (n : ℕ) :
    OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
      ⟨1, 0, Fin.elim0, Fin.elim0⟩ n :=
  have := borderedRiemannSurface_opens fullAnnulus
  have := isEmpty_boundary
  { carrier := fullAnnulus
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface _ n
    incoming := fun
      | .inl _, _, z => z
      | .inr i, _, _ => i.elim0
    isCollar_incoming := fun
      | .inl _ => isCollar n _
      | .inr i => i.elim0
    tendsto_incoming := fun
      | .inl _, _ => HalfDiscs.tendsto_cocompact_of_comp _ continuous_radius (fun x => x.2.1.ne')
        fun _ => rfl
      | .inr i, _ => i.elim0
    incoming_ne := fun
      | .inl i, .inl i', h => absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i i')) h
      | .inr i, _, _ => i.elim0
      | .inl _, .inr i, _ => i.elim0
    outgoing := fun
      | .inl _, _, z => z
      | .inr i, _, _ => i.elim0
    isCollar_outgoing := fun
      | .inl _ => isCollar n _
      | .inr i => i.elim0
    tendsto_outgoing := fun
      | .inl _, _ => HalfDiscs.tendsto_cocompact_of_comp _ continuous_radius (fun x => x.2.2.ne)
        fun _ => rfl
      | .inr i, _ => i.elim0
    outgoing_ne := fun
      | .inl i, .inl i', h => absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i i')) h
      | .inr i, _, _ => i.elim0
      | .inl _, .inr i, _ => i.elim0
    radius_le_radius := fun
      | .inl _, .inl _, _, _, _, h => (congrArg radius h).ge
      | .inr i, _, _, _, _, _ => i.elim0
      | .inl _, .inr i, _, _, _, _ => i.elim0
    isCompact_core := fun _ => (congrArg₂ (fun s t => IsCompact (s ∪ t)ᶜ)
      ((iUnion_eq _).trans (image_id _)) ((iUnion_eq _).trans (image_id _))).mpr isCompact_core
    nonempty_boundary := fun _ x => .inr ⟨(0 : Fin 1), x, mem_connectedComponent⟩
    label := isEmptyElim
    isLocallyConstant_label := IsLocallyConstant.of_discrete _
    label_incoming := fun i => i.elim0
    label_outgoing := fun i => i.elim0 }

end ThinAnnulus

end StatementNotions.OpenModuli

end
