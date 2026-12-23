import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MirrorTrianglePiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.CapSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# The columns of a switched triangle in its own diagram

In the second configuration of a third move the kept layer projects onto itself, and the middle
state receives itself and the death of the small circle followed by the saddle, with the sign of
the exchange of `b` for `a`. These are the links of the mirror image turned upside down.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.mirrorEntry_left_layer`;
* `Canon.LinkHomology.ReidemeisterThreeData.mirrorEntry_left_middle`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror) (hD : (ofLinkDiagram D).IsPlanar)

/-- A state of the retract is linked to itself by the identity. -/
theorem leftLink_self {E E' : LinkDiagram} (N : ReidemeisterThreeData E E')
    (X : Finset (Fin E.numCrossings)) : N.leftLink X X = some Eq :=
  if_pos rfl

/-- A middle state is linked to the one with the small circle away from that circle. -/
theorem leftLink_small {E E' : LinkDiagram} (N : ReidemeisterThreeData E E')
    {X Y : Finset (Fin E.numCrossings)} (hne : Y ≠ X) (hc : N.crossingC ∉ X)
    (hY : Y = insert N.crossingB (X.erase N.crossingA)) :
    N.leftLink X Y = some fun p q =>
      q = p ∧ markedCircle p Y ≠ markedCircle (inl (N.crossingB, N.t)) Y :=
  (if_neg hne).trans (if_pos ⟨hc, hY⟩)

/-- A state of the retract is linked to no other state. -/
theorem leftLink_of_ne {E E' : LinkDiagram} (N : ReidemeisterThreeData E E')
    {X Y : Finset (Fin E.numCrossings)} (hne : Y ≠ X)
    (h : ¬(N.crossingC ∉ X ∧ Y = insert N.crossingB (X.erase N.crossingA))) :
    N.leftLink X Y = none :=
  (if_neg hne).trans (if_neg h)

/-- Exchanging `a` for `b` leads from the middle state to the one with the small circle. -/
theorem insert_erase_blockState {E E' : LinkDiagram} (N : ReidemeisterThreeData E E')
    (B : Finset N.Outer) :
    insert N.crossingB ((N.blockState false (true, false) B).erase N.crossingA) =
      N.blockState false (false, true) B := by
  obtain ⟨ho, ha, hb, hc⟩ := N.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨hab, hac, hbc⟩ := N.crossing_ne
  refine N.eq_blockState (fun x => ?_) ?_ ?_ ?_
  · simp [ho x, show x.1 ≠ N.crossingB from Ne.symm (x.2 1),
      show x.1 ≠ N.crossingA from Ne.symm (x.2 0)]
  · simp [hab]
  · simp
  · simp [hc, hac.symm, hbc.symm]

include hD in
/-- The marked side of the small circle, read in the switched diagram, is on the circle that the
cut closes. -/
theorem markedCircle_mirror_small (B : Finset M.Outer) :
    markedCircle (mirrorPoint D (inl (M.crossingB, M.t))) (M.mirrorBlock false (false, true) B) =
      markedCircle (inl (M.mirrorCornerEmb 0, M.mirrorBase 0 + orientSlot (!M.clockwise) 0))
        (M.mirrorBlock false (false, true) B) := by
  refine markedCircle_eq_of_local hD B (.symm _ _ ?_)
  have e : cornerPlace (D := (ofLinkDiagram D.mirror).toUnorientedVirtualTangleDiagram)
      M.clockwise M.cornerEmb M.triangleBase (1, 0) = inl (M.crossingB, M.t) :=
    (M.cornerPlace_eq (1, 0)).trans (congrArg inl M.localSlot_eq.2.2.2.2.2.1)
  have e' := (M.mirror_cornerPlace (0, 1)).trans (congrArg (mirrorPlace D) e)
  exact (congrArg ((ofLinkDiagram D).toUnorientedVirtualTangleDiagram.localSetoid
    M.mirrorOuterEmb (triangleState M.mirrorCornerEmb M.mirrorBase false (false, true))
    (cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (!M.clockwise) M.mirrorCornerEmb M.mirrorBase (0, 0))) e').mp
    M.isTriangleMove_mirror.small_corner.1

/-- The entries of a map out of one block of the switched triangle, put among all states. -/
theorem mirrorProjection_comp_diagonal (j : Bool) (q : Bool × Bool)
    {X : Finset M.Outer → UndottedCob k 0}
    (φ : ∀ B, (⟨stateSmoothing hD (M.mirrorBlock (Equiv.swap false true j) q B)⟩ :
      UndottedCob k 0) ⟶ X B) (B : Finset M.Outer) :
    let P := (layeredSplitting (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase
        (Equiv.swap false true j)) k hD
        (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π j ≫
      (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j))).π q ≫
        Mat_.diagonal φ
    P (M.mirrorBlock (Equiv.swap false true j) q B) B = φ B ∧
      ∀ S, M.mirrorBlock (Equiv.swap false true j) q B ≠ S → P S B = 0 :=
  ⟨layer_π_comp_diagonal (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase
      (Equiv.swap false true j))
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true)) φ B
      M.blockSign_mirrorBlock.1,
    fun _ h => layer_π_comp_diagonal_of_ne (L := fun j => triangleState M.mirrorCornerEmb
      M.mirrorBase (Equiv.swap false true j))
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true)) φ B h⟩

/-- The projection onto the kept layer is the identity turned upside down. -/
theorem mirrorEntry_left_layer (q : Bool × Bool) (B : Finset M.Outer)
    (A : Finset (Fin D.numCrossings)) :
    mirrorEntry k hD hD A (M.mirrorBlock true q B)
        (M.leftLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings))) =
      ((layeredSplitting (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase
          (Equiv.swap false true j)) k hD
          (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π false ≫
        (layerStates M.mirrorOuterEmb k hD
          (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) A B := by
  rw [show (layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q =
        (layerStates M.mirrorOuterEmb k hD
          (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q ≫
          Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD (M.mirrorBlock true q B)⟩ :
            UndottedCob k 0)) from
    ((congrArg (_ ≫ ·) (Mat_.diagonal_id _)).trans (Category.comp_id _)).symm]
  have hc : M.crossingC ∈ ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings)) := by
    rw [M.compl_mirrorBlock]
    exact M.mem_blockState.2.2.2.2 rfl
  by_cases h : M.mirrorBlock true q B = A
  · subst h
    refine Eq.trans ?_ (M.mirrorProjection_comp_diagonal k hD false q (fun B => 𝟙 _) B).1.symm
    refine (congrArg (mirrorEntry k hD hD _ _) (M.leftLink_self _)).trans
      ((mirrorEntry_of_sum_eq rfl).trans
        ((pointSurface_congr k hD hD (R' := Eq) ?_ ?_).trans (pointSurface_eq_id k hD _)))
    · rintro p z ⟨z', p', rfl, rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, rfl⟩
    · rintro p _ rfl
      obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
      exact ⟨_, _, ⟨p', p', rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine Eq.trans ?_
      ((M.mirrorProjection_comp_diagonal k hD false q (fun B => 𝟙 _) B).2 A h).symm
    exact (congrArg (mirrorEntry k hD hD _ _)
      (M.leftLink_of_ne (fun e => h (compl_injective e).symm) fun e => e.1 hc)).trans (smul_zero _)

/-- The projection to the middle state is the identity, and the links of the small circle turned
upside down with the sign of the exchange of `b` for `a`. -/
theorem mirrorEntry_left_middle (B : Finset M.Outer) (A : Finset (Fin D.numCrossings)) :
    mirrorEntry k hD hD A (M.mirrorBlock false (true, false) B)
        (M.leftLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings))) =
      ((layeredSplitting (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase
          (Equiv.swap false true j)) k hD
          (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.squareProjection hD k) A B := by
  have hm := M.isTriangleMove_mirror
  let L : Bool → Bool × Bool → Finset (Fin (ofLinkDiagram D).numCrossings) := fun j =>
    triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j)
  let hbij := hm.bijective_triangleState (Equiv.swap false true)
  have hS : ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) =
      M.blockState false (true, false) Bᶜ := M.compl_mirrorBlock
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := Bᶜ)
  have ha' : M.crossingA ∈
      ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    hS.symm ▸ ha.2 rfl
  have hb' : M.crossingB ∉
      ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    hS.symm ▸ fun h => Bool.noConfusion (hb.1 h)
  have hc' : M.crossingC ∉
      ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    hS.symm ▸ fun h => Bool.noConfusion (hc.1 h)
  have hsmall : insert M.crossingB
      (((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).erase M.crossingA) =
      ((M.mirrorBlock false (false, true) B)ᶜ : Finset (Fin D.numCrossings)) := by
    refine (congrArg (fun X => insert M.crossingB (Finset.erase X M.crossingA)) hS).trans ?_
    exact (M.insert_erase_blockState Bᶜ).trans
      (M.compl_mirrorBlock (i := false) (q := (false, true)) (B := B)).symm
  have hne : M.mirrorBlock false (true, false) B ≠ M.mirrorBlock false (false, true) B :=
    fun e => by
      exact hb' ((congrArg (M.crossingB ∈ ·) (hsmall.trans (congrArg compl e.symm))).mp
        (Finset.mem_insert_self _ _))
  refine Eq.trans ?_ (congrFun (congrFun (hm.comp_squareProjection_eq hD M.mirrorBase_two
    (N := allStates k hD) ((layeredSplitting (L := L) k hD hbij).π true)) A) B).symm
  refine Eq.trans ?_ (Mat_.add_apply (M := allStates k hD) (N := blockStates M.mirrorOuterEmb k hD
    (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false))) _ _ A B).symm
  by_cases h₁ : M.mirrorBlock false (true, false) B = A
  · subst h₁
    refine Eq.trans ?_ (congrArg₂
      (fun x y : StateHom k hD hD _ _ => x + y)
      (layer_π_comp_diagonal (L := L) (j := true) (q := (true, false)) hbij _ B
        M.blockSign_mirrorBlock.1)
      (layer_π_comp_diagonal_of_ne (L := L) (j := true) (q := (false, true)) hbij _ B
        hne.symm)).symm
    refine (congrArg (mirrorEntry k hD hD _ _) (M.leftLink_self _)).trans
      ((mirrorEntry_of_sum_eq rfl).trans
        ((pointSurface_congr k hD hD (R' := Eq) ?_ ?_).trans
          ((pointSurface_eq_id k hD _).trans (add_zero _).symm)))
    · rintro p z ⟨z', p', rfl, rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, rfl⟩
    · rintro p _ rfl
      obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
      exact ⟨_, _, ⟨p', p', rfl, rfl, rfl⟩, rfl, rfl⟩
  by_cases h₂ : M.mirrorBlock false (false, true) B = A
  · subst h₂
    refine Eq.trans ?_ (congrArg₂
      (fun x y : StateHom k hD hD _ _ => x + y)
      (layer_π_comp_diagonal_of_ne (L := L) (j := true) (q := (true, false)) hbij _ B h₁)
      (layer_π_comp_diagonal (L := L) (j := true) (q := (false, true)) hbij _ B
        M.blockSign_mirrorBlock.1)).symm
    refine (congrArg (mirrorEntry k hD hD _ _) (M.leftLink_small
      (fun e => h₁ (compl_injective e).symm) hc' hsmall.symm)).trans
      ((mirrorEntry_of_sum_eq_succ ((congrArg
        (fun X : Finset (Fin D.numCrossings) => ∑ c ∈ X, (c : ℕ)) hsmall.symm).trans
        (M.sum_exchange ha' hb'))).trans (Eq.trans ?_ (zero_add _).symm))
    have he : IsTriangleMove.capSaddleExponent M.mirrorCornerEmb = 1 := by
      have hlt : ∀ j : Fin 3, j ≠ 2 → M.mirrorCornerEmb j < M.mirrorCornerEmb 2 := by
        intro j hj
        refine Fin.lt_def.2 ?_
        show D.numCrossings - 3 + ((Equiv.swap (0 : Fin 3) 1 j : Fin 3) : ℕ) <
          D.numCrossings - 3 + ((Equiv.swap (0 : Fin 3) 1 2 : Fin 3) : ℕ)
        exact Nat.add_lt_add_left (by revert j; decide) _
      simp only [IsTriangleMove.capSaddleExponent, Finset.filter_singleton]
      rw [if_neg (not_lt_of_gt (hlt 1 (by decide))), if_neg (not_lt_of_gt (hlt 0 (by decide)))]
      rfl
    refine congrArg₂ (fun (a : k) u => a • u) (by rw [he, pow_one]) ?_
    have hcut := hm.isCuts.2.1
    have hcov := hm.covBys_odd M.mirrorBase_two
    refine Eq.trans ?_ (Eq.trans (cap_comp_saddle_comp_relabel k hD hD
      (joinState_covBy_of_local (hm.not_mem _ _) hcov.2.1.1 B)
      (B := M.mirrorBlock false (true, false) B) (φ := id) (Equiv.refl _) (fun _ => rfl)
      (Cobordism.matching_eq_of_isEmpty _ _)
      ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hD hD B)
      ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hD hD B)
      (inl (M.mirrorCornerEmb 0, M.mirrorBase 0 + orientSlot (!M.clockwise) 0))
      (fun z hz => hcut.circleEquiv_of_ne (hm.not_mem _ _) (hm.not_mem _ _) hD B hz)
      ?_).symm ?_)
    · have hbt := M.markedCircle_mirror_small hD B
      refine pointSurface_congr k hD hD (fun p z h => ?_) fun p z h => ?_
      · obtain ⟨z', p', ⟨rfl, hp⟩, rfl, rfl⟩ := h
        exact ⟨mirrorPoint D p', mirrorPoint D p', ⟨rfl, fun e => hp
          ((ReidemeisterOneData.markedCircle_mirrorPoint_iff D _ _ _).1 (e.trans hbt.symm))⟩,
          rfl, rfl⟩
      · obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
        exact ⟨mirrorPoint D p', mirrorPoint D p', ⟨p', p', ⟨rfl, fun e => h.2
          (((ReidemeisterOneData.markedCircle_mirrorPoint_iff D _ _ _).2 e).trans hbt)⟩,
          rfl, rfl⟩, rfl,
          ((closedCircleOf_eq_iff_markedCircle hD _ _).2 h.1).symm⟩
    · rintro (x | j)
      · obtain ⟨x' | j, hx', hS', hU⟩ := hm.exists_off_small_empty (inl x)
        · exact ⟨inl x', markedCircle_ne_of_closed hD (hm.not_mem _ _) B hcut.closed hx',
            (markedCircle_eq_of_local hD B hS').symm, (markedCircle_eq_of_local hD B hU).symm⟩
        · exact j.elim0
      · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
    · have gen : ∀ {W X Y Z : UndottedCob k 0} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (e : Z ⟶ Z),
          e = 𝟙 Z → f ≫ g ≫ h ≫ e = f ≫ g ≫ h := fun f g h e he => by
        rw [he, Category.comp_id]
      exact gen _ _ _ _ (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _)))
  refine Eq.trans ?_ (congrArg₂
      (fun x y : StateHom k hD hD _ _ => x + y)
    (layer_π_comp_diagonal_of_ne (L := L) (j := true) (q := (true, false)) hbij _ B h₁)
    (layer_π_comp_diagonal_of_ne (L := L) (j := true) (q := (false, true)) hbij _ B h₂)).symm
  exact ((congrArg (mirrorEntry k hD hD _ _) (M.leftLink_of_ne
    (fun e => h₁ (compl_injective e).symm)
    fun e => h₂ (compl_injective (e.2.trans hsmall)).symm)).trans (smul_zero _)).trans
    (add_zero _).symm

end Canon.LinkHomology.ReidemeisterThreeData
