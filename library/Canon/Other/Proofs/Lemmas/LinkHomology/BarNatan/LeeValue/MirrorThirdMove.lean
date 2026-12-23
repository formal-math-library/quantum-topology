import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Mirror
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMoveRetract

/-!
# Values in the columns of the two projections of a third move in the second configuration

A map of the inverse of such a move is carried to the one projection by the other, so at each state
whose complement lies in the retract of the mirror images its values are those of the links of the
mirror images turned upside down. Where the small circle appears, the edges before the projection
cancel, and the values of a chain map form a cycle on the states of the filled colouring.

## Main results

* `ReidemeisterThreeData.sum_chainEntry_comp_projection`,
  `ReidemeisterThreeData.colourEntry_column_of_inSummand`,
  `ReidemeisterThreeData.colourEntry_column_of_small`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

theorem compl_covBy_compl_of_insert {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} {x : α}
    (h : x ∉ S) : (insert x S)ᶜ ⋖ Sᶜ :=
  Finset.covBy_iff_exists_insert.2 ⟨x, by simp, by ext y; by_cases y = x <;> simp_all⟩

theorem exists_compl_eq_insert {α : Type*} [Fintype α] [DecidableEq α] {T X : Finset α}
    (h : T ⋖ Xᶜ) : ∃ o, o ∉ X ∧ Tᶜ = insert o X := by
  obtain ⟨o, ho, e⟩ := Finset.covBy_iff_exists_insert.1 h
  have hX : o ∉ X := Finset.mem_compl.1 (e ▸ Finset.mem_insert_self o T)
  refine ⟨o, hX, ?_⟩
  rw [← compl_compl X, ← e]
  ext y
  by_cases hy : y = o
  · simp_all
  · simp [hy]

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- Another colouring of a state reaches it with value zero. -/
theorem colourEntry_projection_self_eq_zero {B : Finset (Fin D.numCrossings)}
    {k m : PointColouring D} (hk : IsColoured D B k) (hm : IsColoured D B m) (h : m ≠ k) :
    colourEntry m k (mirrorEntry ℤ hD hD B B (M.leftLink (Bᶜ : Finset (Fin D.numCrossings))
      (Bᶜ : Finset (Fin D.numCrossings)))) = 0 :=
  colourEntry_mirrorEntry_eq_zero (hDm := isPlanar_ofLinkDiagram_mirror hD)
    (hDm' := isPlanar_ofLinkDiagram_mirror hD) hm hk
    (M.colourEntry_leftLink_self_eq_zero (isColoured_mirror_iff.2 hk) (isColoured_mirror_iff.2 hm)
      fun e => h ((mirrorPoint_surjective D).injective_comp_right e).symm)

/-- Another state reaches one of the retract of the mirror images with value zero, and so does
another colouring of the same state. -/
theorem colourEntry_projection_eq_zero {A B : Finset (Fin D.mirror.numCrossings)}
    {k m : PointColouring D} (hS : M.InSummand (Bᶜ : Finset (Fin D.mirror.numCrossings)))
    (hk : IsCanonicalColour D B k) (hm : IsColoured D A m) (h : A ≠ B ∨ m ≠ k) :
    colourEntry m k (mirrorEntry ℤ hD hD A B (M.leftLink (Bᶜ : Finset (Fin D.mirror.numCrossings))
      (Aᶜ : Finset (Fin D.mirror.numCrossings)))) = 0 := by
  by_cases hA : A = B
  · subst hA
    exact M.colourEntry_projection_self_eq_zero hk.toIsColoured hm
      (h.resolve_left fun h => h rfl)
  · exact colourEntry_mirrorEntry_eq_zero (hDm := isPlanar_ofLinkDiagram_mirror hD)
      (hDm' := isPlanar_ofLinkDiagram_mirror hD) hm hk.toIsColoured
      (M.colourEntry_leftLink_eq_zero hS (isCanonicalColour_mirror_iff.2 hk)
        (fun e => hA (compl_injective e)) (isColoured_mirror_iff.2 hm))

/-- Where there is no link the projection has value zero. -/
theorem colourEntry_projection_of_none {r : ℤ} {A J : (ofLinkDiagram D).Layer r}
    (h : M.leftLink (oppositeState J) (oppositeState A) = none) (m n : PointColouring D) :
    colourEntry m n (mirrorEntry ℤ hD hD A.1 J.1
      (M.leftLink (oppositeState J) (oppositeState A))) = 0 := by
  rw [h]
  exact (congrArg (colourEntry m n) (smul_zero _)).trans (map_zero _)

theorem isUnit_colourEntry_projection_self {B : Finset (Fin D.mirror.numCrossings)}
    {k : PointColouring D} (hk : IsColoured D B k) :
    IsUnit (colourEntry k k (mirrorEntry ℤ hD hD B B (M.leftLink
      (Bᶜ : Finset (Fin D.mirror.numCrossings)) (Bᶜ : Finset (Fin D.mirror.numCrossings))))) :=
  isUnit_colourEntry_mirrorEntry (hDm := isPlanar_ofLinkDiagram_mirror hD)
    (hDm' := isPlanar_ofLinkDiagram_mirror hD) hk hk
    (M.isUnit_colourEntry_leftLink_self (isColoured_mirror_iff.2 hk))

open scoped Classical in
/-- The value of a map of the inverse move before a column of the projection is that of the column
of the other projection. -/
theorem sum_chainEntry_comp_projection
    {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ) {r : ℤ}
    {B' : (ofLinkDiagram D').Layer r} {J : (ofLinkDiagram D).Layer r}
    (hJ : M.InSummand (oppositeState J)) (k' : PointColouring D') (n : PointColouring D) :
    ∑ A : (ofLinkDiagram D).Layer r, ∑ m ∈ Finset.univ.filter (IsColoured D A.1),
        colourEntry k' m (chainEntry ℤ hD' hD ψ r B' A) *
          colourEntry m n (mirrorEntry ℤ hD hD A.1 J.1
            (M.leftLink (oppositeState J) (oppositeState A))) =
      colourEntry k' n (mirrorEntry ℤ hD' hD B'.1 J.1
        (M.rightLink (oppositeState J) (oppositeState B'))) := by
  have h := congrArg (colourEntry k' n) (hψ r B' J hJ)
  rw [map_sum] at h
  exact (Finset.sum_congr rfl fun A _ => (colourEntry_comp k' n _ _).symm).trans h

/-- At a state of the retract the value of a map of the inverse move is that of the other
projection, over that of the identity. -/
theorem colourEntry_column_of_inSummand
    {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ) {r : ℤ}
    {B' : (ofLinkDiagram D').Layer r} {B : (ofLinkDiagram D).Layer r}
    (hS : M.InSummand (oppositeState B)) {k : PointColouring D}
    (hk : IsCanonicalColour D B.1 k) (k' : PointColouring D') :
    colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) *
        colourEntry k k (mirrorEntry ℤ hD hD B.1 B.1
          (M.leftLink (oppositeState B) (oppositeState B))) =
      colourEntry k' k (mirrorEntry ℤ hD' hD B'.1 B.1
        (M.rightLink (oppositeState B) (oppositeState B'))) := by
  classical
  refine Eq.trans (Eq.symm ?_) (M.sum_chainEntry_comp_projection hψ hS k' k)
  refine (Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun A _ hA => Finset.sum_eq_zero
    fun m hm => mul_eq_zero_of_right _ (M.colourEntry_projection_eq_zero hS hk
      (Finset.mem_filter.1 hm).2 (.inl fun e => hA (Subtype.ext e)))).trans ?_
  exact Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.toIsColoured⟩)
    fun m hm hmk => mul_eq_zero_of_right _ (M.colourEntry_projection_eq_zero hS hk
      (Finset.mem_filter.1 hm).2 (.inr hmk))

include hD' in
open scoped Classical in
/-- Before the projection the edges out of a state at which `a` and `b` alone have the
`1`-smoothing in the mirror image cancel. -/
theorem sum_edgeEntry_comp_projection {U J : Finset (Fin D.mirror.numCrossings)}
    (hJ : M.InSummand (Jᶜ : Finset (Fin D.mirror.numCrossings)))
    (ha : M.crossingA ∈ (Uᶜ : Finset (Fin D.mirror.numCrossings)))
    (hb : M.crossingB ∈ (Uᶜ : Finset (Fin D.mirror.numCrossings)))
    (hc : M.crossingC ∉ (Uᶜ : Finset (Fin D.mirror.numCrossings))) :
    ∑ A, edgeEntry ℤ hD U A ≫ mirrorEntry ℤ hD hD A J (M.leftLink
      (Jᶜ : Finset (Fin D.mirror.numCrossings)) (Aᶜ : Finset (Fin D.mirror.numCrossings))) = 0 := by
  refine ((M.sum_edgeMatrix_comp_mirrorEntry ℤ hD hD' hJ).1 U).trans
    (Finset.sum_eq_zero fun J₁ hJ₁ => ?_)
  exact (congrArg (· ≫ _) ((congrArg (mirrorEntry ℤ hD hD U J₁)
    (M.leftLink_eq_none (Finset.mem_filter.1 hJ₁).2 ha hb hc)).trans (smul_zero _))).trans
      Limits.zero_comp

/-- A colouring read at the points of the mirror image colours the complementary state. -/
theorem isColoured_compl_of_mirror {l : PointColouring D} {n : PointColouring D.mirror}
    (hl : l ∘ mirrorPoint D = n) {X : Finset (Fin D.mirror.numCrossings)}
    (h : IsColoured D.mirror X n) : IsColoured D (Xᶜ : Finset (Fin D.mirror.numCrossings)) l := by
  subst hl
  exact isColoured_mirror_iff.1 ((compl_compl X).symm ▸ h :)

include hD' in
open scoped Classical in
/-- The projection to the small circle in terms of the edges into the state below. -/
theorem colourEntry_projection_mul_edgeEntry {X : Finset (Fin D.mirror.numCrossings)}
    {n : PointColouring D.mirror} (hn : IsCanonicalColour D.mirror X n) (hS : ¬ M.InSummand X)
    {l : PointColouring D} (hl : l ∘ mirrorPoint D = M.fillTriangle n)
    {X₀ X₁ : Finset (Fin D.mirror.numCrossings)} (h₀ : X₀ = X.erase M.crossingB)
    (h₁ : X₁ = insert M.crossingA X₀) {B T₀ T₁ : Finset (Fin D.mirror.numCrossings)} (eB : Bᶜ = X)
    (e₀ : T₀ᶜ = X₀) (e₁ : T₁ᶜ = X₁) :
    colourEntry l l (mirrorEntry ℤ hD hD B T₁ (M.leftLink X₁ X)) *
        colourEntry l l (edgeEntry ℤ hD T₁ T₀) =
      colourEntry l l (mirrorEntry ℤ hD hD T₁ T₁ (M.leftLink X₁ X₁)) *
        colourEntry l l (edgeEntry ℤ hD B T₀) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hn hS
  subst eB e₀ e₁
  set U : Finset (Fin D.mirror.numCrossings) := B.erase M.crossingA with hU
  have haU : M.crossingA ∉ U := Finset.notMem_erase _ _
  have haB' : M.crossingA ∈ B := by_contra fun h => haB (Finset.mem_compl.2 h)
  have hbB' : M.crossingB ∉ B := Finset.mem_compl.1 hbB
  have hcB' : M.crossingC ∈ B := by_contra fun h => hcB (Finset.mem_compl.2 h)
  have hBU : insert M.crossingA U = B := Finset.insert_erase haB'
  have hT₀ : T₀ = insert M.crossingB B := by
    refine compl_injective (h₀.trans ?_)
    ext y; simp [and_comm]
  have hT₁ : T₁ = insert M.crossingB U := by
    refine compl_injective (h₁.trans ((congrArg (insert M.crossingA) h₀).trans ?_))
    ext y
    by_cases hy : y = M.crossingA <;> simp [U, hy, hab, haB', and_comm]
  have col : ∀ {S : Finset (Fin D.mirror.numCrossings)},
      (∀ c, (∀ j, M.corner j ≠ c) → (c ∈ S ↔ c ∈ B)) → IsColoured D S l := fun {S} h => by
    refine isColoured_mirror_iff.1 (hl ▸ M.isColoured_fillTriangle_of_not hn hS fun c hc => ?_)
    exact Finset.mem_compl.trans ((not_congr (h c hc)).trans Finset.mem_compl.symm)
  have hcolB : IsColoured D B l := col fun c _ => Iff.rfl
  have hcolU : IsColoured D U l := col fun c h => by
    simp [U, show c ≠ M.crossingA from (h 0).symm]
  have hcol0 : IsColoured D T₀ l := col fun c h => by
    simp [hT₀, show c ≠ M.crossingB from (h 1).symm]
  have hcol1 : IsColoured D T₁ l := col fun c h => by
    simp [hT₁, U, show c ≠ M.crossingA from (h 0).symm, show c ≠ M.crossingB from (h 1).symm]
  have hb1 : M.crossingB ∈ T₁ := hT₁ ▸ Finset.mem_insert_self _ _
  have hc1 : M.crossingC ∈ T₁ := hT₁ ▸ by simp [U, hcB', hac.symm]
  have ha1 : M.crossingA ∉ T₁ := by simp [hT₁, hab, haU]
  have hS₁ : M.InSummand (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) :=
    .inr ⟨Finset.mem_compl.2 ha1, fun h => Finset.mem_compl.1 h hb1⟩
  -- the edges before the projection cancel
  have com := congrArg (colourEntry l l) (M.sum_edgeEntry_comp_projection (hD := hD) (hD' := hD')
    hS₁ (U := U) (Finset.mem_compl.2 haU) (Finset.mem_compl.2 (by simp [U, hbB']))
    (fun h => Finset.mem_compl.1 h (by simp [U, hcB', hac.symm])))
  have hsum : ∀ A, IsColoured D A l → colourEntry l l (edgeEntry ℤ hD U A ≫
      mirrorEntry ℤ hD hD A T₁ (M.leftLink (T₁ᶜ : Finset (Fin D.mirror.numCrossings))
        (Aᶜ : Finset (Fin D.mirror.numCrossings)))) =
      colourEntry l l (edgeEntry ℤ hD U A) * colourEntry l l (mirrorEntry ℤ hD hD A T₁
        (M.leftLink (T₁ᶜ : Finset (Fin D.mirror.numCrossings))
          (Aᶜ : Finset (Fin D.mirror.numCrossings)))) :=
    fun A hA => by
      refine (colourEntry_comp l l _ _).trans (Finset.sum_eq_single_of_mem l
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩) fun m hm hml => ?_)
      by_contra h
      exact hml (eq_of_colourEntry_edgeEntry_ne_zero hcolU (Finset.mem_filter.1 hm).2
        (left_ne_zero_of_mul h)).symm
  have hne : B ≠ T₁ := fun e => ha1 (e ▸ haB')
  rw [map_sum, map_zero] at com
  replace com := (congrArg₂ (· + ·) (hsum _ hcol1) (hsum _ hcolB)).symm.trans
    ((Finset.sum_eq_add_of_mem (f := fun A => colourEntry l l (edgeEntry ℤ hD U A ≫
      mirrorEntry ℤ hD hD A T₁ (M.leftLink (T₁ᶜ : Finset (Fin D.mirror.numCrossings))
        (Aᶜ : Finset (Fin D.mirror.numCrossings))))) T₁ B (Finset.mem_univ _) (Finset.mem_univ _)
      hne.symm fun A _ hA => ?_).symm.trans com)
  swap
  · refine (congrArg (colourEntry l l) ((congrArg (_ ≫ ·) ((congrArg (mirrorEntry ℤ hD hD A T₁)
      (M.leftLink_eq_none_of_ne (fun e => hA.1 (compl_injective e)) fun e => hA.2
        (compl_injective (e.trans ?_)))).trans (smul_zero _))).trans Limits.comp_zero)).trans
          (map_zero _)
    exact (congrArg (fun Z => insert M.crossingB (Z.erase M.crossingA)) h₁).trans
      ((congrArg (insert M.crossingB) ((Finset.erase_insert fun h =>
        haB (Finset.mem_of_mem_erase (h₀ ▸ h))).trans h₀)).trans (Finset.insert_erase hbB))
  -- the square above `U`
  have htog' : ∀ S T : Finset (Fin D.mirror.numCrossings),
      (∀ c, c ≠ M.crossingA → (c ∈ S ↔ c ∈ T)) → IsColoured D S l → IsColoured D T l :=
    fun S T h hS' => isColoured_mirror_iff.1 (hl ▸ M.isColoured_fillTriangle_toggle hn hy hz
      (fun c hc => Finset.mem_compl.trans ((not_congr (h c hc)).trans Finset.mem_compl.symm))
      (hl ▸ isColoured_mirror_iff.2 hS'))
  have h10 : insert M.crossingA T₁ = T₀ := by rw [hT₁, hT₀, Finset.insert_comm, hBU]
  have cov₁ : U ⋖ T₁ := hT₁ ▸ Finset.covBy_insert (by simp [U, hbB'])
  have cov₂ : T₁ ⋖ T₀ := h10 ▸ Finset.covBy_insert ha1
  have cov₃ : U ⋖ B := hBU ▸ Finset.covBy_insert haU
  have cov₄ : B ⋖ T₀ := hT₀ ▸ Finset.covBy_insert hbB'
  have sq : keyEdge hD l M.crossingA U T₁ * keyEdge hD l M.crossingA T₁ T₀ +
      keyEdge hD l M.crossingA U B * keyEdge hD l M.crossingA B T₀ = 0 :=
    (congrArg₂ (fun X Y => keyEdge hD l M.crossingA U T₁ * keyEdge hD l M.crossingA T₁ X +
        keyEdge hD l M.crossingA U Y * keyEdge hD l M.crossingA Y X) h10 hBU).symm.trans
      (keyEdge_square (hD := hD) (fun S _ =>
        ⟨htog' _ S fun c hc => Finset.mem_insert.trans (or_iff_right hc),
          htog' S _ fun c hc => (Finset.mem_insert.trans (or_iff_right hc)).symm⟩) haU ha1)
  have hkey : ∀ {S T : Finset (Fin D.numCrossings)}, IsColoured D S l → IsColoured D T l → S ⋖ T →
      keyEdge hD l M.crossingA S T = colourEntry l l (edgeEntry ℤ hD S T) := fun hS hT h =>
    (if_pos h).trans ((if_pos hS).trans (if_pos hT))
  rw [hkey hcolU hcol1 cov₁, hkey hcol1 hcol0 cov₂, hkey hcolU hcolB cov₃,
    hkey hcolB hcol0 cov₄] at sq
  refine mul_left_cancel₀ (isUnit_colourEntry_edgeEntry (hD := hD) hcolU hcolB cov₃).ne_zero ?_
  linear_combination colourEntry l l (edgeEntry ℤ hD T₁ T₀) * com -
    colourEntry l l
        (mirrorEntry ℤ hD hD T₁ T₁ (M.leftLink (T₁ᶜ : Finset (Fin D.mirror.numCrossings))
      (T₁ᶜ : Finset (Fin D.mirror.numCrossings)))) * sq

open scoped Classical in
/-- Where the three strands have one colour in the mirror image, the value follows from the
columns next to the state. -/
theorem colourEntry_column_of_small
    {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ) {r : ℤ}
    {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r}
    {k : PointColouring D} (hk : IsCanonicalColour D B.1 k) {k' : PointColouring D'}
    (hk' : IsCanonicalColour D' B'.1 k') (hS : ¬ M.InSummand (oppositeState B))
    {l : PointColouring D} (hl : l ∘ mirrorPoint D = M.fillTriangle (k ∘ mirrorPoint D))
    {X₁ X₃ : Finset (Fin D.mirror.numCrossings)}
    (hX₁ : X₁ = insert M.crossingA ((oppositeState B).erase M.crossingB))
    (hX₃ : X₃ = insert M.crossingC ((oppositeState B).erase M.crossingB))
    {T₁ T₃ : Finset (Fin D.mirror.numCrossings)} (e₁ : T₁ᶜ = X₁) (e₃ : T₃ᶜ = X₃)
    (h3 : colourEntry k' l
      (mirrorEntry ℤ hD' hD B'.1 T₃ (M.rightLink X₃ (oppositeState B'))) = 0) :
    colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) *
        colourEntry k l (mirrorEntry ℤ hD hD B.1 T₁ (M.leftLink X₁ (oppositeState B))) =
      colourEntry k' l
        (mirrorEntry ℤ hD' hD B'.1 T₁ (M.rightLink X₁ (oppositeState B'))) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hkm : IsCanonicalColour D.mirror (oppositeState B) (k ∘ mirrorPoint D) :=
    isCanonicalColour_mirror_iff.2 hk
  obtain ⟨⟨haB, hbB, hcB⟩, hy, hz⟩ := M.of_not_inSummand hkm hS
  subst e₁ e₃
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = (oppositeState B).erase M.crossingB := ⟨_, rfl⟩
  rw [← hX₀] at hX₁ hX₃
  have hbX₀ : M.crossingB ∉ X₀ := hX₀ ▸ Finset.notMem_erase _ _
  have haX₀ : M.crossingA ∉ X₀ := fun h => haB (Finset.mem_of_mem_erase (hX₀ ▸ h))
  have hcX₀ : M.crossingC ∉ X₀ := fun h => hcB (Finset.mem_of_mem_erase (hX₀ ▸ h))
  have hBins : insert M.crossingB X₀ = oppositeState B := hX₀ ▸ Finset.insert_erase hbB
  set T₀ : Finset (Fin D.mirror.numCrossings) := X₀ᶜ with hT₀
  have e₀ : (T₀ᶜ : Finset (Fin D.mirror.numCrossings)) = X₀ := compl_compl _
  have col : ∀ {S : Finset (Fin D.mirror.numCrossings)},
      (∀ c, (∀ j, M.corner j ≠ c) → (c ∈ (Sᶜ : Finset (Fin D.mirror.numCrossings)) ↔
        c ∈ oppositeState B)) → IsColoured D S l := fun {S} h =>
    isColoured_mirror_iff.1 (hl ▸ M.isColoured_fillTriangle_of_not hkm hS h)
  have hcol0 : IsColoured D T₀ l := col fun c h => by
    rw [e₀, hX₀]; simp [show c ≠ M.crossingB from (h 1).symm]
  have hcol1 : IsColoured D T₁ l := col fun c h => by
    rw [hX₁, hX₀]; exact M.outer_iff (fun c hi => (hi 0).symm) _ c h
  have hcol3 : IsColoured D T₃ l := col fun c h => by
    rw [hX₃, hX₀]; exact M.outer_iff (fun c hi => (hi 2).symm) _ c h
  have hcolB : IsColoured D B.1 l := col fun c _ => Iff.rfl
  have hc1 : M.crossingC ∉ (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) := by
    rw [hX₁]; simp [hac.symm, hcX₀]
  have hb1 : M.crossingB ∉ (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) := by
    rw [hX₁]; simp [hab.symm, hbX₀]
  have ha1 : M.crossingA ∈ (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) := by
    rw [hX₁]; exact Finset.mem_insert_self _ _
  have hm3 : M.crossingC ∈ (T₃ᶜ : Finset (Fin D.mirror.numCrossings)) := by
    rw [hX₃]; exact Finset.mem_insert_self _ _
  have hB1 : oppositeState B =
      insert M.crossingB ((T₁ᶜ : Finset (Fin D.mirror.numCrossings)).erase M.crossingA) := by
    rw [hX₁, Finset.erase_insert haX₀, hBins]
  have hne1 : B.1 ≠ T₁ := fun e => hb1 (e ▸ hbB)
  have hne3 : B.1 ≠ T₃ := fun e => hcB (e ▸ hm3 :)
  have hne13 : T₁ ≠ T₃ := fun e => hc1 (e ▸ hm3 :)
  have hcard : ∀ o, o ∉ X₀ → ∀ {S : Finset (Fin D.mirror.numCrossings)},
      Sᶜ = insert o X₀ → (S.card : ℤ) + 1 = T₀.card := fun o ho S e => by
    have h₁ : S ⋖ T₀ := by
      rw [hT₀, ← compl_compl S, e]
      exact compl_covBy_compl_of_insert ho
    obtain ⟨x, hx, e'⟩ := Finset.covBy_iff_exists_insert.1 h₁
    rw [← e', Finset.card_insert_of_notMem hx]
    push_cast
    rfl
  have hB₀ := hcard _ hbX₀ (S := B.1) hBins.symm
  have hr : (B.1.card : ℤ) - (ofLinkDiagram D).numNegative = r := B.2
  let L₁ : (ofLinkDiagram D).Layer r := ⟨T₁, (congrArg (fun x : ℤ => x - _)
    (add_right_cancel ((hcard _ haX₀ hX₁).trans hB₀.symm))).trans hr⟩
  let L₃ : (ofLinkDiagram D).Layer r := ⟨T₃, (congrArg (fun x : ℤ => x - _)
    (add_right_cancel ((hcard _ hcX₀ hX₃).trans hB₀.symm))).trans hr⟩
  let L₀ : (ofLinkDiagram D).Layer (r + 1) := ⟨T₀, (congrArg (fun x : ℤ => x - _)
    hB₀.symm).trans ((add_sub_right_comm _ _ _).trans (congrArg (· + 1) hr))⟩
  have d₁ : L₁ ≠ B := fun e => hne1 (congrArg Subtype.val e).symm
  have d₃ : B ≠ L₃ := fun e => hne3 (congrArg Subtype.val e)
  have d₁₃ : L₁ ≠ L₃ := fun e => hne13 (congrArg Subtype.val e)
  -- the column at `100`
  have col₁ := M.sum_chainEntry_comp_projection hψ (J := L₁) (B' := B') (.inr ⟨ha1, hb1⟩) k' l
  rw [Finset.sum_eq_add_of_mem L₁ B (Finset.mem_univ _) (Finset.mem_univ _) d₁ fun A _ hA =>
        Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ (M.colourEntry_projection_of_none
          (M.leftLink_eq_none_of_ne (fun e => hA.1 (Subtype.ext (compl_injective e)))
            fun e => hA.2 (Subtype.ext (compl_injective (e.trans hB1.symm)))) m l),
    Finset.sum_eq_single_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol1⟩) fun m hm hml =>
      mul_eq_zero_of_right _ (M.colourEntry_projection_self_eq_zero (B := L₁.1) hcol1
        (Finset.mem_filter.1 hm).2 hml)] at col₁
  have hkl : k ≠ l := fun e => M.fillTriangle_ne hkm hS ((congrArg (· ∘ mirrorPoint D) e).trans hl)
  rw [← Finset.sum_subset (s₁ := ({k, l} : Finset (PointColouring D)))
      (s₂ := Finset.univ.filter (IsColoured D B.1))
      (by simp [Finset.insert_subset_iff, hk.toIsColoured, hcolB]) fun m hm hm' => ?_,
    Finset.sum_pair hkl] at col₁
  swap
  · by_contra h0
    have hm := (Finset.mem_filter.1 hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
    have hv : colourEntry (l ∘ mirrorPoint D) (m ∘ mirrorPoint D)
        (linkEntry ℤ (isPlanar_ofLinkDiagram_mirror hD) (isPlanar_ofLinkDiagram_mirror hD)
          (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) (oppositeState B)
          (M.leftLink (T₁ᶜ : Finset (Fin D.mirror.numCrossings)) (oppositeState B))) ≠ 0 := fun e =>
      h0 (mul_eq_zero_of_right _ (colourEntry_mirrorEntry_eq_zero hm hcol1 e))
    refine (M.eq_or_eq_fillTriangle (hD := isPlanar_ofLinkDiagram_mirror hD) hkm hS
      (isColoured_mirror_iff.2 hm) fun p hp => ?_).elim
      (fun e => hm'.1 ((mirrorPoint_surjective D).injective_comp_right e))
      fun e => hm'.2 ((mirrorPoint_surjective D).injective_comp_right (e.trans hl.symm))
    rw [← M.fillTriangle_of_not (k := k ∘ mirrorPoint D) hp, ← hl]
    exact M.eq_of_colourEntry_leftLink hc1 hB1 (fun e => hne1 (compl_injective e))
      (isColoured_mirror_iff.2 hcol1) (isColoured_mirror_iff.2 hm) hv hp
  -- the column at `001`
  have col₃ := M.sum_chainEntry_comp_projection hψ (J := L₃) (B' := B') (.inl hm3) k' l
  rw [Finset.sum_eq_single_of_mem L₃ (Finset.mem_univ _) fun A _ hA => Finset.sum_eq_zero
      fun m _ => mul_eq_zero_of_right _ (M.colourEntry_projection_of_none
        (M.leftLink_eq_none_of_mem hm3 fun e => hA (Subtype.ext (compl_injective e))) m l),
    Finset.sum_eq_single_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol3⟩) fun m hm hml =>
      mul_eq_zero_of_right _ (M.colourEntry_projection_self_eq_zero (B := L₃.1) hcol3
        (Finset.mem_filter.1 hm).2 hml)] at col₃
  have v₃ : colourEntry k' l (chainEntry ℤ hD' hD ψ r B' L₃) = 0 :=
    (mul_eq_zero.1 (col₃.trans h3)).resolve_right
      (M.isUnit_colourEntry_projection_self hcol3).ne_zero
  -- the values form a cycle
  have cyc := sum_colourEntry_mul_keyEdge ψ (T := L₀) (B := B') (k' := l) hk' hcol0
  rw [← Finset.sum_subset (s₁ := ({L₁, B, L₃} : Finset ((ofLinkDiagram D).Layer r)))
      (Finset.subset_univ _) fun T _ hT => ?_,
    Finset.sum_insert (by simp [d₁, d₁₃]), Finset.sum_pair d₃,
    if_pos hcol1, if_pos hcolB, if_pos hcol3, v₃, zero_mul, add_zero] at cyc
  swap
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    split_ifs with hTl
    · refine mul_eq_zero_of_right _ (colourEntry_edgeEntry_of_not_covBy fun hcov => ?_)
      obtain ⟨o, ho, e⟩ := exists_compl_eq_insert hcov
      have hTm := isColoured_mirror_iff.2 hTl
      have h0m := isColoured_mirror_iff.2 hcol0
      rw [hl] at hTm h0m
      obtain ⟨j, rfl⟩ := M.corner_of_isColoured_insert hkm ho (e₀ ▸ h0m :) (e ▸ hTm :)
      fin_cases j
      exacts [hT.1 (Subtype.ext (compl_injective (e.trans hX₁.symm))),
        hT.2.1 (Subtype.ext (compl_injective (e.trans hBins))),
        hT.2.2 (Subtype.ext (compl_injective (e.trans hX₃.symm)))]
    · rfl
  have hb := M.colourEntry_projection_mul_edgeEntry (hD := hD) (hD' := hD') hkm hS hl hX₀ hX₁
    (B := B.1) (T₀ := T₀) (T₁ := T₁) rfl e₀ rfl
  refine mul_right_cancel₀ (isUnit_colourEntry_edgeEntry (hD := hD) hcol1 hcol0
    (by rw [hT₀, ← compl_compl T₁, hX₁]; exact compl_covBy_compl_of_insert haX₀)).ne_zero ?_
  have alg : ∀ {v₁ p₁ x q v p R e₁ e : GaussianInt}, v₁ * p₁ + (x * q + v * p) = R →
      v₁ * e₁ + v * e = 0 → p * e₁ = p₁ * e → x * q * e₁ = R * e₁ :=
    fun {v₁ p₁ x q v p R e₁ e} h h' h'' => by linear_combination e₁ * h - p₁ * h' - v * h''
  exact alg col₁ cyc hb

end ReidemeisterThreeData

end Canon.LinkHomology
