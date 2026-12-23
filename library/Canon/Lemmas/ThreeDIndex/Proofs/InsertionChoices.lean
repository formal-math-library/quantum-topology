/-
Insertions and layouts with the same choices.
-/
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.QuadrupleChoice
import Canon.Lemmas.SpineCalculus.Filling.FlipStep
import Canon.Lemmas.SpineCalculus.PolygonFlips.Renaming
import Canon.Lemmas.ThreeDIndex.Proofs.InsertionLayout
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Cases

/-!
# Choices by points and by sites

Every equivariant layout of the cells with regular triangulations gives an insertion into the
canonical cells with the same choices, and every insertion comes from a layout.

## Main results

* `SpineCalculus.CellInsertion.exists_insertion`: the insertion of a layout.
* `SpineCalculus.CellInsertion.IsInsertion.exists_layout`: the layout of an insertion.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open Published3.Links
open scoped MatrixGroups OnePoint Classical

namespace SpineCalculus.CellInsertion

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {I : CellInsertion}

/-- The triangles induced on a face are those cut out of the simplices of the cell. -/
theorem induced_eq {A B : Finset (CuspSite hS g)} (hA : IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hB : IsCellSet (cuspSites (hΓ := hS) hk h) B) (hne : A ≠ B) (h3 : 3 ≤ (A ∩ B).card)
    {R : Finset (Finset (CuspSite hS g))}
    (hR : IsConeTriangulation (cuspSites (hΓ := hS) hk h).site A R)
    (hI : I.simplices (points A) = R.image points) :
    I.induced (points A) (points (A ∩ B)) =
      (faceTrace (cuspSites (hΓ := hS) hk h).site (A ∩ B) R).image points := by
  have hinj := cuspPoint_injective (hΓ := hS) h
  have hr := (span_inter_eq_ker (quad_site_cuspSites h hk) hA hB hne h3).2
  have h4 : Module.finrank ℝ
      (Submodule.span ℝ ((cuspSites (hΓ := hS) hk h).site '' (A : Set (CuspSite hS g)))) = 4 := by
    rw [hA.span_eq_top, finrank_top, finrank_space]
  have hmem := fun t => CellFlips.mem_faceTrace_iff (t := t) hR h4 hr
  ext t'
  simp only [induced, Finset.mem_filter, Finset.mem_powersetCard, hI, Finset.mem_image,
    exists_exists_and_eq_and, hmem]
  constructor
  · rintro ⟨⟨hsub, hc⟩, s, hs, hts⟩
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 hsub
    rw [Finset.card_image_of_injective _ hinj] at hc
    exact ⟨t, ⟨Finset.coe_subset.1 ht, hc, s, hs, (Finset.image_subset_image_iff hinj).1 hts⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hc, s, hs, hts⟩, rfl⟩
    exact ⟨⟨Finset.image_subset_image ht, by rwa [points, Finset.card_image_of_injective _ hinj]⟩,
      s, hs, Finset.image_subset_image hts⟩

/-- **An equivariant layout with regular triangulations gives an insertion.** -/
theorem exists_insertion (hg : S.IsEqualVolumeSystem g) {L : Layout (CuspSite hS g)}
    (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)
    (hE : L.IsEquivariant (cuspSiteAction (hΓ := hS) hk h))
    (hreg : ∀ A, IsCellSet (cuspSites (hΓ := hS) hk h) A → Geometry.IsRegularTriangulation
      (kleinPoint '' (cuspPoint hS g '' (A : Set (CuspSite hS g))))
      {R | ∃ t ∈ L.tri A, R = kleinPoint '' (cuspPoint hS g '' (t : Set (CuspSite hS g)))}) :
    ∃ I : CellInsertion, I.IsInsertion S g ∧ Matches h hk I L := by
  set C := cuspSites (hΓ := hS) hk h
  have hcell := isCanonicalCell_iff (hS := hS) h hk hg
  have hface := isFace_iff (hS := hS) h hk hg
  have hp := points_injective (hS := hS) h
  let pre : Finset (OnePoint ℂ) → Finset (CuspSite hS g) := invFun points
  have hpre : ∀ A, pre (points A) = A := leftInverse_invFun hp
  let I : CellInsertion :=
    { simplices := fun P => (L.tri (pre P)).image points
      below := fun F => points (L.below (pre F))
      above := fun F => points (L.above (pre F))
      height := fun F => L.len (pre F)
      stage := fun F j => (L.stage (pre F) j).image points }
  have Q : Matches h hk I L := by
    refine ⟨fun A _ => ?_, fun F _ => ?_, fun F _ => ?_, fun F _ => ?_, fun F _ j _ => ?_⟩ <;>
      simp only [I, hpre]
  have hmove : ∀ {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) (B : Finset (CuspSite hS g)),
      (points B).image (moebiusAtInfinity A) =
        points (B.image ((⟨moebius A, hA⟩ : S.Γ) • ·)) := fun {A} hA B => by
    rw [points, points, Finset.image_image, Finset.image_image]
    exact (Finset.image_congr fun i _ => cuspPoint_smul (γ := ⟨moebius A, hA⟩) rfl i).symm
  have hmoves : ∀ {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) (R : Finset (Finset (CuspSite hS g))),
      (R.image points).image (Finset.image (moebiusAtInfinity A)) =
        (R.image (Finset.image ((⟨moebius A, hA⟩ : S.Γ) • ·))).image points := fun {A} hA R => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun B _ => hmove hA B
  refine ⟨I, ⟨fun P hP => ?_, fun F hF => ?_, fun F hF => ?_, fun F hF j hj => ?_, fun F hF => ?_,
    fun A hA P hP => ?_, fun A hA F hF => ?_⟩, Q⟩
  · obtain ⟨A, hA, rfl⟩ := (hcell P).1 hP
    rw [Q.simplices A hA]
    simpa only [points, Finset.coe_image, Finset.mem_image, exists_exists_and_eq_and]
      using hreg A hA
  · obtain ⟨F, hF', rfl⟩ := (hface F).1 hF
    obtain ⟨h1, h2, h3, h4⟩ := hL.cells F hF'
    rw [Q.below F hF', Q.above F hF']
    refine ⟨(hcell _).2 ⟨_, h1, rfl⟩, (hcell _).2 ⟨_, h2, rfl⟩, fun e => h3 (hp e), ?_⟩
    exact (Finset.image_inter _ _ (cuspPoint_injective (hΓ := hS) h)).symm.trans (congrArg _ h4)
  · obtain ⟨F, hF', rfl⟩ := (hface F).1 hF
    obtain ⟨h1, h2, h3, h4⟩ := hL.cells F hF'
    have := induced_eq h1 h2 h3 (h4.symm ▸ (hL.twoCell_spec hF').2.2.1)
      (hL.tri_isTriangulation _ h1) (Q.simplices _ h1)
    rw [h4] at this
    rw [Q.stage F hF' 0 (Nat.zero_le _), Q.below F hF', this, hL.stage_zero F hF']
  · obtain ⟨F, hF', rfl⟩ := (hface F).1 hF
    rw [Q.height F hF'] at hj
    rw [Q.stage F hF' j hj.le, Q.stage F hF' (j + 1) hj]
    have := List.isChain_iff_getElem.1 (hL.isChain_stageList hF') j (by simpa [Layout.stageList])
    simp only [Layout.stageList, List.getElem_map, List.getElem_range] at this
    exact this.image (cuspPoint_injective (hΓ := hS) h)
  · obtain ⟨F, hF', rfl⟩ := (hface F).1 hF
    obtain ⟨h1, h2, h3, h4⟩ := hL.cells F hF'
    rw [Finset.inter_comm] at h4
    have := induced_eq h2 h1 h3.symm (h4.symm ▸ (hL.twoCell_spec hF').2.2.1)
      (hL.tri_isTriangulation _ h2) (Q.simplices _ h2)
    rw [h4] at this
    rw [Q.height F hF', Q.stage F hF' _ le_rfl, Q.above F hF', this, hL.stage_len F hF']
  · obtain ⟨B, hB, rfl⟩ := (hcell P).1 hP
    simp only [I, hmove hA, hmoves hA, hpre, hE.tri _ B hB]
  · obtain ⟨F, hF', rfl⟩ := (hface F).1 hF
    obtain ⟨h1, h2, h3, -, h5⟩ := hE.twoCell ⟨moebius A, hA⟩ F hF'
    simp only [I, hmove hA, hmoves hA, hpre, h1, h2, h3, h5, implies_true, and_self]

/-- The simplices of a cell in an insertion triangulate the cone over its sites. -/
theorem IsInsertion.exists_tri (hI : I.IsInsertion S g) (hg : S.IsEqualVolumeSystem g)
    {A : Finset (CuspSite hS g)} (hA : IsCellSet (cuspSites (hΓ := hS) hk h) A) :
    ∃ R, IsConeTriangulation (cuspSites (hΓ := hS) hk h).site A R ∧
      I.simplices (points A) = R.image points := by
  have hx := hA.centre_spec.1
  have hcA : hx.1.finite_contact.toFinset = A := Finset.coe_injective (by
    rw [hx.1.finite_contact.coe_toFinset, hA.centre_spec.2])
  have hP : cellPoints (hΓ := hS) h hk (Filling.centre _ A) = (points A : Set (OnePoint ℂ)) :=
    (congrArg (cuspPoint hS g '' ·) hA.centre_spec.2).trans Finset.coe_image.symm
  obtain ⟨R, hR, e⟩ := QuadrupleTriangulation.exists_isQuadrupleTriangulation hx
    (T := (↑) '' (I.simplices (points A) : Set (Finset (OnePoint ℂ)))) (by
      rw [hP, Published3.IsRegularIdealTriangulation, image_image]
      convert hI.regular _ ((isCanonicalCell_iff (hS := hS) h hk hg _).2 ⟨A, hA, rfl⟩) using 1
      ext F
      simp [eq_comm])
  refine ⟨R.image fun t => Finset.univ.image t, hcA ▸ hR.isConeTriangulation hx,
    Finset.coe_injective (Finset.coe_injective.image_injective (e.trans ?_))⟩
  rw [Finset.coe_image, Finset.coe_image, image_image, image_image]
  refine image_congr fun t _ => ?_
  rw [points, Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ]

/-- **Every insertion has the choices of a layout.** -/
theorem IsInsertion.exists_layout (hI : I.IsInsertion S g) (hg : S.IsEqualVolumeSystem g) :
    ∃ L : Layout (CuspSite hS g), IsLayout (cuspSites (hΓ := hS) hk h) L ∧ Matches h hk I L := by
  set C := cuspSites (hΓ := hS) hk h
  have hnull := quad_site_cuspSites (hΓ := hS) h hk
  have hcell := isCanonicalCell_iff (hS := hS) h hk hg
  have hface := isFace_iff (hS := hS) h hk hg
  have hp := points_injective (hS := hS) h
  have hinj := cuspPoint_injective (hΓ := hS) h
  choose! tri htri hsimp using fun A (hA : IsCellSet C A) => hI.exists_tri hg hA
  have hcells : ∀ F, IsTwoCell C F → ∃ A B, (IsCellSet C A ∧ IsCellSet C B ∧ A ≠ B ∧ A ∩ B = F) ∧
      I.below (points F) = points A ∧ I.above (points F) = points B := fun F hF => by
    obtain ⟨h1, h2, h3, h4⟩ := hI.cells _ ((hface _).2 ⟨F, hF, rfl⟩)
    obtain ⟨A, hA, eA⟩ := (hcell _).1 h1
    obtain ⟨B, hB, eB⟩ := (hcell _).1 h2
    rw [← eA, ← eB] at h3 h4
    exact ⟨A, B, ⟨hA, hB, fun e => h3 (e ▸ rfl), hp ((Finset.image_inter _ _ hinj).trans h4)⟩,
      eA.symm, eB.symm⟩
  choose! below above hcells hbelow habove using hcells
  have hstage : ∀ F, IsTwoCell C F → ∃ (q : ℕ → Fin 4 → CuspSite hS g)
      (R : ℕ → Finset (Finset (CuspSite hS g))),
      (∀ j ≤ I.height (points F), I.stage (points F) j = (R j).image points) ∧
      (∀ j ≤ I.height (points F), IsConeTriangulation C.site F (R j)) ∧
      (∀ j < I.height (points F), IsFlip C.site (R j) (R (j + 1)) (q j)) ∧
      R 0 = faceTrace C.site F (tri (below F)) ∧
      R (I.height (points F)) = faceTrace C.site F (tri (above F)) := fun F hF => by
    obtain ⟨h1, h2, h3, h4⟩ := hcells F hF
    have hF' := (hface _).2 ⟨F, hF, rfl⟩
    obtain ⟨-, -, -, -, -, -, hc⟩ := id hF
    have e0 := induced_eq h1 h2 h3 (h4.symm ▸ hc) (htri _ h1) (hsimp _ h1)
    have e1 := induced_eq h2 h1 h3.symm (((Finset.inter_comm _ _).trans h4).symm ▸ hc) (htri _ h2)
      (hsimp _ h2)
    rw [Finset.inter_comm] at e1
    rw [h4] at e0 e1
    have hsub : F ⊆ below F := h4.symm.subset.trans Finset.inter_subset_left
    rw [← hbelow F hF, ← hI.stage_zero _ hF'] at e0
    rw [← habove F hF, ← hI.stage_height _ hF'] at e1
    obtain ⟨R, hR0, hR, hflip⟩ := PolygonFlips.exists_flips_of_image hinj e0 (hI.isFlip _ hF')
    obtain ⟨φ, hφ, hzero, -⟩ := hF.exists_form hnull h1 hsub
    have hconv := fun i (_ : i ∈ F) => not_inCone_erase_site hnull F i
    have hcone : ∀ j ≤ I.height (points F), IsConeTriangulation C.site F (R j) := fun j hj => by
      induction j with
      | zero => exact hR0 ▸ (htri _ h1).trace hsub hφ hzero
      | succ j ih =>
        exact ((ih (by omega)).exists_isFlip hconv hF.exists_pos.2 (hflip j hj)).choose_spec.2
    have : Nonempty (Fin 4 → CuspSite hS g) := ⟨fun _ => hF.exists_pos.1.choose⟩
    choose! q hq using fun j (hj : j < I.height (points F)) =>
      (hcone j hj.le).exists_isFlip hconv hF.exists_pos.2 (hflip j hj)
    exact ⟨q, R, hR, hcone, fun j hj => (hq j hj).1, hR0,
      Finset.image_injective hp ((hR _ le_rfl).symm.trans e1)⟩
  have : Nonempty (ℕ → Fin 4 → CuspSite hS g) := ⟨fun _ _ => Orbit.of 1 ⟨0, hk⟩⟩
  choose! flip stage hst hcone hflip hzero hlen using hstage
  exact ⟨⟨tri, below, above, fun F => I.height (points F), flip, stage⟩,
    ⟨hnull, htri, hcells, hcone, hflip, hzero, hlen⟩,
    ⟨hsimp, hbelow, habove, fun _ _ => rfl, hst⟩⟩

end SpineCalculus.CellInsertion

end
