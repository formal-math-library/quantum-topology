/-
The neck twist on the links of the three-dimensional block.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistSupport
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockAnnuli
import Canon.Lemmas.Skein.OpensSpectator

/-!
# The neck twist on the three-dimensional block

The three links `u ∪ v₁`, `v₁ ∪ v₁' ∪ v₂`, `v₂` of the block used at the level `10`
(`Surface.StandardModel.exists_block_links`) are flat links on the upper sheet of the standard
surface.  The annuli `v₁`, `v₁'`, `v₂` about the holes `0` and `1` do not meet the slab of the
neck twist, so the neck twist fixes the classes of the second and of the third link.  The first
link is the link `u` of the two-dimensional block together with the spectator `v₁`, which the
neck twist fixes; the neck identity is applied to `u` in an open subset of the neighbourhood
which contains `u` and `v₁' ∪ v₂` and misses the spectator
(`Surface.StandardModel.map_neckTwist_mk_block_of_isUnit`).

## Main results

* `Surface.StandardModel.map_neckTwist_mk_threeAnnuli`: the neck twist fixes the class of
  `v₁ ∪ v₁' ∪ v₂`.
* `Surface.StandardModel.map_neckTwist_mk_holeAnnulus`: the neck twist fixes the class of an
  annulus about the hole `0` or the hole `1`, in particular of `v₂`.
* `Surface.StandardModel.exists_framedLink_holeAnnulus_zero`: the spectator `v₁` as a framed
  link of the neighbourhood.
* `Surface.StandardModel.exists_neck_links_of_subset`: the links `u` and `v₁' ∪ v₂` as framed
  links of an open subset containing the handlebody off a solid cylinder about the hole `0`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ} {ε : ℝ}

/-- The lift to a sheet of a round annulus about the hole `0` or the hole `1` with outer radius
at most `2 ρ` does not meet the slab of the neck twist. -/
theorem sheet_notMem_neckBand_of_mem_holeAnnulus (hg : 0 < g) {i : ℕ} (hi : i = 0 ∨ i = 1)
    {a b : ℝ} (hb : b ≤ 2) (s : ℝ) {w : ℂ} (hw : w ∈ holeAnnulus g i a b) :
    sheet g s w ∉ neckBand g := by
  have h := le_abs_re_sub_of_mem_holeAnnulus hg hi hw
  have hρ := holeRadius_pos hg
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have h1 : (1 : ℝ) / (6 * g) = holeRadius g / 2 := by
    unfold holeRadius
    field_simp
    ring
  have h0 : sheet g s w 0 = w.re := congrArg Complex.re (planeProj_sheet g s w)
  rw [neckBand, mem_ofPred_eq, h0, h1, not_le]
  nlinarith

/-- The neck twist fixes the class of the lift of a round annulus about the hole `0` or the hole
`1` with outer radius at most `2 ρ`. -/
theorem map_neckTwist_mk_holeAnnulus (hg : 2 ≤ g) (hε : 0 < ε) (R : Type*) [CommRing R] (A : Rˣ)
    {i : ℕ} (hi : i = 0 ∨ i = 1) {a b : ℝ} (hb : b ≤ 2)
    {N : Skein.FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnulus g i a b) :
    Skein.SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N := by
  refine map_neckTwist_mk_of_forall_notMem hg hε A fun q hq => ?_
  obtain ⟨w, hw, hwq⟩ := hN ▸ mem_image_of_mem Subtype.val hq
  rw [← hwq]
  exact sheet_notMem_neckBand_of_mem_holeAnnulus (by omega) hi hb 1 hw

/-- The neck twist fixes the class of the second link `v₁ ∪ v₁' ∪ v₂` of the block: the lift of
the annuli between the radii `6/5 ρ` and `7/5 ρ` and between `8/5 ρ` and `9/5 ρ` about the
hole `0` and of the annulus between `6/5 ρ` and `7/5 ρ` about the hole `1`. -/
theorem map_neckTwist_mk_threeAnnuli (hg : 2 ≤ g) (hε : 0 < ε) (R : Type*) [CommRing R]
    (A : Rˣ) {N : Skein.FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5))) :
    Skein.SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N := by
  refine map_neckTwist_mk_of_forall_notMem hg hε A fun q hq => ?_
  obtain ⟨w, hw, hwq⟩ := hN ▸ mem_image_of_mem Subtype.val hq
  rw [← hwq]
  rcases hw with (hw | hw) | hw
  · exact sheet_notMem_neckBand_of_mem_holeAnnulus (by omega) (Or.inl rfl) (by norm_num) 1 hw
  · exact sheet_notMem_neckBand_of_mem_holeAnnulus (by omega) (Or.inl rfl) (by norm_num) 1 hw
  · exact sheet_notMem_neckBand_of_mem_holeAnnulus (by omega) (Or.inr rfl) (by norm_num) 1 hw

/-- There is a framed link of the neighbourhood of the standard handlebody which is the lift to
the upper sheet of the annulus `v₁` between the radii `6/5 ρ` and `7/5 ρ` about the hole `0`. -/
theorem exists_framedLink_holeAnnulus_zero (hg : 2 ≤ g) (hε : 0 < ε) :
    ∃ S : Skein.FramedLink (𝓡 3) (handleNbhd hg ε),
      Subtype.val '' (S : Set (handleNbhd hg ε)) =
        sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5) := by
  obtain ⟨-, S, -, -, hS⟩ := (annuliInRegion_holeAnnulus (⟨0, by omega⟩ : Fin g)
    (a := 6 / 5) (b := 7 / 5) (by norm_num) (by norm_num) (by norm_num)).exists_flat_links
    (U := handleNbhd hg ε) (standard_subset_handleSet hg hε)
    (j := fun p => (p.1 : EuclideanSpace ℝ (Fin 3))) fun _ => rfl
  refine ⟨S, hS.trans (congrArg (fun T => sheet g 1 '' T) ?_)⟩
  ext w
  simp only [holeAnnulus, mem_ofPred_eq, exists_const]

/-! ### The links of the neck identity in an open subset -/

/-- The points of the annulus of `u` lie further than `3/2 ρ` from the centre of the
hole `0`. -/
theorem lt_norm_sub_holeCentre_of_mem_neckAnnulus (hg : 0 < g) {w : ℂ}
    (hw : w ∈ neckAnnulus g) : 3 / 2 * holeRadius g < ‖w - (holeCentre g 0 : ℂ)‖ := by
  have hρ := holeRadius_pos hg
  have hc : (neckCentre g : ℂ) - (holeCentre g 0 : ℂ) = ((3 * holeRadius g : ℝ) : ℂ) := by
    rw [holeCentre_zero hg]
    push_cast
    ring
  have htri := norm_sub_le (w - (holeCentre g 0 : ℂ)) ((neckCentre g : ℂ) - (holeCentre g 0 : ℂ))
  rw [sub_sub_sub_cancel_right, hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at htri
  linarith [hw.1]

/-- **The two links of the neck identity in an open subset.**  Let `V` be an open subset of
the neighbourhood of the standard handlebody containing the points of the handlebody which lie
further than `3/2 ρ` from the vertical line through the centre of the hole `0`.  The lift `u`
of the annulus round the holes `0` and `1` and the lift `v₁' ∪ v₂` of the annuli between
`8/5 ρ` and `9/5 ρ` about the hole `0` and between `6/5 ρ` and `7/5 ρ` about the hole `1` are
framed links of `V`. -/
theorem exists_neck_links_of_subset (hg : 2 ≤ g) (hε : 0 < ε)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ Lu Le : Skein.FramedLink (𝓡 3) V,
      Subtype.val '' (Lu : Set V) = sheet g 1 '' neckAnnulus g ∧
      Subtype.val '' (Le : Set V) =
        sheet g 1 '' (holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5)) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hstd : ∀ q ∈ Surface.standard g, defect g q ≤ 0 := fun q hq =>
    ((Set.ext_iff.1 (carrier_eq_zeroSet g) q).1 hq).le
  -- the link `u`
  obtain ⟨Ku, Nu, -, hNuK, hNu⟩ := (annuliInRegion_neckAnnulus hg).exists_flat_links
    (U := handleNbhd hg ε) (standard_subset_handleSet hg hε)
    (j := fun p => (p.1 : EuclideanSpace ℝ (Fin 3))) fun _ => rfl
  have hNu' : Subtype.val '' (Nu : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g := by
    refine hNu.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext w
    simp only [neckAnnulus, mem_ofPred_eq, exists_const]
  have hNustd : ∀ q ∈ Subtype.val '' (Nu : Set (handleNbhd hg ε)), q ∈ Surface.standard g := by
    rw [hNuK]
    rintro _ ⟨p, -, rfl⟩
    exact p.1.2
  obtain ⟨Lu, hLu⟩ := Nu.exists_opens_of_image_subset (V := V) fun q hq => hV ⟨hstd q (hNustd q hq),
    by
      rw [hNu'] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      rw [planeProj_sheet]
      exact lt_norm_sub_holeCentre_of_mem_neckAnnulus hg0 hw⟩
  -- the link `v₁' ∪ v₂`
  have hreg : AnnuliInRegion g (fun i : Fin 2 => (holeCentre g (![0, 1] i : ℕ) : ℂ))
      (fun i => ![8 / 5, 6 / 5] i * holeRadius g) (fun i => ![9 / 5, 7 / 5] i * holeRadius g) := by
    have key := annuliInRegion_holes (g := g)
      (fun i : Fin 2 => (![⟨0, hg0⟩, ⟨1, by omega⟩] i : Fin g))
      (ρ₁ := fun i => ![8 / 5, 6 / 5] i * holeRadius g)
      (ρ₂ := fun i => ![9 / 5, 7 / 5] i * holeRadius g)
      (fun i => by fin_cases i <;> simp <;> nlinarith)
      (fun i => by fin_cases i <;> simp <;> nlinarith)
      (fun i => by fin_cases i <;> simp <;> nlinarith)
      (fun i j hij hk => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact absurd (congrArg Fin.val hk) (by simp)
        · exact absurd (congrArg Fin.val hk) (by simp)
        · exact absurd rfl hij)
    convert key using 2
    rename_i i
    fin_cases i <;> rfl
  obtain ⟨Ke, Ne, -, hNeK, hNe⟩ := hreg.exists_flat_links
    (U := handleNbhd hg ε) (standard_subset_handleSet hg hε)
    (j := fun p => (p.1 : EuclideanSpace ℝ (Fin 3))) fun _ => rfl
  have hNe' : Subtype.val '' (Ne : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5)) := by
    refine hNe.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext w
    simp only [holeAnnulus, mem_union, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hNestd : ∀ q ∈ Subtype.val '' (Ne : Set (handleNbhd hg ε)), q ∈ Surface.standard g := by
    rw [hNeK]
    rintro _ ⟨p, -, rfl⟩
    exact p.1.2
  obtain ⟨Le, hLe⟩ := Ne.exists_opens_of_image_subset (V := V) fun q hq => hV ⟨hstd q (hNestd q hq),
    by
      rw [hNe'] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      rw [planeProj_sheet]
      rcases hw with hw | hw
      · have h := hw.1
        linarith
      · have hc : (holeCentre g 1 : ℂ) - (holeCentre g 0 : ℂ) = ((6 * holeRadius g : ℝ) : ℂ) := by
          rw [holeCentre_zero hg0, holeCentre_one hg0]
          push_cast
          ring
        have htri := norm_sub_le (w - (holeCentre g 0 : ℂ))
          (w - (holeCentre g 1 : ℂ))
        rw [sub_sub_sub_cancel_left, hc, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at htri
        have h := hw.2
        linarith⟩
  exact ⟨Lu, Le, hLu.trans hNu', hLe.trans hNe'⟩

end Surface.StandardModel
