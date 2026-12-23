/-
The Kauffman brackets of the links of the three-dimensional block, with and without the clasp
round the bridge.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelBrackets

/-!
# The brackets of the links of the three-dimensional block

The three links of the block of the standard surface of genus `g ≥ 2`
(`Surface.StandardModel.exists_block_links`) are the lifts to the upper sheet of `u ∪ v₁`, of
`v₁ ∪ v₁' ∪ v₂` and of `v₂`, where `u` runs round the holes `0` and `1`, `v₁` and `v₁'` round
the hole `0` and `v₂` round the hole `1`.  With `δ = -A² - A⁻²` and `λ = -A⁴ - A⁻⁴`, their
Kauffman brackets alone and with the outer link `Surface.StandardModel.outerLink`, the clasp
round the bridge between the two holes, are

|            | `u ∪ v₁` | `v₁ ∪ v₁' ∪ v₂` | `v₂`  |
|------------|----------|-----------------|-------|
| alone      | `δ²`     | `δ³`            | `δ`   |
| with clasp | `δ² λ`   | `δ λ³`          | `δ λ` |

the clasp links `v₁`, `v₁'` and `v₂` once each and does not link `u`.
-/

open scoped Manifold ContDiff

open Set Skein

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ} {ε : ℝ}

/-! ### The three families with centres on the real axis -/

/-- The annuli of `u` and `v₁`, as a family of annuli with centres on the real axis. -/
theorem annuliInRegion_blockZero (hg : 2 ≤ g) :
    AnnuliInRegion g (fun i : Fin 2 => ((![neckCentre g, holeCentre g 0] i : ℝ) : ℂ))
      ![26 / 5 * holeRadius g, 6 / 5 * holeRadius g]
      ![11 / 2 * holeRadius g, 7 / 5 * holeRadius g] := by
  have h := annuliInRegion_neck_hole hg
  have e1 : (Fin.append (fun _ : Fin 1 => (neckCentre g : ℂ))
      fun _ : Fin 1 => (holeCentre g 0 : ℂ)) =
      fun i : Fin 2 => ((![neckCentre g, holeCentre g 0] i : ℝ) : ℂ) := by
    funext i
    fin_cases i <;> rfl
  have e2 : (Fin.append (fun _ : Fin 1 => 26 / 5 * holeRadius g)
      fun _ : Fin 1 => 6 / 5 * holeRadius g) =
      ![26 / 5 * holeRadius g, 6 / 5 * holeRadius g] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (Fin.append (fun _ : Fin 1 => 11 / 2 * holeRadius g)
      fun _ : Fin 1 => 7 / 5 * holeRadius g) =
      ![11 / 2 * holeRadius g, 7 / 5 * holeRadius g] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, e3] at h
  exact h

/-- The planar set of `u ∪ v₁` as the union of a family of annuli. -/
theorem blockZero_eq (g : ℕ) :
    neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5) =
      {w | ∃ i : Fin 2, ![26 / 5 * holeRadius g, 6 / 5 * holeRadius g] i ≤
          ‖w - ((![neckCentre g, holeCentre g 0] i : ℝ) : ℂ)‖ ∧
        ‖w - ((![neckCentre g, holeCentre g 0] i : ℝ) : ℂ)‖ ≤
          ![11 / 2 * holeRadius g, 7 / 5 * holeRadius g] i} := by
  ext w
  simp [neckAnnulus, holeAnnulus, Fin.exists_fin_two]

/-- The planar set of `v₁ ∪ v₁' ∪ v₂` as the union of a family of annuli. -/
theorem blockOne_eq (g : ℕ) :
    holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5) =
      {w | ∃ i : Fin 3, ![6 / 5, 8 / 5, 6 / 5] i * holeRadius g ≤
          ‖w - ((holeCentre g (![0, 0, 1] i : ℕ) : ℝ) : ℂ)‖ ∧
        ‖w - ((holeCentre g (![0, 0, 1] i : ℕ) : ℝ) : ℂ)‖ ≤
          ![7 / 5, 9 / 5, 7 / 5] i * holeRadius g} := by
  ext w
  simp only [holeAnnulus, mem_union, mem_ofPred_eq, Fin.exists_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, or_assoc]
  simp

/-- The planar set of `v₂` as the union of a family of one annulus. -/
theorem blockTwo_eq (g : ℕ) :
    holeAnnulus g 1 (6 / 5) (7 / 5) =
      {w | ∃ _ : Fin 1, 6 / 5 * holeRadius g ≤ ‖w - ((holeCentre g 1 : ℝ) : ℂ)‖ ∧
        ‖w - ((holeCentre g 1 : ℝ) : ℂ)‖ ≤ 7 / 5 * holeRadius g} := by
  ext w
  simp only [holeAnnulus, mem_ofPred_eq, exists_const]

/-- The annulus of `v₂` is an annulus of the region of the sheets. -/
theorem annuliInRegion_blockTwo (hg : 2 ≤ g) :
    AnnuliInRegion g (fun _ : Fin 1 => ((holeCentre g 1 : ℝ) : ℂ))
      (fun _ => 6 / 5 * holeRadius g) (fun _ => 7 / 5 * holeRadius g) :=
  annuliInRegion_holeAnnulus (⟨1, by omega⟩ : Fin g) (by norm_num) (by norm_num) (by norm_num)

/-! ### The brackets without the clasp -/

/-- **The bracket of `u ∪ v₁`**: `(-A² - A⁻²)²`. -/
theorem bracket_blockZero (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 := by
  have h := annuliInRegion_blockZero hg
  rw [bracket_eq_of_sheetBand A h.isBandFamily_clampBand h.clampBand_mem
    (by rw [hK, h.bandSet_clampBand, blockZero_eq]), Units.val_inv_eq_inv_val]

/-- **The bracket of `v₁ ∪ v₁' ∪ v₂`**: `(-A² - A⁻²)³`. -/
theorem bracket_blockOne (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 3 := by
  have h := annuliInRegion_three hg
  rw [bracket_eq_of_sheetBand A h.isBandFamily_clampBand h.clampBand_mem
    (by rw [hK, h.bandSet_clampBand, blockOne_eq]), Units.val_inv_eq_inv_val]

/-- **The bracket of `v₂`**: `-A² - A⁻²`. -/
theorem bracket_blockTwo (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5)) :
    K.bracket A = -(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 := by
  have h := annuliInRegion_blockTwo hg
  rw [bracket_eq_of_sheetBand A h.isBandFamily_clampBand h.clampBand_mem
    (by rw [hK, h.bandSet_clampBand, blockTwo_eq]), pow_one, Units.val_inv_eq_inv_val]

/-! ### The brackets with the clasp -/

/-- **The bracket of `u ∪ v₁` with the outer link**: `(-A² - A⁻²)² (-A⁴ - A⁻⁴)`. -/
theorem bracket_blockZero_union_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)) ∪
        (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hε3 : ε ≤ holeRadius g := hε'
  have h0 := holeCentre_zero hg0
  have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 1)
    (a := ![neckCentre g, holeCentre g 0]) (annuliInRegion_blockZero hg)
    (isSheetClasp_bridgeClasp hg hε hε') (η := holeRadius g / 4) (st := ![1])
    (σ := ![1])
    (by linarith)
    (fun i => by
      fin_cases i
      · show _ ≤ (26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2
        linarith
      · show _ ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith)
    (fun j j' _ => Subsingleton.elim j j')
    (fun j => Or.inl (by fin_cases j; rfl))
    (fun j => by
      fin_cases j
      show _ ≤ holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
        holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ ≤ _
      rw [h0]
      constructor <;> linarith)
    (fun i s hs hlo hhi => by
      fin_cases i
      · exfalso
        rcases hs with rfl | rfl
        · have hhi' : neckCentre g +
              1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) < _ := hhi
          linarith
        · have hlo' : _ < neckCentre g +
              -1 * ((26 / 5 * holeRadius g + 11 / 2 * holeRadius g) / 2) := hlo
          linarith
      · rcases hs with rfl | rfl
        · exact ⟨0, rfl, rfl⟩
        · exfalso
          have hlo' : _ < holeCentre g 0 +
              -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) := hlo
          rw [h0] at hlo'
          linarith)
    (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj'.ne)
    (by norm_num) (K := K)
    (by rw [hK, coe_outerLink hg hε hε', blockZero_eq])
  rw [h, Units.val_inv_eq_inv_val]
  ring

/-- **The bracket of `v₁ ∪ v₁' ∪ v₂` with the outer link**: `(-A² - A⁻²) (-A⁴ - A⁻⁴)³`. -/
theorem bracket_blockOne_union_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5)) ∪ (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 3 := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hε3 : ε ≤ holeRadius g := hε'
  have h0 := holeCentre_zero hg0
  have h1 := holeCentre_one hg0
  have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 3)
    (a := fun i : Fin 3 => holeCentre g (![0, 0, 1] i : ℕ)) (annuliInRegion_three hg)
    (isSheetClasp_bridgeClasp hg hε hε') (η := holeRadius g / 4) (st := ![0, 1, 2])
    (σ := ![1, 1, -1])
    (by linarith)
    (fun i => by
      fin_cases i
      · show _ ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith
      · show _ ≤ (8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2
        linarith
      · show _ ≤ (6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2
        linarith)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j' <;> simp_all)
    (fun j => by fin_cases j <;> simp)
    (fun j => by
      fin_cases j
      · show _ ≤ holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
          holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ ≤ _
        rw [h0]
        constructor <;> linarith
      · show _ ≤ holeCentre g 0 + 1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) ∧
          holeCentre g 0 + 1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) + _ ≤ _
        rw [h0]
        constructor <;> linarith
      · show _ ≤ holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
          holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ ≤ _
        rw [h1]
        constructor <;> linarith)
    (fun i s hs hlo hhi => by
      fin_cases i
      · rcases hs with rfl | rfl
        · exact ⟨0, rfl, rfl⟩
        · exfalso
          have hlo' : _ < holeCentre g 0 +
              -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) := hlo
          rw [h0] at hlo'
          linarith
      · rcases hs with rfl | rfl
        · exact ⟨1, rfl, rfl⟩
        · exfalso
          have hlo' : _ < holeCentre g 0 +
              -1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) := hlo
          rw [h0] at hlo'
          linarith
      · rcases hs with rfl | rfl
        · exfalso
          have hhi' : holeCentre g 1 +
              1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) < _ := hhi
          rw [h1] at hhi'
          linarith
        · exact ⟨2, rfl, rfl⟩)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j'
      · exact absurd hjj' (lt_irrefl _)
      · show holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ <
          holeCentre g 0 + 1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2)
        linarith
      · show holeCentre g 0 + 1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ <
          holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2)
        rw [h0, h1]
        linarith
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (lt_irrefl _)
      · show holeCentre g 0 + 1 * ((8 / 5 * holeRadius g + 9 / 5 * holeRadius g) / 2) + _ <
          holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2)
        rw [h0, h1]
        linarith
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (lt_irrefl _))
    (by norm_num) (K := K)
    (by rw [hK, coe_outerLink hg hε hε', blockOne_eq])
  rw [h, Units.val_inv_eq_inv_val]
  ring

/-- **The bracket of `v₂` with the outer link**: `(-A² - A⁻²) (-A⁴ - A⁻⁴)`. -/
theorem bracket_blockTwo_union_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5) ∪
        (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hε3 : ε ≤ holeRadius g := hε'
  have h1 := holeCentre_one hg0
  have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 1)
    (a := fun _ : Fin 1 => holeCentre g 1) (annuliInRegion_blockTwo hg)
    (isSheetClasp_bridgeClasp hg hε hε') (η := holeRadius g / 4) (st := ![0])
    (σ := ![-1])
    (by linarith) (fun _ => by linarith)
    (fun j j' _ => Subsingleton.elim j j')
    (fun j => Or.inr (by fin_cases j; rfl))
    (fun j => by
      fin_cases j
      show _ ≤ holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) ∧
        holeCentre g 1 + -1 * ((6 / 5 * holeRadius g + 7 / 5 * holeRadius g) / 2) + _ ≤ _
      rw [h1]
      constructor <;> linarith)
    (fun i s hs hlo hhi => by
      rcases hs with rfl | rfl
      · exfalso
        rw [h1] at hhi
        linarith
      · exact ⟨0, Subsingleton.elim _ _, rfl⟩)
    (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj'.ne)
    (by norm_num) (K := K)
    (by rw [hK, coe_outerLink hg hε hε', blockTwo_eq])
  rw [h, Units.val_inv_eq_inv_val]
  ring

end Surface.StandardModel
