/-
The Kauffman brackets of the links of the model, with and without the clasp round the bridge.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeClasp
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli
import Canon.Lemmas.Skein.Cable

/-!
# The brackets of the links of the model

The two links `u` and `v` of the model of the standard surface of genus `g ≥ 2` are the lifts
to the upper sheet of the annulus round the holes `0` and `1`
(`Surface.StandardModel.neckAnnulus`) and of the two annuli round the hole `0` and round the
hole `1` (`Surface.StandardModel.holeAnnuli`).  The *outer link* is the clasp round the bridge
between the two holes, a framed link of `ℝ³` outside the neighbourhood
`Surface.StandardModel.handleSet g ε` of the handlebody.  With `δ = -A² - A⁻²` and
`λ = -A⁴ - A⁻⁴`, the Kauffman brackets are

|            | `u`  | `v`     |
|------------|------|---------|
| alone      | `δ`  | `δ²`    |
| with clasp | `δ²` | `δ λ²`  |

a matrix of determinant `δ² (λ² - δ²)`.

## Main definitions and results

* `Surface.StandardModel.outerLink g ε`, `Surface.StandardModel.disjoint_handleSet_outerLink`.
* `Surface.StandardModel.bracket_neckAnnulus`, `Surface.StandardModel.bracket_holeAnnuli`,
  `Surface.StandardModel.bracket_neckAnnulus_union_outerLink`,
  `Surface.StandardModel.bracket_holeAnnuli_union_outerLink`: the four values.
-/

open scoped Manifold ContDiff

open Set Skein

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ} {ε : ℝ}

/-- **The outer link of the model**: the framed link of `ℝ³` swept out by the clasp round the
bridge between the holes `0` and `1` (the empty link unless `g ≥ 2` and `0 < ε ≤ 1 / (3 g)`). -/
def outerLink (g : ℕ) (ε : ℝ) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  FramedLink.ofSet (𝓡 3) (bandSet fun _ : Fin 1 => bridgeClasp g ε)

/-- The outer link is swept out by the bridge clasp. -/
theorem coe_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet fun _ : Fin 1 => bridgeClasp g ε :=
  FramedLink.coe_ofSet_bandSet (isBandFamily_bridgeClasp hg hε hε')

/-- **The outer link lies outside the neighbourhood of the handlebody.** -/
theorem disjoint_handleSet_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    Disjoint (handleSet g ε) (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [coe_outerLink hg hε hε']
  exact disjoint_handleSet_bridgeClasp hg hε hε'

/-- The annulus of `u` as the union of a family of one annulus. -/
theorem neckAnnulus_eq (g : ℕ) :
    neckAnnulus g = {w | ∃ _ : Fin 1, 26 / 5 * holeRadius g ≤ ‖w - (neckCentre g : ℂ)‖ ∧
      ‖w - (neckCentre g : ℂ)‖ ≤ 11 / 2 * holeRadius g} := by
  ext w
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- **The bracket of `u`**: `-A² - A⁻²`. -/
theorem bracket_neckAnnulus (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = sheet g 1 '' neckAnnulus g) :
    K.bracket A = -(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 := by
  have hu := annuliInRegion_neckAnnulus hg
  rw [bracket_eq_of_sheetBand A hu.isBandFamily_clampBand hu.clampBand_mem
    (by rw [hK, hu.bandSet_clampBand, neckAnnulus_eq]), pow_one, Units.val_inv_eq_inv_val]

/-- **The bracket of `v`**: `(-A² - A⁻²)²`. -/
theorem bracket_holeAnnuli (hg : 2 ≤ g) (A : ℂˣ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = sheet g 1 '' holeAnnuli g) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 := by
  have hv := annuliInRegion_holeAnnuli hg
  rw [bracket_eq_of_sheetBand A hv.isBandFamily_clampBand hv.clampBand_mem
    (by rw [hK, hv.bandSet_clampBand]; rfl), Units.val_inv_eq_inv_val]

/-- **The bracket of `u` with the outer link**: `(-A² - A⁻²)²`; the clasp round the bridge does
not link the annulus round the two holes. -/
theorem bracket_neckAnnulus_union_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' neckAnnulus g ∪ (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hε3 : ε ≤ holeRadius g := hε'
  have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 0)
    (a := fun _ : Fin 1 => neckCentre g) (annuliInRegion_neckAnnulus hg)
    (isSheetClasp_bridgeClasp hg hε hε') (η := holeRadius g / 4) (st := Fin.elim0)
    (σ := Fin.elim0) (by linarith) (fun _ => by linarith) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0)
    (fun i s hs h1 h2 => by
      exfalso
      rcases hs with rfl | rfl <;> linarith)
    (fun j => j.elim0) (by norm_num) (K := K)
    (by rw [hK, coe_outerLink hg hε hε', neckAnnulus_eq])
  rw [h, Units.val_inv_eq_inv_val]
  ring

/-- **The bracket of `v` with the outer link**: `(-A² - A⁻²) (-A⁴ - A⁻⁴)²`; the clasp round
the bridge links each of the annuli round the two holes once. -/
theorem bracket_holeAnnuli_union_outerLink (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      sheet g 1 '' holeAnnuli g ∪ (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3)))) :
    K.bracket A = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2 := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hε3 : ε ≤ holeRadius g := hε'
  have h0 : holeCentre g ((0 : Fin 2) : ℕ) = neckCentre g - 3 * holeRadius g :=
    holeCentre_zero hg0
  have h1 : holeCentre g ((1 : Fin 2) : ℕ) = neckCentre g + 3 * holeRadius g :=
    holeCentre_one hg0
  have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 2)
    (a := fun i : Fin 2 => holeCentre g i) (annuliInRegion_holeAnnuli hg)
    (isSheetClasp_bridgeClasp hg hε hε') (η := holeRadius g / 4) (st := ![0, 1])
    (σ := ![1, -1]) (by linarith) (fun _ => by linarith)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j' <;> simp_all)
    (fun j => by fin_cases j <;> simp)
    (fun j => by
      fin_cases j
      · show _ ≤ holeCentre g ((0 : Fin 2) : ℕ) + 1 * _ ∧
          holeCentre g ((0 : Fin 2) : ℕ) + 1 * _ + _ ≤ _
        rw [h0]
        constructor <;> linarith
      · show _ ≤ holeCentre g ((1 : Fin 2) : ℕ) + -1 * _ ∧
          holeCentre g ((1 : Fin 2) : ℕ) + -1 * _ + _ ≤ _
        rw [h1]
        constructor <;> linarith)
    (fun i s hs hlo hhi => by
      fin_cases i
      · rcases hs with rfl | rfl
        · exact ⟨0, rfl, rfl⟩
        · exfalso
          have hlo' : _ < holeCentre g ((0 : Fin 2) : ℕ) + -1 * _ := hlo
          rw [h0] at hlo'
          linarith
      · rcases hs with rfl | rfl
        · exfalso
          have hhi' : holeCentre g ((1 : Fin 2) : ℕ) + 1 * _ < _ := hhi
          rw [h1] at hhi'
          linarith
        · exact ⟨1, rfl, rfl⟩)
    (fun j j' hjj' => by
      fin_cases j <;> fin_cases j'
      · exact absurd hjj' (lt_irrefl _)
      · show holeCentre g ((0 : Fin 2) : ℕ) + 1 * _ + _ <
          holeCentre g ((1 : Fin 2) : ℕ) + -1 * _
        rw [h0, h1]
        linarith
      · exact absurd hjj' (by decide)
      · exact absurd hjj' (lt_irrefl _))
    (by norm_num) (K := K)
    (by rw [hK, coe_outerLink hg hε hε']; rfl)
  rw [h, Units.val_inv_eq_inv_val]
  ring

end Surface.StandardModel
