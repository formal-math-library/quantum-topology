/-
The annuli of the three-dimensional block of the model: two parallel annuli about the first hole.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli

/-!
# The links of the three-dimensional block

Besides the links `u` (an annulus round the holes `0` and `1`) and `v = v₁ ∪ v₂` (an annulus
round each of the two holes) the model carries a second annulus `v₁'` round the hole `0`,
parallel to `v₁` and outside it.  The three links

* `u ∪ v₁`,
* `v₁ ∪ v₁' ∪ v₂`,
* `v₂`

span the block used at the level `10`.  This file draws them as flat framed links on the upper
sheet of the standard surface.

## Main definitions and statements

* `Surface.StandardModel.holeAnnulus g i a b`: the round annulus about the centre of the hole
  `i` between the radii `a ρ` and `b ρ`.
* `Surface.StandardModel.AnnuliInRegion.append`: two families of annuli of the region which do
  not meet form one family.
* `Surface.StandardModel.AnnuliInRegion.exists_flat_links`: a family of annuli of the region
  gives a flat framed link of the thickened surface and a framed link of every open
  neighbourhood of the surface in `ℝ³`.
* `Surface.StandardModel.exists_block_links`: the three links of the block.
* `Surface.StandardModel.le_abs_re_sub_of_mem_holeAnnulus`: the annuli about the holes `0` and
  `1` stay away from the neck.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ}

/-- The round annulus about the centre of the hole `i` between the radii `a ρ` and `b ρ`. -/
def holeAnnulus (g : ℕ) (i : ℕ) (a b : ℝ) : Set ℂ :=
  {w | a * holeRadius g ≤ ‖w - (holeCentre g i : ℂ)‖ ∧
    ‖w - (holeCentre g i : ℂ)‖ ≤ b * holeRadius g}

/-- The annuli of `v` are the annuli between the radii `6/5 ρ` and `7/5 ρ` about the holes `0`
and `1`. -/
theorem holeAnnuli_eq_union (g : ℕ) :
    holeAnnuli g = holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5) := by
  ext w
  simp only [holeAnnuli, holeAnnulus, mem_ofPred_eq, mem_union, Fin.exists_fin_two, Fin.val_zero,
    Fin.val_one]

/-- An annulus about the hole `0` or the hole `1` with outer radius `b ρ` stays away from the
neck: its points are at least `(3 - b) ρ` to the left or to the right of `x₀`. -/
theorem le_abs_re_sub_of_mem_holeAnnulus (hg : 0 < g) {i : ℕ} (hi : i = 0 ∨ i = 1) {a b : ℝ}
    {w : ℂ} (hw : w ∈ holeAnnulus g i a b) : (3 - b) * holeRadius g ≤ |w.re - neckCentre g| := by
  have hre : |w.re - holeCentre g i| ≤ b * holeRadius g := by
    have h := Complex.abs_re_le_norm (w - (holeCentre g i : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact h.trans hw.2
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  rcases hi with rfl | rfl
  · rw [holeCentre_zero hg] at h1 h2
    rw [le_abs]
    right
    linarith
  · rw [holeCentre_one hg] at h1 h2
    rw [le_abs]
    left
    linarith

section Append

variable {m n : ℕ} {c : Fin m → ℂ} {c' : Fin n → ℂ} {ρ₁ ρ₂ : Fin m → ℝ} {ρ₁' ρ₂' : Fin n → ℝ}

/-- Two families of annuli of the region of the sheets, no annulus of the first meeting an
annulus of the second, form one family. -/
theorem AnnuliInRegion.append (h : AnnuliInRegion g c ρ₁ ρ₂) (h' : AnnuliInRegion g c' ρ₁' ρ₂')
    (hd : ∀ i j z, ρ₁ i ≤ ‖z - c i‖ → ‖z - c i‖ ≤ ρ₂ i → ρ₁' j ≤ ‖z - c' j‖ →
      ‖z - c' j‖ ≤ ρ₂' j → False) :
    AnnuliInRegion g (Fin.append c c') (Fin.append ρ₁ ρ₁') (Fin.append ρ₂ ρ₂') where
  pos i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact h.pos i
    · rw [Fin.append_right]
      exact h'.pos i
  lt i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact h.lt i
    · rw [Fin.append_right, Fin.append_right]
      exact h'.lt i
  disjoint i j z := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      intro h1 h2 h3 h4
      rw [h.disjoint i j z h1 h2 h3 h4]
    · simp only [Fin.append_left, Fin.append_right]
      intro h1 h2 h3 h4
      exact (hd i j z h1 h2 h3 h4).elim
    · simp only [Fin.append_left, Fin.append_right]
      intro h1 h2 h3 h4
      exact (hd j i z h3 h4 h1 h2).elim
    · simp only [Fin.append_right]
      intro h1 h2 h3 h4
      rw [h'.disjoint i j z h1 h2 h3 h4]
  profile_pos i w := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact h.profile_pos i w
    · simp only [Fin.append_right]
      exact h'.profile_pos i w

/-- The union of the annuli of two families put together is the union of the two unions. -/
theorem setOf_exists_append (c : Fin m → ℂ) (c' : Fin n → ℂ) (ρ₁ ρ₂ : Fin m → ℝ)
    (ρ₁' ρ₂' : Fin n → ℝ) :
    {w : ℂ | ∃ i, Fin.append ρ₁ ρ₁' i ≤ ‖w - Fin.append c c' i‖ ∧
      ‖w - Fin.append c c' i‖ ≤ Fin.append ρ₂ ρ₂' i} =
      {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i} ∪
        {w | ∃ i, ρ₁' i ≤ ‖w - c' i‖ ∧ ‖w - c' i‖ ≤ ρ₂' i} := by
  ext w
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact fun hi => Or.inl ⟨i, hi⟩
    · simp only [Fin.append_right]
      exact fun hi => Or.inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by simpa only [Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd m i, by simpa only [Fin.append_right] using hi⟩

end Append

/-- **Flat links of round annuli.**  Let the round annuli of centres `c i` and radii
`ρ₁ i < ρ₂ i` be annuli of the region of the sheets, `U` an open subset of `ℝ³` containing the
standard surface and `j` a map of the thickened surface into `ℝ³` which is the inclusion at
height `0`.  There are a framed link `K` of the thickened surface with shadow at height `0` and
a framed link `N` of `U` with `N = j(K)` as sets, both being the lift of the annuli to the upper
sheet. -/
theorem AnnuliInRegion.exists_flat_links {n : ℕ} {c : Fin n → ℂ} {ρ₁ ρ₂ : Fin n → ℝ}
    (h : AnnuliInRegion g c ρ₁ ρ₂)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) :
    ∃ (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ))
      (N : Skein.FramedLink (𝓡 3) U),
      QuantumRep.shadow K ⊆ univ ×ˢ {0} ∧
      Subtype.val '' (N : Set U) = j '' QuantumRep.shadow K ∧
      Subtype.val '' (N : Set U) =
        sheet g 1 '' {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i} := by
  have hUb : ∀ (i : Fin n) (p : ℝ × ℝ), sheet g 1 (Skein.clampBand
      (Skein.PlanarAnnuli.annulusBand (c i) (ρ₁ i) (ρ₂ i)) p) ∈ U := fun i p =>
    hU (sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 (h.clampBand_mem i p)).le)
  obtain ⟨K, N, hK, hN, hN'⟩ :=
    Surface.StandardModel.exists_flat_links h.isBandFamily_clampBand h.clampBand_mem hUb hj
  rw [h.bandSet_clampBand] at hN'
  exact ⟨K, N, hK, hN, hN'⟩

/-! ### The three families -/

/-- One annulus about the centre of a hole, between the radii `a ρ` and `b ρ` with
`1 < (3 a - b) / 2` and `(3 b - a) / 2 ≤ 2`, is an annulus of the region of the sheets. -/
theorem annuliInRegion_holeAnnulus (i : Fin g) {a b : ℝ} (hab : a < b) (ha : 1 < (3 * a - b) / 2)
    (hb : (3 * b - a) / 2 ≤ 2) :
    AnnuliInRegion g (fun _ : Fin 1 => (holeCentre g i : ℂ)) (fun _ => a * holeRadius g)
      (fun _ => b * holeRadius g) := by
  have hρ := holeRadius_pos (Fin.pos i)
  refine annuliInRegion_holes (fun _ : Fin 1 => i) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    (fun k l hkl _ => absurd (Subsingleton.elim k l) hkl)
  · exact mul_lt_mul_of_pos_right hab hρ
  · nlinarith
  · nlinarith

/-- The annulus of `u` and the annulus of `v₁` form a family of annuli of the region. -/
theorem annuliInRegion_neck_hole (hg : 2 ≤ g) :
    AnnuliInRegion g
      (Fin.append (fun _ : Fin 1 => (neckCentre g : ℂ)) fun _ : Fin 1 => (holeCentre g 0 : ℂ))
      (Fin.append (fun _ : Fin 1 => 26 / 5 * holeRadius g) fun _ : Fin 1 => 6 / 5 * holeRadius g)
      (Fin.append (fun _ : Fin 1 => 11 / 2 * holeRadius g)
        fun _ : Fin 1 => 7 / 5 * holeRadius g) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  refine (annuliInRegion_neckAnnulus hg).append
    (annuliInRegion_holeAnnulus (⟨0, hg0⟩ : Fin g) (by norm_num) (by norm_num) (by norm_num))
    fun _ _ z h1 _ _ h4 => ?_
  have hc : (neckCentre g : ℂ) - (holeCentre g 0 : ℂ) = ((3 * holeRadius g : ℝ) : ℂ) := by
    rw [holeCentre_zero hg0]
    push_cast
    ring
  have htri : ‖z - (neckCentre g : ℂ)‖ ≤ ‖z - (holeCentre g 0 : ℂ)‖ + 3 * holeRadius g := by
    have h := norm_sub_le (z - (holeCentre g 0 : ℂ)) ((neckCentre g : ℂ) - (holeCentre g 0 : ℂ))
    rw [sub_sub_sub_cancel_right, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h
    exact h
  have h4' : ‖z - (holeCentre g 0 : ℂ)‖ ≤ 7 / 5 * holeRadius g := h4
  linarith

/-- The annuli of `v₁`, `v₁'` and `v₂` form a family of annuli of the region. -/
theorem annuliInRegion_three (hg : 2 ≤ g) :
    AnnuliInRegion g (fun i : Fin 3 => (holeCentre g (![0, 0, 1] i : ℕ) : ℂ))
      (fun i => ![6 / 5, 8 / 5, 6 / 5] i * holeRadius g)
      (fun i => ![7 / 5, 9 / 5, 7 / 5] i * holeRadius g) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have key := annuliInRegion_holes (g := g)
    (fun i : Fin 3 => (![⟨0, hg0⟩, ⟨0, hg0⟩, ⟨1, by omega⟩] i : Fin g))
    (ρ₁ := fun i => ![6 / 5, 8 / 5, 6 / 5] i * holeRadius g)
    (ρ₂ := fun i => ![7 / 5, 9 / 5, 7 / 5] i * holeRadius g)
    (fun i => by fin_cases i <;> simp <;> nlinarith)
    (fun i => by fin_cases i <;> simp <;> nlinarith)
    (fun i => by fin_cases i <;> simp <;> nlinarith)
    (fun i j hij hk => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Or.inl (mul_lt_mul_of_pos_right (by norm_num) hρ)
      · exact absurd (congrArg Fin.val hk) (by simp)
      · exact Or.inr (mul_lt_mul_of_pos_right (by norm_num) hρ)
      · exact absurd rfl hij
      · exact absurd (congrArg Fin.val hk) (by simp)
      · exact absurd (congrArg Fin.val hk) (by simp)
      · exact absurd (congrArg Fin.val hk) (by simp)
      · exact absurd rfl hij)
  convert key using 2
  rename_i i
  fin_cases i <;> rfl

/-- **The links of the three-dimensional block.**  Let `g ≥ 2`, let `U` be an open subset of
`ℝ³` containing the standard surface of genus `g`, and `j` a map of the thickened surface into
`ℝ³` which is the inclusion at height `0`.  There are framed links `K i` of the thickened
surface with shadows at height `0` and framed links `N i` of `U` with `N i = j(K i)` as sets,
`i = 0, 1, 2`, such that `N 0` is the lift to the upper sheet of `u ∪ v₁`, `N 1` the lift of
`v₁ ∪ v₁' ∪ v₂` and `N 2` the lift of `v₂`: here `u` is the annulus round the holes `0` and
`1`, `v₁` and `v₂` are the annuli between the radii `6/5 ρ` and `7/5 ρ` about the holes `0` and
`1`, and `v₁'` is the annulus between the radii `8/5 ρ` and `9/5 ρ` about the hole `0`. -/
theorem exists_block_links (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) :
    ∃ (K : Fin 3 → Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ))
      (N : Fin 3 → Skein.FramedLink (𝓡 3) U),
      (∀ i, QuantumRep.shadow (K i) ⊆ univ ×ˢ {0}) ∧
      (∀ i, Subtype.val '' (N i : Set U) = j '' QuantumRep.shadow (K i)) ∧
      Subtype.val '' (N 0 : Set U) =
        sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)) ∧
      Subtype.val '' (N 1 : Set U) = sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪
        holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5)) ∧
      Subtype.val '' (N 2 : Set U) = sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5) := by
  have hg0 : 0 < g := by omega
  obtain ⟨K₀, N₀, hK₀, hN₀, hN₀'⟩ := (annuliInRegion_neck_hole hg).exists_flat_links hU hj
  obtain ⟨K₁, N₁, hK₁, hN₁, hN₁'⟩ := (annuliInRegion_three hg).exists_flat_links hU hj
  obtain ⟨K₂, N₂, hK₂, hN₂, hN₂'⟩ := (annuliInRegion_holeAnnulus (⟨1, by omega⟩ : Fin g)
    (a := 6 / 5) (b := 7 / 5) (by norm_num) (by norm_num) (by norm_num)).exists_flat_links hU hj
  refine ⟨![K₀, K₁, K₂], ![N₀, N₁, N₂], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hK₀
    · exact hK₁
    · exact hK₂
  · intro i
    fin_cases i
    · exact hN₀
    · exact hN₁
    · exact hN₂
  · refine hN₀'.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    rw [setOf_exists_append]
    ext w
    simp only [neckAnnulus, holeAnnulus, mem_union, mem_ofPred_eq, exists_const]
  · refine hN₁'.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext w
    simp only [holeAnnulus, mem_union, mem_ofPred_eq, Fin.exists_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, or_assoc]
    simp
  · refine hN₂'.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext w
    simp only [holeAnnulus, mem_ofPred_eq, exists_const]

end Surface.StandardModel
