import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Stars

/-!
# The cusp of the figure-eight group

The elements of the group moving one high point to another are the translations by the lattice of
`1` and the longitude `2 + 4ω`, and a high point lies, up to these translations, in one of the
eight corners of the two tetrahedra that meet at infinity, each reached from the first two by a
chain of face pairings.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.eq_cuspShift_of_height`: the cusp subgroup.
* `Canon.UpperHalfSpace3.FigureEight.exists_corner`: the corners at infinity cover.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The product of pairings that turns the corner `a` of the tetrahedron `i` to infinity. -/
def cornerWord {G : Type*} [Group G] (P : Fin 4 → G) : Fin 2 → Fin 4 → G :=
  ![![1, P 0 * (P 1)⁻¹ * P 2, P 0, (P 3)⁻¹ * P 0],
    ![1, P 0 * (P 1)⁻¹, (P 3)⁻¹, (P 3)⁻¹ * P 0 * (P 1)⁻¹]]

/-- Homomorphisms commute with the products at the corners. -/
theorem map_cornerWord {G H : Type*} [Group G] [Group H] (f : G →* H) (P : Fin 4 → G) (i : Fin 2)
    (a : Fin 4) : f (cornerWord P i a) = cornerWord (f ∘ P) i a := by
  fin_cases i <;> fin_cases a <;> simp [cornerWord]

/-- The corner of the first square of the cusp link that a corner triangle lies in. -/
def cornerOrigin : Fin 2 → Fin 4 → EisensteinInt :=
  ![![0, ⟨1, 2⟩, ⟨0, 1⟩, ⟨-1, -1⟩], ![0, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, -2⟩]]

/-- The positions of the cusps of a corner triangle in its square. -/
def cornerPerm : Fin 2 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 1, 2, 3], ![1, 0, 3, 2], ![3, 1, 0, 2], ![1, 3, 2, 0]],
    ![![0, 1, 2, 3], ![3, 0, 2, 1], ![1, 2, 0, 3], ![3, 2, 1, 0]]]

/-- The data of the corners are correct, and meet every row of squares. -/
theorem corner_spec : (∀ i a, cornerWord pairingMatrix i a ∈ riley ∧
    Function.Bijective (cornerPerm i a) ∧ cornerPerm i a a = 0 ∧
    ∀ c, ∃ ε ∈ units,
      (!![1, -cornerOrigin i a; 0, 1] *
        ((cornerWord pairingMatrix i a : SL(2, EisensteinInt)) :
            Matrix (Fin 2) (Fin 2) EisensteinInt)) *ᵥ vertex i c =
        ε • vertex i (cornerPerm i a c)) ∧
    ∀ (i : Fin 2) (k : Fin 4), ∃ a, (cornerOrigin i a).im % 4 = (k : ℕ) := by
  decide +kernel

/-- The longitude `2 + 4ω`. -/
def longitude : EisensteinInt := ⟨2, 4⟩

/-- The translation by `n` meridians and `j` longitudes, in Riley's group. -/
def cuspShift (n j : ℤ) : riley :=
  ⟨translation ⟨n + 2 * j, 4 * j⟩, translation_mem (dvd_mul_right 4 j)⟩

/-- Cusp shifts compose by addition. -/
theorem cuspShift_add (n j n' j' : ℤ) :
    cuspShift (n + n') (j + j') = cuspShift n j * cuspShift n' j' := by
  refine Subtype.ext (Eq.trans ?_ (translation_add _ _))
  exact congrArg translation (QuadraticAlgebra.ext (by simp; ring) (by simp; ring))

/-- The longitude as a complex number, `2 √3 i`. -/
theorem toComplex_longitude : toComplex longitude = ⟨0, 2 * √3⟩ := by
  apply Complex.ext <;> simp [longitude, toComplex_re, toComplex_im] <;> ring

/-- A cusp shift moves points horizontally. -/
theorem toGroup_cuspShift_smul (n j : ℤ) (p : UpperHalfSpace3) :
    toGroup (cuspShift n j) • p = translationMatrix (n * 1 + j * toComplex longitude) • p := by
  rw [toGroup_smul]
  congr 1
  ext a b
  rw [toSL_apply]
  fin_cases a <;> fin_cases b <;>
    simp [cuspShift, translation, translationMatrix, longitude, toComplex_apply]
  ring

/-- Two points of height above one in one orbit differ by a cusp shift. -/
theorem eq_cuspShift_of_height {γ : figureEightGroup} {p : UpperHalfSpace3} (hp : 1 < p.height)
    (hγ : 1 < (γ • p).height) : ∃ n j : ℤ, γ = toGroup (cuspShift n j) := by
  obtain ⟨g, rfl⟩ := toGroup_surjective γ
  rw [toGroup_smul] at hγ
  have hc : g.1 1 0 = 0 := by
    by_contra hc
    have h1 : (1 : ℝ) ≤ norm (g.1 1 0) := by exact_mod_cast one_le_norm hc
    have hle : p.height ^ 2 ≤ p.heightFactor (toSL g.1) := by
      simp only [heightFactor, toSL_apply, normSq_toComplex]
      nlinarith [Complex.normSq_nonneg (toComplex (g.1 1 0) * p.base + toComplex (g.1 1 1)),
        sq_nonneg p.height]
    have : (toSL g.1 • p).height ≤ 1 / p.height := by
      change p.height / p.heightFactor (toSL g.1) ≤ 1 / p.height
      rw [div_le_div_iff₀ (p.heightFactor_pos _) p.height_pos]
      nlinarith
    linarith [(div_le_one p.height_pos).2 hp.le]
  have hcode := (mem_riley_iff g.1).1 g.2
  have hdet := g.1.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have hn : norm (g.1 0 0) * norm (g.1 1 1) = 1 := by rw [← norm_mul, hdet]; decide
  have hform : residueMatrix g.1 = !![residue (g.1 0 0),
      ⟨((g.1 0 1).re : ZMod 4), ((g.1 0 1).im : ZMod 4)⟩; 0, residue (g.1 1 1)] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [residueMatrix, hc]
    rfl
  rw [hform] at hcode
  obtain ⟨hdiag, him⟩ := table_triangular _
    (mem_units_of_norm_eq_one (Int.eq_one_of_mul_eq_one_right (norm_nonneg _) hn)) _
    (mem_units_of_norm_eq_one (Int.eq_one_of_mul_eq_one_left (norm_nonneg _) hn)) _ _ hdet hcode
  obtain ⟨j, hj⟩ : (4 : ℤ) ∣ (g.1 0 1).im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 him
  rcases hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(g.1 0 1).re - 2 * j, j, congrArg toGroup (Subtype.ext ?_)⟩
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [cuspShift, translation, h1, h2, hc]
    exact QuadraticAlgebra.ext (by simp) (by simp [hj])
  · refine ⟨-(g.1 0 1).re + 2 * j, -j, Subtype.ext ?_⟩
    refine (toIsometry_neg g.1).symm.trans (congrArg toIsometry ?_)
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [cuspShift, translation, h1, h2, hc]
    exact QuadraticAlgebra.ext (by simp) (by simp [hj])

/-- A point of height above one lies, up to a cusp shift, in a corner at infinity, whose weight
there is at least `1 - 1 / height`. -/
theorem exists_corner {p : UpperHalfSpace3} (hp : 1 < p.height) :
    ∃ (n j : ℤ) (i : Fin 2) (a : Fin 4) (u : Fin 4 → ℝ), IsWeight u ∧ 1 - u a ≤ 1 / p.height ∧
      p = (toGroup (cuspShift n j) * cornerWord groupPairing i a) • develop i u := by
  set s := 2 * p.base.im / √3 with hs
  set m := p.base.re + s / 2 with hm
  set e : EisensteinInt := ⟨⌊m⌋, ⌊s⌋⟩ with he
  have hT : ∀ x, toSL (translation x) = translationMatrix (toComplex x) := fun x => by
    ext a b
    rw [toSL_apply]
    fin_cases a <;> fin_cases b <;> simp [translation, translationMatrix]
  set q := toSL (translation (-e)) • p with hq
  have hh : q.height = p.height := by rw [hq, hT, translationMatrix_smul_height]
  have hbase : q.base = ((Int.fract m : ℝ) : ℂ) + ((Int.fract s : ℝ) : ℂ) * omegaComplex := by
    have hb : p.base = (m : ℂ) + (s : ℂ) * omegaComplex := by
      apply Complex.ext <;> simp [omegaComplex, hm, hs] <;> field_simp <;> ring
    rw [hq, hT, translationMatrix_smul_base, hb, map_neg, toComplex_apply, he, Int.fract, Int.fract]
    push_cast
    ring
  have hhigh : 1 ≤ Complex.normSq q.base + q.height ^ 2 := by
    nlinarith [Complex.normSq_nonneg q.base]
  obtain ⟨i, u, hu, hdev⟩ := exists_develop_of_mem_square
    ⟨Int.fract_nonneg m, (Int.fract_lt_one m).le⟩ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    hbase hhigh
  have hu0 : 1 - u 0 ≤ 1 / p.height := by
    obtain ⟨hd, hc⟩ := hu.pos
    have hsum := hu.sum_eq_one
    simp [Fin.sum_univ_four] at hsum
    have hps : pairSum u ≤ 1 := by
      have := hu.nonneg 0; have := hu.nonneg 1; have := hu.nonneg 2; have := hu.nonneg 3
      simp only [pairSum]
      nlinarith
    have hH : p.height = √(pairSum u) / (u 1 + u 2 + u 3) := by
      rw [← hh, ← hdev, develop, dif_pos ⟨hd, hc⟩]
    rw [hH, one_div_div, le_div_iff₀ (Real.sqrt_pos.2 hd),
      show 1 - u 0 = u 1 + u 2 + u 3 by linarith]
    exact mul_le_of_le_one_right hc.le (Real.sqrt_le_one.2 hps)
  obtain ⟨a, ha⟩ := corner_spec.2 i ⟨(⌊s⌋ % 4).toNat, by omega⟩
  obtain ⟨hmem, hbij, hzero, hperm⟩ := corner_spec.1 i a
  set σ := Equiv.ofBijective _ hbij
  obtain ⟨hu', hgd⟩ := smul_develop_of_perm
    (g := translation (-cornerOrigin i a) * cornerWord pairingMatrix i a) (j := i) σ
    (fun c => by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simpa [translation, σ] using hperm c) hu
  simp only at ha
  obtain ⟨j, hj⟩ : (4 : ℤ) ∣ ⌊s⌋ - (cornerOrigin i a).im := by omega
  refine ⟨⌊m⌋ - (cornerOrigin i a).re - 2 * j, j, i, a, u ∘ σ, hu', ?_, ?_⟩
  · simpa [σ, hzero] using hu0
  · have hword : cornerWord groupPairing i a = toGroup ⟨_, hmem⟩ := by
      have hcoe : (cornerWord rileyPairing i a : riley).1 = cornerWord pairingMatrix i a :=
        map_cornerWord riley.subtype rileyPairing i a
      rw [show groupPairing = toGroup ∘ rileyPairing from rfl, ← map_cornerWord]
      exact congrArg toGroup (Subtype.ext hcoe)
    have hshift : (cuspShift (⌊m⌋ - (cornerOrigin i a).re - 2 * j) j).1 =
        translation e * translation (-cornerOrigin i a) := by
      refine (congrArg translation (QuadraticAlgebra.ext ?_ ?_)).trans (translation_add _ _)
      · simp [he, sub_eq_add_neg]
      · simp [he]; omega
    rw [hword, ← map_mul, toGroup_smul, Subgroup.coe_mul, hshift, mul_assoc, map_mul, mul_smul,
      hgd, hdev, hq, ← mul_smul, ← map_mul, ← translation_add, add_neg_cancel,
      show translation 0 = 1 by decide +kernel, map_one, one_smul]

/-- The product of pairings round the cusp that is the longitude. -/
def longitudeWord {G : Type*} [Group G] (P : Fin 4 → G) : G :=
  cornerWord P 0 1 * (P 3)⁻¹ * (cornerWord P 1 3)⁻¹

/-- Homomorphisms commute with the longitude word. -/
theorem map_longitudeWord {G H : Type*} [Group G] [Group H] (f : G →* H) (P : Fin 4 → G) :
    f (longitudeWord P) = longitudeWord (f ∘ P) := by
  simp [longitudeWord, map_cornerWord]

/-- The longitude word gives the translation by the longitude. -/
theorem longitudeWord_groupPairing : longitudeWord groupPairing = toGroup (cuspShift 0 1) := by
  have h : longitudeWord pairingMatrix = -translation longitude := by decide +kernel
  have hcoe : (longitudeWord rileyPairing : riley).1 = longitudeWord pairingMatrix :=
    map_longitudeWord riley.subtype rileyPairing
  rw [show groupPairing = toGroup ∘ rileyPairing from rfl, ← map_longitudeWord]
  refine Subtype.ext ?_
  change toIsometry (longitudeWord rileyPairing : riley).1 = toIsometry (cuspShift 0 1).1
  rw [hcoe, h, toIsometry_neg]
  rfl

/-- The first pairing but one is the inverse meridian. -/
theorem groupPairing_one_inv : (groupPairing 1)⁻¹ = toGroup (cuspShift 1 0) := by
  rw [groupPairing, ← map_inv]
  refine congrArg toGroup (Subtype.ext ?_)
  simp [rileyPairing, pairingMatrix, cuspShift, meridian]
  rfl

end Canon.UpperHalfSpace3.FigureEight

end
