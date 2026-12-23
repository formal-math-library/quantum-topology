import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.GridState
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Skein.ModuleLift

/-!
# The skein relation of two bands crossing on the square grid

Let `π` be an orientation-preserving covering of an oriented 3-manifold by `ℝ³` with deck group
the lattice `ℤ² × 0`, for instance the covering of a thickened torus in the coordinates of a
basis of its lattice.  The vertical bands over the two coordinate axes, the first above the
second, project to a framed link whose two components cross once.  This file proves that in the
skein module its class is `A` times the class of the vertical band over the diagonal plus `A⁻¹`
times the class of the vertical band over the antidiagonal.

## Main results

* `Skein.IsLatticeCover.isSkeinTriple_crossBands`: the flat crossing bands and the two flat
  staircase bands form a skein triple.
* `Skein.IsLatticeCover.exists_isSkeinTriple_isotopicB`: the vertical bands over the axes, the
  diagonal and the antidiagonal are isotopic to the links of a skein triple.
* `Skein.IsLatticeCover.mk_crossBands`: the skein relation for the vertical bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- Near the origin the flat band along the first axis is the upper band of the standard
crossing at scale `l`, run through lengthwise. -/
theorem overBand_eq_overStrip {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    overBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) =
      !₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s) := by
  have h1 : hillWave l (0 + l * t) = hill t := by
    have h2 : |0 + l * t - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
    rw [hillWave_eq hl (by linarith) 0 h2]
    congr 1
    push_cast
    field_simp
    ring
  simp only [overBand, overStrip, h1]
  rw [vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
    ring
  · simp

/-- Near the origin the flat band along the second axis is the lower band of the standard
crossing at scale `l`, run through lengthwise. -/
theorem underBand_eq_underStrip {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    underBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) =
      !₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s) := by
  have h1 : hillWave l (0 + l * t) = hill t := by
    have h2 : |0 + l * t - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
    rw [hillWave_eq hl (by linarith) 0 h2]
    congr 1
    push_cast
    field_simp
    ring
  simp only [underBand, underStrip, h1]
  rw [vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp
    ring
  · simp
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The skein relation holds for framed links isotopic to the three links of a skein triple. -/
theorem SkeinModule.mk_eq_of_isotopicB_skeinTriple (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {Lp L0 Li Kp K0 Ki : FramedLink I M} (h : IsSkeinTriple o Kp K0 Ki)
    (hp : Lp.IsotopicB Kp) (h0 : L0.IsotopicB K0) (hi : Li.IsotopicB Ki) :
    mk o R A Lp = (A : R) • mk o R A L0 + ((A⁻¹ : Rˣ) : R) • mk o R A Li := by
  rw [mk_eq_of_isotopic o R A hp, mk_eq_of_isotopic o R A h0, mk_eq_of_isotopic o R A hi,
    mk_skeinTriple o R A h]

/-- **The skein triple of the square grid.**  Through an orientation-preserving covering of a
3-manifold by `ℝ³` with deck group `ℤ² × 0`, the framed link of the two flat bands along the
axes crossing at the integer points, the framed link of the flat staircase band of slope `(1, 1)`
and the framed link of the flat staircase band of slope `(-1, 1)` form a skein triple: the
staircases are the two smoothings of the crossing. -/
theorem IsLatticeCover.isSkeinTriple_crossBands {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) {Lp L0 Li : FramedLink I M}
    (hLp : (Lp : Set M) =
      π '' bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1])
    (hL0 : (L0 : Set M) = π '' bandSet ![stairBand 1 l 1 (l / 2) 0 0])
    (hLi : (Li : Set M) = π '' bandSet ![stairBand (-1) l 1 (l / 2) 0 0]) :
    IsSkeinTriple o Lp L0 Li := by
  have hΓ : ∀ γ ∈ gridLattice, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0] :=
    fun γ hγ => exists_eq_vec_of_mem_gridLattice hγ
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  have hw : |l / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    linarith
  have hbp : IsBandFamilyMod gridLattice
      ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] := by
    refine isBandFamilyMod_crossBands hl (by linarith) hw hw (Or.inl hl4.ne') (Or.inl hl4.ne')
      zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
    rw [abs_of_pos hl4]
    linarith
  have hsatp : saturation gridLattice
      (bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1]) =
        gridSet l (fun _ => Tile.cross) := by
    rw [saturation_crossBands hl (by linarith)]
    ext p
    exact (mem_gridSet_iff_of_cross hl rfl).symm
  have hsat0 : saturation gridLattice (bandSet ![stairBand 1 l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.zero) := by
    rw [saturation_stairBand (Or.inl rfl) hl hl'.le]
    ext p
    rw [mem_gridSet_iff_of_zero hl rfl, mem_ofPred_eq, one_mul, add_comm (p 1 - round (p 1))]
  have hsati : saturation gridLattice (bandSet ![stairBand (-1) l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.infty) := by
    rw [saturation_stairBand (Or.inr rfl) hl hl'.le]
    ext p
    have h3 : p 1 - round (p 1) - -1 * (p 0 - round (p 0)) =
        p 0 - round (p 0) + (p 1 - round (p 1)) := by ring
    have h4 : p 1 - round (p 1) + -1 * (p 0 - round (p 0)) =
        p 1 - round (p 1) - (p 0 - round (p 0)) := by ring
    rw [mem_gridSet_iff_of_infty hl rfl, mem_ofPred_eq, h3, h4]
  refine hπ.isSkeinTriple_of_gridSet ho hl hl' hΓ (σp := fun _ => Tile.cross)
    (σ0 := fun _ => Tile.zero) (σi := fun _ => Tile.infty) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) 0 0 rfl rfl rfl (fun a b h => absurd (vec_mem_gridLattice _ _) h)
    (fun a b h => absurd (vec_mem_gridLattice _ _) h) hbp hsatp
    ⟨0, 0, l, 1, hl.ne', by simp, fun t ht s _ => ?_⟩
    ⟨1, 0, l, 1, hl.ne', by simp, fun t ht s _ => ?_⟩
    hLp ?_ ?_
  · show overBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) -
      (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s)) ∈ gridLattice
    rw [overBand_eq_overStrip hl hl' ht s, sub_self]
    exact gridLattice.zero_mem
  · show underBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) -
      (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s)) ∈ gridLattice
    rw [underBand_eq_underStrip hl hl' ht s, sub_self]
    exact gridLattice.zero_mem
  · rw [hL0]
    refine hπ.image_eq_of_saturation_eq ?_
    rw [hsat0, saturation_gridSet hΓ l (fun _ _ _ _ _ => rfl)]
  · rw [hLi]
    refine hπ.image_eq_of_saturation_eq ?_
    rw [hsati, saturation_gridSet hΓ l (fun _ _ _ _ _ => rfl)]

/-- **The skein triple of two vertical bands crossing once.**  Let `π` be an
orientation-preserving covering of an oriented 3-manifold by `ℝ³` with deck group `ℤ² × 0`.
Let `L` be the framed link which is the image of the vertical band over the first axis between
the heights `a` and `b` and of the vertical band over the second axis between the lower heights
`c` and `d`; let `L₀` and `L∞` be the images of the vertical bands over the diagonal
`q 0 = q 1` and over the antidiagonal `q 0 = -q 1`, at any heights.  Then `L`, `L₀`, `L∞` are
isotopic to the three framed links of a skein triple. -/
theorem IsLatticeCover.exists_isSkeinTriple_isotopicB [T2Space M]
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {a b c d a₀ b₀ a₁ b₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) (h₀ : a₀ < b₀)
    (h₁ : a₁ < b₁) {L L0 Li : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL0 : (L0 : Set M) = π '' {q | q 0 = q 1 ∧ q 2 ∈ Icc a₀ b₀})
    (hLi : (Li : Set M) = π '' {q | q 0 = -q 1 ∧ q 2 ∈ Icc a₁ b₁}) :
    ∃ Kp K0 Ki : FramedLink I M, IsSkeinTriple o Kp K0 Ki ∧
      L.IsotopicB Kp ∧ L0.IsotopicB K0 ∧ Li.IsotopicB Ki := by
  have hl : (0 : ℝ) < 1 / 8 := by norm_num
  have hl' : (1 / 8 : ℝ) < 1 / 6 := by norm_num
  have hl4 : (0 : ℝ) < 1 / 8 / 4 := by norm_num
  have hw : |(1 / 8 : ℝ) / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    norm_num
  have hbp : IsBandFamilyMod gridLattice
      ![overBand (1 / 8) (1 / 8 / 4) 0 0 1, underBand (1 / 8) (1 / 8 / 4) 0 0 1] := by
    refine isBandFamilyMod_crossBands hl (by norm_num) hw hw (Or.inl hl4.ne') (Or.inl hl4.ne')
      zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
    rw [abs_of_pos hl4]
    norm_num
  have hb0 : IsBandFamilyMod gridLattice ![stairBand 1 (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inl rfl) hl (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  have hbi : IsBandFamilyMod gridLattice ![stairBand (-1) (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inr rfl) hl (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  exact ⟨hπ.link hbp, hπ.link hb0, hπ.link hbi, hπ.isSkeinTriple_crossBands ho hl hl' rfl rfl rfl,
    (hπ.bandIsotopic_crossBands hl (by norm_num) hab hcd hda hL rfl).isotopic,
    .symm _ _ (hπ.bandIsotopic_stairBand (Or.inl rfl) hl (by norm_num) h₀ rfl
      (by simpa using hL0)).isotopic,
    .symm _ _ (hπ.bandIsotopic_stairBand (Or.inr rfl) hl (by norm_num) h₁ rfl
      (by simpa using hLi)).isotopic⟩

/-- **The skein relation of two vertical bands crossing once**: for the framed links of
`Skein.IsLatticeCover.exists_isSkeinTriple_isotopicB`, `[L] = A [L₀] + A⁻¹ [L∞]` in the skein
module. -/
theorem IsLatticeCover.mk_crossBands [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {a b c d a₀ b₀ a₁ b₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) (h₀ : a₀ < b₀)
    (h₁ : a₁ < b₁) {L L0 Li : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL0 : (L0 : Set M) = π '' {q | q 0 = q 1 ∧ q 2 ∈ Icc a₀ b₀})
    (hLi : (Li : Set M) = π '' {q | q 0 = -q 1 ∧ q 2 ∈ Icc a₁ b₁}) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A L0 + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A Li := by
  obtain ⟨Kp, K0, Ki, h, hp, h0, hi⟩ :=
    hπ.exists_isSkeinTriple_isotopicB ho hab hcd hda h₀ h₁ hL hL0 hLi
  exact SkeinModule.mk_eq_of_isotopicB_skeinTriple o R A h hp h0 hi

end Skein
