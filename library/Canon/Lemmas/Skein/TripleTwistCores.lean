/-
Bands with known cores for the picture with both pairs of turn-backs of the full twist of
three strands.
-/
import Canon.Lemmas.Skein.TripleTwist
import Canon.Lemmas.Skein.TwoStrand.CoresModel

/-!
# The cores of the picture with both pairs of turn-backs

The computation of the full twist of three strands ends in four pictures with turn-backs
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`).  For the picture with the
turn-backs both of the pair `out`, `inn` and of the pair `far`, `inn`
(`Skein.TripleTwist.picAB`) this file gives a family of bands with known cores: the cores of
the bands of the setting outside the tubes of the two zones, and the centre lines of the two
pairs of turn-backs (`Skein.TripleTwist.IsTripleSetting.exists_bands_picAB`).

The cores are followed through the construction: inside the cylinder the cores of the bands
of the setting are the three centre lines
(`Skein.TripleTwist.IsTripleSetting.core_mem_image_cyl`); the bands are first tilted about
their centre lines, which does not move the cores
(`Skein.TripleTwist.IsTripleSetting.chartMap_stripMap_core`), and the two uses of the
two-strand twist lemma replace the cores in the two tubes by the centre lines of the
turn-backs.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- A point of a core of a band family which lies in a window of the family lies on the centre
line of the strip of the window. -/
theorem HasWindow.eq_zero_of_core {y₀ y₁ : ℝ} {q d : ℝ → ℂ} (hb : IsBandFamily IM b)
    (hwin : HasWindow c b y₀ y₁ q d) (h01 : y₀ < y₁) {i : Fin n} {τ y t : ℝ}
    (hy : y ∈ Icc y₀ y₁) (ht : |t| ≤ 1) (h : b i (τ, 0) = c (pt y (q y + t * d y))) : t = 0 := by
  obtain ⟨ι, α, κ, e, he, -, hw⟩ := hwin
  have hpos : 0 < y₁ - y₀ := by linarith
  have hx : (y - y₀) / (y₁ - y₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hy.1]) hpos.le, by
      rw [div_le_one hpos]
      linarith [hy.2]⟩
  have h1 := hw _ hx t (abs_le.1 ht)
  have h2 : y₀ + (y₁ - y₀) * ((y - y₀) / (y₁ - y₀)) = y := by
    field_simp
    ring
  rw [h2, ← h] at h1
  have h3 := (hb.2.2.2.1 ι i _ _ τ 0 (by rw [abs_mul, he, one_mul]; exact ht) (by simp) h1).2.1
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  exact (mul_eq_zero.1 h3).resolve_left he0

end Skein.StripTube

namespace Skein.TripleTwist

open StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}
  {s w δ a : ℝ} {q : Fin 3 → ℝ → ℂ} {φ : Fin 3 → ℝ → ℝ}

namespace IsTripleSetting

/-- **The cores of the bands of the setting in the cylinder.**  A point of the cylinder whose
image under the chart is a point of a core of the bands of the setting lies on one of the three
centre lines of the static triple. -/
theorem core_mem_image_cyl (hS : IsTripleSetting c c' Z O b s w δ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cyl (Icc (-δ) δ) (16 * s))
    (h : ∃ i t, b i (t, 0) = c p) : ∃ k, cx p = pos s k := by
  obtain ⟨i, τ, hτ⟩ := h
  have hmem : c p ∈ bandSet b := ⟨i, τ, 0, by simp, hτ⟩
  rw [hS.isPicture.bandSet_eq] at hmem
  have h1 : c p ∈ c '' (triPic w δ (fun k _ => pos s k) (fun _ _ => 0) ∩
      cyl (Icc (-δ) δ) (16 * s)) := by
    rw [← union_image_inter_image (hS.chart.injOn.mono hS.subset) hS.disjoint
      hS.isPicture.subset subset_rfl]
    exact ⟨hmem, mem_image_of_mem c hp⟩
  obtain ⟨p', ⟨hp', hpc'⟩, hpe⟩ := h1
  rw [hS.chart.injOn (hS.subset hpc') (hS.subset hp) hpe] at hp'
  obtain ⟨hp0, k, t, ht, htp⟩ := mem_triPic.1 hp'
  have hpt : p = pt (p 0) (pos s k + t * (w : ℂ)) := by
    rw [ext_iff]
    refine ⟨rfl, ?_⟩
    rw [cx_pt, htp]
    simp
  have ht0 : t = 0 := (hS.window k).eq_zero_of_core hS.isPicture.isBandFamily
    (by linarith [hS.δ_pos]) hp0 ht (hτ.trans (congrArg c hpt))
  refine ⟨k, ?_⟩
  rw [hpt, cx_pt, ht0, Complex.ofReal_zero, zero_mul, add_zero]

/-- **Tilting the strips does not move the cores.**  The strip move of strip data of three
strands whose centre lines are those of the static triple fixes the points of the cores of the
bands of the setting. -/
theorem chartMap_stripMap_core (hS : IsTripleSetting c c' Z O b s w δ)
    (hD : IsTripleData s δ q φ) (hq : ∀ k y, q k y = pos s k) (i : Fin n) (τ : ℝ) :
    chartMap c c' Z (stripMap (s / 6) (s / 3) (fun k _ => pos s k) q φ) (b i (τ, 0)) =
      b i (τ, 0) := by
  have hm := hD.isStripMove hS.s_pos hS.w_pos hS.w_le
  by_cases hx : b i (τ, 0) ∈ c '' cyl (Icc (-δ) δ) (16 * s)
  · obtain ⟨p, hpc, hpe⟩ := hx
    obtain ⟨k, hk⟩ := hS.core_mem_image_cyl hpc ⟨i, τ, hpe.symm⟩
    rw [← hpe, hS.chart.chartMap_apply _ (hS.subset hpc)]
    congr 1
    have h2 := hm.stripMap_strip k hpc.1 (t := 0) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    rw [← pt_cx p, hk, h2, hq]
  · exact hS.chart.chartMap_eq_self (fun _ hp => hm.stripMap_of_notMem_cyl hp) hx

/-- **Bands with known cores for the picture with both pairs of turn-backs.**  In the setting
of three strips `out`, `far`, `inn` in a cylinder of a chart there is a family of bands which
shows the picture with the turn-backs both of `out` and `inn` and of `far` and `inn`
(`Skein.TripleTwist.picAB`) and whose cores are the cores of the bands of the setting outside
the tubes of the zones `A` and `B`, together with the centre lines of the two pairs of
turn-backs. -/
theorem exists_bands_picAB (hS : IsTripleSetting c c' Z O b s w δ) (ha : 0 < a) (haδ : a < δ)
    (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) :
    ∃ (n₄ : ℕ) (β₄ : Fin n₄ → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O β₄ (picAB s w a δ) ∧
      ∀ x : U, (∃ i t, β₄ i (t, 0) = x) ↔
        ((∃ i t, b i (t, 0) = x) ∧ x ∉ c '' (tubeA s a ∪ tubeB s a)) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  -- a ring in which the two-strand twist lemma holds
  have hA₁ : IsUnit (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 4 - 1) :=
    isUnit_iff_ne_zero.2 (by norm_num)
  have hA₂ : IsUnit (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 4 + 1) :=
    isUnit_iff_ne_zero.2 (by norm_num)
  have hA0 : ∀ y, y ∉ Ioo (-a) 0 → exp ((0 : ℝ → ℝ) y * I) = 1 := fun y _ => by simp
  have hB0 : ∀ y, y ∉ Ioo 0 a → exp ((0 : ℝ → ℝ) y * I) = 1 := fun y _ => by simp
  have hAa : ∀ y, y ∉ Ioo (-a) 0 → exp (angA a y * I) = 1 := fun y hy =>
    exp_angA_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have hBa : ∀ y, y ∉ Ioo 0 a → exp (angB a y * I) = 1 := fun y hy =>
    exp_angB_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have c0 : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
  have hD := isTripleData_pair hs ha haδ 1 1 c0 c0 hA0 hB0
  -- the links of the strip data
  obtain ⟨DQ, hDQ⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 (contDiff_angA a) (contDiff_angB a) hAa hBa)
  obtain ⟨LA, hLA⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 c0 (contDiff_angB a) hA0 hBa)
  obtain ⟨M, hM⟩ := hS.exists_framedLink hD
  obtain ⟨MT, hMT⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 (contDiff_angA a) c0 hAa hB0)
  -- the turn-backs of the zone `A`, with `far`, `inn` turned over the zone `B` and static
  obtain ⟨n₂, b₂, hpic₂, -, -, -, -⟩ := hS.exists_zoneA_twist ℚ (Units.mk0 2 two_ne_zero) hA₁
    hA₂ ha haδ hws hwa 1 (contDiff_angB a) hBa hLA hDQ
  obtain ⟨K₂', hK₂'⟩ := hpic₂.exists_framedLink
  obtain ⟨n₃, b₃, hpic₃, hw₁, hw₂, hcA, -⟩ := hS.exists_zoneA_twist ℚ (Units.mk0 2 two_ne_zero)
    hA₁ hA₂ ha haδ hws hwa 1 c0 hB0 hM hMT
  obtain ⟨K₂, hK₂⟩ := hpic₃.exists_framedLink
  -- the turn-backs of the zone `B` beside those of the zone `A`
  have hAB : Disjoint (tubeA s a) (tubeB s a) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, -⟩ ⟨hp', -⟩
    have h1 : p 0 ≤ -(a / 8) := hp.2
    have h2 : a / 8 ≤ p 0 := hp'.1
    linarith
  have hAc := tubeA_subset_cyl (δ := δ) hs.le ha.le haδ.le
  have hBc := tubeB_subset_cyl (δ := δ) hs.le ha.le haδ.le
  obtain ⟨n₄, b₄, hpic₄, hcB, -⟩ := hS.exists_zoneB_twist ℚ (Units.mk0 2 two_ne_zero) hA₁ hA₂
    ha haδ hws hwa 1 c0 hA0 (capA_subset_tubeA hw hws) hAB
    ((capA_subset_tubeA hw hws).trans hAc) hpic₃ hw₁ hw₂ hK₂ hK₂'
  refine ⟨n₄, b₄, hpic₄, fun x => ?_⟩
  have hstat : (∃ i t, chartMap c c' Z (stripMap (s / 6) (s / 3) (fun k _ => pos s k)
      (pairPos s 0 0) (pairAngle a 1 1 0 0)) (b i (t, 0)) = x) ↔ ∃ i t, b i (t, 0) = x := by
    simp only [hS.chartMap_stripMap_core hD (pairPos_zero s)]
  have hinj : InjOn c (cyl (Icc (-δ) δ) (16 * s)) := hS.chart.injOn.mono hS.subset
  -- the centre lines of the turn-backs of the zone `A` are outside the tube of the zone `B`
  have hcap : x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
      TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) → x ∉ c '' tubeB s a := by
    rintro ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    have hpA : p ∈ tubeA s a := capA_subset_tubeA hw hws
      (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) hp)
    rw [hinj (hBc hp') (hAc hpA) hpp] at hp'
    exact Set.disjoint_left.1 hAB hpA hp'
  rw [hcB x, hcA x, hstat, image_union]
  constructor
  · rintro (⟨⟨hx, hxA⟩ | hx, hxB⟩ | hx)
    · exact Or.inl ⟨hx, fun h => h.elim hxA hxB⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · rintro (⟨hx, hxAB⟩ | hx | hx)
    · exact Or.inl ⟨Or.inl ⟨hx, fun h => hxAB (Or.inl h)⟩, fun h => hxAB (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr hx, hcap hx⟩
    · exact Or.inr hx

end IsTripleSetting

end Skein.TripleTwist
