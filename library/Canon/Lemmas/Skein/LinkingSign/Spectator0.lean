/-
Thin spectator bands beside a framed link.
-/
import Canon.Lemmas.Skein.CoreComplement.TwoCircles

/-!
# Thin spectator bands beside a framed link

In the construction of a sign of framed links from the self-linking of null-homologous links, a
framed link `L` of a given class modulo 2 is completed by a thin reference band of the same
class, a *spectator*.  This file holds the elementary moves of spectators.

## Main results

* `Skein.exists_pos_forall_disjoint_thinBand`: the thin bands about the cores of a band family
  miss a closed set which misses the cores.
* `Skein.IsBandFamily.comp_widthAffine`, `Skein.bandSet_comp_widthAffine_subset`: lengthwise
  sub-bands of a band family.
* `Skein.FramedLink.bandIsotopic_widthAffine_union`: moving a system of lengthwise sub-bands
  affinely inside its bands, beside a fixed family, is an isotopy.
* `Skein.FramedLink.isotopicB_union_thinBand`: thinning a family beside a fixed link is an
  isotopy.
* `Skein.FramedLink.isotopicB_subBand_union`: passing to lengthwise sub-bands beside a fixed
  family is an isotopy.
* `Skein.IsBandFamily.exists_isotopicB_compl_circles`: a band family is moved off two disjoint
  tubed circles, all its sub-families at once.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Thin bands miss a closed set off the cores.**  Let `c` be a band family and `K` a closed
set which does not meet the cores of `c`.  Then the bands of `c` made thinner by every
sufficiently small factor do not meet `K`. -/
theorem exists_pos_forall_disjoint_thinBand {m : ℕ} {c : Fin m → ℝ × ℝ → M}
    (hc : IsBandFamily I c) {K : Set M} (hK : IsClosed K) (hKc : ∀ i s, c i (s, 0) ∉ K) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∀ w : ℝ, 0 < w → w ≤ w₀ → Disjoint K (bandSet (thinBand w c)) := by
  obtain ⟨ε, hε, hεU⟩ := Skein.exists_pos_forall_mem_of_core_mem (F := fun _ => c) (U := Kᶜ)
    (fun i => (hc.1 i).continuous.comp continuous_snd) (fun u _ i s t => hc.2.1 i s t)
    hK.isOpen_compl (fun u _ i s => hKc i s)
  refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun w hw hw0 => ?_⟩
  rw [Set.disjoint_right]
  rintro x ⟨i, s, t, ht, rfl⟩ hxK
  rw [thinBand_apply] at hxK
  refine hεU 0 (left_mem_Icc.2 zero_le_one) i s (w * t) ?_ hxK
  have h1 : |w * t| ≤ w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  have h2 : w ≤ ε / 2 := hw0.trans (min_le_right _ _)
  linarith

/-- The bound on the width variable of a lengthwise sub-band: the affine map `t ↦ z + r * t`
with `|z| + |r| ≤ 1` keeps the interval `[-1, 1]` inside itself. -/
theorem abs_add_mul_le_one {z r t : ℝ} (hz : |z| + |r| ≤ 1) (ht : |t| ≤ 1) :
    |z + r * t| ≤ 1 := by
  have h1 : |r * t| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) ht
  exact (abs_add_le z (r * t)).trans (by linarith)

/-- **Lengthwise sub-bands.**  For a band family `b`, a centre `z` and a half-width `r > 0` with
`|z| + r ≤ 1`, the sub-bands `(s, t) ↦ b i (s, z + r * t)` form a band family. -/
theorem IsBandFamily.comp_widthAffine {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {z r : ℝ} (hr : 0 < r) (hz : |z| + r ≤ 1) :
    IsBandFamily I (fun i p => b i (widthAffine z r p)) :=
  bandConditions_comp_widthAffine (I := I) (W := {t : ℝ | |t| ≤ 1}) (W' := {t : ℝ | |t| ≤ 1})
    (b := b) hb id (fun _ => z) (fun _ => r) (fun _ => hr.ne')
    (fun _ t ht => abs_add_mul_le_one (by rwa [abs_of_pos hr]) ht) (fun _ _ h _ _ _ _ _ => h)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Lengthwise sub-bands lie in their bands. -/
theorem bandSet_comp_widthAffine_subset {n : ℕ} (b : Fin n → ℝ × ℝ → M) {z r : ℝ}
    (hz : |z| + |r| ≤ 1) : bandSet (fun i p => b i (widthAffine z r p)) ⊆ bandSet b := by
  rintro x ⟨i, s, t, ht, rfl⟩
  exact ⟨i, s, z + r * t, abs_add_mul_le_one hz ht, rfl⟩

/-- A band precomposed with an affine change of the width variable whose centre and slope depend
smoothly on a parameter is smooth in the parameter and the two variables of the band
together. -/
theorem contMDiff_comp_widthAffine_family {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {z r : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) (hr : ContDiff ℝ ∞ r) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun q : ℝ × ℝ × ℝ => f (widthAffine (z q.1) (r q.1) q.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, z q.1 + r q.1 * q.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((hz.comp contDiff_fst).add ((hr.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)))
  exact hf.comp h1.contMDiff

/-- **Sub-bands moving beside a fixed family.**  Let `b` and `c` be band families with disjoint
sets.  The system of lengthwise sub-bands of `b` with centre `z₀` and half-width `r₀`, together
with `c`, is joined by an isotopy of bands to the system with centre `z₁` and half-width `r₁`,
together with `c`: centre and half-width move linearly. -/
theorem FramedLink.bandIsotopic_widthAffine_union {n m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b) (hc : IsBandFamily I c)
    (hd : Disjoint (bandSet b) (bandSet c)) {z₀ r₀ z₁ r₁ : ℝ} (h0 : 0 < r₀)
    (h0' : |z₀| + r₀ ≤ 1) (h1 : 0 < r₁) (h1' : |z₁| + r₁ ≤ 1) {X Y : FramedLink I M}
    (hX : (X : Set M) = bandSet (fun i p => b i (widthAffine z₀ r₀ p)) ∪ bandSet c)
    (hY : (Y : Set M) = bandSet (fun i p => b i (widthAffine z₁ r₁ p)) ∪ bandSet c) :
    X.BandIsotopic Y := by
  refine ⟨n + m, fun u => Fin.append
    (fun i p => b i (widthAffine ((1 - u) * z₀ + u * z₁) ((1 - u) * r₀ + u * r₁) p)) c,
    fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact contMDiff_comp_widthAffine_family (hb.1 i) (z := fun u => (1 - u) * z₀ + u * z₁)
        (r := fun u => (1 - u) * r₀ + u * r₁) (by fun_prop) (by fun_prop)
    | right j =>
      simp only [Fin.append_right]
      exact (hc.1 j).comp contDiff_snd.contMDiff
  · have hr : 0 < (1 - u) * r₀ + u * r₁ := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]
        simpa using h0
      · have := mul_pos h h1
        have := mul_nonneg (sub_nonneg.2 hu.2) h0.le
        linarith
    have hz : |(1 - u) * z₀ + u * z₁| + ((1 - u) * r₀ + u * r₁) ≤ 1 := by
      have e1 : |(1 - u) * z₀| = (1 - u) * |z₀| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      have e2 : |u * z₁| = u * |z₁| := by rw [abs_mul, abs_of_nonneg hu.1]
      have h3 := abs_add_le ((1 - u) * z₀) (u * z₁)
      have h4 := mul_le_mul_of_nonneg_left h0' (sub_nonneg.2 hu.2)
      have h5 := mul_le_mul_of_nonneg_left h1' hu.1
      linarith
    refine (hb.comp_widthAffine hr hz).append hc ?_
    exact hd.mono_left (bandSet_comp_widthAffine_subset b (by rwa [abs_of_pos hr]))
  · rw [hX, bandSet_append]
    simp
  · rw [hY, bandSet_append]
    simp

variable [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] [IsManifold I ∞ M] in
/-- **Thinning a family beside a fixed link is an isotopy.**  Let `c` be a band family and `L` a
framed link which misses the bands of `c` of width `w'`.  For `0 < w ≤ w' ≤ 1` the union of `L`
with the bands of width `w` is isotopic to the union of `L` with the bands of width `w'`. -/
theorem FramedLink.isotopicB_union_thinBand {m : ℕ} {c : Fin m → ℝ × ℝ → M}
    (hc : IsBandFamily I c) {L : FramedLink I M} {w w' : ℝ} (hw : 0 < w) (hww' : w ≤ w')
    (hw' : w' ≤ 1) (hd : Disjoint (L : Set M) (bandSet (thinBand w' c))) {X Y : FramedLink I M}
    (hX : (X : Set M) = (L : Set M) ∪ bandSet (thinBand w c))
    (hY : (Y : Set M) = (L : Set M) ∪ bandSet (thinBand w' c)) : X.IsotopicB Y := by
  obtain ⟨n, bL, hbL, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet bL := hL
  have hw'0 : 0 < w' := hw.trans_le hww'
  have hq : 0 < w / w' := div_pos hw hw'0
  have hq1 : |(0 : ℝ)| + w / w' ≤ 1 := by
    rw [abs_zero, zero_add]
    exact (div_le_one hw'0).2 hww'
  have e0 : (fun i p => thinBand w' c i (widthAffine 0 (w / w') p)) = thinBand w c := by
    funext i p
    simp only [thinBand, widthAffine, zero_add]
    rw [← mul_assoc, mul_div_cancel₀ _ hw'0.ne']
  have e1 : (fun i p => thinBand w' c i (widthAffine 0 1 p)) = thinBand w' c := by
    funext i p
    simp [widthAffine]
  have h11 : |(0 : ℝ)| + 1 ≤ 1 := by simp
  refine (FramedLink.bandIsotopic_widthAffine_union (hc.thinBand hw'0 hw') hbL
    (by rw [← hL']; exact hd.symm) hq hq1 one_pos h11 ?_ ?_).isotopic
  · rw [hX, e0, hL', Set.union_comm]
  · rw [hY, e1, hL', Set.union_comm]

omit [T2Space M] [IsManifold I ∞ M] in
/-- **Passing to lengthwise sub-bands beside a fixed family is an isotopy.**  Let `b` and `c` be
band families with disjoint sets.  The union of the two is isotopic to the union of `c` with the
lengthwise sub-bands of `b` of centre `z` and half-width `r`, for `0 < r` and `|z| + r ≤ 1`. -/
theorem FramedLink.isotopicB_subBand_union {n m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b) (hc : IsBandFamily I c)
    (hd : Disjoint (bandSet b) (bandSet c)) {z r : ℝ} (hr : 0 < r) (hz : |z| + r ≤ 1)
    {X Y : FramedLink I M} (hX : (X : Set M) = bandSet b ∪ bandSet c)
    (hY : (Y : Set M) = bandSet (fun i p => b i (widthAffine z r p)) ∪ bandSet c) :
    X.IsotopicB Y := by
  have e1 : (fun i p => b i (widthAffine 0 1 p)) = b := by
    funext i p
    simp [widthAffine]
  have h11 : |(0 : ℝ)| + 1 ≤ 1 := by simp
  refine (FramedLink.bandIsotopic_widthAffine_union hb hc hd one_pos h11 hr hz ?_
    hY).isotopic
  rw [hX, e1]

/-- **A band family is moved off two circles, sub-family by sub-family.**  Let `c₁`, `c₂` be
disjoint tubed circles of a Hausdorff three-manifold and `b` a band family.  There is a band
family `b'` whose bands miss both circles such that, for every sub-family of `b` and the
corresponding sub-family of `b'`, the framed links swept out are isotopic.  So disjoint framed
links are moved off the circles together, each by an isotopy and the union by an isotopy. -/
theorem IsBandFamily.exists_isotopicB_compl_circles (hE : Module.finrank ℝ E = 3)
    {c₁ c₂ : Set M} (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ Disjoint (bandSet b') (c₁ ∪ c₂) ∧
      ∀ (k : ℕ) (ι : Fin k → Fin n), Injective ι → ∀ X Y : FramedLink I M,
        (X : Set M) = bandSet (fun j => b (ι j)) → (Y : Set M) = bandSet (fun j => b' (ι j)) →
        X.IsotopicB Y := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- push the cores off the two circles
  obtain ⟨Φ, hΦ, -, hoff⟩ := IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem_union hE
    h₁ h₂ hd isOpen_univ (subset_univ _) (γ := fun (i : Fin n) (s : ℝ) => b i (s, 0))
    (fun i => (hb.1 i).comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun s : ℝ => (s, (0 : ℝ))).contMDiff)
  -- the image family
  have hb₁ : IsBandFamily I (fun i p => Φ 1 (b i p)) :=
    hb.comp_of_injOn (hΦ.contMDiff_apply 1) (hΦ.injective 1 h11).injOn
      (fun x _ => hΦ.injective_mfderiv 1 h11 x) (by
        rintro x ⟨i, s, t, ht, rfl⟩
        exact (hΦ.isInteriorPoint_apply_iff h11).2 (hb.2.2.2.2 i s t ht))
  -- thin it off the two circles
  obtain ⟨w, hw, hw1, hwd⟩ := exists_pos_forall_disjoint_thinBand hb₁
    (h₁.isCompact.isClosed.union h₂.isCompact.isClosed) (fun i s => hoff i s)
  refine ⟨Skein.thinBand w (fun i p => Φ 1 (b i p)), hb₁.thinBand hw hw1,
    (hwd w hw le_rfl).symm, fun k ι hι X Y hX hY => ?_⟩
  obtain ⟨X', hX', hXX'⟩ := CoreComplement.exists_bandIsotopic_image hΦ X
  have hX'' : (X' : Set M) = bandSet (fun j p => Φ 1 (b (ι j) p)) := by
    rw [hX', hX, ← Skein.bandSet_comp]
  exact Relation.EqvGen.trans _ _ _ hXX'.isotopic
    (FramedLink.bandIsotopic_thinBand (hb₁.reindex hι) hw hw1 hX'' hY).isotopic

end Skein
