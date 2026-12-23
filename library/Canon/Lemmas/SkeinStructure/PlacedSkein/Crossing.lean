/-
The crossing relation for links in a placed manifold.
-/
import Canon.Lemmas.Homfly.FramedSkein.Smoothing
import Canon.Lemmas.SkeinStructure.PlacedSkein.Passages
import Canon.Lemmas.SkeinStructure.PlacedSkein.Pictures

/-!
# The crossing relation in a placed manifold

A framed link over a plane region with a crossing in a coordinate cube has bands with a standard
crossing.  These bands, the bands with the crossing changed and the bands of the oriented smoothing
are a skein triple, and they run along the links of the crossing relation of the region.

## Main results

* `SkeinStructure.PlacedSkein.exists_isCrossing`: bands with a standard crossing.
* `SkeinStructure.PlacedSkein.ofClass_linkClass_crossing`: the crossing relation.
-/

open Set Function Filter Homfly Homfly.Writhe Skein SkeinStructure.BandBridge
open Skein.KauffmanSphere (zeroArcs oppositeArcs)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3} {n m : ℕ}
  {R : Type*} [CommRing R]

/-- A closed curve in the arcs of the smoothing meets itself. -/
theorem exists_eq_of_mem_zeroArcs {q : ℝ → R3} (hq : Continuous q) (h1 : Periodic q 1)
    (h : ∀ t, q t ∈ zeroArcs) : ∃ t, q (t + 1 / 2) = q t := by
  have hk (k : Fin 3) : Continuous fun t => q t k := (PiLp.continuous_apply 2 _ k).comp hq
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t =>
      q (t + 1 / 2) 0 + q (t + 1 / 2) 1 - (q t 0 + q t 1) := by
    have hc : Continuous fun t : ℝ => q (t + 1 / 2) 0 + q (t + 1 / 2) 1 - (q t 0 + q t 1) := by
      have := hk 0
      have := hk 1
      fun_prop
    have e : q (1 / 2 + 1 / 2) = q 0 := by rw [add_halves, ← zero_add (1 : ℝ), h1]
    rcases le_total (q (0 + 1 / 2) 0 + q (0 + 1 / 2) 1 - (q 0 0 + q 0 1)) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h0⟩ ⟨1 / 2, by
        rw [e]; rw [zero_add] at h0; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨1 / 2, by
        rw [e]; rw [zero_add] at h0; linarith⟩ ⟨0, h0⟩
  have ht : q (t + 1 / 2) 0 + q (t + 1 / 2) 1 = q t 0 + q t 1 := sub_eq_zero.1 ht
  have hd : q (t + 1 / 2) 1 - q (t + 1 / 2) 0 = q t 1 - q t 0 := by
    have hne (t : ℝ) : q t 1 - q t 0 ≠ 0 := fun e => by
      have := (h t).2
      rw [e, abs_zero] at this
      linarith [smoothAbs_pos (q t 0 + q t 1)]
    have habs : |q (t + 1 / 2) 1 - q (t + 1 / 2) 0| = |q t 1 - q t 0| := by
      rw [(h _).2, (h _).2, ht]
    refine (abs_eq_abs.1 habs).resolve_right fun e => ?_
    obtain ⟨u, hu⟩ : (0 : ℝ) ∈ range fun t => q t 1 - q t 0 := by
      rcases le_total (q t 1 - q t 0) 0 with h0 | h0
      · exact mem_range_of_exists_le_of_exists_ge ((hk 1).sub (hk 0)) ⟨t, h0⟩ ⟨t + 1 / 2, by
          simp only [e]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge ((hk 1).sub (hk 0)) ⟨t + 1 / 2, by
          simp only [e]; linarith⟩ ⟨t, h0⟩
    exact hne u hu
  refine ⟨t, PiLp.ext fun k => ?_⟩
  fin_cases k
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith
  · exact (h _).1.trans (h _).1.symm

/-- **The bands of a link with a crossing** in a coordinate cube have a standard crossing in the
squeezed cube. -/
theorem exists_isCrossing [FiniteDimensional ℝ E] [I.Boundaryless] (hj : IsPlacement F o j)
    (hF : thickening F ⊆ range j) {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ)
    {T : ClosedLink F} (hT : ShowsPicture φ positiveCrossing T.1) :
    ∃ (s : ℝ → ℝ) (b : Fin T.1.2.1 → ℝ × ℝ → M) (ψ : R3 → M) (i₁ i₂ : Fin T.1.2.1)
      (t₁ c₁ t₂ c₂ : ℝ), StrictMono s ∧ (∀ t, |t| ≤ 2 → s t = t) ∧ (∀ t, |s t| ≤ 3) ∧
        IsBandFamily I b ∧ IsBandsOf j b T.1 ∧ (∀ i, ∃ t, j (b i (t, 0)) ∉ φ '' standardBall) ∧
        ContMDiff (𝓡 3) I ∞ ψ ∧ Injective ψ ∧ (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
        (∀ q, j (ψ q) = φ (coordMap s q)) ∧ 0 < c₁ ∧ 0 < c₂ ∧
        Homotopy.IsCrossing (fun i t => b i (t, 0)) ψ i₁ i₂ t₁ c₁ t₂ c₂ := by
  obtain ⟨s, g, hs, hg, hsd, hgd, hs2, hs3, hgs⟩ := exists_squeezeLine
  have hm : StrictMono s := strictMono_of_deriv_pos hsd
  have hs3' t : |s t| ≤ 3 := (hs3 t).le.trans (by norm_num)
  obtain ⟨c, f, hcf, hpts, hout, hcr⟩ := exists_standardCurves hφ hT hs hg hgd hs2 hs3 hgs
  obtain ⟨b, hb, hbc, hbT⟩ := exists_bands hj hF hcf
  obtain ⟨ψ, hψs, hψi, hψo, hψ⟩ := exists_placedChart hj hF hφ (contDiff_coordMap hs)
    (injective_coordMap hm.injective) (preserves_coordMap hs hsd) fun q k => hs3' (q k)
  obtain ⟨i₁, t₁, c₁, hc₁, h₁⟩ := hcr 0
  obtain ⟨i₂, t₂, c₂, hc₂, h₂⟩ := hcr 1
  refine ⟨s, b, ψ, i₁, i₂, t₁, c₁, t₂, c₂, hm, hs2, hs3', hb, hbT.trans hpts, fun i => ?_, hψs, hψi,
    hψo, hψ, hc₁, hc₂, hc₁.ne', hc₂.ne', fun x hx => hj.injective ?_, fun y hy => hj.injective ?_,
    fun i t q hq e => ?_⟩
  · obtain ⟨t, ht⟩ := hout i
    exact ⟨t, by rwa [hbc]⟩
  · rw [hbc, h₁ x (abs_le.2 hx), hψ, coordMap_vec, hs2 0 (by simp), hs2 _ (abs_hill_le x).1,
      ← hill_squeeze hm hs2 x]
    rfl
  · rw [hbc, h₂ y (abs_le.2 hy), hψ, coordMap_vec, hs2 0 (by simp), hs2 _ (abs_hill_le y).2,
      ← hill_squeeze hm hs2 y]
    rfl
  · have h1 : φ (coordMap s q) ∈ Prod.fst '' T.1.points ∩ φ '' standardBall :=
      ⟨(mem_fst_image_of_isBandsOf (hbT.trans hpts)).2 ⟨i, t, (congrArg j e).trans (hψ q)⟩,
        mem_image_of_mem φ fun k => hs3' (q k)⟩
    rw [fst_image_inter_of_showsPicture hT, fst_image_pictures.1] at h1
    obtain ⟨q', ⟨hq', hb'⟩, e'⟩ := h1
    exact (coordMap_mem_iff hm hs2 q).1.1 (hφ.1.2.2 hb' (fun k => hs3' (q k)) e' ▸ hq')

omit [IsManifold I ∞ M] in
/-- The centre lines of bands with the crossing changed. -/
theorem mem_core_of_changed {d : Fin n → ℝ → M} (hd : Fibred.IsCoreSystem I d) {ψ : R3 → M}
    (hψi : Injective ψ) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : Homotopy.IsCrossing d ψ i₁ i₂ t₁ c₁ t₂ c₂) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (h₁ : ∀ x ∈ Icc (-3 : ℝ) 3, b i₁ (t₁ + c₁ * x, 0) = ψ !₂[x, 0, -hill x])
    (h₂ : ∀ y ∈ Icc (-3 : ℝ) 3, b i₂ (t₂ + c₂ * y, 0) = ψ !₂[0, y, hill y])
    (hout : ∀ i t, d i t ∉ ψ '' standardBall → b i (t, 0) = d i t) (x : M) :
    (∃ i t, b i (t, 0) = x) ↔ ((∃ i t, d i t = x) ∧ x ∉ ψ '' standardBall) ∨
      x ∈ ψ '' (oppositeArcs ∩ standardBall) := by
  constructor
  · rintro ⟨i, t, rfl⟩
    by_cases h : d i t ∈ ψ '' standardBall
    · obtain ⟨q, hq, e⟩ := h
      refine Or.inr ?_
      rcases hst.mem_window_of_core hd.2.2.2.1 (fun k => (hq k).trans (by norm_num)) e.symm with
        ⟨rfl, x, hx, l, rfl⟩ | ⟨rfl, y, hy, l, rfl⟩
      · have eq : q = !₂[x, 0, hill x] := hψi (e.trans
          ((Fibred.apply_add_int_of_periodic_curve (hd.2.1 _) l _).trans
            (hst.strand_over x ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
        have hx3 : x ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by simpa [eq] using hq 0)
        rw [apply_add_int_of_periodic (hb.2.1 _), h₁ x hx3]
        exact ⟨_, ⟨Or.inl ⟨by simp, by simp⟩, Homotopy.abs_vec3_le (abs_le.2 hx3) (by simp)
          ((abs_hill_le x).2.trans (by norm_num))⟩, rfl⟩
      · have eq : q = !₂[0, y, -hill y] := hψi (e.trans
          ((Fibred.apply_add_int_of_periodic_curve (hd.2.1 _) l _).trans
            (hst.strand_under y ⟨by linarith [hy.1], by linarith [hy.2]⟩)))
        have hy3 : y ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by simpa [eq] using hq 1)
        rw [apply_add_int_of_periodic (hb.2.1 _), h₂ y hy3]
        exact ⟨_, ⟨Or.inr ⟨by simp, by simp⟩, Homotopy.abs_vec3_le (by simp) (abs_le.2 hy3)
          ((abs_hill_le y).1.trans (by norm_num))⟩, rfl⟩
    · exact Or.inl (by rw [hout i t h]; exact ⟨⟨i, t, rfl⟩, h⟩)
  · rintro (⟨⟨i, t, rfl⟩, h⟩ | ⟨q, ⟨hq | hq, hb⟩, rfl⟩)
    · exact ⟨i, t, hout i t h⟩
    · refine ⟨i₁, t₁ + c₁ * q 0, (h₁ _ (abs_le.1 (hb 0))).trans (congrArg ψ ?_)⟩
      ext k
      fin_cases k <;> simp [hq.1, hq.2]
    · refine ⟨i₂, t₂ + c₂ * q 1, (h₂ _ (abs_le.1 (hb 1))).trans (congrArg ψ ?_)⟩
      ext k
      fin_cases k <;> simp [hq.1, hq.2]

omit [TopologicalSpace M] in
/-- Bands changed in the squeezed cube, seen in space. -/
theorem exists_iff_of_changed (hj : Injective j) {φ S : R3 → R3} {ψ : R3 → M}
    (hψ : ∀ q, j (ψ q) = φ (S q)) {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M} {P : Set R3}
    (h : ∀ x, (∃ i t, b' i (t, 0) = x) ↔
      ((∃ i t, b i (t, 0) = x) ∧ x ∉ ψ '' standardBall) ∨ x ∈ ψ '' (P ∩ standardBall)) (x : R3) :
    (((∃ i t, j (b i (t, 0)) = x) ∧ ∀ q ∈ standardBall, φ (S q) ≠ x) ∨
      ∃ q ∈ P ∩ standardBall, φ (S q) = x) ↔ ∃ i t, j (b' i (t, 0)) = x := by
  constructor
  · rintro (⟨⟨i, t, rfl⟩, hn⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨i', t', e⟩ := (h (b i (t, 0))).2
        (Or.inl ⟨⟨i, t, rfl⟩, fun ⟨q, hq, e⟩ => hn q hq ((hψ q).symm.trans (congrArg j e))⟩)
      exact ⟨i', t', congrArg j e⟩
    · obtain ⟨i', t', e⟩ := (h (ψ q)).2 (Or.inr ⟨q, hq, rfl⟩)
      exact ⟨i', t', (congrArg j e).trans (hψ q)⟩
  · rintro ⟨i, t, rfl⟩
    rcases (h _).1 ⟨i, t, rfl⟩ with ⟨⟨i', t', e⟩, hn⟩ | ⟨q, hq, e⟩
    · exact Or.inl ⟨⟨i', t', congrArg j e⟩, fun q hq e' => hn ⟨q, hq, hj ((hψ q).trans e')⟩⟩
    · exact Or.inr ⟨q, hq, (hψ q).symm.trans (congrArg j e)⟩

/-- Directions of a curve of one link are directions of another link where the links agree. -/
theorem mem_corePoints_of_agreeOff {φ : R3 → R3} {T T' : ClosedLink F} (h : AgreeOff φ T.1 T'.1)
    {γ γ' : ℝ → R3} {a w t : ℝ} (hw : 0 < w) (hγ : γ' =ᶠ[𝓝 t] fun u => γ (a + w * u))
    (hq : (γ (a + w * t), deriv γ (a + w * t)) ∈ corePoints T.1) (hn : γ' t ∉ φ '' standardBall) :
    (γ' t, deriv γ' t) ∈ corePoints T'.1 := by
  have hd : deriv γ' t = w • deriv γ (a + w * t) := by
    rw [hγ.deriv_eq, deriv_comp_mul_left w (fun y => γ (a + y)) t, deriv_comp_const_add]
  obtain ⟨k, s, e, p, hp, e'⟩ := (mem_corePoints T).1 hq
  have h1 : (γ' t, deriv γ' t) ∈ corePoints T.1 := (mem_corePoints T).2
    ⟨k, s, e.trans hγ.eq_of_nhds.symm, w * p, mul_pos hw hp, by
      rw [hd, mul_smul]; exact congrArg (w • ·) e'⟩
  obtain ⟨q, hq, eq⟩ := h1
  exact ⟨q, (h.le ⟨hq, by rwa [mem_preimage, show q.1 = γ' t from congrArg Prod.fst eq]⟩).1, eq⟩

/-- A band of an oriented smoothing leaves the cube. -/
theorem exists_notMem_of_smoothing {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) (hj : IsPlacement F o j)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {T : ClosedLink F}
    (hT : ShowsPicture φ orientedSmoothing T.1)
    (h : ∀ i t, j (b i (t, 0)) ∈ Prod.fst '' T.1.points) (i : Fin n) :
    ∃ t, j (b i (t, 0)) ∉ φ '' standardBall := by
  by_contra! hn
  obtain ⟨J, hJ, hJe, -⟩ := exists_slide_chart hφ
  have key t : J (j (b i (t, 0))) ∈ zeroArcs ∧ φ (J (j (b i (t, 0)))) = j (b i (t, 0)) := by
    have h1 : j (b i (t, 0)) ∈ Prod.fst '' T.1.points ∩ φ '' standardBall := ⟨h i t, hn t⟩
    rw [fst_image_inter_of_showsPicture hT, fst_image_pictures.2.2] at h1
    obtain ⟨q, hq, e⟩ := h1
    rw [← e, hJe q hq.2]
    exact ⟨hq.1, rfl⟩
  obtain ⟨t, ht⟩ := exists_eq_of_mem_zeroArcs (q := fun t => J (j (b i (t, 0))))
    (hJ.1.continuous.comp (hj.smooth.continuous.comp
      ((hb.1 i).continuous.comp (by fun_prop))))
    (fun t => by simp only [hb.2.1]) fun t => (key t).1
  have e : j (b i (t + 1 / 2, 0)) = j (b i (t, 0)) := by
    rw [← (key _).2, ← (key t).2]
    exact congrArg φ ht
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ abs_zero_le_one abs_zero_le_one (hj.injective e)
  have h2 : (2 : ℝ) * k = 1 ∨ (2 : ℝ) * k = -1 := by
    rcases eq_or_ne (2 * (k : ℝ)) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  norm_cast at h2
  omega

/-- **The crossing relation** for links in a placed manifold. -/
theorem ofClass_linkClass_crossing [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) (z δ : R) {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ) {Tp Tm Tz : ClosedLink F}
    (hp : ShowsPicture φ positiveCrossing Tp.1) (hm : ShowsPicture φ negativeCrossing Tm.1)
    (hz : ShowsPicture φ orientedSmoothing Tz.1) (ham : AgreeOff φ Tp.1 Tm.1)
    (haz : AgreeOff φ Tp.1 Tz.1) :
    FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ Tp)) -
        FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ Tm)) =
      z • FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ Tz)) := by
  obtain ⟨s, b, ψ, i₁, i₂, t₁, c₁, t₂, c₂, hsm, hs2, hs3, hb, hbT, hout, hψs, hψi, hψo, hψ, hc₁,
    hc₂, hst⟩ := exists_isCrossing hj hF hφ hp
  have hd := Fibred.isCoreSystem_of_isBandFamily hb
  obtain ⟨bp, bm, hbp, hbm, hpc, h₁, h₂, hinter, hoff⟩ :=
    hst.exists_crossingBands hE hd hψs hψi hψo hc₁ hc₂
  have hball : IsOrientedBall o ψ := ⟨hψs, hψo, hψi.injOn⟩
  obtain ⟨m, bz, hbz, hset, hcz, hr1, hr2, hstrip⟩ := exists_bands_of_oriented_smoothing_strips hbp
    hball hc₁ hc₂ (fun x hx s hs => (h₁ x hx s hs).1) (fun y hy s hs => (h₂ y hy s hs).1) hinter
  have htriple : IsFramedSkeinTriple o bp bm bz := by
    refine ⟨ψ, hball, hbp, hbm, hbz, ⟨i₁, t₁, c₁, 1, hc₁, abs_one, h₁⟩,
      ⟨i₂, t₂, c₂, -1, hc₂, by simp, h₂⟩, hinter, hoff, ?_, ?_, hr1, hr2⟩
    · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_left.2 (image_mono inter_subset_right)
    · rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  simp only [hpc] at hcz
  have hψφ i t (h : j (b i (t, 0)) ∉ φ '' standardBall) : bp i (t, 0) ∉ ψ '' standardBall :=
    fun ⟨q, hq, e⟩ => h ⟨coordMap s q, fun k => hs3 _,
      (hψ q).symm.trans (congrArg j (e.trans (hpc i t)))⟩
  have hcm := mem_core_of_changed hd hψi hst hbm
    (fun x hx => by simpa [oppositeUnderStrip] using (h₁ x hx 0 (by simp)).2)
    (fun y hy => by simpa [oppositeOverStrip] using (h₂ y hy 0 (by simp)).2)
    fun i t h => (hoff i t 0 (by simp) (by rw [hpc]; exact h)).trans (hpc i t)
  have hm' (x : R3) : x ∈ Prod.fst '' Tm.1.points ↔ ∃ i t, j (bm i (t, 0)) = x :=
    (mem_changed_iff hsm hs2 hs3 hφ.1.2.2 hp hm ham (Or.inl rfl) x).trans (by
    rw [mem_fst_image_of_isBandsOf hbT, fst_image_pictures.2.1]
    exact exists_iff_of_changed hj.injective hψ hcm x)
  have hz' (x : R3) : x ∈ Prod.fst '' Tz.1.points ↔ ∃ i t, j (bz i (t, 0)) = x :=
    (mem_changed_iff hsm hs2 hs3 hφ.1.2.2 hp hz haz (Or.inr rfl) x).trans (by
    rw [mem_fst_image_of_isBandsOf hbT, fst_image_pictures.2.2]
    exact exists_iff_of_changed hj.injective hψ hcz x)
  have ep := ofClass_linkClass_eq hj hF hE v z δ hbp (T := Tp)
    (by simp only [hpc]; exact fun x => mem_fst_image_of_isBandsOf hbT)
    (by simp only [hpc]; exact fun i => ⟨0, mem_corePoints_of_isBandsOf hbT i 0⟩)
  have hcl : IsClosed (φ '' standardBall) :=
    (isCompact_standardBall.image hφ.1.1.continuous).isClosed
  have hcont {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n) :
      Continuous fun t => j (b i (t, 0)) :=
    hj.smooth.continuous.comp ((hb.1 i).continuous.comp (by fun_prop))
  have em := ofClass_linkClass_eq hj hF hE v z δ hbm (T := Tm) hm' fun i => by
    obtain ⟨t, ht⟩ := hout i
    have hev : (fun t => j (bm i (t, 0))) =ᶠ[𝓝 t] fun u => j (b i (0 + 1 * u, 0)) := by
      filter_upwards [(hcont hb i).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ht)]
        with u hu
      rw [zero_add, one_mul, hoff i u 0 (by simp) (hψφ i u hu), hpc]
    refine ⟨t, mem_corePoints_of_agreeOff (γ := fun t => j (b i (t, 0)))
      (γ' := fun t => j (bm i (t, 0))) ham one_pos hev (mem_corePoints_of_isBandsOf hbT i _) ?_⟩
    rw [hev.eq_of_nhds, zero_add, one_mul]
    exact ht
  have ez := ofClass_linkClass_eq hj hF hE v z δ hbz (T := Tz) hz' fun i => by
    obtain ⟨t, ht⟩ := exists_notMem_of_smoothing hφ.1 hj hbz hz (fun i t => (hz' _).2 ⟨i, t, rfl⟩) i
    refine ⟨t, ?_⟩
    rcases hstrip i t with ⟨k, a, w, e, hw, he, hev⟩ | ⟨⟨q, hq, e⟩, -⟩
    · have hev : (fun t => j (bz i (t, 0))) =ᶠ[𝓝 t] fun u => j (b k (a + w * u, 0)) := by
        have hc : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
          (by fun_prop : Continuous fun u : ℝ => (u, (0 : ℝ))).tendsto t
        filter_upwards [hc.eventually hev] with u hu
        rw [hu, mul_zero, hpc]
      exact mem_corePoints_of_agreeOff (γ := fun t => j (b k (t, 0)))
        (γ' := fun t => j (bz i (t, 0))) haz hw hev (mem_corePoints_of_isBandsOf hbT k _) ht
    · exact (ht ⟨coordMap s q, fun k => hs3 _, (hψ q).symm.trans (congrArg j e)⟩).elim
  have hw := placedWrithe_triple hj hbp hbm hbz htriple
  have hwp := writhe_sub_of_positiveCrossing hφ.1 Tp.2 Tz.2 hp hz haz
  have hwm := writhe_sub_of_negativeCrossing hφ.1 Tm.2 Tz.2 hm hz (ham.symm.trans haz)
  rw [ep, em, ez, show Tp.1.writhe - placedWrithe j bp = Tz.1.writhe - placedWrithe j bz by omega,
    show Tm.1.writhe - placedWrithe j bm = Tz.1.writhe - placedWrithe j bz by omega, ← smul_sub,
    FramedSkein.mk_triple hbp hbm hbz htriple, smul_comm]

end SkeinStructure.PlacedSkein
