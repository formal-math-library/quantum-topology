/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.TrivialUnionLinking
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Surface.PlaneIsotopy
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsAddLoop
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A trivial component of a framed link of `ℝ³` is a far round circle

A trivial framed knot is the image of the standard flat annulus under an oriented coordinate
ball.  If the ball misses a framed link `L` of Euclidean 3-space, the cores of the bands of `L`
together with the core of the trivial knot form a link, and this link is isotopic, by an isotopy
which moves the last component only, to the cores of `L` together with a small round horizontal
circle far away from them.  So a code of `L` with one more loop is a code of the union, since it
is a code of such a far circle (`Skein.KauffmanSphere.isDiagramOf_addLoop`).

The isotopy has four stages, each a family of closed curves which miss the cores of `L`: the
circle is shrunk inside the ball; the small curve is blown up to its linear part, an ellipse, by
the radial family of Hadamard's lemma; the ellipse is made round along a path of linear maps of
positive determinant; the round circle is carried away along a segment which misses the cores.
Such a segment exists since the lines through a point and the points of the cores sweep out a set
of Hausdorff dimension at most two.

## Main results

* `Skein.KauffmanSphere.exists_isotopic_of_lastFamily`: moving the last component of a link
  through closed curves which miss the other components is an isotopy.
* `Skein.KauffmanSphere.exists_generic_point`: a point on no line through a given point and a
  point of a link.
* `Skein.KauffmanSphere.exists_isotopic_farCircle`: the isotopy to a far round circle.
* `Skein.KauffmanSphere.isBandFamily_append_annulusBand`: the bands of the union.
* `Skein.KauffmanSphere.IsTrivialUnion.isCode_addLoop`: a trivial component adds a loop to the
  code.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The band of the image of the standard flat annulus under a map `φ`. -/
def annulusBand (φ : E3 → E3) : Fin 1 → ℝ × ℝ → E3 := fun _ p => φ (tiltedBand 0 p)

/-- The bands of a family together with the image of the standard flat annulus under an oriented
coordinate ball which misses them form a family of bands. -/
theorem isBandFamily_append_annulusBand {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {φ : E3 → E3}
    {o : Manifold.Orientation 𝓘(ℝ, E3) E3} (hφ : IsOrientedBall o φ)
    (hdisj : Disjoint (φ '' standardBall) (bandSet b)) :
    IsBandFamily 𝓘(ℝ, E3) (Fin.append b (annulusBand φ)) ∧
      bandSet (Fin.append b (annulusBand φ)) = bandSet b ∪ φ '' standardAnnulus := by
  have hsub : bandSet (fun _ : Fin 1 => tiltedBand 0) ⊆ standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hasub : bandSet (annulusBand φ) = φ '' standardAnnulus := by
    show bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = _
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hab : IsBandFamily 𝓘(ℝ, E3) (annulusBand φ) :=
    (isBandFamily_tiltedBand 0).comp_of_injOn hφ.contDiff.contMDiff (hφ.2.2.mono hsub)
      (fun x _ => by rw [mfderiv_eq_fderiv]; exact hφ.injective_fderiv x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hann : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    exact hsub
  refine ⟨hb.append hab ?_, ?_⟩
  · rw [hasub]
    exact (hdisj.mono_left (image_mono hann)).symm
  · rw [bandSet_append, hasub]

/-- Moving the last component of a link through closed curves which miss the other components
is an isotopy. -/
theorem exists_isotopic_of_lastFamily {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 (n + 1))
    (γ : ℝ → ℝ → E3) (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (γ u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (γ u) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, γ u s = γ u t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s t : ℝ), L i.castSucc s ≠ γ u t)
    (h0 : ∀ t, L (Fin.last n) t = γ 0 t) :
    ∃ L' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), L.IsotopicB L' ∧
      (∀ (i : Fin n) (t : ℝ), L' i.castSucc t = L i.castSucc t) ∧
      ∀ t, L' (Fin.last n) t = γ 1 t := by
  set Γ : ℝ → Fin (n + 1) → ℝ → E3 := fun u => Fin.lastCases (γ u) fun i => L i.castSucc with hΓ
  have hΓl : ∀ u, Γ u (Fin.last n) = γ u := fun u => by simp [hΓ]
  have hΓc : ∀ u (i : Fin n), Γ u i.castSucc = L i.castSucc := fun u i => by simp [hΓ]
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [hΓl] using hγ
    | cast i =>
      simp only [hΓc]
      exact (L.contDiff i.castSucc).comp contDiff_snd
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u hu i
    induction i using Fin.lastCases with
    | last => simpa only [hΓl] using hper u hu
    | cast i => simpa only [hΓc] using L.periodic i.castSucc
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i
    induction i using Fin.lastCases with
    | last => simpa only [hΓl] using hderiv u hu
    | cast i => simpa only [hΓc] using L.deriv_ne_zero i.castSucc
  have hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [hΓl] at h
        exact ⟨rfl, hinj u hu s t h⟩
      | cast j =>
        rw [hΓl, hΓc] at h
        exact absurd h.symm (hdisj u hu j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hΓl, hΓc] at h
        exact absurd h (hdisj u hu i s t)
      | cast j =>
        rw [hΓc, hΓc] at h
        exact L.injective h
  have hcurve : ∀ i, ContDiff ℝ ∞ (Γ 1 i) := fun i =>
    (hsm i).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨Knot.Link.ofContDiff (Γ 1) hcurve (hp 1 (by simp)) (hd 1 (by simp)) (hi 1 (by simp)),
    ?_, fun i t => ?_, fun t => ?_⟩
  · refine Knot.Link.isotopic_of_curveFamily _ _ Γ hsm hp hd hi (fun i t => ?_) fun i t => rfl
    induction i using Fin.lastCases with
    | last => rw [hΓl, h0]
    | cast i => rw [hΓc]
  · rw [Knot.Link.ofContDiff_apply, hΓc]
  · rw [Knot.Link.ofContDiff_apply, hΓl]

/-- The plane circle has norm `1`. -/
theorem norm_unknotCurve (θ : ℝ) : ‖Knot.unknotCurve θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_three, Knot.unknotCurve]

/-- The curve `θ ↦ a + c • ψ (d • (cos θ, sin θ, 0))`, for an immersion `ψ` which is injective on
the circle of radius `d`, is a closed curve with nowhere vanishing velocity which is injective
modulo its period. -/
theorem unknotCurve_comp_props {ψ : E3 → E3} (hψ : Differentiable ℝ ψ)
    (hψd : ∀ x, Function.Injective (fderiv ℝ ψ x)) (a : E3) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hinj : ∀ s t, ψ (d • Knot.unknotCurve s) = ψ (d • Knot.unknotCurve t) →
      Knot.unknotCurve s = Knot.unknotCurve t) :
    Function.Periodic (fun θ => a + c • ψ (d • Knot.unknotCurve θ)) (2 * Real.pi) ∧
    (∀ t, deriv (fun θ => a + c • ψ (d • Knot.unknotCurve θ)) t ≠ 0) ∧
    ∀ s t, a + c • ψ (d • Knot.unknotCurve s) = a + c • ψ (d • Knot.unknotCurve t) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine ⟨fun θ => ?_, fun t => ?_, fun s t h => ?_⟩
  · simp only [Knot.periodic_unknotCurve θ]
  · have h1 : HasDerivAt (fun θ => d • Knot.unknotCurve θ) (d • deriv Knot.unknotCurve t) t :=
      ((Knot.contDiff_unknotCurve.differentiable (by simp)) t).hasDerivAt.const_smul d
    have h2 : HasDerivAt (fun θ => a + c • ψ (d • Knot.unknotCurve θ))
        (c • fderiv ℝ ψ (d • Knot.unknotCurve t) (d • deriv Knot.unknotCurve t)) t :=
      (((hψ _).hasFDerivAt.comp_hasDerivAt t h1).const_smul c).const_add a
    rw [h2.deriv]
    intro h0
    have h3 := (smul_eq_zero.1 h0).resolve_left hc
    have h4 : d • deriv Knot.unknotCurve t = 0 := hψd _ (by rw [h3, map_zero])
    exact Knot.deriv_unknotCurve_ne_zero t ((smul_eq_zero.1 h4).resolve_left hd)
  · have h1 := smul_right_injective E3 hc (add_left_cancel h)
    exact Knot.unknotCurve_injective (hinj s t h1)

/-- A point of `ℝ³` whose first coordinate differs from that of `q` and which lies on no line
through `q` and a point of the link `K`. -/
theorem exists_generic_point {n : ℕ} (K : Knot.Link 𝓘(ℝ, E3) E3 n) (q : E3) :
    ∃ m : E3, m 0 ≠ q 0 ∧ ∀ (i : Fin n) (t s : ℝ), q + s • (K i t - q) ≠ m := by
  set g : Fin n → ℝ × ℝ → E3 := fun i p => q + p.2 • (K i p.1 - q) with hg
  set pl : ℝ × ℝ → E3 := fun p => !₂[q 0, p.1, p.2] with hpl
  have hg1 : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    contDiff_const.add (contDiff_snd.smul
      ((((K.contDiff i).of_le (by simp)).comp contDiff_fst).sub contDiff_const))
  have hpl1 : ContDiff ℝ 1 pl := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hbad : dimH ((⋃ i, range (g i)) ∪ range pl) < Module.finrank ℝ E3 := by
    rw [dimH_union, dimH_iUnion, finrank_euclideanSpace_fin]
    refine lt_of_le_of_lt (max_le (iSup_le fun i => ?_) ?_)
      (by norm_num : ((2 : ℕ) : ENNReal) < (3 : ℕ))
    · exact hfin ▸ (hg1 i).dimH_range_le
    · exact hfin ▸ hpl1.dimH_range_le
  obtain ⟨m, hm⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
  refine ⟨m, fun h0 => hm (Or.inr ⟨(m 1, m 2), ?_⟩), fun i t s h => hm (Or.inl ?_)⟩
  · ext k
    fin_cases k
    · simp [hpl, h0]
    · simp [hpl]
    · simp [hpl]
  · exact mem_iUnion.2 ⟨i, (t, s), h⟩

/-- A point of `ℝ³` of norm at most `3` lies in the standard ball. -/
theorem mem_standardBall_of_norm_le {x : E3} (h : ‖x‖ ≤ 3) : x ∈ standardBall := fun k =>
  (Real.norm_eq_abs (x k) ▸ PiLp.norm_apply_le x k).trans h

/-- The core of the standard flat annulus is the circle of radius `3/2` of the plane `z = 0`. -/
theorem tiltedBand_zero_core (θ : ℝ) :
    tiltedBand 0 (θ / (2 * Real.pi), 0) = (3 / 2 : ℝ) • Knot.unknotCurve θ := by
  have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  ext k
  fin_cases k <;> simp [tiltedBand, Knot.unknotCurve, e]

/-- **A trivial component is isotopic to a far round circle.**  Let the last component of a link
of `ℝ³` be the image of the circle of radius `3/2` of the plane `z = 0` under an oriented
coordinate ball whose standard ball misses the other components.  Then the link is isotopic, by
an isotopy fixing the other components, to a link whose last component is a round circle of the
horizontal plane the vertical column over whose disc misses the other components. -/
theorem exists_isotopic_farCircle {n : ℕ} (K : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)) {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hK : ∀ (i : Fin n) (t : ℝ), K i.castSucc t ∉ φ '' standardBall)
    (hlast : ∀ t, K (Fin.last n) t = φ ((3 / 2 : ℝ) • Knot.unknotCurve t)) :
    ∃ (K' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)) (q' : E3) (r : ℝ), 0 < r ∧ K.IsotopicB K' ∧
      (∀ (i : Fin n) (t : ℝ), K' i.castSucc t = K i.castSucc t) ∧
      (∀ t, K' (Fin.last n) t = q' + r • Knot.unknotCurve t) ∧
      ∀ (i : Fin n) (t : ℝ),
        r ^ 2 < (K i.castSucc t 0 - q' 0) ^ 2 + (K i.castSucc t 1 - q' 1) ^ 2 := by
  have hφc : ContDiff ℝ ∞ φ := hφ.contDiff
  have hφd : Differentiable ℝ φ := hφc.differentiable (by simp)
  have hφi : ∀ x, Function.Injective (fderiv ℝ φ x) := hφ.injective_fderiv
  set q : E3 := φ 0 with hq
  set K₀ : Knot.Link 𝓘(ℝ, E3) E3 n := K.sublink Fin.castSuccEmb with hK₀
  have hK₀a : ∀ i t, K₀ i t = K i.castSucc t := fun i t => rfl
  have h0ball : (0 : E3) ∈ standardBall := mem_standardBall_of_norm_le (by simp)
  have hqK : ∀ i t, K₀ i t ≠ q := fun i t h => hK i t ⟨0, h0ball, h.symm⟩
  -- the compact set of the other components
  set T : Set E3 := ⋃ i, range (K₀ i) with hT
  have hTc : IsCompact T := isCompact_iUnion fun i => K₀.isCompact_range_component i
  have hTmem : ∀ i t, K₀ i t ∈ T := fun i t => mem_iUnion.2 ⟨i, mem_range_self t⟩
  -- a bound for the other components
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i t, ‖K₀ i t - q‖ ≤ B := by
    obtain ⟨R, hR⟩ := hTc.isBounded.subset_closedBall q
    refine ⟨max R 0, le_max_right _ _, fun i t => ?_⟩
    have := hR (hTmem i t)
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this.trans (le_max_left _ _)
  -- a generic direction
  obtain ⟨m, hm0, hm⟩ := exists_generic_point K₀ q
  have hm0' : 0 < |m 0 - q 0| := abs_pos.2 (sub_ne_zero.2 hm0)
  set S : ℝ := (B + 2) / |m 0 - q 0| with hS
  have hSpos : 0 < S := div_pos (by linarith) hm0'
  set v : E3 := S • (m - q) with hv
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, q + u • v ≠ K₀ i t := by
    intro u hu i t h
    by_cases hu0 : u * S = 0
    · have : q = K₀ i t := by
        rw [← h, hv, smul_smul, hu0, zero_smul, add_zero]
      exact hqK i t this.symm
    · refine hm i t (u * S)⁻¹ ?_
      have e : K₀ i t - q = (u * S) • (m - q) := by
        rw [← h, hv, smul_smul, add_sub_cancel_left]
      rw [e, smul_smul, inv_mul_cancel₀ hu0, one_smul, add_sub_cancel]
  -- the distance from the segment to the other components
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      δ ≤ dist (q + u • v) (K₀ i t) := by
    have hsegc : IsCompact ((fun u : ℝ => q + u • v) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (by fun_prop)
    have hdisj : Disjoint ((fun u : ℝ => q + u • v) '' Icc (0 : ℝ) 1) T := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
      exact hseg u hu i t ht.symm
    obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings hsegc hTc.isClosed
    refine ⟨δ, hδ, fun u hu i t => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    refine Set.disjoint_left.1 hd (Metric.mem_thickening_iff.2
      ⟨q + u • v, mem_image_of_mem _ hu, ?_⟩) (Metric.self_subset_thickening hδ T (hTmem i t))
    rwa [dist_comm]
  -- the radial family and the linear family
  set f : E3 → E3 := fun x => φ x - q with hf
  have hfc : ContDiff ℝ ∞ f := hφc.sub contDiff_const
  have hf0 : f 0 = 0 := sub_self _
  have hfd0 : fderiv ℝ f 0 = fderiv ℝ φ 0 := fderiv_sub_const q
  have hdet : 0 < LinearMap.det (fderiv ℝ f 0 : E3 →ₗ[ℝ] E3) := by
    rw [hfd0]
    rcases hφ.det_fderiv_cases 0 with h | h
    · exact h.1
    · exact absurd h.2 (Module.Ray.ne_neg_self _)
  obtain ⟨A, hAdet, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family (fderiv ℝ f 0) hdet
  have hAinj : ∀ u, Function.Injective (A u) := fun u =>
    (LinearMap.equivOfDetNeZero _ (hAdet u).ne').injective
  -- bounds for the two families
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w ∈ Icc (0 : ℝ) 1, ∀ y : E3, ‖y‖ ≤ 3 / 2 →
      ‖Hadamard.meanFDeriv f (w • y) y‖ ≤ C ∧ ‖A w y‖ ≤ C := by
    have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E3) (3 / 2)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hcont : Continuous fun p : ℝ × E3 =>
        (Hadamard.meanFDeriv f (p.1 • p.2) p.2, A p.1 p.2) :=
      (Hadamard.contDiff_meanFDeriv_smul_apply hfc).continuous.prodMk hAs.continuous
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨C, fun w hw y hy => ?_⟩
    have h1 := hC (w, y) ⟨hw, by simpa using hy⟩
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
  set C₁ : ℝ := max C 2 with hC₁
  have hC₁2 : (2 : ℝ) ≤ C₁ := le_max_right _ _
  have hC₁C : C ≤ C₁ := le_max_left _ _
  set ρ₀ : ℝ := min 1 (δ / (2 * C₁)) with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min one_pos (div_pos hδ (by linarith))
  have hρ₀le : ρ₀ ≤ 1 := min_le_left _ _
  have hρ₀C : ρ₀ * C₁ < δ := by
    have h1 : ρ₀ ≤ δ / (2 * C₁) := min_le_right _ _
    have h2 : ρ₀ * C₁ ≤ δ / (2 * C₁) * C₁ := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : δ / (2 * C₁) * C₁ = δ / 2 := by
      field_simp
    linarith
  have hUn : ∀ θ, ‖(3 / 2 : ℝ) • Knot.unknotCurve θ‖ = 3 / 2 := fun θ => by
    rw [norm_smul, norm_unknotCurve]
    norm_num
  have hUinj : ∀ {d : ℝ}, d ≠ 0 → ∀ s t, d • Knot.unknotCurve s = d • Knot.unknotCurve t →
      Knot.unknotCurve s = Knot.unknotCurve t := fun hd s t h => smul_right_injective E3 hd h
  have hφinj : ∀ {d : ℝ}, d ≠ 0 → |d| ≤ 3 → ∀ s t,
      φ (d • Knot.unknotCurve s) = φ (d • Knot.unknotCurve t) →
      Knot.unknotCurve s = Knot.unknotCurve t := by
    intro d hd hd3 s t h
    have hmem : ∀ θ, d • Knot.unknotCurve θ ∈ standardBall := fun θ =>
      mem_standardBall_of_norm_le (by rw [norm_smul, norm_unknotCurve, mul_one]; exact hd3)
    exact hUinj hd s t (hφ.2.2 (hmem s) (hmem t) h)
  have hnear : ∀ (x : E3) (i : Fin n) (s : ℝ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      dist x (q + u • v) ≤ ρ₀ * C₁ → K i.castSucc s ≠ x := by
    intro x i s u hu hx h
    have h1 := hδd u hu i s
    rw [hK₀a, h, dist_comm] at h1
    linarith
  -- Stage A: shrink the circle inside the ball
  obtain ⟨K₁, hi₁, hc₁, hl₁⟩ : ∃ K₁ : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), K.IsotopicB K₁ ∧
      (∀ (i : Fin n) (t : ℝ), K₁ i.castSucc t = K i.castSucc t) ∧
      ∀ t, K₁ (Fin.last n) t = φ ((ρ₀ * (3 / 2)) • Knot.unknotCurve t) := by
    have hd : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - (1 - ρ₀) * u) * (3 / 2) ∧
        (1 - (1 - ρ₀) * u) * (3 / 2) ≤ 3 / 2 := by
      intro u hu
      have h1 : 0 ≤ (1 - ρ₀) * u := mul_nonneg (by linarith) hu.1
      have h2 : (1 - ρ₀) * u ≤ 1 - ρ₀ := by nlinarith [hu.1, hu.2]
      constructor <;> nlinarith
    have props : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u hu =>
      unknotCurve_comp_props hφd hφi 0 one_ne_zero (hd u hu).1.ne'
        (hφinj (hd u hu).1.ne' (by rw [abs_of_pos (hd u hu).1]; linarith [(hd u hu).2]))
    simp only [zero_add, one_smul] at props
    obtain ⟨K₁, h1, h2, h3⟩ := exists_isotopic_of_lastFamily K
      (fun u θ => φ (((1 - (1 - ρ₀) * u) * (3 / 2)) • Knot.unknotCurve θ))
      (hφc.comp (((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul contDiff_const).smul
        (Knot.contDiff_unknotCurve.comp contDiff_snd)))
      (fun u hu => (props u hu).1) (fun u hu => (props u hu).2.1) (fun u hu => (props u hu).2.2)
      (fun u hu i s t h => hK i s ⟨_, mem_standardBall_of_norm_le (by
        rw [norm_smul, norm_unknotCurve, mul_one, Real.norm_eq_abs, abs_of_pos (hd u hu).1]
        linarith [(hd u hu).2]), h.symm⟩)
      (fun t => by rw [hlast]; simp)
    refine ⟨K₁, h1, h2, fun t => ?_⟩
    rw [h3]
    congr 2
    ring
  -- Stage B: blow the small curve up to its linear part
  obtain ⟨K₂, hi₂, hc₂, hl₂⟩ : ∃ K₂ : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), K₁.IsotopicB K₂ ∧
      (∀ (i : Fin n) (t : ℝ), K₂ i.castSucc t = K i.castSucc t) ∧
      ∀ t, K₂ (Fin.last n) t =
        q + ρ₀ • fderiv ℝ f 0 ((3 / 2 : ℝ) • Knot.unknotCurve t) := by
    set γ : ℝ → ℝ → E3 := fun u θ => q + ρ₀ • Hadamard.meanFDeriv f
      (((1 - u) * ρ₀) • ((3 / 2 : ℝ) • Knot.unknotCurve θ)) ((3 / 2 : ℝ) • Knot.unknotCurve θ)
      with hγ
    have props : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (γ u) (2 * Real.pi) ∧
        (∀ t, deriv (γ u) t ≠ 0) ∧
        ∀ s t, γ u s = γ u t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
      intro u hu
      by_cases hu1 : u = 1
      · have e : γ u = fun θ => q + ρ₀ • (fderiv ℝ f 0) ((3 / 2 : ℝ) • Knot.unknotCurve θ) := by
          funext θ
          simp only [hγ, hu1, sub_self, zero_mul, zero_smul, Hadamard.meanFDeriv_zero]
        rw [e]
        refine unknotCurve_comp_props (ψ := fderiv ℝ f 0) (fderiv ℝ f 0).differentiable
          (fun x => ?_) q hρ₀pos.ne' (by norm_num) fun s t h => ?_
        · rw [ContinuousLinearMap.fderiv, hfd0]
          exact hφi 0
        · rw [hfd0] at h
          exact hUinj (by norm_num) s t (hφi 0 h)
      · have hw : 0 < (1 - u) * ρ₀ := mul_pos (by
          rcases lt_or_eq_of_le hu.2 with h | h
          · linarith
          · exact absurd h hu1) hρ₀pos
        have hw1 : (1 - u) * ρ₀ ≤ 1 := by nlinarith [hu.1, hu.2]
        have e : γ u = fun θ => (q - (ρ₀ * ((1 - u) * ρ₀)⁻¹) • q) +
            (ρ₀ * ((1 - u) * ρ₀)⁻¹) • φ ((((1 - u) * ρ₀) * (3 / 2)) • Knot.unknotCurve θ) := by
          funext θ
          simp only [hγ]
          rw [Hadamard.meanFDeriv_smul_apply hfc hf0 hw.ne', smul_smul, smul_smul, hf, smul_sub]
          abel
        rw [e]
        refine unknotCurve_comp_props hφd hφi _ (mul_ne_zero hρ₀pos.ne' (inv_ne_zero hw.ne'))
          (mul_ne_zero hw.ne' (by norm_num)) (hφinj (mul_ne_zero hw.ne' (by norm_num)) ?_)
        rw [abs_of_pos (mul_pos hw (by norm_num))]
        linarith
    obtain ⟨K₂, h1, h2, h3⟩ := exists_isotopic_of_lastFamily K₁ γ
      (contDiff_const.add (((Hadamard.contDiff_meanFDeriv_smul_apply hfc).comp
        (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk
          ((Knot.contDiff_unknotCurve.comp contDiff_snd).const_smul (3 / 2 : ℝ)))).const_smul ρ₀))
      (fun u hu => (props u hu).1) (fun u hu => (props u hu).2.1) (fun u hu => (props u hu).2.2)
      (fun u hu i s t => by
        rw [hc₁]
        refine hnear _ i s 0 (by simp) ?_
        have hw : (1 - u) * ρ₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg (by linarith [hu.2]) hρ₀pos.le, by nlinarith [hu.1, hu.2]⟩
        have h4 := (hC _ hw _ (hUn t).le).1
        simp only [hγ, zero_smul, add_zero, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hρ₀pos]
        exact mul_le_mul_of_nonneg_left (h4.trans hC₁C) hρ₀pos.le)
      (fun t => by
        rw [hl₁]
        simp only [hγ, sub_zero, one_mul]
        rw [Hadamard.meanFDeriv_smul_apply hfc hf0 hρ₀pos.ne', smul_smul, smul_smul,
          mul_inv_cancel₀ hρ₀pos.ne', one_smul, hf]
        simp)
    refine ⟨K₂, h1, fun i t => (h2 i t).trans (hc₁ i t), fun t => ?_⟩
    rw [h3]
    simp only [hγ, sub_self, zero_mul, zero_smul, Hadamard.meanFDeriv_zero]
  -- Stage C: make the ellipse round
  obtain ⟨K₃, hi₃, hc₃, hl₃⟩ : ∃ K₃ : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), K₂.IsotopicB K₃ ∧
      (∀ (i : Fin n) (t : ℝ), K₃ i.castSucc t = K i.castSucc t) ∧
      ∀ t, K₃ (Fin.last n) t = q + (ρ₀ * (3 / 2)) • Knot.unknotCurve t := by
    have props : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u _ =>
      unknotCurve_comp_props (ψ := A u) (A u).differentiable
        (fun x => by rw [ContinuousLinearMap.fderiv]; exact hAinj u) q hρ₀pos.ne'
        (by norm_num : (3 / 2 : ℝ) ≠ 0) fun s t h => hUinj (by norm_num) s t (hAinj u h)
    obtain ⟨K₃, h1, h2, h3⟩ := exists_isotopic_of_lastFamily K₂
      (fun u θ => q + ρ₀ • A u ((3 / 2 : ℝ) • Knot.unknotCurve θ))
      (contDiff_const.add ((hAs.comp (contDiff_fst.prodMk
        ((Knot.contDiff_unknotCurve.comp contDiff_snd).const_smul (3 / 2 : ℝ)))).const_smul ρ₀))
      (fun u hu => (props u hu).1) (fun u hu => (props u hu).2.1) (fun u hu => (props u hu).2.2)
      (fun u hu i s t => by
        rw [hc₂]
        refine hnear _ i s 0 (by simp) ?_
        have h4 := (hC u hu _ (hUn t).le).2
        simp only [zero_smul, add_zero, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hρ₀pos]
        exact mul_le_mul_of_nonneg_left (h4.trans hC₁C) hρ₀pos.le)
      (fun t => by rw [hl₂, hA0])
    refine ⟨K₃, h1, fun i t => (h2 i t).trans (hc₂ i t), fun t => ?_⟩
    rw [h3, hA1, ContinuousLinearMap.id_apply, smul_smul]
  -- Stage D: carry the round circle away along the segment
  obtain ⟨K₄, hi₄, hc₄, hl₄⟩ : ∃ K₄ : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), K₃.IsotopicB K₄ ∧
      (∀ (i : Fin n) (t : ℝ), K₄ i.castSucc t = K i.castSucc t) ∧
      ∀ t, K₄ (Fin.last n) t = (q + v) + (ρ₀ * (3 / 2)) • Knot.unknotCurve t := by
    have hr : ρ₀ * (3 / 2) ≠ 0 := mul_ne_zero hρ₀pos.ne' (by norm_num)
    have props : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u _ =>
      unknotCurve_comp_props (ψ := id) differentiable_id
        (fun x => by rw [fderiv_id]; exact Function.injective_id) (q + u • v) hr one_ne_zero
        fun s t h => hUinj one_ne_zero s t h
    simp only [id, one_smul] at props
    obtain ⟨K₄, h1, h2, h3⟩ := exists_isotopic_of_lastFamily K₃
      (fun u θ => q + u • v + (ρ₀ * (3 / 2)) • Knot.unknotCurve θ)
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        ((Knot.contDiff_unknotCurve.comp contDiff_snd).const_smul _))
      (fun u hu => (props u hu).1) (fun u hu => (props u hu).2.1) (fun u hu => (props u hu).2.2)
      (fun u hu i s t => by
        rw [hc₃]
        refine hnear _ i s u hu ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unknotCurve, mul_one,
          Real.norm_eq_abs, abs_of_pos (mul_pos hρ₀pos (by norm_num))]
        nlinarith)
      (fun t => by rw [hl₃]; simp)
    refine ⟨K₄, h1, fun i t => (h2 i t).trans (hc₃ i t), fun t => ?_⟩
    rw [h3, one_smul]
  -- the far circle
  refine ⟨K₄, q + v, ρ₀ * (3 / 2), mul_pos hρ₀pos (by norm_num),
    ((hi₁.trans hi₂).trans hi₃).trans hi₄, hc₄, hl₄, fun i t => ?_⟩
  have ha : |K i.castSucc t 0 - q 0| ≤ B := by
    have h1 := (PiLp.norm_apply_le (K₀ i t - q) 0).trans (hB i t)
    rwa [Real.norm_eq_abs] at h1
  have hv0 : (q + v) 0 = q 0 + S * (m 0 - q 0) := by
    simp [hv]
  have hS2 : |S * (m 0 - q 0)| = B + 2 := by
    rw [abs_mul, abs_of_pos hSpos, hS, div_mul_cancel₀ _ hm0'.ne']
  have h2 : 2 ≤ |K i.castSucc t 0 - (q + v) 0| := by
    rw [hv0]
    have h3 : |S * (m 0 - q 0)| - |K i.castSucc t 0 - q 0| ≤
        |S * (m 0 - q 0) - (K i.castSucc t 0 - q 0)| := abs_sub_abs_le_abs_sub _ _
    have h4 : |S * (m 0 - q 0) - (K i.castSucc t 0 - q 0)| =
        |K i.castSucc t 0 - (q 0 + S * (m 0 - q 0))| := by
      rw [← abs_neg]
      congr 1
      ring
    linarith
  have h5 : (2 : ℝ) ^ 2 ≤ (K i.castSucc t 0 - (q + v) 0) ^ 2 := by
    rw [← sq_abs (K i.castSucc t 0 - (q + v) 0)]
    exact pow_le_pow_left₀ (by norm_num) h2 2
  nlinarith [sq_nonneg (K i.castSucc t 1 - (q + v) 1), hρ₀pos, hρ₀le]

/-- The cores of the bands of a family with the image of the standard flat annulus appended: the
first ones are the cores of the family. -/
theorem coreLink_append_castSucc {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {φ : E3 → E3}
    (hb' : IsBandFamily 𝓘(ℝ, E3) (Fin.append b (annulusBand φ))) (i : Fin n) (t : ℝ) :
    coreLink (Fin.append b (annulusBand φ)) hb' i.castSucc t = coreLink b hb i t := by
  show Fin.append b (annulusBand φ) i.castSucc (t / (2 * Real.pi), 0) = b i (t / (2 * Real.pi), 0)
  rw [Fin.append_right_eq_snoc, Fin.snoc_castSucc]

/-- The cores of the bands of a family with the image of the standard flat annulus appended: the
last one is the image of the circle of radius `3/2`. -/
theorem coreLink_append_last {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3}
    (hb' : IsBandFamily 𝓘(ℝ, E3) (Fin.append b (annulusBand φ))) (t : ℝ) :
    coreLink (Fin.append b (annulusBand φ)) hb' (Fin.last n) t =
      φ ((3 / 2 : ℝ) • Knot.unknotCurve t) := by
  show Fin.append b (annulusBand φ) (Fin.last n) (t / (2 * Real.pi), 0) = _
  rw [Fin.append_right_eq_snoc, Fin.snoc_last, annulusBand, tiltedBand_zero_core]

/-- **A trivial component adds a loop to the code.**  A code of a framed link of `ℝ³` with one
more loop is a code of the union of the framed link with a trivial framed knot: the cores of the
union are isotopic to the cores of the link together with a far round circle
(`exists_isotopic_farCircle`), which have that code (`isDiagramOf_addLoop`). -/
theorem IsTrivialUnion.isCode_addLoop {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsTrivialUnion (Manifold.Orientation.euclidean 3) L L') {P : PD} (hP : IsCode L P) :
    IsCode L' P.addLoop := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  obtain ⟨n, b, hb, o, hL, hPd⟩ := hP
  obtain ⟨hb', hset⟩ := isBandFamily_append_annulusBand hb hφ (hL ▸ hdisj)
  have hmem : ∀ (i : Fin n) (t : ℝ), coreLink b hb i t ∈ bandSet b := fun i t =>
    ⟨i, t / (2 * Real.pi), 0, by simp, rfl⟩
  obtain ⟨K', q', r, hr, hiso, hc, hl, hf⟩ :=
    exists_isotopic_farCircle (coreLink (Fin.append b (annulusBand φ)) hb') hφ
      (fun i t hx => Set.disjoint_left.1 (hL ▸ hdisj) hx
        (coreLink_append_castSucc hb hb' i t ▸ hmem i t))
      (coreLink_append_last hb')
  obtain ⟨o', ho'⟩ := isDiagramOf_addLoop (K := K') (K₀ := coreLink b hb)
    (fun i t => by rw [hc, coreLink_append_castSucc hb hb']) hPd hr
    (fun t => by
      rw [hl]
      congr 1
      ext k
      fin_cases k <;> simp [Knot.unknotCurve])
    (fun i t => by
      have := hf i t
      rwa [coreLink_append_castSucc hb hb'] at this)
  exact ⟨n + 1, Fin.append b (annulusBand φ), hb', o', by rw [hset, hL', hL],
    ho'.of_isotopic hiso.symm⟩

end KauffmanSphere

end Skein
