/-
Lemmas only: the completed skein of the solid torus over the planar annulus.
-/
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian
import Canon.Lemmas.SkeinCount.PlaneSkein
import Canon.Lemmas.SkeinCount.WindingParts

/-!
# The completed skein of the solid torus over the planar annulus

The solid torus `S¹ × ℂ` is placed over the annulus, with either orientation. The map of its
completed skein to that of the annulus takes the part of each winding number into the part of this
winding number.

* `SkeinsOnBranes.exists_annulusMap`: the map.
-/

open Function Set Homfly Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinsOnBranes

/-- The point below the opposite point. -/
theorem shadow_neg (x : EuclideanSpace ℝ (Fin 3)) : shadow (-x) = -shadow x := by
  apply Complex.ext <;> simp [shadow]

/-- The solid torus, with any orientation, may be placed over the annulus so that its angle is the
angle about the axis up to sign. -/
theorem exists_isPlacement_annulus
    (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    ∃ j : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsPlacement Annulus.region o j ∧
      ∀ p, ∃ r : ℝ, shadow (j p) = r * p.1 := by
  let φ : Circle × ℂ → (Circle × ℝ) × ℝ := fun p => ((p.1, p.2.re), p.2.im)
  let ψ : (Circle × ℝ) × ℝ → Circle × ℂ := fun p =>
    (p.1.1, Complex.equivRealProdCLM.symm (p.1.2, p.2))
  have hφ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ :=
    (contMDiff_fst.prodMk (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd)).prodMk
      (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd)
  have hψ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ψ :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd))
  have hψφ (p : Circle × ℂ) : ψ (φ p) = p := rfl
  have hJ := contMDiff_annulusPlane.comp hφ
  have hi : Injective (annulusPlane ∘ φ) := injective_annulusPlane.comp (LeftInverse.injective hψφ)
  have hm (p : Circle × ℂ) := annulusPlane_mem_thickening (φ p)
  have hs (p : Circle × ℂ) : ∃ r : ℝ, shadow (annulusPlane (φ p)) = r * p.1 := by
    refine ⟨planeRadius p.2.re, ?_⟩
    rw [show φ p = ((Circle.exp (Complex.arg p.1), p.2.re), p.2.im) by rw [Circle.exp_arg],
      annulusPlane_exp]
    conv_rhs => rw [← Circle.exp_arg p.1, Circle.coe_exp]
    apply Complex.ext <;> simp [shadow, Braid.ClosedBraid.cyl, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have hb (p : Circle × ℂ) :
      Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (annulusPlane ∘ φ) p) := by
    obtain ⟨A, hA, -⟩ := preserves_annulusPlane (φ p)
    rw [mfderiv_comp p (contMDiff_annulusPlane.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))]
    refine Bijective.comp (g := mfderiv _ _ annulusPlane (φ p)) ?_
      (QuantumRep.bijective_mfderiv_of_leftInverse hψφ (by simp)
        (hφ.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp)))
    rw [← show (A : _ → _) = mfderiv _ _ annulusPlane (φ p) from funext hA]
    exact A.bijective
  rcases QuantumRep.preserves_or_preserves_neg o hJ hb with h | h
  · exact ⟨_, ⟨hJ, hi, h, range_subset_iff.2 hm⟩, hs⟩
  · have hn : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : EuclideanSpace ℝ (Fin 3) => -v :=
      contDiff_neg.contMDiff
    refine ⟨fun p => -annulusPlane (φ p), ⟨hn.comp hJ, neg_injective.comp hi, fun p =>
      Manifold.Orientation.PreservesAt.comp (QuantumRep.preserves_neg_euclidean_three _) (h p)
        (hn.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp)),
      range_subset_iff.2 fun p => ?_⟩, fun p => ?_⟩
    · rw [Annulus.mem_thickening_region, shadow_neg, norm_neg]
      exact Annulus.mem_thickening_region.1 (hm p)
    · obtain ⟨r, hr⟩ := hs p
      exact ⟨-r, by rw [shadow_neg, hr]; push_cast; ring⟩

variable {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {j : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The integral of the logarithmic derivative is the turn of the angle. -/
theorem integral_shadow_eq {s : ℝ → ℂ} (hs : ContDiff ℝ ∞ s) (hp : Periodic s 1)
    (h0 : ∀ t, s t ≠ 0) {g : ℝ → ℝ} (hg : Continuous g)
    (hr : ∀ t, ∃ r : ℝ, s t = r * Circle.exp (g t)) :
    ∫ t in (0 : ℝ)..1, deriv s t / s t = (g 1 - g 0 : ℝ) * Complex.I := by
  obtain ⟨f, m, hf, he, hf1, hm⟩ := SkeinCount.exists_log hs hp h0
  have h1 := FloerAnalysis.CR.sub_eq_sub_of_real_mul (α := fun t => (f t).im)
    (Complex.continuous_im.comp hf.continuous) hg (fun t => ?_) 1 0
  · have h2 := congrArg Complex.im (hf1 0)
    rw [zero_add] at h2
    have h3 : (f 1).im - (f 0).im = 2 * Real.pi * m := by
      rw [h2]
      simp
    rw [hm, ← h1, h3]
    push_cast
    ring
  · obtain ⟨r, hr⟩ := hr t
    refine ⟨r / Real.exp (f t).re, ?_⟩
    have h2 : Complex.exp (f t) = Complex.exp (f t).re * Complex.exp ((f t).im * Complex.I) := by
      rw [← Complex.exp_add, Complex.re_add_im]
    rw [he, hr, Circle.coe_exp] at h2
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _), h2, mul_comm]

/-- A placed link winds around the axis as often as it winds in the solid torus. -/
theorem exists_hasWinding_planeLink (hj : IsPlacement Annulus.region o j)
    (hs : ∀ p, ∃ r : ℝ, shadow (j p) = r * p.1) {c : OrientedLinkClass _ (Circle × ℂ)} {k : ℤ}
    (hc : (SeriesSpace.link c).HasWinding k) :
    ∃ D, SkeinCount.HasWinding D k ∧ planeLink hj c = SkeinCount.linkClass D := by
  obtain ⟨n, b, hb, g, rfl, hg, hk⟩ := hc 0 c (by simp [SeriesSpace.coeff_link])
  have hB := (hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one
  have h (i : Fin n) : ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (j (b i (t, 0)))) t /
      shadow (j (b i (t, 0))) = (g i 1 - g i 0 : ℝ) * Complex.I := by
    refine integral_shadow_eq (SkeinCount.contDiff_shadow.comp (hB.1.contDiff i))
      (fun t => congrArg shadow (hB.1.periodic i t)) (fun t h0 => ?_) (hg i).1 fun t => ?_
    · have h1 : 1 < ‖shadow (j (b i (t, 0)))‖ := (Annulus.mem_thickening_region.1 (hB.2 i t)).1
      rw [show shadow (j (b i (t, 0))) = 0 from h0, norm_zero] at h1
      linarith
    · rw [(hg i).2]
      exact hs _
  have h1 : ∑ i, (g i 1 - g i 0 : ℝ) * Complex.I = 2 * Real.pi * Complex.I * k := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hk]
    push_cast
    ring
  exact ⟨⟨closedCurves _ _, hB.isSurfaceTangle⟩, (Finset.sum_congr rfl fun i _ => h i).trans h1,
    bandValue_eq_mk rfl⟩

/-- **The completed skein of the solid torus** over the annulus: the map of the completed skeins
takes the part of each winding number into the part of this winding number. -/
theorem exists_annulusMap (hj : IsPlacement Annulus.region o j)
    (hs : ∀ p, ∃ r : ℝ, shadow (j p) = r * p.1) :
    ∃ Ψ : CompletedSkein o →+ SkeinCount.CompletedSkein Annulus.region,
      (∀ n e c, Ψ (CompletedSkein.mk o (.monomial n e c)) =
        SkeinCount.CompletedSkein.of (planeScalar n e • planeLink hj c)) ∧
      ∀ k, ∀ x ∈ CompletedSkein.windingPart o k, Ψ x ∈ SkeinCount.windingPart k := by
  obtain ⟨Ψ, hΨ, hm⟩ := exists_planeMap hj
  refine ⟨Ψ, hm, ?_⟩
  rintro k _ ⟨f, rfl, hf⟩ N
  have h1 (n : ℤ) (c : OrientedLinkClass _ (Circle × ℂ)) (hc : (SeriesSpace.link c).HasWinding k)
      (p : FramingRing (Circle × ℂ)) :
      Ψ (CompletedSkein.mk o (SeriesSpace.term n (Finsupp.single c p))) ∈
        SkeinCount.windingPart k := by
    obtain ⟨D, hD, hcD⟩ := exists_hasWinding_planeLink hj hs hc
    have h0 : (QuotientAddGroup.mk' (SkeinCount.windingPart k).toAddSubgroup).comp
        ((Ψ.comp ((CompletedSkein.mk o).comp (SeriesSpace.term n))).comp
          (Finsupp.singleAddHom c)) = 0 := by
      refine AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int ?_
      refine (QuotientAddGroup.eq_zero_iff _).2 ?_
      have h3 := hm n e c
      rw [SeriesSpace.monomial_eq_term] at h3
      refine (show Ψ _ = _ from h3) ▸ fun N => ⟨planeScalar n e • SkeinCount.linkClass D,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩), ?_⟩
      rw [← hcD]
      rfl
    exact (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun h0 p)
  have h2 (n : ℤ) : Ψ (CompletedSkein.mk o (SeriesSpace.term n (f.coeff n))) ∈
      SkeinCount.windingPart k := by
    rw [← Finsupp.sum_single (f.coeff n), Finsupp.sum, map_sum, map_sum, map_sum]
    exact Submodule.sum_mem _ fun c hc => h1 n c (hasWinding_iff.1 hf n c hc) _
  obtain ⟨n₀, hn⟩ := f.exists_sum_term N
  obtain ⟨y, hy, hyN⟩ := Submodule.sum_mem (SkeinCount.windingPart k)
    (fun n (_ : n ∈ Finset.Ico n₀ N) => h2 n) N
  refine ⟨y, hy, Eq.trans (sub_eq_zero.1 ?_) hyN⟩
  have h3 := hΨ _ N hn
  rw [map_sub, map_sub, map_sum, map_sum] at h3
  exact h3

end SkeinsOnBranes
