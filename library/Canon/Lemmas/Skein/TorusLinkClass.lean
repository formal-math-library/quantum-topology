/-
Isotopy classes of the vertical annuli over the slope curves of the torus.
-/
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.AxisTwist
import Canon.Lemmas.Skein.CoverGerm

/-!
# Vertical annuli over the slope curves of the torus

For coprime integers `p` and `q` the vertical annulus over the curve of slope `(p, q)` of the
torus, between two heights `a < b`, is a framed link of the thickened torus.  Its isotopy class
does not depend on the heights, and its class in the skein algebra is the threaded element
`(p, q)_T`.  Since the threaded elements of pairs which differ by more than a sign are different,
the annuli over curves of slopes `(p, q)` and `(r, s)` are isotopic only if `(r, s)` is `(p, q)`
or `(-p, -q)`.

## Main results

* `Skein.isotopicB_ofSet_torusCurve_prod_Icc`: the vertical annuli over one slope curve at two
  segments of heights are isotopic.
* `Skein.mk_ofSet_torusCurve_prod_Icc`: the class of such an annulus in the skein algebra is the
  threaded element of the slope.
* `Skein.torusThreaded_eq_iff`: over a nontrivial ring, two non-zero pairs have the same threaded
  element if and only if they are equal or opposite.
* `Skein.not_isotopicB_ofSet_torusCurve_prod_Icc`: annuli over curves of slopes that are neither
  equal nor opposite are not isotopic.
* `Skein.isotopicB_torusCurve_prod_Icc_level`: the vertical annulus over the curve of slope
  `(p, q)` is isotopic to an annulus lying in the level torus of height `0`, a neighbourhood of
  the curve there.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open TorusProductToSum

/-- The vertical annuli over a curve of coprime slope of the torus, at two segments of heights,
are isotopic framed links of the thickened torus. -/
theorem isotopicB_ofSet_torusCurve_prod_Icc {p q : ℤ} (h : IsCoprime p q) {a b a' b' : ℝ}
    (hab : a < b) (hab' : a' < b') :
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)).IsotopicB
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a' b')) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  refine (FramedLink.bandIsotopic_of_iUnion_prod_Icc (n := 1)
    (γ := fun _ => Torus.slopeParam p q) (a := fun _ => a) (b := fun _ => b)
    (a' := fun _ => a') (b' := fun _ => b') (fun _ => hab) (fun _ => hab')
    (fun _ => Torus.contMDiff_slopeParam _ _) (fun _ => Torus.periodic_slopeParam _ _)
    (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun _ t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_).isotopic
  · rw [coe_ofSet_torusCurve_prod_Icc h hab, iUnion_const, range_slopeParam_eq_torusCurve]
  · rw [coe_ofSet_torusCurve_prod_Icc h hab', iUnion_const, range_slopeParam_eq_torusCurve]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class in the skein algebra of the torus of the vertical annulus over the curve of a
coprime slope `(p, q)`, at any segment of heights, is the threaded element `(p, q)_T`. -/
theorem mk_ofSet_torusCurve_prod_Icc {p q : ℤ} (h : IsCoprime p q) {a b : ℝ} (hab : a < b) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
        (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b)) =
      torusThreaded R A (p, q) := by
  rw [torusThreaded_of_isCoprime R A h, curveClass_of_boundaryless]
  exact SkeinModule.mk_eq_of_isotopic _ _ _
    (isotopicB_ofSet_torusCurve_prod_Icc h hab (by norm_num))

/-- Over a nontrivial ring, two non-zero pairs of integers have the same threaded element in the
skein algebra of the torus if and only if they are equal or opposite. -/
theorem torusThreaded_eq_iff [Nontrivial R] {v w : ℤ × ℤ} (hv : v ≠ 0) (hw : w ≠ 0) :
    torusThreaded R A v = torusThreaded R A w ↔ w = v ∨ w = -v := by
  constructor
  · intro he
    rcases eq_zero_or_isRep_or_isRep_neg v with h0 | h1 | h1
    · exact absurd h0 hv
    · rcases eq_zero_or_isRep_or_isRep_neg w with h0' | h2 | h2
      · exact absurd h0' hw
      · by_contra hcon
        rw [not_or] at hcon
        exact torusThreaded_ne_of_isRep R A h1 h2 (fun e => hcon.1 e.symm) he
      · by_contra hcon
        rw [not_or] at hcon
        rw [← torusThreaded_neg R A w] at he
        exact torusThreaded_ne_of_isRep R A h1 h2 (fun e => hcon.2 (by rw [e, neg_neg])) he
    · rcases eq_zero_or_isRep_or_isRep_neg w with h0' | h2 | h2
      · exact absurd h0' hw
      · by_contra hcon
        rw [not_or] at hcon
        rw [← torusThreaded_neg R A v] at he
        exact torusThreaded_ne_of_isRep R A h1 h2 (fun e => hcon.2 e.symm) he
      · by_contra hcon
        rw [not_or] at hcon
        rw [← torusThreaded_neg R A v, ← torusThreaded_neg R A w] at he
        exact torusThreaded_ne_of_isRep R A h1 h2 (fun e => hcon.1 (neg_injective e).symm) he
  · rintro (rfl | rfl)
    · rfl
    · exact (torusThreaded_neg R A v).symm

/-- Over a nontrivial ring the threaded element of a non-zero pair is not the unit. -/
theorem torusThreaded_ne_one [Nontrivial R] {v : ℤ × ℤ} (hv : v ≠ 0) :
    torusThreaded R A v ≠ 1 := by
  rcases eq_zero_or_isRep_or_isRep_neg v with h0 | h1 | h1
  · exact absurd h0 hv
  · exact torusThreaded_ne_one_of_isRep R A h1
  · rw [← torusThreaded_neg R A v]
    exact torusThreaded_ne_one_of_isRep R A h1

/-- The vertical annuli over curves of coprime slopes `(p, q)` and `(r, s)` of the torus are not
isotopic unless `(r, s)` is `(p, q)` or `(-p, -q)`. -/
theorem not_isotopicB_ofSet_torusCurve_prod_Icc {p q r s : ℤ} (h : IsCoprime p q)
    (h' : IsCoprime r s) (hne : (r, s) ≠ (p, q)) (hne' : (r, s) ≠ (-p, -q)) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    ¬ (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)).IsotopicB
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve r s ×ˢ Icc c d)) := by
  intro hiso
  have he := SkeinModule.mk_eq_of_isotopic (thickenedOrientation Surface.torusOrientation) ℚ 1
    hiso
  rw [mk_ofSet_torusCurve_prod_Icc ℚ 1 h hab, mk_ofSet_torusCurve_prod_Icc ℚ 1 h' hcd] at he
  have hv : ((p, q) : ℤ × ℤ) ≠ 0 := by
    intro e
    rw [Prod.mk_eq_zero] at e
    rw [e.1, e.2] at h
    exact not_isCoprime_zero_zero h
  have hw : ((r, s) : ℤ × ℤ) ≠ 0 := by
    intro e
    rw [Prod.mk_eq_zero] at e
    rw [e.1, e.2] at h'
    exact not_isCoprime_zero_zero h'
  rcases (torusThreaded_eq_iff ℚ 1 hv hw).1 he with e | e
  · exact hne e
  · exact hne' e

/-! ### The annulus in a level torus -/

/-- The flat band over the first coordinate axis of `ℝ³`, of half-width `w`: the point of
parameter `(s, t)` is `(s, w t, 0)`.  For `0 < w < 1 / 2` it is a band modulo the lattice
`ℤ² × 0`. -/
theorem isBandFamilyMod_axis_flat {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) :
    IsBandFamilyMod gridLattice
      ![fun x : ℝ × ℝ => (!₂[x.1, w * x.2, 0] : EuclideanSpace ℝ (Fin 3))] := by
  set B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => !₂[x.1, w * x.2, 0] with hB
  set Λ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, w, 0] : EuclideanSpace ℝ (Fin 3))
    with hΛ
  have hΛB : B = Λ := by
    funext x
    ext k
    fin_cases k <;> simp [hB, hΛ, mul_comm]
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    show ContDiff ℝ ∞ B
    rw [hΛB]
    exact Λ.contDiff
  · fin_cases i
    show B (s + 1, t) - B (s, t) ∈ gridLattice
    refine mem_gridLattice.2 ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩ <;> simp [hB]
  · fin_cases i
    show Function.Injective (fderiv ℝ B (s, t))
    rw [hΛB, Λ.fderiv]
    intro x x' h
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [hΛ] at c0 c1
    exact Prod.ext c0 (c1.resolve_right hw.ne')
  · fin_cases i
    fin_cases j
    replace h : B (s, t) - B (s', t') ∈ gridLattice := h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := mem_gridLattice.1 h
    simp [hB] at ha hb
    have hb0 : b = 0 := by
      have h1 : |(b : ℝ)| < 1 := by
        rw [← hb, ← mul_sub, abs_mul, abs_of_pos hw]
        have h2 : |t - t'| ≤ 2 := by
          rw [abs_le] at ht ht' ⊢
          constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
        nlinarith [abs_nonneg (t - t')]
      have h3 : |b| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h3
    rw [hb0, Int.cast_zero, ← mul_sub] at hb
    have htt : t = t' := by
      rcases mul_eq_zero.1 hb with h0 | h0
      · exact absurd h0 hw.ne'
      · linarith
    exact ⟨rfl, htt, -a, by push_cast; linarith⟩

/-- The derivative of the map `x ↦ x.1 • u + x.2 • v` of the plane into a normed space. -/
theorem fderiv_fst_smul_add_snd_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : F) (x y : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => z.1 • u + z.2 • v) x y = y.1 • u + y.2 • v := by
  have h : (fun z : ℝ × ℝ => z.1 • u + z.2 • v) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v : ℝ × ℝ →L[ℝ] F) := by
    funext z
    simp
  rw [h, ContinuousLinearMap.fderiv]
  simp

/-- The covering of the thickened torus in the coordinates of the integer frame `(p, q)`,
`(r, s)` maps the flat band of half-width `1 / (2π)` over the first coordinate axis onto an
annulus in the level torus of height `0`: the set of the points
`(w ^ p * exp (i θ) ^ r, w ^ q * exp (i θ) ^ s)` with `w` on the circle and `-1 ≤ θ ≤ 1`. -/
theorem frameCover_image_bandSet_axis_flat (p q r s : ℤ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' bandSet
        ![fun x : ℝ × ℝ => (!₂[x.1, 1 / (2 * Real.pi) * x.2, 0] : EuclideanSpace ℝ (Fin 3))] =
      (range fun x : Circle × Icc (-1 : ℝ) 1 =>
        (x.1 ^ p * Circle.exp x.2 ^ r, x.1 ^ q * Circle.exp x.2 ^ s)) ×ˢ {(0 : ℝ)} := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have key : ∀ σ θ : ℝ, frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ))
      (!₂[σ, 1 / (2 * Real.pi) * θ, 0] : EuclideanSpace ℝ (Fin 3)) =
      ((Circle.exp (2 * Real.pi * σ) ^ p * Circle.exp θ ^ r,
        Circle.exp (2 * Real.pi * σ) ^ q * Circle.exp θ ^ s), 0) := by
    intro σ θ
    rw [frameCover_apply]
    have h0 : (!₂[σ, 1 / (2 * Real.pi) * θ, 0] : EuclideanSpace ℝ (Fin 3)) 0 = σ := rfl
    have h1 : (!₂[σ, 1 / (2 * Real.pi) * θ, 0] : EuclideanSpace ℝ (Fin 3)) 1 =
        1 / (2 * Real.pi) * θ := rfl
    have h2 : (!₂[σ, 1 / (2 * Real.pi) * θ, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
    rw [h0, h1, h2, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add, ← Circle.exp_add]
    congr 3
    · field_simp
    · field_simp
  ext y
  constructor
  · rintro ⟨_, ⟨i, σ, θ, hθ, rfl⟩, rfl⟩
    fin_cases i
    show frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ))
      (!₂[σ, 1 / (2 * Real.pi) * θ, 0] : EuclideanSpace ℝ (Fin 3)) ∈ _
    rw [key]
    exact ⟨⟨(Circle.exp (2 * Real.pi * σ), ⟨θ, abs_le.1 hθ⟩), rfl⟩, rfl⟩
  · rintro ⟨⟨⟨w, θ⟩, hy1⟩, hy2⟩
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective w
    refine ⟨!₂[σ / (2 * Real.pi), 1 / (2 * Real.pi) * θ, 0],
      ⟨0, σ / (2 * Real.pi), θ, abs_le.2 θ.2, rfl⟩, ?_⟩
    rw [key]
    have hσ : 2 * Real.pi * (σ / (2 * Real.pi)) = σ := by field_simp
    rw [hσ]
    exact Prod.ext hy1 (Eq.symm hy2)

/-- **The vertical annulus and the annulus in a level torus.**  Let `p s - q r = 1`.  A framed
link of the thickened torus which is the vertical annulus over the curve of slope `(p, q)`
between the heights `-1` and `1` is isotopic to every framed link which is the annulus of the
points `(w ^ p * exp (i θ) ^ r, w ^ q * exp (i θ) ^ s)`, `w` on the circle and `-1 ≤ θ ≤ 1`, of
the level torus of height `0`: the upright band over the curve is laid flat by a quarter turn
about its core. -/
theorem isotopicB_torusCurve_prod_Icc_level {p q r s : ℤ} (h : p * s - q * r = 1)
    {L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve p q ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set ((Circle × Circle) × ℝ)) =
      (range fun x : Circle × Icc (-1 : ℝ) 1 =>
        (x.1 ^ p * Circle.exp x.2 ^ r, x.1 ^ q * Circle.exp x.2 ^ s)) ×ˢ {(0 : ℝ)}) :
    L.IsotopicB L' := by
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hpi' : 1 / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) two_pos]
    linarith [Real.pi_gt_three]
  have hflat := isBandFamilyMod_axis_flat hpi hpi'
  refine (isLatticeCover_frameCover_int h).isotopic_of_core_eq_of_linearIndependent
    isBandFamilyMod_axis_upright hflat (fun i σ t => ?_) (fun i σ => ?_) (fun i σ => ?_)
    (by rw [hL, bandSet_axis_upright, frameCover_image_fst_axis])
    (by rw [hL', frameCover_image_bandSet_axis_flat])
  · fin_cases i
    show (!₂[σ + 1, 1 / (2 * Real.pi) * t, 0] : EuclideanSpace ℝ (Fin 3)) -
        !₂[σ, 1 / (2 * Real.pi) * t, 0] =
      NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (fun _ => !₂[0, 0, 1]) (σ + 1, t) -
      NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (fun _ => !₂[0, 0, 1]) (σ, t)
    rw [bandMap_axis_upright, bandMap_axis_upright]
    ext k
    fin_cases k <;> simp
  · fin_cases i
    show (!₂[σ, 1 / (2 * Real.pi) * 0, 0] : EuclideanSpace ℝ (Fin 3)) =
      NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (fun _ => !₂[0, 0, 1]) (σ, 0)
    rw [bandMap_axis_upright, mul_zero]
  · fin_cases i
    have hup : NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (fun _ => !₂[0, 0, 1]) = fun x : ℝ × ℝ =>
          x.1 • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + x.2 • !₂[0, 0, 1] := by
      funext x
      rw [show x = (x.1, x.2) from rfl, bandMap_axis_upright]
      ext k
      fin_cases k <;> simp
    have hfl : (fun x : ℝ × ℝ => (!₂[x.1, 1 / (2 * Real.pi) * x.2, 0] :
        EuclideanSpace ℝ (Fin 3))) = fun x : ℝ × ℝ =>
          x.1 • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + x.2 • !₂[0, 1 / (2 * Real.pi), 0] := by
      funext x
      ext k
      fin_cases k <;> simp [mul_comm]
    show LinearIndependent ℝ ![fderiv ℝ (NormalBand.bandMap
        (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) fun _ => !₂[0, 0, 1]) (σ, 0) (1, 0),
      fderiv ℝ (NormalBand.bandMap
        (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) fun _ => !₂[0, 0, 1]) (σ, 0) (0, 1),
      fderiv ℝ (fun x : ℝ × ℝ => (!₂[x.1, 1 / (2 * Real.pi) * x.2, 0] :
        EuclideanSpace ℝ (Fin 3))) (σ, 0) (0, 1)]
    rw [hup, hfl]
    simp only [fderiv_fst_smul_add_snd_smul]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hg
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hg
    have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hg
    simp [Fin.sum_univ_three] at c0 c1 c2
    intro k
    fin_cases k
    · exact c0
    · exact c2
    · exact c1

/-- For `p s - q r = 1` the annulus of the points
`(w ^ p * exp (i θ) ^ r, w ^ q * exp (i θ) ^ s)`, `w` on the circle and `-1 ≤ θ ≤ 1`, of the
level torus of height `0` is the underlying set of a framed link of the thickened torus. -/
theorem exists_framedLink_level_annulus {p q r s : ℤ} (h : p * s - q * r = 1) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) =
        (range fun x : Circle × Icc (-1 : ℝ) 1 =>
          (x.1 ^ p * Circle.exp x.2 ^ r, x.1 ^ q * Circle.exp x.2 ^ s)) ×ˢ {(0 : ℝ)} := by
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hpi' : 1 / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) two_pos]
    linarith [Real.pi_gt_three]
  refine ⟨(isLatticeCover_frameCover_int h).link (isBandFamilyMod_axis_flat hpi hpi'), ?_⟩
  rw [IsLatticeCover.coe_link, frameCover_image_bandSet_axis_flat]

end Skein
