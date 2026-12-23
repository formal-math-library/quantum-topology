/-
The classes of simple closed curves of the twice-punctured disc and the arcs beside the holes.
-/
import Canon.Lemmas.Checks.TwicePuncturedDisc
import Canon.Lemmas.Skein.SqrtSignCurves
import Canon.Skein.TwicePuncturedDisc.StandardArcs

/-!
# Simple closed curves of the twice-punctured disc and the arcs beside its holes

The arc `α₁` of the twice-punctured disc joins the left hole to the outer circle, and the arc `α₂`
joins the right hole to the outer circle.  A simple closed curve which does not meet the arc `α₁`
bounds a disc or is isotopic to the loop `x₂`, and one which does not meet `α₂` bounds a disc or is
isotopic to `x₁`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.degreeSpan R A k l`: the combinations of the monomials
  `x₁ ^ a x₂ ^ b y ^ c` with `a + c ≤ k` and `b + c ≤ l`.
* `Skein.TwicePuncturedDisc.curveClass_mem_degreeSpan`: the class of a simple closed curve.
-/

open Set Function TopologicalSpace SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The monomials of bounded degree -/

section Span

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The combinations, in the skein algebra of the twice-punctured disc, of the monomials
`x₁ ^ a x₂ ^ b y ^ c` with `a + c ≤ k` and `b + c ≤ l`. -/
def degreeSpan (k l : ℕ) : Submodule R (SkeinAlgebra orientation R A) :=
  Submodule.span R {x | ∃ a b c : ℕ, a + c ≤ k ∧ b + c ≤ l ∧
    x = generator R A 0 ^ a * generator R A 1 ^ b * generator R A 2 ^ c}

variable {R A}

/-- The span grows with the two bounds. -/
theorem degreeSpan_mono {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') :
    degreeSpan R A k l ≤ degreeSpan R A k' l' :=
  Submodule.span_mono fun _ ⟨a, b, c, h1, h2, h⟩ => ⟨a, b, c, h1.trans hk, h2.trans hl, h⟩

/-- The unit of the skein algebra has degree `0`. -/
theorem one_mem_degreeSpan (k l : ℕ) : (1 : SkeinAlgebra orientation R A) ∈ degreeSpan R A k l :=
  Submodule.subset_span ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, by simp⟩

/-- The loops `x₁`, `x₂` and `y` have the degrees `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
theorem generator_mem_degreeSpan {k l : ℕ} (i : Fin 3) (hk : i ≠ 1 → 1 ≤ k) (hl : i ≠ 0 → 1 ≤ l) :
    generator R A i ∈ degreeSpan R A k l := by
  fin_cases i
  · exact Submodule.subset_span ⟨1, 0, 0, hk (by decide), Nat.zero_le _, by simp⟩
  · exact Submodule.subset_span ⟨0, 1, 0, Nat.zero_le _, hl (by decide), by simp⟩
  · exact Submodule.subset_span ⟨0, 0, 1, hk (by decide), hl (by decide), by simp⟩

/-- The degrees of a product are at most the sums of the degrees. -/
theorem mul_mem_degreeSpan {k l k' l' : ℕ} {x y : SkeinAlgebra orientation R A}
    (hx : x ∈ degreeSpan R A k l) (hy : y ∈ degreeSpan R A k' l') :
    x * y ∈ degreeSpan R A (k + k') (l + l') := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  obtain ⟨e, he⟩ := Checks.TwicePuncturedDisc.exists_mvPolynomial_algEquiv R A
  have h := Submodule.mul_mem_mul hx hy
  unfold degreeSpan at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, b, c, h1, h2, rfl⟩, _, ⟨a', b', c', h1', h2', rfl⟩, rfl⟩
  refine ⟨a + a', b + b', c + c', by omega, by omega, ?_⟩
  simp only [← he, ← map_pow, ← map_mul]
  congr 1
  ring

end Span

/-! ### Simple closed curves -/

section Curves

/-- Off the arc `α₁` the coordinate centred at the left hole lies in the slit plane. -/
theorem holeCoord_mem_slitPlane {p : Opens.interior twicePuncturedDisc}
    (hp : (p : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 1) :
    holeCoord (-2) p ∈ Complex.slitPlane := by
  have hmem : (p : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := interior_subset p.2
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ : (p : EuclideanSpace ℝ (Fin 2)) 0 - -2 ≤ 0 ∧
      (p : EuclideanSpace ℝ (Fin 2)) 1 = 0 := h
  have h2 := hmem.2.1
  rw [← euclidean_two_eta (p : EuclideanSpace ℝ (Fin 2)), h1, dist_euclidean_two, Real.one_le_sqrt]
    at h2
  exact hp ⟨hmem, h1, by nlinarith⟩

/-- Off the arc `α₂` the coordinate centred at the right hole is the negative of a point of the slit
plane. -/
theorem neg_holeCoord_mem_slitPlane {p : Opens.interior twicePuncturedDisc}
    (hp : (p : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 2) :
    -holeCoord 2 p ∈ Complex.slitPlane := by
  have hmem : (p : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := interior_subset p.2
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ : -((p : EuclideanSpace ℝ (Fin 2)) 0 - 2) ≤ 0 ∧
      -(p : EuclideanSpace ℝ (Fin 2)) 1 = 0 := h
  rw [neg_eq_zero] at h1
  have h2 := hmem.2.2
  rw [← euclidean_two_eta (p : EuclideanSpace ℝ (Fin 2)), h1, dist_euclidean_two, Real.one_le_sqrt]
    at h2
  exact hp ⟨hmem, h1, by nlinarith⟩

variable (R : Type*) [CommRing R] (A : Rˣ) {γ : ℝ → Opens.interior twicePuncturedDisc}

/-- The winding character is `1` on a closed curve along which the coordinate centred at the hole
has a continuous square root. -/
theorem windingChar_curveClass_of_hasSqrtOn (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγp : Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) {a : ℝ} (ha : a = 2 ∨ a = -2)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h : HasSqrtOn (holeCoord a) (range γ)) :
    windingChar R A ha hA (curveClass orientation R A (range γ)) = 1 := by
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := 𝓡 2) (γ := fun _ : Fin 1 => γ)
    (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun i j t t' e => ⟨Subsingleton.elim i j, hinj t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1)
  rw [iUnion_const] at hL
  have hcl : IsClosed (range γ) := by
    rw [← hγp.image_Icc one_pos 0]
    exact (isCompact_Icc.image hγ.continuous).isClosed
  rw [curveClass_eq_mk_of_coe_eq orientation R A hL, windingChar_mk,
    L.sqrtSign_eq_prod (C := fun _ : Fin 1 => range γ ×ˢ Icc (-1 : ℝ) 1)
      (fun _ => (isConnected_range hγ.continuous).prod (isConnected_Icc (by norm_num)))
      (fun _ => hcl.prod isClosed_Icc) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (by rw [hL, iUnion_const])]
  obtain ⟨s, hs, hs2⟩ := h
  have h1 : pieceSign (fun p : Opens.interior twicePuncturedDisc × ℝ => holeCoord a p.1)
      (range γ ×ˢ Icc (-1 : ℝ) 1) = 1 :=
    pieceSign_of_hasSqrtOn ⟨fun p => s p.1, hs.comp continuousOn_fst fun p hp => hp.1,
      fun p hp => hs2 p.1 hp.1⟩
  simp [h1]

/-- A closed curve which does not meet the arc `α₁` has the winding character `1` for the left
hole. -/
theorem windingChar_curveClass_of_notMem_left (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγp : Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h : ∀ t, (γ t : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 1) :
    windingChar R A (a := -2) (Or.inr rfl) hA (curveClass orientation R A (range γ)) = 1 := by
  have hs : ∀ p ∈ range γ, holeCoord (-2) p ∈ Complex.slitPlane := by
    rintro _ ⟨t, rfl⟩
    exact holeCoord_mem_slitPlane (h t)
  refine windingChar_curveClass_of_hasSqrtOn R A hγ hγp himm hinj _ hA
    ⟨fun p => Complex.exp (Complex.log (holeCoord (-2) p) / 2),
      (((continuous_holeCoord (-2)).continuousOn.clog hs).div_const 2).cexp, fun p hp => ?_⟩
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (holeCoord_ne_zero (Or.inr rfl) p)]

/-- A closed curve which does not meet the arc `α₂` has the winding character `1` for the right
hole. -/
theorem windingChar_curveClass_of_notMem_right (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγp : Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h : ∀ t, (γ t : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 2) :
    windingChar R A (a := 2) (Or.inl rfl) hA (curveClass orientation R A (range γ)) = 1 := by
  have hs : ∀ p ∈ range γ, -holeCoord 2 p ∈ Complex.slitPlane := by
    rintro _ ⟨t, rfl⟩
    exact neg_holeCoord_mem_slitPlane (h t)
  refine windingChar_curveClass_of_hasSqrtOn R A hγ hγp himm hinj _ hA
    ⟨fun p => Complex.I * Complex.exp (Complex.log (-holeCoord 2 p) / 2),
      continuousOn_const.mul
        (((continuous_holeCoord 2).neg.continuousOn.clog hs).div_const 2).cexp, fun p hp => ?_⟩
  rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (neg_ne_zero.2 (holeCoord_ne_zero (Or.inl rfl) p)), neg_one_mul, neg_neg]

open Surface Checks.TwicePuncturedDisc in
/-- **The class of a simple closed curve.**  A smooth simple closed curve of the twice-punctured
disc has a class of degree `(k, l)`, where `k` is `0` or `1` according to whether it meets the arc
`α₁`, and `l` according to whether it meets `α₂`. -/
theorem curveClass_mem_degreeSpan (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγp : Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) {k l : ℕ}
    (hk : (∃ t, (γ t : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 1) → 1 ≤ k)
    (hl : (∃ t, (γ t : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 2) → 1 ≤ l) :
    curveClass orientation R A (range γ) ∈ degreeSpan R A k l := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ :=
    exists_halfSpace_model orientation isOfType_interior_twicePuncturedDisc
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨ι, hι⟩ := exists_isPuncturedSurface_sphere hF₀
  obtain ⟨κ, hκ⟩ := exists_puncture_equiv Φ hΦ (Manifold.sphereOrientation 2) hι
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := 𝓡 2) (γ := fun _ : Fin 1 => γ)
    (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun i j t t' e => ⟨Subsingleton.elim i j, hinj t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1)
  rw [iUnion_const] at hL
  have hC : IsSmoothSimpleClosedCurve (Φ '' range γ) := by
    refine ⟨Φ ∘ γ, Φ.contMDiff.comp hγ, fun t => congrArg Φ (hγp t), fun t => ?_,
      fun t t' h => hinj t t' (Φ.injective h), fun _ => BoundarylessManifold.isInteriorPoint,
      range_comp _ _⟩
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    rw [mfderiv_comp t ((Φ.contMDiff _).mdifferentiableAt hn) ((hγ t).mdifferentiableAt hn)]
    rw [ContinuousLinearMap.coe_comp]
    refine Injective.comp ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).injective ?_
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t
    refine (injective_iff_map_eq_zero D).2 fun x hx => by_contra fun hx0 => himm t ?_
    refine ContinuousLinearMap.ext_ring (R₁ := ℝ) (f := D) (g := 0) ?_
    have h1 : D (x⁻¹ • x) = 0 := by rw [map_smul, hx, smul_zero]
    rwa [smul_eq_mul, inv_mul_cancel₀ hx0] at h1
  have hmap : SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ
      (curveClass orientation R A (range γ)) = curveClass o₀ R A (Φ '' range γ) :=
    SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL
  by_cases hd : BoundsSmoothDisk (Φ '' range γ)
  · rw [curveClass_of_boundsSmoothDisk o₀ R A hd,
      show (1 : SkeinModule (thickenedOrientation o₀) R A) =
        SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ 1 from (map_one _).symm, ← map_smul,
      ← map_neg] at hmap
    rw [(SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).injective hmap]
    exact neg_mem (Submodule.smul_mem _ _ (one_mem_degreeSpan k l))
  · obtain ⟨v, hv, hCv⟩ := exists_isPeripheralLoopAround o₀ (Manifold.sphereOrientation 2) hι hC hd
    obtain ⟨i, hi⟩ := κ.surjective ⟨v, hv⟩
    have hi' : IsPeripheralLoopAround (range ι)ᶜ v (ι '' (Φ '' range (loopCircle i))) := by
      have h := hκ i
      rwa [hi] at h
    have hLi := isSmoothSimpleClosedCurve_image_loopCircle Φ i
    rw [KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o₀ R A hι hC hLi
      hCv hi', ← mapAlgEquiv_generator R A Φ hΦ] at hmap
    rw [(SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).injective hmap]
    -- the characters of the two holes over `ℤ / 3` tell which arcs the curve has to meet
    have hA : (((-1 : (ZMod 3)ˣ) : ZMod 3)) + (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
      decide
    have hmap' : SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ
        (curveClass orientation (ZMod 3) (-1) (range γ)) =
          SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ (generator (ZMod 3) (-1) i) := by
      rw [mapAlgEquiv_generator,
        ← KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o₀ (ZMod 3) (-1)
          hι hC hLi hCv hi']
      exact SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL
    have hg := (SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective hmap'
    have hv : ∀ j, windingChar (ZMod 3) (-1) (a := -2) (Or.inr rfl) hA (generator (ZMod 3) (-1) j) =
        ![-1, 1, -1] j ∧ windingChar (ZMod 3) (-1) (a := 2) (Or.inl rfl) hA
          (generator (ZMod 3) (-1) j) = ![1, -1, -1] j := fun j => by
      fin_cases j
      exacts [windingChar_firstLoop _ _ hA rfl, windingChar_secondLoop _ _ hA rfl,
        windingChar_outerLoop _ _ hA rfl]
    refine generator_mem_degreeSpan i (fun h1 => hk (by_contra fun hn => ?_))
      fun h0 => hl (by_contra fun hn => ?_)
    · have h := windingChar_curveClass_of_notMem_left (ZMod 3) (-1) hγ hγp himm hinj hA
        (not_exists.1 hn)
      rw [hg, (hv i).1] at h
      clear hi hi' hLi hmap hmap' hg
      revert i
      decide
    · have h := windingChar_curveClass_of_notMem_right (ZMod 3) (-1) hγ hγp himm hinj hA
        (not_exists.1 hn)
      rw [hg, (hv i).2] at h
      clear hi hi' hLi hmap hmap' hg
      revert i
      decide

end Curves

end Skein.TwicePuncturedDisc
