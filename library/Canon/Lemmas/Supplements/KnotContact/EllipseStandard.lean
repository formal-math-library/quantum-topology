/-
The standard structure is not generic for an ellipse and a point over its centre.
-/
import Canon.Lemmas.Checks.KnotContact.EllipseData
import Canon.Lemmas.ContactCurves.ConormalDGA.Lengths
import Canon.Lemmas.Supplements.KnotContact.ReflectedProducts
import Canon.Lemmas.KnotContact.MixedStrip
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FiniteCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.InducedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Round

/-!
# An ellipse and a point over its centre

The ellipse with semi-axes two and one has two chords of degree zero from the point `(0, 0, 1)` and
two of degree one to it, with the same two feet.  For generic data their products form a matrix of
rank one that is not zero.  For the standard structure this fails modulo two at the value `1` of
the longitude: the reflection in the plane of the feet makes the products of chords with different
feet zero, and the other reflection exchanges the other two products.  So the standard structure is
not generic, although the ellipse and the point are in general position.

## Main results

* `Supplements.LinkSymmetry.rank_products_unknot`: the products of the chords of an unknot.
* `Supplements.LinkSymmetry.not_isRegularLinkStructure_ellipse`
-/

open KnotContact Multiplicative
open KnotContact.StructureModels (standard)
open scoped RealInnerProductSpace

noncomputable section

namespace Supplements.LinkSymmetry

open LinkChoices in
/-- **The products of the chords of an unknot** form a matrix of rank one over a field where the
meridian is not `-1`. -/
theorem rank_products_unknot {K : SpaceKnot} (hK : K.IsotopicB Knot.unknot) {D : LinkChoices K}
    {hD : D.HasFiniteCounts} {F : Type} [Field F] {φ : ChordAlgebra (PureChord K D.point 0) →+* F}
    (hφ : ∀ c, φ (dA hD c) = 0) (h1 : 1 + φ (wordElement (Monoid.Coprod.inl (ofAdd (0, 1)))) ≠ 0)
    {M : ToKnotChord K D.point 0 → FromKnotChord K D.point 1 → F}
    (hM : ∀ b c, M b c = φ (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))) :
    (∃ b c, M b c ≠ 0) ∧ ∀ b b' c c', M b c * M b' c' = M b c' * M b' c := by
  obtain ⟨_, hdesc⟩ := D.isWellDefined
  obtain ⟨ψ, hψ⟩ := exists_ringHom_cokernel hφ
  obtain ⟨x, y, hx, hy, -, -, hxy⟩ := exists_generators_unknot hD hK
  constructor
  · by_contra! h0
    refine h1 ?_
    rw [← map_one φ, ← map_add, ← hψ, map_add, map_one]
    refine (congrArg ψ hxy.symm).trans ?_
    rw [lowestProduct_eq_extendProduct, hψ]
    simp only [hM] at h0
    simp [extendProduct, map_finsuppSum, h0]
  · have hs (b : ToKnotChord K D.point 0) : ∃ r : ChordAlgebra (PureChord K D.point 0),
        leftClass (dA hD) (dB hD) (Finsupp.single b 1) = leftClass (dA hD) (dB hD) (r • x) := by
      obtain ⟨r, hr⟩ := hx (leftClass (dA hD) (dB hD) (Finsupp.single b 1))
      obtain ⟨r, rfl⟩ := toCokernelRing_surjective _ r
      exact ⟨r, hr.trans (leftClass_smul r x).symm⟩
    have ht (c : FromKnotChord K D.point 1) : ∃ s : ChordAlgebra (PureChord K D.point 0),
        rightClass (dA hD) (dC hD) (Finsupp.single c 1) =
          rightClass (dA hD) (dC hD) (MulOpposite.op s • y) := by
      obtain ⟨s, hs⟩ := hy (rightClass (dA hD) (dC hD) (Finsupp.single c 1))
      obtain ⟨s, rfl⟩ := toCokernelRing_surjective _ s
      exact ⟨s, hs.trans (rightClass_smul s y).symm⟩
    choose r hr using hs
    choose s hs using ht
    have h3 (b c) : M b c = φ (r b) * ψ (lowestProduct hD x y) * φ (s c) := by
      rw [← hψ, ← hψ, ← map_mul, ← map_mul, ← lowestProduct_smul_left, ← lowestProduct_smul_right,
        ← hdesc _ _ _ _ (hr b) (hs c), lowestProduct_eq, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), map_one, one_mul, mul_one, hψ, hM]
    intro b b' c c'
    simp only [h3]
    ring

/-- Isometries keep the standard structure. -/
private theorem carry_standard {K K' : SpaceKnot} (σ : KnotIsometry K K') :
    σ.carry standard = standard := by
  funext x
  obtain ⟨x, rfl⟩ := σ.lift.surjective x
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := σ.lift.surjective v
  rw [σ.carry_lift, StructureModels.standard_apply, StructureModels.standard_apply]
  simp [σ.lift_apply]

/-- A reflection fixes the chords with both ends in its plane. -/
private theorem linkChord_eq_self {K : SpaceKnot} {p v : Space} {σ : KnotSymmetry K}
    (hp : σ.map p = p) (hv : ∀ w, σ.map w = w - (2 * ⟪v, w⟫) • v) {c : LinkChord K p}
    (h1 : ⟪v, c.start.1⟫ = 0) (h2 : ⟪v, c.finish.1⟫ = 0) : linkChord σ hp c = c := by
  have h3 : ⟪v, c.start.2⟫ = 0 := by
    have h4 : ⟪v, c.start.1 + c.length • c.start.2⟫ = 0 := h2
    rw [inner_add_right, h1, zero_add, real_inner_smul_right] at h4
    exact (mul_eq_zero.1 h4).resolve_left c.length_pos.ne'
  exact LinkChord.ext (Prod.ext ((hv _).trans (by simp [h1])) ((hv _).trans (by simp [h3]))) rfl

/-- A reflection of the ellipse in a vertical plane. -/
private theorem exists_reflection_ellipse {v : Space} (hv : ‖v‖ = 1) (hv' : v 2 = 0) {q : ℝ}
    (h : ∀ s, ellipse 0 s - (2 * ⟪v, ellipse 0 s⟫) • v = ellipse 0 (q - s)) :
    ∃ σ : KnotSymmetry ellipse, σ.map upward = upward ∧ (∀ w, σ.map (σ.map w) = w) ∧
      (∀ w, σ.map w = w - (2 * ⟪v, w⟫) • v) ∧
      ∀ a : ℝ × ℝ, σ.lift (torusPoint ellipse vertexNormal a.1 a.2) =
        torusPoint ellipse vertexNormal (q - a.1) a.2 := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_reflection (K := ellipse) hv (p := -1) (by simp) (q := q)
    fun s => by rw [h]; congr 1; simp; ring
  have h5 : σ.map upward = upward := by
    rw [h4]
    simp [upward, PiLp.inner_apply, Fin.sum_univ_three, hv']
  refine ⟨σ, h5, fun w => ?_, h4, fun a => ?_⟩
  · rw [h4, h4, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    module
  have h6 : (σ.slope : ℝ) * a.1 + σ.shift = q - a.1 := by
    rw [h1, h2]
    simp
    ring
  refine Prod.ext ((σ.map_knot a.1).trans (congrArg _ h6)) ?_
  change σ.map (_ • upward + _ • cross _ upward) = _
  rw [map_add, map_smul, map_smul, σ.map_cross_unitTangent, h5, h6, h1, h3]
  simp [torusPoint, vertexNormal]

/-- The feet of the shortest normals of the ellipse through the point `(0, 0, 1)`. -/
private theorem cos_eq_zero {s : ℝ} (h : ⟪ellipse 0 s - upward, deriv (ellipse 0) s⟫ = 0)
    (h' : ¬ footHessian ellipse upward (ellipse 0 s) < 0) : Real.cos s = 0 := by
  rw [footHessian, (deriv_parameter ellipse s).1, (deriv_parameter ellipse s).2,
    deriv_deriv_ellipse, deriv_ellipse, inner_sub_left, ellipse_apply, upward, inner_vec,
    inner_vec, inner_vec] at h'
  rw [deriv_ellipse, inner_sub_left, ellipse_apply, upward, inner_vec, inner_vec] at h
  have h1 := Real.sin_sq_add_cos_sq s
  rcases mul_eq_zero.1 (by linarith : Real.sin s * Real.cos s = 0) with h2 | h2
  · rw [h2] at h1 h'
    exact absurd (by nlinarith) h'
  · exact h2

/-- There are no choices for the ellipse with this point and the standard structure. -/
private theorem false_of_ellipse (C : LinkChoices ellipse) (hp : C.point = upward)
    (hJ : C.acs = standard) (hN : C.normal = vertexNormal) : False := by
  obtain ⟨hC, -⟩ := C.isWellDefined
  have hK := Checks.ConormalDGA.ellipse_isotopicB_unknot
  -- the longitude goes to `1` and the meridian to a variable, modulo two
  have := charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  let t : (RatFunc (ZMod 2))ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  obtain ⟨φ, hφ, hc⟩ := LinkChoices.exists_ringHom_unknot (u := 1) (v := t)
    (by rw [Units.val_one, CharTwo.add_self_eq_zero, zero_mul]) hK hC
  simp only [one_zpow, one_mul] at hc
  have ht : 1 + φ (wordElement (Monoid.Coprod.inl (ofAdd (0, 1)))) ≠ 0 := by
    rw [hc, toAdd_ofAdd, zpow_one]
    have h1 := (RatFunc.algebraMap_injective (ZMod 2)).ne (Polynomial.X_add_C_ne_zero (1 : ZMod 2))
    simpa [add_comm, t] using h1
  let M (b : ToKnotChord ellipse C.point 0) (c : FromKnotChord ellipse C.point 1) :
      RatFunc (ZMod 2) := φ (toDegreeZero (LinkChoices.product hC ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))
  have hM (b : ToKnotChord ellipse C.point 0) (c : FromKnotChord ellipse C.point 1) :
      IsSignedCount C.cap (insertedCocap C.cap C.cocap) (IsProductDisc (J := C.acs) b.1 c.1)
        (HasProductWord C.normal C.coord) wordElement
        (LinkChoices.product hC ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩) :=
    (hC.count_product ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩).exists.choose_spec
  -- the feet of the chords
  have hoff (s) : ellipse 0 s ≠ C.point := C.isRegular.notMem s
  have hpure (d : LinkChord ellipse C.point) (hd : d.IsPure) : d.degree ≠ 0 := by
    rw [LinkChord.degree, dif_pos hd]
    exact Nat.one_le_iff_ne_zero.1 (ContactCurves.ConormalDGA.one_le_degree _)
  have hto (b : ToKnotChord ellipse C.point 0) : ∃ s, ellipse 0 s = b.1.finish.1 ∧
      Real.cos s = 0 := by
    obtain ⟨s, h1, h2, h3⟩ := b.2.1.exists_parameter hoff
    refine ⟨s, h1, cos_eq_zero (hp ▸ h2) fun h4 => ?_⟩
    rw [b.2.2, if_pos (hp ▸ h4)] at h3
    exact zero_ne_one h3
  have hfrom (c : FromKnotChord ellipse C.point 1) : ∃ s, ellipse 0 s = c.1.start.1 ∧
      Real.cos s = 0 := by
    obtain ⟨s, h1, h2, h3⟩ := c.2.1.exists_parameter hoff
    refine ⟨s, h1, cos_eq_zero (hp ▸ h2) fun h4 => ?_⟩
    rw [c.2.2, if_pos (hp ▸ h4)] at h3
    exact absurd h3 (by norm_num)
  -- the reflection in the plane of the feet
  obtain ⟨σ, hσp, hσ, hσv, hσN⟩ := exists_reflection_ellipse (v := !₂[1, 0, 0]) (q := Real.pi)
    (norm_vec_eq_one (by norm_num)) (by simp) fun s => by
      rw [ellipse_apply, inner_vec, ellipse_apply, Real.cos_pi_sub, Real.sin_pi_sub]
      ext i
      fin_cases i <;> simp
      ring
  rw [← hp] at hσp
  rw [← hN] at hσN
  have hzero (b : ToKnotChord ellipse C.point 0) (c : FromKnotChord ellipse C.point 1)
      (h : b.1.finish.1 ≠ c.1.start.1) : M b c = 0 := by
    obtain ⟨s, hs, hs'⟩ := hto b
    obtain ⟨r, hr, hr'⟩ := hfrom c
    refine eq_zero_of_linkChord_eq hσp (by rw [hJ, carry_standard]) hσN hoff hσ hpure
      (by rw [b.2.2, c.2.2]) (hM b c) hc C.isEndCoordinates
      ⟨b.2.1, linkChord_eq_self hσp hσv ?_ ?_⟩ ⟨c.2.1, linkChord_eq_self hσp hσv ?_ ?_⟩ h
    · rw [b.2.1.1.1, hp, upward, inner_vec]
      norm_num
    · rw [← hs, ellipse_apply, inner_vec, hs']
      norm_num
    · rw [← hr, ellipse_apply, inner_vec, hr']
      norm_num
    · rw [c.2.1.2.1, hp, upward, inner_vec]
      norm_num
  -- the reflection that exchanges them
  obtain ⟨τ, hτp, hτ, hτv, hτN⟩ := exists_reflection_ellipse (v := !₂[0, 1, 0]) (q := 0)
    (norm_vec_eq_one (by norm_num)) (by simp) fun s => by
      rw [ellipse_apply, inner_vec, ellipse_apply, zero_sub, Real.cos_neg, Real.sin_neg]
      ext i
      fin_cases i <;> simp
      ring
  rw [← hp] at hτp
  rw [← hN] at hτN
  obtain ⟨⟨b, c, hbc⟩, hrank⟩ := rank_products_unknot hK hφ ht (M := M) fun _ _ => rfl
  let b' : ToKnotChord ellipse C.point 0 :=
    ⟨linkChord τ hτp b.1, (isToKnot_linkChord τ hτp).2 b.2.1, by rw [degree_linkChord, b.2.2]⟩
  let c' : FromKnotChord ellipse C.point 1 :=
    ⟨linkChord τ hτp c.1, (isFromKnot_linkChord τ hτp).2 c.2.1, by rw [degree_linkChord, c.2.2]⟩
  have h1 : M b' c' ≠ 0 := fun h => hbc (eq_zero_of_linkChord hτp (by rw [hJ, carry_standard]) hτN
    hoff hτ hpure (by rw [b.2.2, c.2.2]) (hM b c) hc (hM b' c') h)
  refine mul_ne_zero hbc h1 ((hrank b b' c c').trans
    (mul_eq_zero_of_left (hzero b c' fun h => ?_) _))
  obtain ⟨s, hs, hs'⟩ := hto b
  have h3 : b.1.finish.1 = c.1.start.1 := by_contra fun h => hbc (hzero b c h)
  have h4 : ellipse 0 s = τ.map (ellipse 0 s) := by
    rw [hs]
    exact h.trans (congrArg τ.map h3.symm)
  have h5 := congrArg (fun v : Space => v 1) (h4.trans (hτv _))
  rw [ellipse_apply, inner_vec] at h5
  simp at h5
  have h6 := Real.sin_sq_add_cos_sq s
  rw [hs'] at h6
  nlinarith

/-- **The standard structure is not generic** for the ellipse with semi-axes two and one and the
point at height one over its centre. -/
theorem not_isRegularLinkStructure_ellipse :
    ¬ IsRegularLinkStructure ellipse !₂[0, 0, 1] standard := fun h => by
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates isSeifertNormal_vertexNormal !₂[0, 0, 1]
  choose cap cocap hcap using fun c : LinkChord ellipse !₂[0, 0, 1] =>
    c.exists_areCoherent h.cylindrical h.nondegenerate.hasMorseLinkChords
  exact false_of_ellipse ⟨_, _, h, vertexNormal, coord, hcoord, cap, fun c => (hcap c).1,
    fun c => cocap c.1, fun c => (hcap c.1).2⟩ rfl rfl rfl

end Supplements.LinkSymmetry

end
