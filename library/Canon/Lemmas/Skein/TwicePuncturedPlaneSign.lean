/-
The representation of the skein algebra of the twice-punctured plane by winding signs around
one of the punctures.
-/
import Canon.Lemmas.Skein.PuncturedPlaneSign

/-!
# Winding signs on the twice-punctured plane

The plane without the points `0` and `1` is the Riemann sphere with three punctures.  At the
parameter `A = 1/2 + (√3/2) i` its skein algebra has a representation of dimension one in which
the class of a framed link acts by `(-1) ^ k`, where `k` is the number of its components along
which the coordinate `z` has no continuous square root.  Only the puncture `0` is seen by `z`:
small loops around `0` act by `-1` and small loops around `1` by `1`.  The file contains lemmas
only.

## Main results

* `Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere`: the twice-punctured plane is the
  Riemann sphere with three punctures.
* `Surface.TwicePuncturedPlane.signRep` and `isIrreducible_signRep`: the representation.
* `signRep_curveClass_of_isPeripheralLoopAround_zero`,
  `signRep_curveClass_of_isPeripheralLoopAround_one`: the values on small loops around the
  punctures `0` and `1`.
* `Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt`: the circles of radius `1/2`
  around `0` and `1` are small loops around them.
-/

open Set Metric Topology SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Surface.TwicePuncturedPlane

/-- The plane without the points `0` and `1`, as an open subset of `ℂ`. -/
def opens : TopologicalSpace.Opens ℂ :=
  ⟨({0, 1} : Set ℂ)ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩

/-- The inclusion of the twice-punctured plane into the Riemann sphere. -/
def toSphere (z : opens) : OnePoint ℂ := ((z : ℂ) : OnePoint ℂ)

/-- The points of the twice-punctured plane are not `0`. -/
theorem coe_ne_zero (z : opens) : (z : ℂ) ≠ 0 := fun h => z.2 (Or.inl h)

/-- The points of the Riemann sphere off the twice-punctured plane are `0`, `1` and `∞`. -/
theorem compl_range_toSphere :
    (range toSphere)ᶜ = {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [mem_compl_iff, mem_range, mem_insert_iff, mem_singleton_iff, or_true, iff_true]
    rintro ⟨z, hz⟩
    exact OnePoint.coe_ne_infty _ hz
  | coe w =>
    simp only [mem_compl_iff, mem_range, mem_insert_iff, mem_singleton_iff,
      OnePoint.coe_ne_infty, or_false, OnePoint.coe_eq_coe]
    constructor
    · intro h
      by_contra hw
      exact h ⟨⟨w, hw⟩, rfl⟩
    · rintro hw ⟨z, hz⟩
      exact z.2 (OnePoint.coe_injective hz ▸ hw)

/-- The point `0` of the Riemann sphere is a puncture of the twice-punctured plane. -/
theorem coe_zero_notMem_range_toSphere : ((0 : ℂ) : OnePoint ℂ) ∉ range toSphere :=
  fun h => absurd h (by rw [← mem_compl_iff, compl_range_toSphere]; exact mem_insert _ _)

/-- The point `1` of the Riemann sphere is a puncture of the twice-punctured plane. -/
theorem coe_one_notMem_range_toSphere : ((1 : ℂ) : OnePoint ℂ) ∉ range toSphere :=
  fun h => absurd h (by
    rw [← mem_compl_iff, compl_range_toSphere]
    exact mem_insert_of_mem _ (mem_insert _ _))

/-- The twice-punctured plane in the Riemann sphere is a punctured surface of genus zero with
three punctures. -/
theorem isPuncturedSurface_toSphere : IsPuncturedSurface toSphere 0 3 := by
  refine ⟨isOfType_onePoint_complex,
    OnePoint.isOpenEmbedding_coe.comp opens.isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩
  · rw [compl_range_toSphere]
    exact toFinite _
  · rw [compl_range_toSphere, ncard_insert_of_notMem _ (toFinite _),
      ncard_pair (OnePoint.coe_ne_infty 1)]
    simp

/-- The twice-punctured plane is orientable. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) opens) :=
  ⟨(Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation).restrictOpens opens⟩

/-- Every point of the twice-punctured plane is an interior point. -/
theorem isInteriorPoint (x : opens) : (𝓘(ℝ, ℂ)).IsInteriorPoint x :=
  BoundarylessManifold.isInteriorPoint

/-! ### The circles around the punctures -/

/-- The circle of radius `1/2` around the puncture `c = 0` or `c = 1`. -/
def circleAt (c : ℂ) (hc : c = 0 ∨ c = 1) : C(Circle, opens) where
  toFun z := ⟨c + (z : ℂ) / 2, by
    have h1 : ‖(z : ℂ) / 2‖ = 1 / 2 := by rw [norm_div, Circle.norm_coe]; norm_num
    rintro (h | h) <;> rcases hc with rfl | rfl
    · rw [zero_add] at h; rw [h] at h1; norm_num at h1
    · rw [eq_neg_of_add_eq_zero_right h] at h1; norm_num at h1
    · rw [zero_add] at h; rw [mem_singleton_iff.1 h] at h1; norm_num at h1
    · rw [mem_singleton_iff, add_eq_left] at h; rw [h] at h1; norm_num at h1⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

variable {c : ℂ} (hc : c = 0 ∨ c = 1)

/-- The points of the circle around `c` are the numbers `c + z / 2` for `z` of norm `1`. -/
theorem coe_circleAt (z : Circle) : ((circleAt c hc z : opens) : ℂ) = c + (z : ℂ) / 2 := rfl

/-- The circle around `c` is a simple curve. -/
theorem circleAt_injective : Function.Injective (circleAt c hc) := fun z w h => by
  have h1 : (z : ℂ) / 2 = (w : ℂ) / 2 :=
    add_left_cancel (congrArg (fun p : opens => (p : ℂ)) h)
  exact Circle.ext ((div_left_inj' two_ne_zero).1 h1)

/-- As a curve in the complex numbers, the circle around `c` run by the angle is
`t ↦ c + exp (t i) / 2`. -/
theorem val_comp_circleAt_exp :
    (Subtype.val ∘ fun t : ℝ => circleAt c hc (Circle.exp t)) =
      fun t : ℝ => c + Complex.exp (t * Complex.I) / 2 :=
  funext fun t => by rw [Function.comp_apply, coe_circleAt, Circle.coe_exp]

/-- The circle around `c` is a smooth function of the angle. -/
theorem contMDiff_circleAt :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => circleAt c hc (Circle.exp t)) := by
  refine (ContMDiff.subtypeVal_comp_iff opens _).1 (contMDiff_iff_contDiff.2 ?_)
  rw [val_comp_circleAt_exp]
  exact contDiff_const.add
    ((Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).div_const _)

/-- The circle around `c` is a regular curve. -/
theorem mfderiv_circleAt_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => circleAt c hc (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (Subtype.val ∘ fun t : ℝ => circleAt c hc (Circle.exp t)) t = 0 := by
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_circleAt hc).mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  have hd : HasDerivAt (fun s : ℝ => c + Complex.exp (s * Complex.I) / 2)
      (Complex.exp (t * Complex.I) * Complex.I / 2) t :=
    (h1.cexp.div_const 2).const_add c
  rw [val_comp_circleAt_exp, mfderiv_eq_fderiv] at hcomp
  have h2 : deriv (fun s : ℝ => c + Complex.exp (s * Complex.I) / 2) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, hcomp]
    rfl
  rw [hd.deriv] at h2
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) two_ne_zero h2

/-- The circle of radius `1/2` around the puncture `c` is a small loop around it: it bounds the
disc of radius `1/2` around `c`, which contains no other puncture. -/
theorem isPeripheralLoopAround_circleAt :
    IsPeripheralLoopAround (range toSphere)ᶜ ((c : ℂ) : OnePoint ℂ)
      (toSphere '' range (circleAt c hc)) := by
  let e : ℂ → ℂ := fun w => c + w / 2
  have he : IsEmbedding e :=
    ((Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by norm_num)).trans (Homeomorph.addLeft c)).isEmbedding
  refine Surface.isPeripheralLoopAround_iff.2 ⟨?_, fun z => ((e (z : ℂ) : ℂ) : OnePoint ℂ),
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp (he.comp IsEmbedding.subtypeVal), ?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    have h1 : c + (z : ℂ) / 2 = c := OnePoint.coe_injective hz
    rw [add_eq_left] at h1
    exact div_ne_zero z.coe_ne_zero two_ne_zero h1
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨circleAt c hc ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hz⟩, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨⟨(z : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩, Circle.norm_coe z, rfl⟩
  · rw [compl_range_toSphere]
    ext x
    simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, rfl⟩, h⟩
      have hz : ‖(z : ℂ) / 2‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [mem_closedBall_zero_iff.1 z.2]
      simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false, e] at h ⊢
      rcases hc with rfl | rfl <;> rcases h with h | h
      · exact h
      · rw [zero_add] at h; rw [h] at hz; norm_num at hz
      · rw [eq_neg_of_add_eq_zero_right h] at hz; norm_num at hz
      · exact h
    · rintro rfl
      refine ⟨⟨⟨0, by simp⟩, by simp [e]⟩, ?_⟩
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

/-! ### Square roots of the coordinate along small loops -/

/-- Along a small loop around `0` the coordinate `z` has no continuous square root. -/
theorem not_hasSqrtOn_of_isPeripheralLoopAround_zero (γ : C(Circle, opens))
    (h : IsPeripheralLoopAround (range toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (toSphere '' range γ)) :
    ¬ HasSqrtOn (fun z : opens => (z : ℂ)) (range γ) := by
  let j : C(opens, PuncturedPlane.opens) :=
    ⟨fun z => ⟨(z : ℂ), coe_ne_zero z⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have hj : Function.Injective j := fun z w hzw =>
    Subtype.ext (congrArg (fun p : PuncturedPlane.opens => (p : ℂ)) hzw)
  have himg : PuncturedPlane.toSphere '' range (j.comp γ) = toSphere '' range γ := by
    rw [ContinuousMap.coe_comp, range_comp, image_image]
    rfl
  have hV : (range PuncturedPlane.toSphere)ᶜ ⊆ (range toSphere)ᶜ := by
    rw [compl_range_toSphere, PuncturedPlane.compl_range_toSphere]
    exact insert_subset_insert (subset_insert _ _)
  have h' : IsPeripheralLoopAround (range PuncturedPlane.toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (PuncturedPlane.toSphere '' range (j.comp γ)) := by
    rw [himg]
    obtain ⟨hvC, f, hf, hC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 h
    refine Surface.isPeripheralLoopAround_iff.2 ⟨hvC, f, hf, hC, Subset.antisymm ?_ ?_⟩
    · rw [← hfV]
      exact inter_subset_inter_right _ hV
    · rw [singleton_subset_iff]
      exact ⟨(hfV.symm ▸ mem_singleton _ : ((0 : ℂ) : OnePoint ℂ) ∈ range f ∩ _).1,
        PuncturedPlane.coe_zero_notMem_range_toSphere⟩
  intro hsq
  refine PuncturedPlane.not_hasSqrtOn_of_isPeripheralLoopAround (j.comp γ) h' ?_
  rw [ContinuousMap.coe_comp, range_comp]
  exact (hasSqrtOn_image_iff j.continuous.continuousOn hj.injOn (isCompact_range γ.continuous)
    fun _ _ => rfl).2 hsq

/-- Along a small loop around `1` the coordinate `z` has a continuous square root: it does not
vanish on the disc that the loop bounds. -/
theorem hasSqrtOn_of_isPeripheralLoopAround_one (γ : C(Circle, opens))
    (h : IsPeripheralLoopAround (range toSphere)ᶜ ((1 : ℂ) : OnePoint ℂ)
      (toSphere '' range γ)) :
    HasSqrtOn (fun z : opens => (z : ℂ)) (range γ) := by
  obtain ⟨-, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 h
  rw [compl_range_toSphere] at hfV
  have hinfty : ∀ z, f z ≠ OnePoint.infty := by
    intro z hz
    have h1 : (OnePoint.infty : OnePoint ℂ) ∈ ({((1 : ℂ) : OnePoint ℂ)} : Set _) :=
      hfV ▸ ⟨⟨z, hz⟩, Or.inr (Or.inr rfl)⟩
    exact OnePoint.infty_ne_coe _ h1
  choose F₀ hF₀ using fun z => OnePoint.ne_infty_iff_exists.1 (hinfty z)
  have hF₀c : Continuous F₀ := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    have e : ((↑) : ℂ → OnePoint ℂ) ∘ F₀ = f := funext hF₀
    rw [e]
    exact hf.continuous
  have hne : ∀ z, F₀ z ≠ 0 := by
    intro z hz
    have h1 : ((0 : ℂ) : OnePoint ℂ) ∈ ({((1 : ℂ) : OnePoint ℂ)} : Set _) :=
      hfV ▸ ⟨⟨z, by rw [← hF₀, hz]⟩, Or.inl rfl⟩
    exact zero_ne_one (OnePoint.coe_injective h1)
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1) := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let K : Set ↥(closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  have hK : IsCompact K :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
  have hsq : HasSqrtOn (fun w : ℂ => w) (F₀ '' K) :=
    hasSqrtOn_image (u := fun w : ℂ => w) continuous_id hF₀c hne hK fun z _ w _ hzw =>
      hf.injective (by rw [← hF₀, ← hF₀, hzw])
  have himg : F₀ '' K = Subtype.val '' range γ := by
    apply OnePoint.coe_injective.image_injective
    rw [image_image, image_image]
    simp only [hF₀]
    exact hfC
  rw [himg] at hsq
  exact (hasSqrtOn_image_iff continuous_subtype_val.continuousOn Subtype.val_injective.injOn
    (isCompact_range γ.continuous) fun _ _ => rfl).1 hsq

/-! ### The representation -/

section Rep

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens)

/-- **The representation by winding signs around `0`.**  At the parameter
`A = 1/2 + (√3/2) i` the class of a framed link acts on `ℂ` by `(-1) ^ k`, where `k` is the
number of components of the link along which the coordinate `z` has no continuous square
root. -/
def signRep : Skein.SkeinAlgebra o ℂ Skein.SixthRoot.unit →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp
    (Skein.SkeinAlgebra.sqrtSignChar o ℂ Skein.SixthRoot.unit (fun z : opens => (z : ℂ))
      continuous_subtype_val coe_ne_zero Skein.SixthRoot.unit_add_inv)

/-- The representation is irreducible: it has dimension one. -/
theorem isIrreducible_signRep :
    Representation.IsIrreducible
      (signRep o : Skein.SkeinAlgebra o ℂ Skein.SixthRoot.unit →* Module.End ℂ ℂ) :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- The class of a simple closed curve acts by the sign of the coordinate along it. -/
theorem signRep_curveClass_range (γ : C(Circle, opens)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (range γ)) =
      ((Skein.pieceSign (fun z : opens => (z : ℂ)) (range γ) : ℤ) : ℂ) •
        (1 : Module.End ℂ ℂ) := by
  unfold signRep
  rw [AlgHom.comp_apply, Skein.SkeinAlgebra.sqrtSignChar_curveClass_range o ℂ _ _ _ _ _ γ hinj
    hsm hreg (fun _ => isInteriorPoint _), Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- Small loops around the puncture `0` act by `-1`. -/
theorem signRep_curveClass_of_isPeripheralLoopAround_zero (γ : C(Circle, opens))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (h : IsPeripheralLoopAround (range toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (toSphere '' range γ)) :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (range γ)) =
      (-1 : ℂ) • (1 : Module.End ℂ ℂ) := by
  rw [signRep_curveClass_range o γ hinj hsm hreg,
    Skein.pieceSign_of_not_hasSqrtOn (not_hasSqrtOn_of_isPeripheralLoopAround_zero γ h)]
  norm_num

/-- Small loops around the puncture `1` act by `1`. -/
theorem signRep_curveClass_of_isPeripheralLoopAround_one (γ : C(Circle, opens))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (h : IsPeripheralLoopAround (range toSphere)ᶜ ((1 : ℂ) : OnePoint ℂ)
      (toSphere '' range γ)) :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (range γ)) =
      (1 : ℂ) • (1 : Module.End ℂ ℂ) := by
  rw [signRep_curveClass_range o γ hinj hsm hreg,
    Skein.pieceSign_of_hasSqrtOn (hasSqrtOn_of_isPeripheralLoopAround_one γ h), Int.cast_one]

end Rep

end Surface.TwicePuncturedPlane
