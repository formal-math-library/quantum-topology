import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.LatticeCusp
import Canon.Other.Proofs.Manifold.Hyperbolic.ComplexLength
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The bent lattice cusps

With parameter `c` the developing map of the bent cusp sends `(z, h)` to
`((exp (c z) - 1) / c, |exp (c z)| h)`, which for `c = 0` is the identity. For `c ≠ 0` the end is
that of a generalised surgery with complex lengths `c i` and `c`.
-/

noncomputable section

namespace Canon.LatticeCusp

open Canon UpperHalfSpace3 Topology
open scoped MatrixGroups unitInterval

lemma continuous_of_coordinates {X : Type} [TopologicalSpace X] {F : X → UpperHalfSpace3}
    (hb : Continuous fun x => (F x).base) (hh : Continuous fun x => (F x).height) :
    Continuous F := by
  refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- The function `(exp x - 1) / x`, completed at `0`. -/
def expSlope : ℂ → ℂ := dslope Complex.exp 0

lemma mul_expSlope (x : ℂ) : x * expSlope x = Complex.exp x - 1 := by
  simpa [expSlope] using sub_smul_dslope Complex.exp 0 x

lemma continuous_expSlope : Continuous expSlope :=
  continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.2 Complex.differentiable_exp.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).2 Complex.continuous_exp.continuousAt

/-- The bending of the horizontal plane, `(exp (c z) - 1) / c`. -/
def bendBase (c z : ℂ) : ℂ := z * expSlope (c * z)

lemma mul_bendBase (c z : ℂ) : c * bendBase c z = Complex.exp (c * z) - 1 := by
  rw [bendBase, ← mul_assoc, mul_expSlope]

lemma bendBase_zero (z : ℂ) : bendBase 0 z = z := by
  simp [bendBase, expSlope]

lemma bendBase_add (c z n : ℂ) :
    bendBase c (z + n) = Complex.exp (c * n) * bendBase c z + bendBase c n := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bendBase_zero]
  · refine mul_left_cancel₀ hc ?_
    rw [mul_add c (_ * _), mul_left_comm c, mul_bendBase, mul_bendBase, mul_bendBase, mul_add,
      Complex.exp_add]
    ring

lemma hasStrictDerivAt_bendBase (c z : ℂ) :
    HasStrictDerivAt (bendBase c) (Complex.exp (c * z)) z := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show bendBase 0 = id from funext bendBase_zero, zero_mul, Complex.exp_zero]
    exact hasStrictDerivAt_id z
  · have he : bendBase c = fun z => (Complex.exp (c * z) - 1) / c := funext fun z => by
      rw [eq_div_iff hc, mul_comm, mul_bendBase]
    rw [he]
    have h := ((((hasStrictDerivAt_id z).const_mul c).cexp).sub
      (hasStrictDerivAt_const z (1 : ℂ))).mul_const c⁻¹
    simpa [hc, div_eq_mul_inv] using h

/-- The developing map of the bent cusp. -/
def bend (c : ℂ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  ⟨bendBase c p.base, Real.exp (c * p.base).re * p.height, mul_pos (Real.exp_pos _) p.height_pos⟩

lemma continuous_bend : Continuous fun x : ℂ × UpperHalfSpace3 => bend x.1 x.2 := by
  have := continuous_base
  have := continuous_height
  have := continuous_expSlope
  refine continuous_of_coordinates ?_ ?_ <;> unfold bend bendBase <;> simp only <;> fun_prop

/-- Shearing of the coordinates of hyperbolic space. -/
def shear (c : ℂ) : UpperHalfSpace3 ≃ₜ ℂ × ↥(Set.Ioi (0 : ℝ)) where
  toFun p := (p.base, ⟨Real.exp (c * p.base).re * p.height,
    mul_pos (Real.exp_pos _) p.height_pos⟩)
  invFun x := ⟨x.1, Real.exp (-(c * x.1).re) * x.2, mul_pos (Real.exp_pos _) x.2.2⟩
  left_inv p := by ext1 <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [← mul_assoc, ← Real.exp_add]
  continuous_toFun := by
    have := continuous_base
    have := continuous_height
    fun_prop
  continuous_invFun := continuous_of_coordinates (by fun_prop) (by fun_prop)

theorem isLocalHomeomorph_bend (c : ℂ) : IsLocalHomeomorph (bend c) := by
  have h : IsLocalHomeomorph (Prod.map (bendBase c) (id : ↥(Set.Ioi (0 : ℝ)) → _)) := fun x =>
    let h := (hasStrictDerivAt_bendBase c x.1).hasStrictFDerivAt_equiv (Complex.exp_ne_zero _)
    ⟨(h.toOpenPartialHomeomorph (bendBase c)).prod (OpenPartialHomeomorph.refl _),
      ⟨h.mem_toOpenPartialHomeomorph_source, Set.mem_univ _⟩, rfl⟩
  have he : bend c = (shear 0).symm ∘ Prod.map (bendBase c) id ∘ shear c := funext fun p => by
    ext1 <;> simp [bend, shear]
  rw [he]
  exact (shear 0).symm.isLocalHomeomorph.comp (h.comp (shear c).isLocalHomeomorph)

/-- The holonomy of the translation by `n` in the bent cusp. -/
def bendIso (c n : ℂ) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  IsometryEquiv.constSMul (translationMatrix (bendBase c n) *
    dilationMatrix (Units.mk0 (Complex.exp (c * n / 2)) (Complex.exp_ne_zero _)))

lemma bendIso_apply (c n : ℂ) (p : UpperHalfSpace3) :
    (bendIso c n p).base = Complex.exp (c * n) * p.base + bendBase c n ∧
      (bendIso c n p).height = Real.exp (c * n).re * p.height := by
  have hp : bendIso c n p = translationMatrix (bendBase c n) •
      dilationMatrix (Units.mk0 (Complex.exp (c * n / 2)) (Complex.exp_ne_zero _)) • p :=
    mul_smul (translationMatrix (bendBase c n)) _ p
  have hb := dilationMatrix_smul_base p
    (Units.mk0 (Complex.exp (c * n / 2)) (Complex.exp_ne_zero _))
  have hh := dilationMatrix_smul_height p
    (Units.mk0 (Complex.exp (c * n / 2)) (Complex.exp_ne_zero _))
  rw [hp, translationMatrix_smul_base, translationMatrix_smul_height]
  simp only [Units.val_mk0] at hb hh
  refine ⟨(congrArg (· + bendBase c n) hb).trans ?_, hh.trans ?_⟩
  · rw [← Complex.exp_nat_mul]; congr 2; congr 1; push_cast; ring
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2
    simp
    ring

lemma bendIso_add (c a b : ℂ) : bendIso c (a + b) = bendIso c a * bendIso c b := by
  refine IsometryEquiv.ext fun p => ?_
  rw [IsometryEquiv.mul_apply]
  ext1
  · rw [(bendIso_apply _ _ _).1, (bendIso_apply _ _ _).1, (bendIso_apply _ _ _).1, add_comm a b,
      bendBase_add, mul_add c, Complex.exp_add]
    ring
  · rw [(bendIso_apply _ _ _).2, (bendIso_apply _ _ _).2, (bendIso_apply _ _ _).2, mul_add c,
      Complex.add_re, Real.exp_add]
    ring

lemma bendIso_zero (n : ℂ) (p : UpperHalfSpace3) :
    bendIso 0 n p = translationMatrix n • p := by
  ext1
  · rw [(bendIso_apply _ _ _).1]; simp [bendBase_zero]
  · rw [(bendIso_apply _ _ _).2]; simp

/-- For `c ≠ 0` the holonomy of the translation by `n` moves along one axis, of length `c n`. -/
lemma bendIso_eq_along {c : ℂ} (hc : c ≠ 0) (n : ℂ) :
    HasComplexLengthAlong (translationMatrix (-c⁻¹)) (bendIso c n) (c * n) := fun r w => by
  ext1
  · rw [(bendIso_apply _ _ _).1, translationMatrix_smul_base, translationMatrix_smul_base]
    simp only [axisCoordinates, Complex.exp_add]
    refine mul_left_cancel₀ hc ?_
    have := mul_bendBase c n
    have := mul_inv_cancel₀ hc
    grind
  · rw [(bendIso_apply _ _ _).2, translationMatrix_smul_height, translationMatrix_smul_height]
    simp only [axisCoordinates, Complex.add_re, Real.exp_add]
    ring

/-- The translation vector of an element of the lattice. -/
def vec (γ : lattice) : ℂ := (γ • (default : UpperHalfSpace3)).base

lemma vec_shift (m n : ℤ) : vec (shift m n) = ⟨m, n⟩ :=
  (base_shift_smul m n default).trans (zero_add _)

lemma base_lattice_smul (γ : lattice) (p : UpperHalfSpace3) :
    (γ • p).base = p.base + vec γ := by
  obtain ⟨m, n, rfl⟩ := exists_shift γ
  rw [base_shift_smul, vec_shift]

lemma vec_mul (γ δ : lattice) : vec (γ * δ) = vec γ + vec δ := by
  rw [vec, mul_smul, base_lattice_smul, add_comm]; rfl

lemma bend_add (c n : ℂ) (p q : UpperHalfSpace3) (hb : q.base = p.base + n)
    (hh : q.height = p.height) : bend c q = bendIso c n (bend c p) := by
  ext1
  · rw [(bendIso_apply _ _ _).1]
    simp [bend, hb, bendBase_add]
  · rw [(bendIso_apply _ _ _).2]
    simp [bend, hb, hh, mul_add, Real.exp_add]
    ring

/-- A set containing a horoball about `∞` gives a neighbourhood of the end of the lattice cusp. -/
lemma cuspRegion_mem_nhdsSet {S : Set UpperHalfSpace3} {h : ℝ} (hh : 0 < h)
    (hS : ∀ p, h < p.height → p ∈ S) :
    cuspRegion edge structureMap (fun _ => S) () ∈ 𝓝ˢ (Set.range (edge ())) := by
  refine mem_nhdsSet_iff_exists.2 ⟨{x | (x.2 : ℝ) < 1 / (1 + h)},
    isOpen_lt (by fun_prop) continuous_const, fun x ⟨y, hy⟩ => by
      subst hy; simp [edge]; linarith, fun x hx => ?_⟩
  rcases eq_or_lt_of_le x.2.2.1 with h0 | h0
  · exact Or.inl ⟨x.1, Prod.ext rfl (Subtype.ext h0)⟩
  · obtain ⟨p, hp⟩ := project_surjective ⟨x, h0⟩
    refine Or.inr ⟨⟨x, h0⟩, ⟨p, hS p ?_, ?_⟩, rfl⟩
    · have h1 : (1 : ℝ) / (1 + p.height) < 1 / (1 + h) := by
        rw [show (1 : ℝ) / (1 + p.height) = x.2 from congrArg (fun y : inner => (y.1.2 : ℝ)) hp]
        exact hx
      rw [one_div_lt_one_div (by linarith [p.height_pos]) (by linarith)] at h1
      linarith
    · rw [← hp, ← structureMap_symm_mk, Homeomorph.apply_symm_apply]

lemma linearIndependent_mul_I {c : ℂ} (hc : c ≠ 0) : LinearIndependent ℝ ![c * Complex.I, c] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h' : c * ((t : ℂ) + s * Complex.I) = 0 := by
    rw [← h]; simp [Complex.real_smul]; ring
  have := (mul_eq_zero.1 h').resolve_left hc
  simp [Complex.ext_iff] at this
  exact ⟨this.2, this.1⟩

lemma tanh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hr) (Real.cosh_pos r)

/-- The inverse developing map near the end of the bent cusp. -/
def endLift (c : ℂ) (x : ℝ × ℂ) : UpperHalfSpace3 :=
  ⟨(x.2 + Complex.log c + Real.log (Real.tanh x.1)) / c,
    Real.exp (-(Real.log ‖c‖ + Real.log (Real.sinh x.1))), Real.exp_pos _⟩

lemma bend_endLift {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    bend c (endLift c (r, w)) = translationMatrix (-c⁻¹) • axisCoordinates r w := by
  have ht : 0 < Real.tanh r := tanh_pos_of_pos hr
  have hs : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hz : c * ((w + Complex.log c + Real.log (Real.tanh r)) / c) =
      w + Complex.log c + Real.log (Real.tanh r) := mul_div_cancel₀ _ hc
  ext1
  · refine mul_left_cancel₀ hc ?_
    simp only [translationMatrix_smul_base, bend, endLift, axisCoordinates, mul_bendBase, hz,
      Complex.exp_add, Complex.exp_log hc, ← Complex.ofReal_exp, Real.exp_log ht]
    have := mul_inv_cancel₀ hc
    grind
  · simp only [translationMatrix_smul_height, bend, endLift, axisCoordinates, hz]
    simp only [Complex.add_re, Complex.log_re, Complex.ofReal_re, Real.exp_add, Real.exp_neg,
      Real.exp_log hn, Real.exp_log hs, Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos r
    rw [Real.exp_log (div_pos hs this)]
    field_simp

/-- The inverse developing map is continuous near the end. -/
lemma continuousOn_endLift {c : ℂ} (hc : c ≠ 0) :
    ContinuousOn (endLift c) (Set.Ioo 0 1 ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have ht : ∀ x : ↥(Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℂ)), Real.tanh x.1.1 ≠ 0 :=
    fun x => (tanh_pos_of_pos x.2.1.1).ne'
  have hs : ∀ x : ↥(Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℂ)), Real.sinh x.1.1 ≠ 0 :=
    fun x => (Real.sinh_pos_iff.2 x.2.1.1).ne'
  have htc : Continuous Real.tanh := by
    simp only [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  refine continuous_of_coordinates ?_ ?_ <;> simp only [endLift, Set.domRestrict_apply] <;>
    fun_prop (disch := assumption)

/-- Going round the meridian adds `c i`. -/
lemma endLift_add_meridian {c : ℂ} (hc : c ≠ 0) (r : ℝ) (w : ℂ) :
    endLift c (r, w + c * Complex.I) = shift 0 1 • endLift c (r, w) := by
  ext1
  · rw [base_shift_smul, show (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) = Complex.I by
      apply Complex.ext <;> simp]
    simp only [endLift]
    field_simp
    ring
  · rw [height_shift_smul]; rfl

/-- Going round the longitude adds `c`. -/
lemma endLift_add_longitude {c : ℂ} (hc : c ≠ 0) (r : ℝ) (w : ℂ) :
    endLift c (r, w + c) = shift 1 0 • endLift c (r, w) := by
  ext1
  · rw [base_shift_smul, show (⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = 1 by
      apply Complex.ext <;> simp]
    simp only [endLift]
    field_simp
    ring
  · rw [height_shift_smul]; rfl

/-- Near the end two lifts in one orbit differ by the lattice of `c i` and `c`. -/
lemma exists_of_endLift_mem_orbit {c : ℂ} (hc : c ≠ 0) : ∀ x ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ,
    ∀ y ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ, endLift c x ∈ MulAction.orbit lattice (endLift c y) →
      ∃ j k : ℤ, x = (y.1, y.2 + j * (c * Complex.I) + k * c) := by
  rintro ⟨r, w⟩ hx ⟨r', w'⟩ hy ⟨γ, hγ⟩
  obtain ⟨j, k, rfl⟩ := exists_shift γ
  have hh := congrArg (·.height) hγ
  have hb := congrArg (·.base) hγ
  simp only [height_shift_smul, endLift, Real.exp_eq_exp, neg_inj, add_right_inj] at hh
  have hrr : r' = r := Real.sinh_injective (Real.log_injOn_pos
    (Real.sinh_pos_iff.2 hy.1.1) (Real.sinh_pos_iff.2 hx.1.1) hh)
  subst hrr
  simp only [base_shift_smul, endLift] at hb
  refine ⟨k, j, Prod.ext rfl ?_⟩
  rw [show (⟨(j : ℝ), (k : ℝ)⟩ : ℂ) = j + k * Complex.I by apply Complex.ext <;> simp] at hb
  field_simp at hb
  show w = w' + k * (c * Complex.I) + j * c
  linear_combination -hb

/-- The lifts fill a neighbourhood of the end. -/
lemma cuspRegion_endLift_mem_nhdsSet {c : ℂ} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) :
    cuspRegion edge structureMap (fun _ => endLift c '' (Set.Ioo (0 : ℝ) R ×ˢ Set.univ)) () ∈
      𝓝ˢ (Set.range (edge ())) := by
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hh : 0 < 1 / (‖c‖ * Real.sinh R) := by
    have := Real.sinh_pos_iff.2 hR; positivity
  refine cuspRegion_mem_nhdsSet hh fun p hp => ?_
  set r := Real.arsinh (1 / (‖c‖ * p.height)) with hr
  have hp' := p.height_pos
  have hs : Real.sinh r = 1 / (‖c‖ * p.height) := Real.sinh_arsinh _
  have hr1 : r < R := by
    rw [← Real.sinh_lt_sinh, hs, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by have := Real.sinh_pos_iff.2 hR; positivity)] at hp
    nlinarith
  have hr0 : 0 < r := Real.arsinh_pos_iff.2 (by positivity)
  refine ⟨(r, c * p.base - Complex.log c - Real.log (Real.tanh r)), ⟨⟨hr0, hr1⟩, Set.mem_univ _⟩,
    ?_⟩
  ext1
  · simp only [endLift]
    field_simp
    ring
  · simp only [endLift, hs, Real.exp_neg, Real.exp_add, Real.exp_log hn,
      Real.exp_log (show 0 < 1 / (‖c‖ * p.height) by positivity)]
    field_simp

end Canon.LatticeCusp

end
