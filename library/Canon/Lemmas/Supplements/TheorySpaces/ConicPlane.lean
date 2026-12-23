import Canon.Lemmas.FurtherProofs.ReflectionComparison.BallExtension
import Canon.Lemmas.FurtherProofs.ReflectionComparison.HopfLoop
import Canon.Lemmas.StableHomotopy.ThomLine

/-!
# The Hopf map in the Thom space of the complements of lines

A point `[z]` of the complex projective plane off the conic `z · z = 0` is `[x + i y]` for
orthogonal real vectors with `|y| < |x| = 1`, which are unique up to a common sign. So
`[z] ↦ [x, y × x]` is a map of the plane to the Thom space of the complements of the lines of `ℝ³`,
which takes the conic to the base point. A projective line that touches the conic is homotopic there
to the disc over one line. The Hopf map to the projective line is homotopic to a constant map in the
plane, and so it is in the Thom space.

## Main results

* `Supplements.TheorySpaces.Conic.exists_planeMap`: the map of the projective plane.
* `Supplements.TheorySpaces.Conic.homotopyGroupMap_hopfLoop_eq_one_of_neg`: a group with an
  element over `-1` and a map of the sphere to its space give a Thom spectrum in which the class of
  the Hopf map is trivial.
-/

open StiefelThom Topology Matrix Kirby
open scoped unitInterval ComplexConjugate

noncomputable section

namespace Supplements.TheorySpaces.Conic

open FurtherProofs.ReflectionComparison

/-- The vectors of `ℝ² ⊕ ℝ`. -/
abbrev Vec : Type :=
  Fin 2 ⊕ Fin 1 → ℝ

/-- The vector with the given coordinates. -/
def vec (a b c : ℝ) : Vec :=
  Sum.elim ![a, b] ![c]

/-- A vector is given by its coordinates. -/
theorem vec_eta (x : Vec) : vec (x (.inl 0)) (x (.inl 1)) (x (.inr 0)) = x := by
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

/-- The scalar product in coordinates. -/
theorem dot_eq (x y : Vec) : x ⬝ᵥ y =
    x (.inl 0) * y (.inl 0) + x (.inl 1) * y (.inl 1) + x (.inr 0) * y (.inr 0) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- The square of the length is not negative. -/
theorem dot_self_nonneg (x : Vec) : 0 ≤ x ⬝ᵥ x := by
  rw [dot_eq]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- A vector with continuous coordinates is continuous. -/
theorem continuous_vec {Z : Type*} [TopologicalSpace Z] {a b c : Z → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun z => vec (a z) (b z) (c z) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i <;> fin_cases i
  exacts [ha, hb, hc]

/-- The cross product `y × x`. -/
def cross (y x : Vec) : Vec :=
  vec (y (.inl 1) * x (.inr 0) - y (.inr 0) * x (.inl 1))
    (y (.inr 0) * x (.inl 0) - y (.inl 0) * x (.inr 0))
    (y (.inl 0) * x (.inl 1) - y (.inl 1) * x (.inl 0))

/-- The cross product is orthogonal to the second factor. -/
theorem dot_cross (x y : Vec) : x ⬝ᵥ cross y x = 0 := by
  rw [dot_eq]
  change x (.inl 0) * (y (.inl 1) * x (.inr 0) - y (.inr 0) * x (.inl 1)) +
    x (.inl 1) * (y (.inr 0) * x (.inl 0) - y (.inl 0) * x (.inr 0)) +
    x (.inr 0) * (y (.inl 0) * x (.inl 1) - y (.inl 1) * x (.inl 0)) = 0
  ring

/-- The length of the cross product. -/
theorem cross_dot_cross (x y : Vec) :
    cross y x ⬝ᵥ cross y x = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  rw [dot_eq, dot_eq, dot_eq, dot_eq]
  change (y (.inl 1) * x (.inr 0) - y (.inr 0) * x (.inl 1)) *
      (y (.inl 1) * x (.inr 0) - y (.inr 0) * x (.inl 1)) +
    (y (.inr 0) * x (.inl 0) - y (.inl 0) * x (.inr 0)) *
      (y (.inr 0) * x (.inl 0) - y (.inl 0) * x (.inr 0)) +
    (y (.inl 0) * x (.inl 1) - y (.inl 1) * x (.inl 0)) *
      (y (.inl 0) * x (.inl 1) - y (.inl 1) * x (.inl 0)) = _
  ring

/-- The unit vectors. -/
abbrev UnitVec : Type :=
  {x : Vec // x ⬝ᵥ x = 1}

variable {P : Type}

/-- The point of the disc bundle given by a unit vector, the frame, and a vector that is orthogonal
to it. -/
def lineDisc (e : UnitVec → P) (x v : Vec) (hx : x ⬝ᵥ x = 1) (hxv : x ⬝ᵥ v = 0)
    (hv : v ⬝ᵥ v ≤ 1) : Disc P true 2 1 1 :=
  ⟨(e ⟨x, hx⟩, Matrix.of fun i _ => x i, v), by
    ext i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    exact hx, fun _ => funext fun _ => hxv, hv⟩

/-- The point depends continuously on the two vectors. -/
theorem continuous_lineDisc [TopologicalSpace P] {e : UnitVec → P} (he : Continuous e) {Z : Type*}
    [TopologicalSpace Z] {x v : Z → Vec} (hx : ∀ z, x z ⬝ᵥ x z = 1) (hxv : ∀ z, x z ⬝ᵥ v z = 0)
    (hv : ∀ z, v z ⬝ᵥ v z ≤ 1) (hxc : Continuous x) (hvc : Continuous v) :
    Continuous fun z => lineDisc e (x z) (v z) (hx z) (hxv z) (hv z) := by
  refine Continuous.subtype_mk ((he.comp (hxc.subtype_mk hx)).prodMk
    (Continuous.prodMk ?_ hvc)) _
  exact continuous_pi fun i => continuous_pi fun _ => (continuous_apply i).comp hxc

/-- The point depends only on the two vectors. -/
theorem lineDisc_congr (e : UnitVec → P) {x v x' v' : Vec} (hx : x ⬝ᵥ x = 1) (hxv : x ⬝ᵥ v = 0)
    (hv : v ⬝ᵥ v ≤ 1) (hx' : x' ⬝ᵥ x' = 1) (hxv' : x' ⬝ᵥ v' = 0) (hv' : v' ⬝ᵥ v' ≤ 1)
    (h : x = x') (h' : v = v') : lineDisc e x v hx hxv hv = lineDisc e x' v' hx' hxv' hv' := by
  subst h h'
  rfl

/-! ### The pairs of orthogonal vectors cover the projective plane -/

/-- The pairs `(x, y)` of orthogonal vectors with `|x| = 1` and `|y| ≤ 1`. -/
def Pairs : Type :=
  {p : Vec × Vec // p.1 ⬝ᵥ p.1 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 ∧ p.2 ⬝ᵥ p.2 ≤ 1}

instance : TopologicalSpace Pairs :=
  instTopologicalSpaceSubtype

/-- The coordinates of a vector of length at most one. -/
theorem abs_le_one_of_dot_le {x : Vec} (h : x ⬝ᵥ x ≤ 1) (i : Fin 2 ⊕ Fin 1) : |x i| ≤ 1 := by
  rw [dot_eq] at h
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  have h0 := mul_self_nonneg (x (.inl 0))
  have h1 := mul_self_nonneg (x (.inl 1))
  have h2 := mul_self_nonneg (x (.inr 0))
  rcases i with i | i <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

instance : CompactSpace Pairs := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have h1 : Continuous fun p : Vec × Vec => p.1 ⬝ᵥ p.1 := by
      simp only [dot_eq]
      fun_prop
    have h2 : Continuous fun p : Vec × Vec => p.1 ⬝ᵥ p.2 := by
      simp only [dot_eq]
      fun_prop
    have h3 : Continuous fun p : Vec × Vec => p.2 ⬝ᵥ p.2 := by
      simp only [dot_eq]
      fun_prop
    exact (isClosed_eq h1 continuous_const).inter ((isClosed_eq h2 continuous_const).inter
      (isClosed_le h3 continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Vec × Vec)) (r := 1)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_of_dot_le hp.1.le i,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_of_dot_le hp.2.2 i⟩

/-- The homogeneous coordinates of the point `x + i y`, in which the isotropic vector
`(-1, i, 0)` is the second coordinate vector. -/
def coords (x y : Vec) : Fin 3 → ℂ :=
  ![⟨x (.inr 0), y (.inr 0)⟩, ⟨(y (.inl 1) - x (.inl 0)) / 2, -(x (.inl 1) + y (.inl 0)) / 2⟩,
    ⟨(x (.inl 0) + y (.inl 1)) / 2, (y (.inl 0) - x (.inl 1)) / 2⟩]

/-- The real part of the vector with the given coordinates. -/
def rePart (z : Fin 3 → ℂ) : Vec :=
  vec ((z 2).re - (z 1).re) (-((z 1).im + (z 2).im)) (z 0).re

/-- The imaginary part of the vector with the given coordinates. -/
def imPart (z : Fin 3 → ℂ) : Vec :=
  vec ((z 2).im - (z 1).im) ((z 1).re + (z 2).re) (z 0).im

/-- The parts determine the coordinates. -/
theorem coords_parts (z : Fin 3 → ℂ) : coords (rePart z) (imPart z) = z := by
  funext i
  fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [coords, rePart, imPart, vec] <;> ring

/-- The real part of the point `x + i y`. -/
theorem rePart_coords (x y : Vec) : rePart (coords x y) = x := by
  refine Eq.trans ?_ (vec_eta x)
  simp only [rePart, coords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1 <;> ring

/-- The imaginary part of the point `x + i y`. -/
theorem imPart_coords (x y : Vec) : imPart (coords x y) = y := by
  refine Eq.trans ?_ (vec_eta y)
  simp only [imPart, coords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1 <;> ring

/-- The real part of a multiple. -/
theorem rePart_smul (l : ℂ) (z : Fin 3 → ℂ) :
    rePart (l • z) = l.re • rePart z - l.im • imPart z := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [rePart, imPart, vec] <;> ring

/-- The imaginary part of a multiple. -/
theorem imPart_smul (l : ℂ) (z : Fin 3 → ℂ) :
    imPart (l • z) = l.re • imPart z + l.im • rePart z := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [rePart, imPart, vec] <;> ring

/-- The homogeneous coordinates are not all zero. -/
theorem coords_ne_zero {x : Vec} (hx : x ⬝ᵥ x = 1) (y : Vec) : coords x y ≠ 0 := fun h => by
  have h1 := rePart_coords x y
  rw [h] at h1
  have h2 : rePart 0 = 0 := by
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [rePart, vec]
  rw [← h1, h2, zero_dotProduct] at hx
  exact zero_ne_one hx

/-- The point `[x + i y]` of the projective plane. -/
def planePoint (p : Pairs) : ProjectivePlane :=
  .mk ⟨coords p.1.1 p.1.2, coords_ne_zero p.2.1 _⟩

/-- The homogeneous coordinates depend continuously on the two vectors. -/
theorem continuous_coords {Z : Type*} [TopologicalSpace Z] {x y : Z → Vec} (hx : Continuous x)
    (hy : Continuous y) : Continuous fun z => coords (x z) (y z) := by
  have hx' (i) : Continuous fun z => x z i := (continuous_apply i).comp hx
  have hy' (i) : Continuous fun z => y z i := (continuous_apply i).comp hy
  have hc {a b : Z → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous fun z => (⟨a z, b z⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hc (hx' _) (hy' _)
  · exact hc (((hy' _).sub (hx' _)).div_const _) (((hx' _).add (hy' _)).neg.div_const _)
  · exact hc (((hx' _).add (hy' _)).div_const _) (((hy' _).sub (hx' _)).div_const _)

/-- The point of the plane depends continuously on the pair. -/
theorem continuous_planePoint : Continuous planePoint :=
  ProjectivePlane.continuous_mk.comp (Continuous.subtype_mk (continuous_coords
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)) _)

/-- Every point is `[x + i y]` for orthogonal vectors: a number of norm one makes the square of the
vector real and nonnegative. -/
theorem surjective_planePoint : Function.Surjective planePoint := by
  intro q
  obtain ⟨z, rfl⟩ := ProjectivePlane.surjective_mk q
  -- the square of the vector
  let Q : ℂ := z.1 0 ^ 2 - 4 * z.1 1 * z.1 2
  obtain ⟨u, hu, hQ⟩ : ∃ u : ℂ, u ≠ 0 ∧ ∃ r : ℝ, 0 ≤ r ∧ u ^ 2 * Q = r := by
    by_cases h : Q = 0
    · exact ⟨1, one_ne_zero, 0, le_rfl, by rw [h, mul_zero, Complex.ofReal_zero]⟩
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq Q⁻¹ (n := 2) two_pos
      refine ⟨u, fun h0 => inv_ne_zero h (hu.symm.trans (by rw [h0, zero_pow two_ne_zero])), 1,
        zero_le_one, by rw [hu, inv_mul_cancel₀ h, Complex.ofReal_one]⟩
  obtain ⟨r, hr, hQ⟩ := hQ
  let x := rePart (u • z.1)
  let y := imPart (u • z.1)
  have hxy : coords x y = u • z.1 := coords_parts _
  have hre : x ⬝ᵥ x - y ⬝ᵥ y = r := by
    have h := congrArg Complex.re hQ
    rw [Complex.ofReal_re] at h
    rw [← h, dot_eq, dot_eq]
    simp only [x, y, rePart, imPart, vec, Q, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, pow_two,
      Complex.sub_re, Complex.sub_im, Matrix.cons_val_fin_one, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have him : x ⬝ᵥ y = 0 := by
    have h := congrArg Complex.im hQ
    rw [Complex.ofReal_im] at h
    rw [dot_eq]
    simp only [x, y, rePart, imPart, vec, Q, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, pow_two,
      Complex.sub_re, Complex.sub_im, Matrix.cons_val_fin_one, Complex.re_ofNat,
      Complex.im_ofNat] at h ⊢
    linear_combination h / 2
  have hy0 := dot_self_nonneg y
  have hx : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    have h1 : x = 0 := dotProduct_self_eq_zero.1 h.symm
    have h2 : y = 0 := dotProduct_self_eq_zero.1 (by linarith)
    rw [h1, h2] at hxy
    refine smul_ne_zero hu z.2 (hxy.symm.trans ?_)
    funext i
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [coords]
  let N := √(x ⬝ᵥ x)
  have hN : N * N = x ⬝ᵥ x := Real.mul_self_sqrt hx.le
  have hN0 : N ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hd (a b : Vec) : (N⁻¹ • a) ⬝ᵥ (N⁻¹ • b) = (a ⬝ᵥ b) / (x ⬝ᵥ x) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hN,
      inv_mul_eq_div]
  refine ⟨⟨(N⁻¹ • x, N⁻¹ • y), ?_, ?_, ?_⟩, ProjectivePlane.mk_eq_mk_iff.2
    ⟨((N⁻¹ : ℝ) : ℂ) * u, ?_⟩⟩
  · exact (hd x x).trans (div_self hx.ne')
  · exact (hd x y).trans (by rw [him, zero_div])
  · exact (hd y y).trans_le ((div_le_one hx).2 (by linarith))
  · change _ = coords (N⁻¹ • x) (N⁻¹ • y)
    rw [mul_smul, ← hxy]
    funext i
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [coords] <;> ring

/-! ### The map to the Thom space -/

section Space

variable {Γ : Type} [Group Γ] [MulAction Γ P] [TopologicalSpace P]
  (ρ : Γ →* orthogonalGroup (Fin 1) ℝ) (e : C(UnitVec, P))

/-- The point `[e x, x, y × x]` of the Thom space. -/
def pairMap (p : Pairs) : Space ρ P true 1 2 :=
  Space.mk ρ (lineDisc e p.1.1 (cross p.1.2 p.1.1) p.2.1 (dot_cross _ _) (by
    rw [cross_dot_cross, p.2.1, p.2.2.1, one_mul, zero_pow two_ne_zero, sub_zero]
    exact p.2.2.2))

/-- The cross product is continuous. -/
theorem continuous_cross {Z : Type*} [TopologicalSpace Z] {x y : Z → Vec} (hx : Continuous x)
    (hy : Continuous y) : Continuous fun z => cross (y z) (x z) := by
  have hx' (i) : Continuous fun z => x z i := (continuous_apply i).comp hx
  have hy' (i) : Continuous fun z => y z i := (continuous_apply i).comp hy
  exact continuous_vec (((hy' _).mul (hx' _)).sub ((hy' _).mul (hx' _)))
    (((hy' _).mul (hx' _)).sub ((hy' _).mul (hx' _)))
    (((hy' _).mul (hx' _)).sub ((hy' _).mul (hx' _)))

/-- The point of the Thom space depends continuously on the two vectors. -/
theorem continuous_mk_lineDisc {Z : Type*} [TopologicalSpace Z] {x v : Z → Vec}
    (hx : ∀ z, x z ⬝ᵥ x z = 1) (hxv : ∀ z, x z ⬝ᵥ v z = 0) (hv : ∀ z, v z ⬝ᵥ v z ≤ 1)
    (hxc : Continuous x) (hvc : Continuous v) :
    Continuous fun z => Space.mk ρ (lineDisc e (x z) (v z) (hx z) (hxv z) (hv z)) :=
  (continuous_quotient_mk'.comp continuous_inl).comp
    (continuous_lineDisc e.continuous hx hxv hv hxc hvc)

/-- The point of the Thom space depends continuously on the pair. -/
theorem continuous_pairMap : Continuous (pairMap ρ e) :=
  continuous_mk_lineDisc ρ e _ _ _ (continuous_fst.comp continuous_subtype_val)
    (continuous_cross (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val))

variable {ρ e}

/-- The conic goes to the base point. -/
theorem pairMap_eq_base {p : Pairs} (h : p.1.2 ⬝ᵥ p.1.2 = 1) : pairMap ρ e p = Space.base ρ := by
  refine Space.mk_eq_base ?_
  change cross p.1.2 p.1.1 ⬝ᵥ cross p.1.2 p.1.1 = 1
  rw [cross_dot_cross, p.2.1, p.2.2.1, h, one_mul, zero_pow two_ne_zero, sub_zero]

/-- If an element of the group reverses the frames, the point depends only on the point of the
projective plane. -/
theorem pairMap_eq_of_planePoint_eq {g : Γ} (hg : (ρ g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = -1)
    (he : ∀ x y : UnitVec, x.1 = -y.1 → e x = g • e y) {p p' : Pairs}
    (h : planePoint p = planePoint p') : pairMap ρ e p = pairMap ρ e p' := by
  obtain ⟨⟨x, y⟩, hx, hxy, hy⟩ := p
  obtain ⟨⟨x', y'⟩, hx', hxy', hy'⟩ := p'
  obtain ⟨l, hl⟩ := ProjectivePlane.mk_eq_mk_iff.1 h
  dsimp only at hx hxy hy hx' hxy' hy'
  have hl' : l • coords x' y' = coords x y := hl
  have h1 : x = l.re • x' - l.im • y' := by
    have h2 := congrArg rePart hl'
    rw [rePart_smul, rePart_coords, rePart_coords, imPart_coords] at h2
    exact h2.symm
  have h2 : y = l.re • y' + l.im • x' := by
    have h2 := congrArg imPart hl'
    rw [imPart_smul, imPart_coords, rePart_coords, imPart_coords] at h2
    exact h2.symm
  have hyx' : y' ⬝ᵥ x' = 0 := (dotProduct_comm _ _).trans hxy'
  have e1 : l.re * l.re + l.im * l.im * (y' ⬝ᵥ y') = 1 := by
    rw [h1] at hx
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx',
      hxy', hyx'] at hx
    linear_combination hx
  have e2 : l.re * l.im * (1 - y' ⬝ᵥ y') = 0 := by
    rw [h1, h2] at hxy
    simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx',
      hxy', hyx'] at hxy
    linear_combination hxy
  have e3 : y ⬝ᵥ y = l.re * l.re * (y' ⬝ᵥ y') + l.im * l.im := by
    rw [h2]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx',
      hxy', hyx']
    ring
  by_cases h3 : y' ⬝ᵥ y' = 1
  · rw [h3] at e1 e3
    exact (pairMap_eq_base (p := ⟨(x, y), hx, hxy, hy⟩) (by
      change y ⬝ᵥ y = 1
      linarith)).trans (pairMap_eq_base (p := ⟨(x', y'), hx', hxy', hy'⟩) h3).symm
  have h4 : l.im = 0 := by
    rcases mul_eq_zero.1 e2 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · rw [h6] at e1 e3
        have h7 : l.im * l.im ≤ 1 := by linarith
        have h8 := mul_le_mul_of_nonneg_right h7 (dot_self_nonneg y')
        exact absurd (le_antisymm hy' (by linarith)) h3
      · exact h6
    · exact absurd (by linarith) h3
  rw [h4] at h1 h2 e1
  rw [zero_smul, sub_zero] at h1
  rw [zero_smul, add_zero] at h2
  rcases mul_self_eq_one_iff.1 (by linarith : l.re * l.re = 1) with h5 | h5
  · rw [h5, one_smul] at h1 h2
    subst h1 h2
    rfl
  · rw [h5, neg_one_smul] at h1 h2
    refine Eq.trans (congrArg (Space.mk ρ) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))))
      (Space.mk_smul g _)
    · exact he ⟨x, hx⟩ ⟨x', hx'⟩ h1
    · change (Matrix.of fun i _ => x i : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ) =
        (Matrix.of fun i _ => x' i) * (ρ g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ)
      rw [hg, h1, Matrix.mul_neg, Matrix.mul_one]
      rfl
    · change cross y x = cross y' x'
      rw [h1, h2]
      simp [cross]

/-- The map of the projective plane to the Thom space. -/
theorem exists_planeMap {g : Γ} (hg : (ρ g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = -1)
    (he : ∀ x y : UnitVec, x.1 = -y.1 → e x = g • e y) :
    ∃ F : C(ProjectivePlane, Space ρ P true 1 2), ∀ p, F (planePoint p) = pairMap ρ e p := by
  have hq : IsQuotientMap (⟨planePoint, continuous_planePoint⟩ : C(Pairs, ProjectivePlane)) :=
    continuous_planePoint.isClosedMap.isQuotientMap continuous_planePoint surjective_planePoint
  have hf : Function.FactorsThrough (⟨pairMap ρ e, continuous_pairMap ρ e⟩ : C(Pairs, _))
      (⟨planePoint, continuous_planePoint⟩ : C(Pairs, ProjectivePlane)) := fun _ _ h =>
    pairMap_eq_of_planePoint_eq hg he h
  exact ⟨hq.lift _ hf, fun p => DFunLike.congr_fun (hq.lift_comp _ hf) p⟩

/-- The vectors of the frame, between the last coordinate vector and that of the projective line. -/
def tiltFrame (s : ℝ) (w : ℂ) : Vec :=
  vec (-(s * w.re)) (-(s * w.im)) √(1 - s ^ 2 * Complex.normSq w)

/-- The vectors orthogonal to them. -/
def tiltVec (s : ℝ) (w : ℂ) : Vec :=
  vec (√(1 - s ^ 2 * Complex.normSq w) * w.re) (√(1 - s ^ 2 * Complex.normSq w) * w.im)
    (s * Complex.normSq w)

/-- The square of the last coordinate of the tilted frame. -/
theorem sqrt_tilt_mul_self (s : I) {w : ℂ} (hw : Complex.normSq w ≤ 1) :
    √(1 - (s : ℝ) ^ 2 * Complex.normSq w) * √(1 - (s : ℝ) ^ 2 * Complex.normSq w) =
      1 - (s : ℝ) ^ 2 * Complex.normSq w :=
  Real.mul_self_sqrt (sub_nonneg.2 (mul_le_one₀ (pow_le_one₀ s.2.1 s.2.2) (Complex.normSq_nonneg w)
    hw))

/-- The tilted frame has length one. -/
theorem tiltFrame_dot (s : I) {w : ℂ} (hw : Complex.normSq w ≤ 1) :
    tiltFrame s w ⬝ᵥ tiltFrame s w = 1 := by
  rw [dot_eq]
  change -((s : ℝ) * w.re) * -((s : ℝ) * w.re) + -((s : ℝ) * w.im) * -((s : ℝ) * w.im) +
    √(1 - (s : ℝ) ^ 2 * Complex.normSq w) * √(1 - (s : ℝ) ^ 2 * Complex.normSq w) = 1
  rw [sqrt_tilt_mul_self s hw, Complex.normSq_apply]
  ring

/-- The two vectors are orthogonal. -/
theorem tiltFrame_dot_tiltVec (s : ℝ) (w : ℂ) : tiltFrame s w ⬝ᵥ tiltVec s w = 0 := by
  rw [dot_eq]
  change -(s * w.re) * (√(1 - s ^ 2 * Complex.normSq w) * w.re) +
    -(s * w.im) * (√(1 - s ^ 2 * Complex.normSq w) * w.im) +
    √(1 - s ^ 2 * Complex.normSq w) * (s * Complex.normSq w) = 0
  generalize √(1 - s ^ 2 * Complex.normSq w) = r
  rw [Complex.normSq_apply]
  ring

/-- The length of the second vector. -/
theorem tiltVec_dot (s : I) {w : ℂ} (hw : Complex.normSq w ≤ 1) :
    tiltVec s w ⬝ᵥ tiltVec s w = Complex.normSq w := by
  rw [dot_eq]
  change √(1 - (s : ℝ) ^ 2 * Complex.normSq w) * w.re *
      (√(1 - (s : ℝ) ^ 2 * Complex.normSq w) * w.re) +
    √(1 - (s : ℝ) ^ 2 * Complex.normSq w) * w.im *
      (√(1 - (s : ℝ) ^ 2 * Complex.normSq w) * w.im) +
    (s : ℝ) * Complex.normSq w * ((s : ℝ) * Complex.normSq w) = _
  have h := sqrt_tilt_mul_self s hw
  have h1 := Complex.normSq_apply w
  linear_combination (w.re * w.re + w.im * w.im) * h -
    (1 - (s : ℝ) ^ 2 * Complex.normSq w) * h1

variable (e) in
/-- The point of the disc bundle over the frame between the two. -/
def tiltDisc (s : I) (w : ℂ) (hw : Complex.normSq w ≤ 1) : Disc P true 2 1 1 :=
  lineDisc e (tiltFrame s w) (tiltVec s w) (tiltFrame_dot s hw) (tiltFrame_dot_tiltVec s w)
    ((tiltVec_dot s hw).trans_le hw)

/-- The boundary of the disc goes to the base point. -/
theorem mk_tiltDisc_eq_base {s : I} {w : ℂ} (hw : Complex.normSq w = 1) :
    Space.mk ρ (tiltDisc e s w hw.le) = Space.base ρ :=
  Space.mk_eq_base ((tiltVec_dot s hw.le).trans hw)

variable (ρ e) in
/-- The map of the second space of the sphere spectrum to the Thom space with the tilted frames. -/
def tiltMap (s : I) : pointThom.space 2 → Space ρ P true 1 2 :=
  Quotient.lift (Sum.elim (fun x => Space.mk ρ (tiltDisc e s (toComplex x.1.2.2)
    ((normSq_toComplex _).trans_le x.2.2.2))) fun _ => Space.base ρ) (by
    rintro (x | u) (y | v) (⟨h, h'⟩ | ⟨γ, h⟩)
    · exact (mk_tiltDisc_eq_base ((normSq_toComplex _).trans h)).trans
        (mk_tiltDisc_eq_base ((normSq_toComplex _).trans h')).symm
    · exact (congrArg (Sum.elim (fun x => Space.mk ρ (tiltDisc e s (toComplex x.1.2.2)
        ((normSq_toComplex _).trans_le x.2.2.2))) fun _ => Space.base ρ) h :)
    · exact mk_tiltDisc_eq_base ((normSq_toComplex _).trans h)
    · exact absurd h (by simp)
    · exact (mk_tiltDisc_eq_base ((normSq_toComplex _).trans h')).symm
    · exact absurd h (by simp)
    · rfl
    · rfl)

/-- The map is continuous in the tilt and the point. -/
theorem continuous_tiltMap :
    Continuous fun z : I × pointThom.space 2 => tiltMap ρ e z.1 z.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  have hs : Continuous fun z : I × Disc Unit true 2 0 0 => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hv (i) : Continuous fun z : I × Disc Unit true 2 0 0 => z.2.1.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hw : Continuous fun z : I × Disc Unit true 2 0 0 => toComplex z.2.1.2.2 :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hv _).prodMk (hv _))
  have hr := Complex.continuous_re.comp hw
  have hi := Complex.continuous_im.comp hw
  have hn := Complex.continuous_normSq.comp hw
  have hq : Continuous fun z : I × Disc Unit true 2 0 0 =>
      √(1 - (z.1 : ℝ) ^ 2 * Complex.normSq (toComplex z.2.1.2.2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ((hs.pow 2).mul hn))
  have h : Continuous fun z : I × Disc Unit true 2 0 0 =>
      Space.mk ρ (tiltDisc e z.1 (toComplex z.2.1.2.2) ((normSq_toComplex _).trans_le z.2.2.2.2)) :=
    continuous_mk_lineDisc ρ e _ _ _
      (continuous_vec (hs.mul hr).neg (hs.mul hi).neg hq)
      (continuous_vec (hq.mul hr) (hq.mul hi) (hs.mul hn))
  have h' : Continuous (Sum.elim (fun z : I × Disc Unit true 2 0 0 =>
      Space.mk ρ (tiltDisc e z.1 (toComplex z.2.1.2.2) ((normSq_toComplex _).trans_le z.2.2.2.2)))
      (fun _ : I × Unit => Space.base ρ) ∘
        (Homeomorph.prodSumDistrib : I × (Disc Unit true 2 0 0 ⊕ Unit) ≃ₜ _)) :=
    (h.sumElim continuous_const).comp (Homeomorph.continuous _)
  refine h'.congr ?_
  rintro ⟨t, x | u⟩ <;> rfl

/-- The tilted frames of the projective line. -/
theorem tiltMap_one {F : C(ProjectivePlane, Space ρ P true 1 2)}
    (hF : ∀ p, F (planePoint p) = pairMap ρ e p) (z : pointThom.space 2) :
    tiltMap ρ e 1 z = F (lineMap z) := by
  have h (w : ℂ) (hw : Complex.normSq w ≤ 1) : Space.mk ρ (tiltDisc e 1 w hw) =
      F (.mk ⟨lineVec w, lineVec_ne_zero hw⟩) := by
    let p : Pairs := ⟨(tiltFrame ((1 : I) : ℝ) w, vec (-w.im) w.re 0), tiltFrame_dot 1 hw, by
      rw [dot_eq]
      change -(1 * w.re) * -w.im + -(1 * w.im) * w.re + _ * 0 = 0
      ring, by
      rw [dot_eq]
      change -w.im * -w.im + w.re * w.re + 0 * 0 ≤ 1
      rw [Complex.normSq_apply] at hw
      linarith⟩
    have hp : planePoint p = .mk ⟨lineVec w, lineVec_ne_zero hw⟩ := by
      refine congrArg ProjectivePlane.mk (Subtype.ext (funext fun i => ?_))
      fin_cases i <;> refine Complex.ext ?_ ?_ <;>
        simp [p, coords, lineVec, tiltFrame, vec]
    refine Eq.trans ?_ ((hF p).symm.trans (congrArg F hp))
    refine congrArg (Space.mk ρ) (lineDisc_congr e _ _ _ _ _ _ rfl ?_)
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [tiltVec, cross, p, tiltFrame, vec, Complex.normSq_apply] <;> ring
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · exact h _ _
  · have h1 : Complex.normSq 1 = 1 := map_one _
    refine (mk_tiltDisc_eq_base h1).symm.trans ((h 1 h1.le).trans (congrArg F ?_))
    refine congrArg ProjectivePlane.mk (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [lineVec]

/-- Without tilt the map adds the last coordinate vector to the frame. -/
theorem tiltMap_zero {φ : pointThom ⟶ spectrum ρ P true 1} {p : P}
    (hp : ∀ h, e ⟨vec 0 0 1, h⟩ = p)
    (hφ : ∀ x, SequentialSpectrum.Hom.app φ 2 (Space.mk _ x) =
      Space.mk ρ (Disc.extend (Nat.zero_le 1) (fun _ => p) x)) (z : pointThom.space 2) :
    tiltMap ρ e 0 z = SequentialSpectrum.Hom.app φ 2 z := by
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · refine Eq.trans ?_ (hφ x).symm
    have h0 (w : ℂ) : tiltFrame ((0 : I) : ℝ) w = vec 0 0 1 := by
      simp [tiltFrame]
    refine congrArg (Space.mk ρ) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · refine Eq.trans (congrArg e (Subtype.ext (h0 _))) (hp ?_)
      rw [dot_eq]
      change 0 * 0 + 0 * 0 + 1 * 1 = 1
      norm_num
    · change (Matrix.of fun i _ => tiltFrame ((0 : I) : ℝ) (toComplex x.1.2.2) i) =
        extendFrame (Nat.zero_le 1) x.1.2.1
      rw [h0]
      ext i j
      rcases i with i | i <;> fin_cases i <;> fin_cases j <;> simp [vec, extendFrame]
    · change tiltVec ((0 : I) : ℝ) (toComplex x.1.2.2) = extendZero (Nat.zero_le 1) x.1.2.2
      funext i
      rcases i with i | i <;> fin_cases i <;> simp [tiltVec, vec, toComplex, extendZero]
  · exact (φ.app_base 2).symm

/-- **The Hopf map is homotopic to the constant loop** in the Thom spectrum of lines. -/
theorem homotopic_const_of_neg {g : Γ} (hg : (ρ g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = -1)
    (he : ∀ x y : UnitVec, x.1 = -y.1 → e x = g • e y) (φ : pointThom ⟶ spectrum ρ P true 1) {p : P}
    (hp : ∀ h, e ⟨vec 0 0 1, h⟩ = p)
    (hφ : ∀ x, SequentialSpectrum.Hom.app φ 2 (Space.mk _ x) =
      Space.mk ρ (Disc.extend (Nat.zero_le 1) (fun _ => p) x)) :
    GenLoop.Homotopic (φ.mapLoop 2 hopfLoop) GenLoop.const := by
  obtain ⟨F, hF⟩ := exists_planeMap hg he
  let K : C(I × (Fin 3 → I), Space ρ P true 1 2) :=
    ⟨fun z => tiltMap ρ e z.1 (hopfLoop z.2), continuous_tiltMap.comp
      (continuous_fst.prodMk (hopfLoop.1.continuous.comp continuous_snd))⟩
  have hK (s : I) (t : Fin 3 → I) (ht : t ∈ Cube.boundary (Fin 3)) : K (s, t) = Space.base ρ :=
    congrArg (tiltMap ρ e s) (hopfLoop.2 t ht)
  let γ : GenLoop (Fin 3) ((spectrum ρ P true 1).space 2) ((spectrum ρ P true 1).base 2) :=
    ⟨K.comp ⟨fun t => (1, t), by fun_prop⟩, fun t ht => hK 1 t ht⟩
  have h₁ : GenLoop.Homotopic (φ.mapLoop 2 hopfLoop) γ :=
    ⟨{ toContinuousMap := K
       map_zero_left := fun t => tiltMap_zero hp hφ _
       map_one_left := fun t => rfl
       prop' := fun s t ht => (hK s t ht).trans ((φ.mapLoop 2 hopfLoop).2 t ht).symm }⟩
  have hn (q : ballTwo) : 0 ≤ 1 - (Complex.normSq q.1.1 + Complex.normSq q.1.2) := sub_nonneg.2 q.2
  let v (q : ballTwo) : Fin 3 → ℂ :=
    ![q.1.2, q.1.1, (√(1 - (Complex.normSq q.1.1 + Complex.normSq q.1.2)) : ℝ)]
  have hv (q : ballTwo) : v q ≠ 0 := fun h => by
    have h0 : q.1.2 = 0 := congrFun h 0
    have h1 : q.1.1 = 0 := congrFun h 1
    have h2 : ((√(1 - (Complex.normSq q.1.1 + Complex.normSq q.1.2)) : ℝ) : ℂ) = 0 := congrFun h 2
    simp [h0, h1] at h2
  have hvc : Continuous v := by
    have h1 : Continuous fun q : ballTwo => q.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun q : ballTwo => q.1.2 := continuous_snd.comp continuous_subtype_val
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h2
    · exact h1
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
        ((Complex.continuous_normSq.comp h1).add (Complex.continuous_normSq.comp h2))))
  refine h₁.trans (homotopic_const_of_ball γ ⟨fun q => F (.mk ⟨v q, hv q⟩), F.continuous.comp
    (ProjectivePlane.continuous_mk.comp (hvc.subtype_mk hv))⟩ fun t => ?_)
  refine Eq.trans (congrArg F ?_) (tiltMap_one hF (hopfLoop t)).symm
  refine Eq.trans (congrArg ProjectivePlane.mk (Subtype.ext (funext fun i => ?_)))
    (lineMap_hopfLoop t).symm
  have h := normSq_cubeSphere t
  fin_cases i
  · simp [v, coneVec]
  · simp [v, coneVec]
  · simp [v, coneVec, h]

/-- The class of the Hopf map goes to the identity of `π_1` of such a spectrum. -/
theorem homotopyGroupMap_hopfLoop_eq_one_of_neg {g : Γ}
    (hg : (ρ g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = -1)
    (he : ∀ x y : UnitVec, x.1 = -y.1 → e x = g • e y) (φ : pointThom ⟶ spectrum ρ P true 1) {p : P}
    (hp : ∀ h, e ⟨vec 0 0 1, h⟩ = p)
    (hφ : ∀ x, SequentialSpectrum.Hom.app φ 2 (Space.mk _ x) =
      Space.mk ρ (Disc.extend (Nat.zero_le 1) (fun _ => p) x)) :
    φ.homotopyGroupMap 1 (pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop)) = 1 := by
  refine (congrArg ((spectrum ρ P true 1).homotopyGroupOf 1 0) ((Quotient.sound
    (homotopic_const_of_neg hg he φ hp hφ) : Quotient.mk _ (φ.mapLoop 2 hopfLoop) = _).trans
      HomotopyGroup.one_def.symm)).trans (map_one _)

end Space

end Supplements.TheorySpaces.Conic
