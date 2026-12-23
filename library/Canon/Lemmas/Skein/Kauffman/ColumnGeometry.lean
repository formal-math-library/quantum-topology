import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Transport

/-!
# The standard smoothings away from the inner box

Outside the box of half side `2` the cores of the standard `0`-smoothing and of the standard
`∞`-smoothing are the flat cross of the standard crossing.  Hence a link that carries a standard
crossing in a column, and the link obtained by replacing the crossing by one of its smoothings,
have the same points outside the column over the closed square of half side `2 ε`.

## Main definitions and statements

* `Skein.KauffmanSphere.portPt`: the four ends of the standard cross on the square of half side
  `9/4`.
* `Skein.KauffmanSphere.innerSquare`, `Skein.KauffmanSphere.portSquare`: the closed square of
  half side `2 ε` and the open square of half side `(9/4) ε` about the projection of a point.
* `Skein.KauffmanSphere.zeroArcs_inter_iff`, `Skein.KauffmanSphere.inftyArcs_inter_iff`: away
  from the inner box the smoothings are the cross.
* `Skein.KauffmanSphere.carrier_iff_of_column`: the two links agree outside the inner square.
* `Skein.KauffmanSphere.exists_deriv_eq_smul_of_carrier`: two links with the same points outside
  a column are tangent there.
* `Skein.KauffmanSphere.exists_isProjectionOf_of_column`: the smoothed link projects regularly:
  outside the inner square it is tangent to the link, and over the open square of half side
  `(5/2) ε` it is flat, at the height of the centre of the chart.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace KauffmanSphere

open Diagram

/-- The four ends of the standard cross on the square of half side `9/4`, counterclockwise. -/
noncomputable def portPt (j : ZMod 4) : E3 :=
  if j = 0 then !₂[9 / 4, 0, 0] else if j = 1 then !₂[0, 9 / 4, 0]
  else if j = 2 then !₂[-(9 / 4), 0, 0] else !₂[0, -(9 / 4), 0]

/-- The closed square of half side `2 ε` about the projection of `q₀`. -/
def innerSquare (q₀ : E3) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0 - q₀ 0| ≤ 2 * ε ∧ |p 1 - q₀ 1| ≤ 2 * ε}

/-- The open square of half side `(9/4) ε` about the projection of `q₀`. -/
def portSquare (q₀ : E3) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0 - q₀ 0| < 9 / 4 * ε ∧ |p 1 - q₀ 1| < 9 / 4 * ε}

variable {n n' : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {K' : Knot.Link 𝓘(ℝ, E3) E3 n'}
  {D : PlaneDiagram n} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  {q₀ : E3} {ε η : ℝ}

/-- The hill vanishes outside the interval `(-1, 1)`. -/
theorem hill_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : hill x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [abs_mul_abs_self x]

/-- The smooth absolute value is the absolute value outside the interval `(-√2, √2)`. -/
theorem smoothAbs_eq_abs_of_two_le_sq {u : ℝ} (hu : 2 ≤ u * u) : smoothAbs u = |u| := by
  rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero,
    Real.sqrt_mul_self_eq_abs]

/-- If `|v| = smoothAbs u` then `v² - u²` is the value of the transition function at `2 - u²`. -/
theorem sq_sub_sq_of_abs_eq_smoothAbs {u v : ℝ} (h : |v| = smoothAbs u) :
    v * v - u * u = Real.smoothTransition (2 - u * u) := by
  have h0 : 0 ≤ u * u + Real.smoothTransition (2 - u * u) :=
    add_nonneg (mul_self_nonneg u) (Real.smoothTransition.nonneg _)
  have h1 : |v| * |v| = u * u + Real.smoothTransition (2 - u * u) := by
    rw [h, smoothAbs, Real.mul_self_sqrt h0]
  rw [abs_mul_abs_self] at h1
  linarith

/-- If `2 < |a|` and `-4 a c` is the value of the transition function at `2 - (a + c)²`, then
`c = 0`. -/
theorem eq_zero_of_neg_mul_eq_smoothTransition {a c : ℝ} (ha : 2 < |a|)
    (h : -(4 * (a * c)) = Real.smoothTransition (2 - (a + c) * (a + c))) : c = 0 := by
  by_contra hc
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at ha
    linarith
  have hac : a * c ≠ 0 := mul_ne_zero ha0 hc
  have hpos : 0 < Real.smoothTransition (2 - (a + c) * (a + c)) := by
    refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) ?_
    rw [← h]
    intro h0
    exact hac (by linarith)
  have hlt : 0 < 2 - (a + c) * (a + c) := by
    by_contra hn
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hn)] at hpos
    exact lt_irrefl _ hpos
  have h4 : 4 * (|a| * |c|) ≤ 1 := by
    have h5 : |-(4 * (a * c))| ≤ 1 := by
      rw [h, abs_of_nonneg hpos.le]
      exact Real.smoothTransition.le_one _
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h5
  have hc8 : |c| < 1 / 8 := by
    by_contra hn
    have : 1 / 8 ≤ |c| := not_lt.1 hn
    nlinarith [abs_nonneg a, abs_nonneg c]
  have hsum : 15 / 8 < |a + c| := by
    have h6 := abs_sub_abs_le_abs_sub a (-c)
    rw [abs_neg, sub_neg_eq_add] at h6
    linarith
  nlinarith [abs_mul_abs_self (a + c), abs_nonneg (a + c)]

/-- (GEO) away from the inner box the smoothings are the cross. -/
theorem zeroArcs_inter_iff {p : E3} (h2 : 2 < |p 0| ∨ 2 < |p 1|) :
    p ∈ zeroArcs ↔ p ∈ crossArcs := by
  constructor
  · rintro ⟨hz, h⟩
    have hk := sq_sub_sq_of_abs_eq_smoothAbs h
    rcases h2 with h2 | h2
    · have h1 : p 1 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by rw [← hk]; ring)
      refine Or.inl ⟨h1, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith)]
    · have h0 : p 0 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        rw [add_comm (p 1) (p 0), ← hk]; ring)
      refine Or.inr ⟨h0, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero]
  · rintro (⟨h1, hz⟩ | ⟨h0, hz⟩)
    · have h3 : 2 < |p 0| := by
        rcases h2 with h2 | h2
        · exact h2
        · rw [h1, abs_zero] at h2
          linarith
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith)], ?_⟩
      rw [h1, zero_sub, abs_neg, add_zero, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 0), abs_nonneg (p 0)]
    · have h3 : 2 < |p 1| := by
        rcases h2 with h2 | h2
        · rw [h0, abs_zero] at h2
          linarith
        · exact h2
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero], ?_⟩
      rw [h0, sub_zero, zero_add, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 1), abs_nonneg (p 1)]

/-- (GEO) away from the inner box the `∞`-smoothing is the cross. -/
theorem inftyArcs_inter_iff {p : E3} (h2 : 2 < |p 0| ∨ 2 < |p 1|) :
    p ∈ inftyArcs ↔ p ∈ crossArcs := by
  constructor
  · rintro ⟨hz, h⟩
    have hk := sq_sub_sq_of_abs_eq_smoothAbs h
    rcases h2 with h2 | h2
    · have h1 : -p 1 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        have e : (p 0 + -p 1) * (p 0 + -p 1) = (p 1 - p 0) * (p 1 - p 0) := by ring
        rw [e, ← hk]; ring)
      refine Or.inl ⟨neg_eq_zero.1 h1, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith)]
    · have h0 : -p 0 = 0 := eq_zero_of_neg_mul_eq_smoothTransition h2 (by
        rw [← sub_eq_add_neg, ← hk]; ring)
      refine Or.inr ⟨neg_eq_zero.1 h0, ?_⟩
      rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero]
  · rintro (⟨h1, hz⟩ | ⟨h0, hz⟩)
    · have h3 : 2 < |p 0| := by
        rcases h2 with h2 | h2
        · exact h2
        · rw [h1, abs_zero] at h2
          linarith
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith)], ?_⟩
      rw [h1, add_zero, zero_sub, smoothAbs_eq_abs_of_two_le_sq, abs_neg]
      nlinarith [abs_mul_abs_self (p 0), abs_nonneg (p 0)]
    · have h3 : 2 < |p 1| := by
        rcases h2 with h2 | h2
        · rw [h0, abs_zero] at h2
          linarith
        · exact h2
      refine ⟨by rw [hz, hill_eq_zero_of_one_le_abs (by linarith), neg_zero], ?_⟩
      rw [h0, zero_add, sub_zero, smoothAbs_eq_abs_of_two_le_sq]
      nlinarith [abs_mul_abs_self (p 1), abs_nonneg (p 1)]

/-- A point of the box whose image under the chart does not project into the inner square lies
outside the box of half side `2`. -/
theorem two_lt_abs_of_vertProj_boxChart_notMem (hε : 0 < ε) {p : E3}
    (hp : vertProj (boxChart q₀ ε η p) ∉ innerSquare q₀ ε) : 2 < |p 0| ∨ 2 < |p 1| := by
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  refine hp ⟨?_, ?_⟩
  · simp only [vertProj_boxChart, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
      add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith [hn.1]
  · simp only [vertProj_boxChart, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith [hn.2]

/-- Away from the inner box each of the two standard smoothings is the cross. -/
theorem mem_smoothing_iff_mem_crossArcs {S : Set E3} (hS : S = zeroArcs ∨ S = inftyArcs) {p : E3}
    (h2 : 2 < |p 0| ∨ 2 < |p 1|) : p ∈ S ↔ p ∈ crossArcs := by
  rcases hS with rfl | rfl
  · exact zeroArcs_inter_iff h2
  · exact inftyArcs_inter_iff h2

/-- (CI) the two links agree outside the inner square. -/
theorem carrier_iff_of_column (hε : 0 < ε) (hη : 0 < η) {S : Set E3}
    (hS : S = zeroArcs ∨ S = inftyArcs)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) (p : E3) (hp : vertProj p ∉ innerSquare q₀ ε) :
    p ∈ K.carrier ↔ p ∈ K'.carrier := by
  rw [h']
  constructor
  · intro hK
    by_cases hb : p ∈ boxChart q₀ ε η '' crossBox
    · have hb' := (mem_image_crossBox_iff hε hη).1 hb
      have hcolp : p ∈ K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} :=
        ⟨hK, hb'.1, hb'.2.1⟩
      rw [hcol] at hcolp
      obtain ⟨p', ⟨hp'a, hp'b⟩, rfl⟩ := hcolp
      exact Or.inr ⟨p', ⟨(mem_smoothing_iff_mem_crossArcs hS
        (two_lt_abs_of_vertProj_boxChart_notMem hε hp)).2 hp'a, hp'b⟩, rfl⟩
    · exact Or.inl ⟨hK, hb⟩
  · rintro (⟨hK, _⟩ | ⟨p', ⟨hp'S, hp'b⟩, rfl⟩)
    · exact hK
    · have h1 : boxChart q₀ ε η p' ∈ boxChart q₀ ε η '' (crossArcs ∩ crossBox) :=
        ⟨p', ⟨(mem_smoothing_iff_mem_crossArcs hS
          (two_lt_abs_of_vertProj_boxChart_notMem hε hp)).1 hp'S, hp'b⟩, rfl⟩
      rw [← hcol] at h1
      exact h1.1

/-- The inner square is closed. -/
theorem isClosed_innerSquare (q₀ : E3) (ε : ℝ) : IsClosed (innerSquare q₀ ε) := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => |p 0 - q₀ 0| := by fun_prop
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => |p 1 - q₀ 1| := by fun_prop
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

/-- **Tangency of two links with the same points outside a column.**  Let `K` and `K'` have the
same points outside the column over a closed set `C` of the plane.  Then every point of `K'`
outside the column is a point of `K`, and there the velocity of `K'` is a nonzero multiple of
the velocity of `K`. -/
theorem exists_deriv_eq_smul_of_carrier {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsClosed C)
    (hC : ∀ p, vertProj p ∉ C → (p ∈ K.carrier ↔ p ∈ K'.carrier)) (j : Fin n') (t : ℝ)
    (hout : vertProj (K' j t) ∉ C) :
    ∃ (i : Fin n) (s c : ℝ), K i s = K' j t ∧ c ≠ 0 ∧ deriv (K' j) t = c • deriv (K i) s := by
  -- a short run of `K'` through the point stays outside the column
  have hcont : Continuous fun u : ℝ => vertProj (K' j (t + u)) :=
    vertProjL.continuous.comp ((K'.contDiff j).continuous.comp (continuous_const.add continuous_id))
  have hopen : IsOpen ((fun u : ℝ => vertProj (K' j (t + u))) ⁻¹' Cᶜ) :=
    hCc.isOpen_compl.preimage hcont
  have h0mem : (0 : ℝ) ∈ (fun u : ℝ => vertProj (K' j (t + u))) ⁻¹' Cᶜ := by
    simpa using hout
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  have hrun : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), vertProj (K' j (t + x)) ∉ C := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- the run lies in one component of `K`
  have hγ : ContDiff ℝ ∞ fun x : ℝ => K' j (t + x) :=
    (K'.contDiff j).comp (contDiff_const.add contDiff_id)
  have hγd : ∀ x, deriv (fun x : ℝ => K' j (t + x)) x = deriv (K' j) (t + x) := fun x =>
    deriv_comp_const_add (K' j) t x
  have hsubK : (fun x : ℝ => K' j (t + x)) '' Icc (-(δ / 2)) (δ / 2) ⊆ K.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hC _ (hrun x hx)).2 (Knot.Link.apply_mem_carrier K' j (t + x))
  have h0Icc : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := K.exists_subset_range_of_subset_carrier
    (isPreconnected_Icc.image _ hγ.continuous.continuousOn) ⟨_, ⟨0, h0Icc, rfl⟩⟩ hsubK
  obtain ⟨s, hs⟩ := hi ⟨0, h0Icc, rfl⟩
  replace hs : K i s = K' j t := by simpa using hs
  obtain ⟨σ, ψ, hσ, -, -, hψ0, -, htan⟩ := Knot.Link.exists_transport hγ
    (fun x => by rw [hγd]; exact K'.deriv_ne_zero j (t + x)) (K.contDiff i) (K.periodic i)
    (K.deriv_ne_zero i) (fun a b h => (K.injective h).2) (a := -(δ / 2)) (b := δ / 2) (θ := s)
    (by linarith) (by linarith) (by linarith) (by rw [add_zero, hs])
    (fun x hx => hi ⟨x, hx, rfl⟩)
  obtain ⟨c, hc, hder⟩ := htan 0 ⟨by linarith, by linarith⟩
  rw [hψ0, mul_zero, add_zero, hγd, add_zero] at hder
  have hσc : σ * c ≠ 0 := by
    rcases hσ with rfl | rfl
    · simpa using hc.ne'
    · simpa using hc.ne'
  refine ⟨i, s, (σ * c)⁻¹, hs, inv_ne_zero hσc, ?_⟩
  rw [hder, smul_smul, inv_mul_cancel₀ hσc, one_smul]

/-- Over the closed square of half side `(5/2) ε` the smoothed link lies at the height of the
centre of the chart. -/
theorem apply_two_eq_of_column (hε : 0 < ε) (hη : 0 < η) {S : Set E3}
    (hS : S = zeroArcs ∨ S = inftyArcs)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) {p : E3} (hp : p ∈ K'.carrier)
    (h0 : |p 0 - q₀ 0| ≤ 5 / 2 * ε) (h1 : |p 1 - q₀ 1| ≤ 5 / 2 * ε) : p 2 = q₀ 2 := by
  have _ := hε
  have _ := hη
  rw [h'] at hp
  rcases hp with ⟨hK, hnb⟩ | ⟨p', ⟨hp'S, -⟩, rfl⟩
  · exfalso
    have hcolp : p ∈ K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} :=
      ⟨hK, h0, h1⟩
    rw [hcol] at hcolp
    exact hnb (image_mono inter_subset_right hcolp)
  · have hz : p' 2 = 0 := by
      rcases hS with rfl | rfl
      · exact hp'S.1
      · exact hp'S.1
    rw [boxChart_apply_two, hz, mul_zero, add_zero]

/-- Over the open square of half side `(5/2) ε` the velocity of the smoothed link is
horizontal. -/
theorem deriv_apply_two_eq_zero_of_column (hε : 0 < ε) (hη : 0 < η) {S : Set E3}
    (hS : S = zeroArcs ∨ S = inftyArcs)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) (j : Fin n') (t : ℝ)
    (h0 : |K' j t 0 - q₀ 0| < 5 / 2 * ε) (h1 : |K' j t 1 - q₀ 1| < 5 / 2 * ε) :
    deriv (K' j) t 2 = 0 := by
  rw [deriv_euclidean_apply ((K'.contDiff j).differentiable (by simp) t)]
  have hc0 : Continuous fun x : ℝ => |K' j x 0 - q₀ 0| := by
    have := (K'.contDiff j).continuous
    fun_prop
  have hc1 : Continuous fun x : ℝ => |K' j x 1 - q₀ 1| := by
    have := (K'.contDiff j).continuous
    fun_prop
  have hev : (fun x : ℝ => K' j x 2) =ᶠ[nhds t] fun _ => q₀ 2 := by
    have hopen : IsOpen {x : ℝ | |K' j x 0 - q₀ 0| < 5 / 2 * ε ∧ |K' j x 1 - q₀ 1| < 5 / 2 * ε} :=
      (isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)
    filter_upwards [hopen.mem_nhds (show t ∈ _ from ⟨h0, h1⟩)] with x hx
    exact apply_two_eq_of_column hε hη hS hcol h' (Knot.Link.apply_mem_carrier K' j x)
      hx.1.le hx.2.le
  rw [hev.deriv_eq, deriv_const]

/-- The projection of a link by its diagram: the velocity of the diagram is the projection of the
velocity of the link. -/
theorem vertProj_deriv_eq_of_isProjectionOf (hD : D.IsProjectionOf K) (i : Fin n) (s : ℝ) :
    vertProj (deriv (K i) s) = deriv (D i) s := by
  rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) s)]
  congr 1
  funext x
  exact (hD.1 i x).symm

/-- (REG) **The smoothed link projects regularly.** -/
theorem exists_isProjectionOf_of_column (hD : D.IsProjectionOf K) (hε : 0 < ε) (hη : 0 < η)
    {S : Set E3} (hS : S = zeroArcs ∨ S = inftyArcs)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) :
    ∃ E : PlaneDiagram n', E.IsProjectionOf K' := by
  have hCI := carrier_iff_of_column hε hη hS hcol h'
  have hCc := isClosed_innerSquare q₀ ε
  -- a point of `K'` over the inner square lies in the open square of half side `(5/2) ε`
  have hin : ∀ j t, vertProj (K' j t) ∈ innerSquare q₀ ε →
      |K' j t 0 - q₀ 0| < 5 / 2 * ε ∧ |K' j t 1 - q₀ 1| < 5 / 2 * ε := by
    intro j t h
    have h0 : |K' j t 0 - q₀ 0| ≤ 2 * ε := by simpa [vertProj] using h.1
    have h1 : |K' j t 1 - q₀ 1| ≤ 2 * ε := by simpa [vertProj] using h.2
    constructor <;> linarith
  -- two points of `K'` over the same point of the inner square coincide
  have hsame : ∀ i j s t, vertProj (K' i s) = vertProj (K' j t) →
      vertProj (K' i s) ∈ innerSquare q₀ ε → SameParam i j s t := by
    intro i j s t h hi
    have hj : vertProj (K' j t) ∈ innerSquare q₀ ε := h ▸ hi
    refine K'.injective (eq_of_vertProj_eq_of_apply_two_eq h ?_)
    rw [apply_two_eq_of_column hε hη hS hcol h' (Knot.Link.apply_mem_carrier K' i s)
        (hin i s hi).1.le (hin i s hi).2.le,
      apply_two_eq_of_column hε hη hS hcol h' (Knot.Link.apply_mem_carrier K' j t)
        (hin j t hj).1.le (hin j t hj).2.le]
  have himm : ∀ j t, vertProj (deriv (K' j) t) ≠ 0 := by
    intro j t
    by_cases hC : vertProj (K' j t) ∈ innerSquare q₀ ε
    · intro hv
      refine K'.deriv_ne_zero j t (eq_of_vertProj_eq_of_apply_two_eq ?_ ?_)
      · rw [hv, ← vertProjL_apply 0, map_zero]
      · rw [deriv_apply_two_eq_zero_of_column hε hη hS hcol h' j t (hin j t hC).1 (hin j t hC).2]
        rfl
    · obtain ⟨i, s, c, -, hc, hd⟩ := exists_deriv_eq_smul_of_carrier hCc hCI j t hC
      rw [hd, ← vertProjL_apply, map_smul, vertProjL_apply,
        vertProj_deriv_eq_of_isProjectionOf hD]
      exact smul_ne_zero hc (D.deriv_ne_zero i s)
  have htrans : ∀ i j s t, vertProj (K' i s) = vertProj (K' j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (K' i) s), vertProj (deriv (K' j) t)] := by
    intro i j s t h hne
    have hCi : vertProj (K' i s) ∉ innerSquare q₀ ε := fun hi => hne (hsame i j s t h hi)
    have hCj : vertProj (K' j t) ∉ innerSquare q₀ ε := h ▸ hCi
    obtain ⟨a, u, c, hK, hc, hd⟩ := exists_deriv_eq_smul_of_carrier hCc hCI i s hCi
    obtain ⟨a', u', c', hK', hc', hd'⟩ := exists_deriv_eq_smul_of_carrier hCc hCI j t hCj
    have hDeq : D a u = D a' u' := by rw [hD.1, hD.1, hK, hK', h]
    have hne' : ¬ SameParam a a' u u' := fun hs =>
      hne (K'.injective (by rw [← hK, ← hK', PlaneDiagram.link_apply_eq_of_sameParam K hs]))
    have hli := D.transversal hDeq hne'
    rw [hd, hd', ← vertProjL_apply, ← vertProjL_apply, map_smul, map_smul, vertProjL_apply,
      vertProjL_apply, vertProj_deriv_eq_of_isProjectionOf hD,
      vertProj_deriv_eq_of_isProjectionOf hD]
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x y hxy
    have h2 := hli (x * c) (y * c') (by rw [mul_smul, mul_smul]; exact hxy)
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right hc, (mul_eq_zero.1 h2.2).resolve_right hc'⟩
  have htriple : ∀ i j k s t u, vertProj (K' i s) = vertProj (K' j t) →
      vertProj (K' j t) = vertProj (K' k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
    intro i j k s t u h1 h2
    by_cases hCi : vertProj (K' i s) ∈ innerSquare q₀ ε
    · exact Or.inl (hsame i j s t h1 hCi)
    · have hCj : vertProj (K' j t) ∉ innerSquare q₀ ε := h1 ▸ hCi
      have hCk : vertProj (K' k u) ∉ innerSquare q₀ ε := h2 ▸ hCj
      obtain ⟨a, x, -, hK, -, -⟩ := exists_deriv_eq_smul_of_carrier hCc hCI i s hCi
      obtain ⟨a', x', -, hK', -, -⟩ := exists_deriv_eq_smul_of_carrier hCc hCI j t hCj
      obtain ⟨a'', x'', -, hK'', -, -⟩ := exists_deriv_eq_smul_of_carrier hCc hCI k u hCk
      have e1 : D a x = D a' x' := by rw [hD.1, hD.1, hK, hK', h1]
      have e2 : D a' x' = D a'' x'' := by rw [hD.1, hD.1, hK', hK'', h2]
      rcases D.no_triple e1 e2 with hs | hs | hs
      · exact Or.inl (K'.injective
          (by rw [← hK, ← hK', PlaneDiagram.link_apply_eq_of_sameParam K hs]))
      · exact Or.inr (Or.inl (K'.injective
          (by rw [← hK', ← hK'', PlaneDiagram.link_apply_eq_of_sameParam K hs])))
      · exact Or.inr (Or.inr (K'.injective
          (by rw [← hK, ← hK'', PlaneDiagram.link_apply_eq_of_sameParam K hs])))
  exact ⟨PlaneDiagram.ofLink K' himm htrans htriple,
    PlaneDiagram.isProjectionOf_ofLink K' himm htrans htriple⟩

end KauffmanSphere

end Skein
