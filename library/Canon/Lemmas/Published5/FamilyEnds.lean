/-
The ends of a half-line of holomorphic rectangles.
-/
import Canon.Published5.RectangleEnds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One rectangle of each height

Let the holomorphic rectangles of a class be one of each height.  When they break into triangles as
they become tall and as they become flat, and there are no other triangles and no disks, the two
ends of the half-line are modelled on the only two broken rectangles.

## Main results

* `Published5.tendsto_dualHeight_iff`: the dual height goes to infinity when the height goes to
  zero.
* `Published5.isRectangleEnd_familyLine`: the ends of the half-line.
* `Published5.exists_isRectangleEnd_of_family`: the only broken rectangles.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Published5

/-- The dual height goes to infinity exactly when the height goes to zero. -/
theorem tendsto_dualHeight_iff {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) :
    Tendsto (fun n => dualHeight (h n)) atTop atTop ↔ Tendsto h atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hpos : ∀ n, 0 < Real.tanh (Real.pi * h n / 2) := fun n => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by have := hh n; positivity)) (Real.cosh_pos _)
  have h1 : Tendsto (fun n => dualHeight (h n)) atTop atTop ↔
      Tendsto (fun n => Real.tanh (Real.pi * h n / 2)) atTop (𝓝 0) := by
    simp only [dualHeight]
    rw [tendsto_div_const_atTop_of_pos hπ, tendsto_neg_atTop_iff, ← Real.tendsto_exp_comp_nhds_zero]
    simp only [Real.exp_log (hpos _)]
  rw [h1]
  constructor
  · intro h
    have hc : ContinuousAt Real.artanh 0 := by
      unfold Real.artanh
      refine ContinuousAt.log ?_ (by simp)
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).sqrt
    have h2 := ((hc.tendsto.comp h).const_mul (2 / Real.pi))
    simp only [Function.comp_def, Real.artanh_tanh, Real.artanh_zero, mul_zero] at h2
    refine h2.congr fun n => ?_
    field_simp
  · intro h
    have hc : Continuous fun x : ℝ => Real.tanh (Real.pi * x / 2) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact (by fun_prop : Continuous fun x : ℝ => Real.sinh (Real.pi * x / 2)).div (by fun_prop)
        fun x => (Real.cosh_pos _).ne'
    simpa [Function.comp_def] using (hc.tendsto 0).comp h

variable {X : Type*} [TopologicalSpace X]

/-- One rectangle of each height, continuous in the height: this is a line. -/
def familyLine {M : Set (ℝ × C(closedBall (0 : ℂ) 1, X))} {u : ℝ → C(closedBall (0 : ℂ) 1, X)}
    (hu : Continuous u) (hM : M = {p | 0 < p.1 ∧ p.2 = u p.1}) : ℝ ≃ₜ ↥M where
  toFun t := ⟨(Real.exp t, u (Real.exp t)), hM ▸ ⟨Real.exp_pos t, rfl⟩⟩
  invFun p := Real.log p.1.1
  left_inv t := Real.log_exp t
  right_inv p := by
    have h : 0 < p.1.1 ∧ p.1.2 = u p.1.1 := hM.subset p.2
    refine Subtype.ext (Prod.ext (Real.exp_log h.1) ?_)
    change u (Real.exp (Real.log p.1.1)) = p.1.2
    rw [Real.exp_log h.1, h.2]
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.log (by fun_prop) fun p => (hM.subset p.2).1.ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
  {P : Fin 4 → Fin 4 → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x} {T : Fin 4 → Set X} {x y v w : X}
  {φ : RectangleClass (T 0) (T 1) (T 2) (T 3) x y v w}

/-- The end of a line of rectangles. -/
theorem isRectangleEnd_of_homeomorph {b : BrokenRectangle I P K J T x y v w}
    (e : ℝ ≃ₜ ↥(rectangleModuli I J φ)) (h : ∀ p : ℕ → ↥(rectangleModuli I J φ),
      b.IsLimit (fun n => (p n).1) ↔ Tendsto (fun n => e.symm (p n)) atTop atTop) :
    IsRectangleEnd b e := by
  refine ⟨e.isOpenEmbedding, fun p => (h p).trans ⟨fun h => ⟨_, h, Eventually.of_forall
    fun n => (e.apply_symm_apply _).symm⟩, fun ⟨t, ht, h⟩ => ht.congr' ?_⟩⟩
  filter_upwards [h] with n hn
  rw [hn, e.symm_apply_apply]

/-- **A half-line of rectangles.**  Let there be one holomorphic rectangle of each height.  If the
rectangles break into triangles when they become tall or flat, the two ends are modelled on
these. -/
theorem isRectangleEnd_familyLine {u : ℝ → C(closedBall (0 : ℂ) 1, X)} (hu : Continuous u)
    (hφ : rectangleModuli I J φ = {p | 0 < p.1 ∧ p.2 = u p.1}) {z z' : X}
    {f : ↥(holomorphicTriangles I (K 0 1 2) (T 0) (T 1) (T 2) x y z)}
    {g : ↥(holomorphicTriangles I (K 0 2 3) (T 0) (T 2) (T 3) z v w)}
    {f' : ↥(holomorphicTriangles I (K 1 2 3) (T 1) (T 2) (T 3) y v z')}
    {g' : ↥(holomorphicTriangles I (K 0 1 3) (T 0) (T 1) (T 3) x z' w)}
    (hT : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → BreaksTall f.1 g.1 fun n => (h n, u (h n)))
    (hF : ∀ h : ℕ → ℝ, (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      BreaksFlat f'.1 g'.1 fun n => (h n, u (h n))) :
    IsRectangleEnd (P := P) (K := K) (.tall z f g) (familyLine hu hφ) ∧
      IsRectangleEnd (P := P) (K := K) (.flat z' f' g') (familyLine hu hφ ∘ Neg.neg) := by
  let e := familyLine hu hφ
  have hp : ∀ p : ↥(rectangleModuli I J φ), 0 < p.1.1 ∧ p.1 = (p.1.1, u p.1.1) := fun p =>
    ⟨(hφ.subset p.2).1, Prod.ext rfl (hφ.subset p.2).2⟩
  have he : ∀ p : ↥(rectangleModuli I J φ), Real.exp (e.symm p) = p.1.1 := fun p =>
    Real.exp_log (hp p).1
  refine ⟨isRectangleEnd_of_homeomorph e fun p => ?_,
    isRectangleEnd_of_homeomorph ((Homeomorph.neg ℝ).trans e) fun p => ?_⟩
  · rw [← Real.tendsto_exp_comp_atTop]
    simp only [he]
    refine ⟨fun h => h.1, fun h => ?_⟩
    have := hT _ h
    simp only [← (hp _).2] at this
    exact this
  · change _ ↔ Tendsto (fun n => -e.symm (p n)) atTop atTop
    rw [tendsto_neg_atTop_iff, ← Real.tendsto_exp_comp_nhds_zero]
    simp only [he]
    refine ⟨fun h => (tendsto_dualHeight_iff fun n => (hp (p n)).1).1 h.1, fun h => ?_⟩
    have := hF _ (fun n => (hp (p n)).1) h
    simp only [← (hp _).2] at this
    exact this

/-- If moreover there is no holomorphic disk that is not constant and only one holomorphic triangle
between any three subsets, there are no other broken rectangles. -/
theorem exists_isRectangleEnd_of_family {u : ℝ → C(closedBall (0 : ℂ) 1, X)} (hu : Continuous u)
    (hφ : rectangleModuli I J φ = {p | 0 < p.1 ∧ p.2 = u p.1})
    (hP : ∀ i j x y, i < j → breakingDisks I (P i j) (T i) (T j) x y = ∅) {z z' : X}
    {f : ↥(holomorphicTriangles I (K 0 1 2) (T 0) (T 1) (T 2) x y z)}
    {g : ↥(holomorphicTriangles I (K 0 2 3) (T 0) (T 2) (T 3) z v w)}
    {f' : ↥(holomorphicTriangles I (K 1 2 3) (T 1) (T 2) (T 3) y v z')}
    {g' : ↥(holomorphicTriangles I (K 0 1 3) (T 0) (T 1) (T 3) x z' w)}
    (hf : ∀ z, holomorphicTriangles I (K 0 1 2) (T 0) (T 1) (T 2) x y z ⊆ {f.1})
    (hg : holomorphicTriangles I (K 0 2 3) (T 0) (T 2) (T 3) z v w ⊆ {g.1})
    (hf' : ∀ z, holomorphicTriangles I (K 1 2 3) (T 1) (T 2) (T 3) y v z ⊆ {f'.1})
    (hg' : holomorphicTriangles I (K 0 1 3) (T 0) (T 1) (T 3) x z' w ⊆ {g'.1})
    (hT : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → BreaksTall f.1 g.1 fun n => (h n, u (h n)))
    (hF : ∀ h : ℕ → ℝ, (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      BreaksFlat f'.1 g'.1 fun n => (h n, u (h n))) :
    ∃ (b b' : BrokenRectangle I P K J T x y v w) (γ : ℝ ≃ₜ ↥(rectangleModuli I J φ)),
      IsRectangleEnd b γ ∧ IsRectangleEnd b' (γ ∘ Neg.neg) ∧ ∀ c, c = b ∨ c = b' := by
  obtain ⟨h1, h2⟩ := isRectangleEnd_familyLine (P := P) hu hφ hT hF
  refine ⟨_, _, _, h1, h2, fun c => ?_⟩
  have hd : ∀ {i j x y}, i < j → ↥(breakingDisks I (P i j) (T i) (T j) x y) → False :=
    fun h u => (hP _ _ _ _ h).subset u.2
  have hv : ∀ {k : ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x} {A B C : Set X}
      {a b c d : X} {f g : C(closedBall (0 : ℂ) 1, X)}, f ∈ holomorphicTriangles I k A B C a b c →
      g ∈ holomorphicTriangles I k A B C a b d → f = g → c = d := by
    rintro k A B C a b c d f g ⟨_, h, -⟩ ⟨_, h', -⟩ rfl
    exact (h.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (h'.2.2.1 _ rfl)
  cases c with
  | first _ u => exact (hd (by decide) u).elim
  | second _ u => exact (hd (by decide) u).elim
  | third _ u => exact (hd (by decide) u).elim
  | fourth _ u => exact (hd (by decide) u).elim
  | tall c a b =>
    left
    obtain rfl : c = z := hv a.2 f.2 (hf _ a.2)
    rw [Subtype.ext (hf _ a.2), Subtype.ext (hg b.2)]
  | flat c a b =>
    right
    obtain rfl : c = z' := hv a.2 f'.2 (hf' _ a.2)
    rw [Subtype.ext (hf' _ a.2), Subtype.ext (hg' b.2)]

end Published5

end
