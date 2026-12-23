/-
The vector product in space and the normal vector of a chart of a surface.
-/
import Canon.Lemmas.RibbonGraph.Tail.Basic

/-!
# Vector products and normals of charts

The vector product of two independent vectors of space is independent of every nonzero vector
of their plane, and two vectors are independent as soon as two linear forms separate them. These
facts give the framing along the continuations of the legs of a coupon: the normal vector of the
chart is nowhere tangent to a curve of the chart.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The determinant as a linear form of its middle vector. -/
def det3Mid (a c : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun b := det3 a b c
  map_add' b b' := by simp only [det3, Prod.fst_add, Prod.snd_add]; ring
  map_smul' t b := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- The determinant as a linear form of its last vector. -/
def det3Last (a b : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun c := det3 a b c
  map_add' c c' := by simp only [det3, Prod.fst_add, Prod.snd_add]; ring
  map_smul' t c := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem det3Mid_apply (a c b : ℝ × ℝ × ℝ) : det3Mid a c b = det3 a b c := rfl

@[simp] theorem det3Last_apply (a b c : ℝ × ℝ × ℝ) : det3Last a b c = det3 a b c := rfl

theorem det3_self_left (a c : ℝ × ℝ × ℝ) : det3 a a c = 0 := by
  simp only [det3]; ring

theorem det3_self_right (a b : ℝ × ℝ × ℝ) : det3 a b b = 0 := by
  simp only [det3]; ring

theorem det3_self_outer (a b : ℝ × ℝ × ℝ) : det3 a b a = 0 := by
  simp only [det3]; ring

/-- The determinant of two vectors and their vector product is the square of the length of the
vector product. -/
theorem det3_cross3 (a b : ℝ × ℝ × ℝ) :
    det3 a b (cross3 a b) =
      (cross3 a b).1 ^ 2 + (cross3 a b).2.1 ^ 2 + (cross3 a b).2.2 ^ 2 := by
  simp only [det3, cross3]; ring

/-- The vector product of two independent vectors does not vanish: the determinant of the two
vectors and their vector product is positive. -/
theorem det3_cross3_pos {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) :
    0 < det3 a b (cross3 a b) := by
  rw [det3_cross3]
  by_contra hc
  have h0 : (cross3 a b).1 ^ 2 + (cross3 a b).2.1 ^ 2 + (cross3 a b).2.2 ^ 2 = 0 :=
    le_antisymm (not_lt.1 hc) (by positivity)
  have key : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z hxyz
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  obtain ⟨h1, h2, h3⟩ := key _ _ _ h0
  simp only [cross3] at h1 h2 h3
  rw [LinearIndependent.pair_iff] at h
  have r1 := h b.1 (-a.1) (by ext <;> simp <;> linarith)
  have r2 := h b.2.1 (-a.2.1) (by ext <;> simp <;> linarith)
  have r3 := h b.2.2 (-a.2.2) (by ext <;> simp <;> linarith)
  have ha : a = 0 := by
    ext
    · simpa using r1.2
    · simpa using r2.2
    · simpa using r3.2
  have := h 1 0 (by rw [ha]; simp)
  exact one_ne_zero this.1

/-- Two vectors that two linear forms separate are independent. -/
theorem linearIndependent_of_forms {v f : ℝ × ℝ × ℝ} (φ ψ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ψ v * φ f ≠ ψ f * φ v) : LinearIndependent ℝ ![v, f] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 : s * φ v + t * φ f = 0 := by
    have := congrArg φ hst
    simpa using this
  have e2 : s * ψ v + t * ψ f = 0 := by
    have := congrArg ψ hst
    simpa using this
  have hs : s * (ψ v * φ f - ψ f * φ v) = 0 := by linear_combination φ f * e2 - ψ f * e1
  have ht : t * (ψ v * φ f - ψ f * φ v) = 0 := by linear_combination ψ v * e1 - φ v * e2
  have hne : ψ v * φ f - ψ f * φ v ≠ 0 := sub_ne_zero.2 h
  exact ⟨(mul_eq_zero.1 hs).resolve_right hne, (mul_eq_zero.1 ht).resolve_right hne⟩

/-- A nonzero vector of the plane of two independent vectors and the vector product of the two
are independent. -/
theorem linearIndependent_cross3 {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) {x y : ℝ}
    (hxy : x • a + y • b ≠ 0) : LinearIndependent ℝ ![x • a + y • b, cross3 a b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hpos := det3_cross3_pos h
  have e := congrArg (det3Last a b) hst
  simp only [map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right, smul_eq_mul,
    mul_zero, add_zero, zero_add, map_zero] at e
  have ht : t = 0 := (mul_eq_zero.1 e).resolve_right hpos.ne'
  rw [ht, zero_smul, add_zero] at hst
  exact ⟨(smul_eq_zero.1 hst).resolve_right hxy, ht⟩

/-- The two partial derivatives of a chart at a point where its derivative is injective are
independent. -/
theorem linearIndependent_partials {K : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (h : Function.Injective (fderiv ℝ K q)) :
    LinearIndependent ℝ ![fderiv ℝ K q (1, 0), fderiv ℝ K q (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e : fderiv ℝ K q (s, t) = 0 := by
    have : ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    exact hst
  have := h (e.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The derivative of a chart in a direction, through the two partial derivatives. -/
theorem fderiv_apply_eq_partials (K : ℝ × ℝ → ℝ × ℝ × ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ K q w = w.1 • fderiv ℝ K q (1, 0) + w.2 • fderiv ℝ K q (0, 1) := by
  have : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]

/-- The normal vector of a chart is independent of the velocity of a curve of the chart, where
the chart is an immersion and the plane curve has a velocity. -/
theorem linearIndependent_deriv_chartNormal {K : ℝ × ℝ → ℝ × ℝ × ℝ} {σ : ℝ → ℝ × ℝ} {s : ℝ}
    (hK : DifferentiableAt ℝ K (σ s)) (hinj : Function.Injective (fderiv ℝ K (σ s)))
    (hσ : DifferentiableAt ℝ σ s) (hσ' : deriv σ s ≠ 0) :
    LinearIndependent ℝ ![deriv (fun s => K (σ s)) s, chartNormal K (σ s)] := by
  have hd : deriv (fun s => K (σ s)) s = fderiv ℝ K (σ s) (deriv σ s) :=
    (hK.hasFDerivAt.comp_hasDerivAt s hσ.hasDerivAt).deriv
  rw [hd, fderiv_apply_eq_partials]
  refine linearIndependent_cross3 (linearIndependent_partials hinj) ?_
  rw [← fderiv_apply_eq_partials]
  intro h0
  exact hσ' (hinj (h0.trans (map_zero _).symm))

end RibbonGraphB

end
