/-
Solid tori in the sphere and in the product of a circle and a sphere.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Splittings into solid tori

The stereographic projection of radius `√3` puts the solid torus of revolution with radii two and
one in the 3-sphere so that what is outside is a solid torus. The band round the equator times
the circle leaves two solid tori of the product of a circle and the 2-sphere.

## Main results

* `Manifold3.SolidTorusSplitting.exists_chart_compl_revolution`
* `Manifold3.SolidTorusSplitting.exists_equatorBand`
-/

open Set Topology Metric

noncomputable section

namespace Manifold3.SolidTorusSplitting

private theorem mem_sphere_four {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

private theorem mem_sphere_three {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem re_sq_add_im_sq (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
  rw [← v.normSq_coe, Complex.normSq_apply]
  ring

private theorem re_sq_add_im_sq_le (w : closedBall (0 : ℂ) 1) :
    (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
  have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
  rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h

/-- The length left over by a point of the disc of radius `√3 / 2`. -/
private def rest (w : ℂ) : ℝ :=
  √(1 - 3 / 4 * (w.re ^ 2 + w.im ^ 2))

private theorem continuous_rest : Continuous rest := by
  unfold rest; fun_prop

private theorem rest_sq (w : closedBall (0 : ℂ) 1) :
    rest w ^ 2 = 1 - 3 / 4 * ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) :=
  Real.sq_sqrt (by linarith [re_sq_add_im_sq_le w])

private theorem half_le_rest (w : closedBall (0 : ℂ) 1) : 1 / 2 ≤ rest w :=
  Real.le_sqrt_of_sq_le (by linarith [re_sq_add_im_sq_le w])

private theorem exists_disc {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 3 / 4) :
    ∃ w : closedBall (0 : ℂ) 1, √3 / 2 * (w : ℂ).re = a ∧ √3 / 2 * (w : ℂ).im = b := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨⟨2 * a / √3, 2 * b / √3⟩, ?_⟩, by field_simp, by field_simp⟩
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_mk]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private theorem exists_circle {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    ∃ v : Circle, √(a ^ 2 + b ^ 2) * (v : ℂ).re = a ∧ √(a ^ 2 + b ^ 2) * (v : ℂ).im = b := by
  have hs : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  refine ⟨⟨⟨a / √(a ^ 2 + b ^ 2), b / √(a ^ 2 + b ^ 2)⟩, ?_⟩, by field_simp, by field_simp⟩
  rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_mk]
  field_simp
  rw [Real.sq_sqrt h.le]

/-- A chart of the 3-sphere in which what is outside the solid torus of revolution with radii two
and one is a solid torus. -/
theorem exists_chart_compl_revolution :
    ∃ e : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding e ∧
      Nonempty (Circle × closedBall (0 : ℂ) 1 ≃ₜ
        ↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ) := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let D : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 3
  have hD : ∀ x, 0 < D x := fun x => by positivity
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun x =>
    WithLp.toLp 2 ![(D x - 6) / D x, 2 * √3 * x 2 / D x, 2 * √3 * x 0 / D x, 2 * √3 * x 1 / D x]
  have hfS : ∀ x, f x ∈ S := fun x => mem_sphere_four.2 <| by
    have := (hD x).ne'
    simp [f]
    field_simp
    rw [h3]
    ring
  have hf0 : ∀ x, f x 0 < 1 := fun x => by
    simp [f]
    rw [div_lt_one (hD x)]
    linarith
  have hq : ∀ p : {p : S | (p : EuclideanSpace ℝ (Fin 4)) 0 < 1},
      0 < 1 - (p.1 : EuclideanSpace ℝ (Fin 4)) 0 := fun p => sub_pos.2 p.2
  let E : EuclideanSpace ℝ (Fin 3) ≃ₜ {p : S | (p : EuclideanSpace ℝ (Fin 4)) 0 < 1} :=
    { toFun := fun x => ⟨⟨f x, hfS x⟩, hf0 x⟩
      invFun := fun p => WithLp.toLp 2
        ![√3 * p.1.1 2 / (1 - p.1.1 0), √3 * p.1.1 3 / (1 - p.1.1 0),
          √3 * p.1.1 1 / (1 - p.1.1 0)]
      left_inv := fun x => by
        have := (hD x).ne'
        ext i; fin_cases i <;> simp [f] <;> field_simp <;> rw [h3] <;> ring
      right_inv := fun p => by
        have hp := mem_sphere_four.1 p.1.2
        have hq := (hq p).ne'
        have hDp : D (WithLp.toLp 2 ![√3 * p.1.1 2 / (1 - p.1.1 0),
            √3 * p.1.1 3 / (1 - p.1.1 0), √3 * p.1.1 1 / (1 - p.1.1 0)]) =
              6 / (1 - p.1.1 0) := by
          simp [D]
          field_simp
          rw [h3]
          linear_combination 3 * hp
        refine Subtype.ext (Subtype.ext ?_)
        ext i; fin_cases i <;> simp [f, hDp] <;> field_simp <;> (try rw [h3]) <;> ring
      continuous_toFun := by
        refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
          |>.subtype_mk _
        fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) fun x => (hD x).ne'
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) fun p => (hq p).ne' }
  have hO : IsOpen {p : S | (p : EuclideanSpace ℝ (Fin 4)) 0 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨_, hO.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding, ?_⟩
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1 ↔
      3 / 4 < f x 2 ^ 2 + f x 3 ^ 2 := fun x => by
    have h : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    have hr := Real.sq_sqrt h
    have hr0 := Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)
    have := hD x
    have e : f x 2 ^ 2 + f x 3 ^ 2 = 12 * √(x 0 ^ 2 + x 1 ^ 2) ^ 2 / D x ^ 2 := by
      rw [hr]
      simp [f]
      field_simp
      rw [h3]
      ring
    rw [e, lt_div_iff₀ (by positivity)]
    constructor
    · intro hx
      have : D x < 4 * √(x 0 ^ 2 + x 1 ^ 2) := by simp only [D]; nlinarith
      nlinarith
    · intro hx
      have : D x < 4 * √(x 0 ^ 2 + x 1 ^ 2) := by nlinarith
      simp only [D] at this
      nlinarith
  have himage : (fun x => ((E x).1 : S)) '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1} =
      {p : S | 3 / 4 < (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + p.1 3 ^ 2} := by
    ext p
    refine ⟨fun ⟨x, hx, hxp⟩ => hxp ▸ (hmem x).1 hx, fun hp => ?_⟩
    have hp0 : (p : EuclideanSpace ℝ (Fin 4)) 0 < 1 := by
      by_contra h
      have := mem_sphere_four.1 p.2
      have hp' : 3 / 4 < (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + p.1 3 ^ 2 := hp
      nlinarith
    obtain ⟨x, hx⟩ := E.surjective ⟨p, hp0⟩
    exact ⟨x, (hmem x).2 (by rw [show f x = p.1 from congrArg (fun q => q.1.1) hx]; exact hp),
      congrArg Subtype.val hx⟩
  let g : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 4) := fun q =>
    WithLp.toLp 2 ![rest q.2 * (q.1 : ℂ).re, rest q.2 * (q.1 : ℂ).im,
      √3 / 2 * (q.2 : ℂ).re, √3 / 2 * (q.2 : ℂ).im]
  have hgS : ∀ q, g q ∈ S := fun q => mem_sphere_four.2 <| by
    simp [g, mul_pow, div_pow, h3]
    linear_combination rest_sq q.2 + rest (q.2 : ℂ) ^ 2 * re_sq_add_im_sq q.1
  let G : Circle × closedBall (0 : ℂ) 1 →
      ↥({p : S | 3 / 4 < (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + p.1 3 ^ 2}ᶜ) := fun q =>
    ⟨⟨g q, hgS q⟩, fun h => by
      have h' : 3 / 4 < g q 2 ^ 2 + g q 3 ^ 2 := h
      simp [g, mul_pow, div_pow, h3] at h'
      linarith [re_sq_add_im_sq_le q.2]⟩
  have hGc : Continuous G := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
      |>.subtype_mk _
    have := continuous_rest
    fin_cases i <;> simp <;> fun_prop
  have hG : Function.Bijective G := by
    refine ⟨fun q q' h => ?_, fun p => ?_⟩
    · have h' : g q = g q' := congrArg (fun z => z.1.1) h
      have e : ∀ i, g q i = g q' i := fun i => by rw [h']
      have h2 := e 2; have h5 := e 3; have h0 := e 0; have h1 := e 1
      simp [g, hs.ne'] at h0 h1 h2 h5
      have hw : q.2 = q'.2 := Subtype.ext (Complex.ext h2 h5)
      rw [hw] at h0 h1
      have hr : rest (q'.2 : ℂ) ≠ 0 := by linarith [half_le_rest q'.2]
      simp [hr] at h0 h1
      exact Prod.ext (Circle.ext (Complex.ext h0 h1)) hw
    · have hp := mem_sphere_four.1 p.1.2
      have hp' : p.1.1 2 ^ 2 + p.1.1 3 ^ 2 ≤ 3 / 4 := not_lt.1 p.2
      obtain ⟨w, hw2, hw3⟩ := exists_disc hp'
      obtain ⟨v, hv0, hv1⟩ := exists_circle (a := p.1.1 0) (b := p.1.1 1) (by linarith)
      have hr : rest (w : ℂ) = √(p.1.1 0 ^ 2 + p.1.1 1 ^ 2) := by
        rw [rest, show p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 - (p.1.1 2 ^ 2 + p.1.1 3 ^ 2) by linarith,
          ← hw2, ← hw3]
        congr 1
        rw [mul_pow, mul_pow, div_pow, h3]
        ring
      refine ⟨(v, w), Subtype.ext (Subtype.ext ?_)⟩
      ext i; fin_cases i <;> simp [G, g, hr, hv0, hv1, hw2, hw3]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hG) hGc).trans
    (Homeomorph.setCongr (congrArg compl himage.symm))⟩

/-- A band round the equator times the circle in the product of a circle and the 2-sphere, outside
which are two solid tori. -/
theorem exists_equatorBand :
    ∃ c : (Circle × Circle) × ℝ → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsOpenEmbedding c ∧
      Nonempty ((Circle × closedBall (0 : ℂ) 1) ⊕ (Circle × closedBall (0 : ℂ) 1) ≃ₜ
        ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let O : Set (Circle × S) := {q | |(q.2 : EuclideanSpace ℝ (Fin 3)) 2| < 1}
  have habs : ∀ t : ℝ, |t / (1 + |t|)| = |t| / (1 + |t|) := fun t => by
    rw [abs_div, abs_of_pos (show 0 < 1 + |t| by positivity)]
  have hlt : ∀ t : ℝ, |t / (1 + |t|)| < 1 := fun t => by
    rw [habs, div_lt_one (by positivity)]; linarith
  have hsq : ∀ t : ℝ, 0 < 1 - (t / (1 + |t|)) ^ 2 := fun t => by
    rw [← sq_abs]; nlinarith [hlt t, abs_nonneg (t / (1 + |t|))]
  let f : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => WithLp.toLp 2
    ![√(1 - (p.2 / (1 + |p.2|)) ^ 2) * (p.1.2 : ℂ).re,
      √(1 - (p.2 / (1 + |p.2|)) ^ 2) * (p.1.2 : ℂ).im, p.2 / (1 + |p.2|)]
  have hfS : ∀ p, f p ∈ S := fun p => mem_sphere_three.2 <| by
    simp only [f, Matrix.cons_val, mul_pow, Real.sq_sqrt (hsq _).le]
    linear_combination (1 - (p.2 / (1 + |p.2|)) ^ 2) * re_sq_add_im_sq p.1.2
  have hpos : ∀ q : O, 0 < 1 - (q.1.2 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := fun q => by
    have h : |(q.1.2 : EuclideanSpace ℝ (Fin 3)) 2| < 1 := q.2
    rw [← sq_abs]; nlinarith [abs_nonneg ((q.1.2 : EuclideanSpace ℝ (Fin 3)) 2)]
  have hcirc : ∀ q : O, (⟨q.1.2.1 0 / √(1 - q.1.2.1 2 ^ 2), q.1.2.1 1 / √(1 - q.1.2.1 2 ^ 2)⟩ : ℂ)
      ∈ Submonoid.unitSphere ℂ := fun q => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_mk]
    have := (Real.sqrt_pos.2 (hpos q)).ne'
    field_simp
    rw [Real.sq_sqrt (hpos q).le]
    linarith [mem_sphere_three.1 q.1.2.2]
  let E : (Circle × Circle) × ℝ ≃ₜ O :=
    { toFun := fun p => ⟨(p.1.1, ⟨f p, hfS p⟩), by simpa [O, f] using hlt p.2⟩
      invFun := fun q => ((q.1.1, ⟨_, hcirc q⟩), q.1.2.1 2 / (1 - |q.1.2.1 2|))
      left_inv := fun p => by
        have hne : √(1 - (p.2 / (1 + |p.2|)) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hsq _)).ne'
        refine Prod.ext (Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_))) ?_
        · simp [f, hne]
        · simp [f, hne]
        · have : (0 : ℝ) < 1 + |p.2| := by positivity
          simp [f, habs]
          field_simp
          ring
      right_inv := fun q => by
        have hq : |q.1.2.1 2| < 1 := q.2
        have h1 : 0 < 1 - |q.1.2.1 2| := by linarith
        have e : q.1.2.1 2 / (1 - |q.1.2.1 2|) / (1 + |q.1.2.1 2 / (1 - |q.1.2.1 2|)|) =
            q.1.2.1 2 := by
          rw [abs_div, abs_of_pos h1]
          field_simp
          ring
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have hne := (Real.sqrt_pos.2 (hpos q)).ne'
        ext i; fin_cases i <;> simp [f, e] <;> field_simp
      continuous_toFun := by
        refine (((continuous_fst.comp continuous_fst).prodMk
          (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i => ?_)) _))).subtype_mk _
        have h : Continuous fun p : (Circle × Circle) × ℝ => p.2 / (1 + |p.2|) :=
          Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        refine ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk ?_ _)).prodMk ?_
        · refine Complex.equivRealProdCLM.symm.continuous.comp
            (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_)
              (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_))
          all_goals exact (Real.sqrt_pos.2 (hpos q)).ne'
        · exact Continuous.div (by fun_prop) (by fun_prop) fun q =>
            (sub_pos.2 (show |q.1.2.1 2| < 1 from q.2)).ne' }
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  refine ⟨_, hO.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding, ?_⟩
  have himage : (fun p => ((E p).1 : Circle × S)) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      {q : Circle × S | |(q.2 : EuclideanSpace ℝ (Fin 3)) 2| < 1 / 2} := by
    have key : ∀ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 ↔ |t / (1 + |t|)| < 1 / 2 := fun t => by
      rw [habs, mem_Ioo, ← abs_lt, div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    ext q
    refine ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ ?_, fun hq => ?_⟩
    · show |f p 2| < 1 / 2
      simpa [f] using (key p.2).1 hp
    · have hq' : |(q.2 : EuclideanSpace ℝ (Fin 3)) 2| < 1 / 2 := hq
      obtain ⟨p, hp⟩ := E.surjective ⟨q, show |q.2.1 2| < 1 by linarith⟩
      refine ⟨p, (key p.2).2 ?_, congrArg Subtype.val hp⟩
      have : f p = q.2.1 := congrArg (fun z => z.1.2.1) hp
      rw [← this] at hq'
      simpa [f] using hq'
  let cap : ℝ → Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3) := fun ε z =>
    WithLp.toLp 2 ![√3 / 2 * (z.2 : ℂ).re, √3 / 2 * (z.2 : ℂ).im, ε * rest z.2]
  have hcapS : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ z, cap ε z ∈ S := fun ε hε z => mem_sphere_three.2 <| by
    simp [cap, mul_pow, div_pow, h3, hε]
    linear_combination rest_sq z.2
  have hcapO : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ z, ¬ |cap ε z 2| < 1 / 2 := fun ε hε z => by
    have : |ε| = 1 := by rwa [← sq_eq_one_iff.trans (abs_eq zero_le_one).symm]
    simp [cap, abs_mul, this, abs_of_nonneg ((half_le_rest z.2).trans' (by norm_num))]
    linarith [half_le_rest z.2]
  let G : (Circle × closedBall (0 : ℂ) 1) ⊕ (Circle × closedBall (0 : ℂ) 1) →
      ↥({q : Circle × S | |(q.2 : EuclideanSpace ℝ (Fin 3)) 2| < 1 / 2}ᶜ) :=
    Sum.elim (fun z => ⟨(z.1, ⟨cap 1 z, hcapS 1 (one_pow 2) z⟩), hcapO 1 (one_pow 2) z⟩)
      fun z => ⟨(z.1, ⟨cap (-1) z, hcapS (-1) (by norm_num) z⟩), hcapO (-1) (by norm_num) z⟩
  have hcap : ∀ ε : ℝ, Continuous (cap ε) := fun ε => by
    have := continuous_rest
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hGc : Continuous G := continuous_sum_dom.2
    ⟨(continuous_fst.prodMk ((hcap 1).subtype_mk _)).subtype_mk _,
      (continuous_fst.prodMk ((hcap (-1)).subtype_mk _)).subtype_mk _⟩
  have hG : Function.Bijective G := by
    refine ⟨fun z z' h => ?_, fun q => ?_⟩
    · rcases z with z | z <;> rcases z' with z' | z' <;>
        simp [G, cap, hs.ne', Prod.ext_iff] at h
      · exact congrArg Sum.inl (Prod.ext h.1 (Subtype.ext (Complex.ext h.2.1 h.2.2.1)))
      · exfalso; linarith [half_le_rest z.2, half_le_rest z'.2, h.2.2.2]
      · exfalso; linarith [half_le_rest z.2, half_le_rest z'.2, h.2.2.2]
      · exact congrArg Sum.inr (Prod.ext h.1 (Subtype.ext (Complex.ext h.2.1 h.2.2.1)))
    · have hq := mem_sphere_three.1 q.1.2.2
      have hq' : 1 / 2 ≤ |q.1.2.1 2| := not_lt.1 q.2
      have hsq' : 1 / 4 ≤ q.1.2.1 2 ^ 2 := by rw [← sq_abs]; nlinarith
      obtain ⟨w, hw0, hw1⟩ := exists_disc (a := q.1.2.1 0) (b := q.1.2.1 1) (by linarith)
      have hr : rest (w : ℂ) = |q.1.2.1 2| := by
        rw [rest, ← Real.sqrt_sq_eq_abs, show q.1.2.1 2 ^ 2 =
          1 - (q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2) by linarith, ← hw0, ← hw1]
        congr 1
        rw [mul_pow, mul_pow, div_pow, h3]
        ring
      rcases le_total 0 (q.1.2.1 2) with h | h
      · refine ⟨Sum.inl (q.1.1, w), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
        ext i; fin_cases i <;> simp [G, cap, hw0, hw1, hr, abs_of_nonneg h]
      · refine ⟨Sum.inr (q.1.1, w), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
        ext i; fin_cases i <;> simp [G, cap, hw0, hw1, hr, abs_of_nonpos h]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hG) hGc).trans
    (Homeomorph.setCongr (congrArg compl himage.symm))⟩

end Manifold3.SolidTorusSplitting

end
