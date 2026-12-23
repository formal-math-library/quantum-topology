/-
The sense of an annulus in the boundary of an oriented 3-manifold.
-/
import Canon.Lemmas.Sutured.CollarOrientation
import Canon.Lemmas.Torus.Covering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The sense of an annulus in the boundary

An immersed annulus in the boundary of an oriented 3-manifold has a sense: the sign by which an
outward vector, the velocity along the circle and the velocity across the annulus are a positive
frame.  The sense decides how the two ends of the annulus are to be run through as the boundary of
what lies beyond them, and an annulus between two parts of the boundary can be squeezed and reversed
to a collar as in a sutured manifold.

## Main definitions and results

* `Sutured.HasSense`: the sense of an annulus.
* `Sutured.exists_hasSense`: every immersed annulus has one.
* `Sutured.HasSense.isPositiveFrame_end_iff`: the boundary orientation of an end.
* `Sutured.exists_collar`: the collar of a suture.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Topology

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line is squeezed into an interval a little longer than `[-1, 1]`. -/
theorem exists_squeeze {b : ℝ} (hb : 0 < b) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    φ 1 = 1 ∧ φ (-1) = -1 ∧ ∀ t, |φ t| < 1 + b := by
  have hc : 0 < π / 2 / (1 + b) := by positivity
  have hc' : π / 2 / (1 + b) < π / 2 := div_lt_self (by positivity) (by linarith)
  obtain ⟨k, hk, hkc⟩ : ∃ k : ℝ, 0 < k ∧ Real.arctan k = π / 2 / (1 + b) :=
    ⟨_, Real.tan_pos_of_pos_of_lt_pi_div_two hc hc', Real.arctan_tan (by linarith) hc'⟩
  refine ⟨fun t => Real.arctan (k * t) / (π / 2 / (1 + b)),
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _, fun t => ?_, ?_, ?_,
    fun t => ?_⟩
  · have h := (((hasDerivAt_id t).const_mul k).arctan).div_const (π / 2 / (1 + b))
    exact lt_of_lt_of_eq (by positivity) h.deriv.symm
  · simp only [mul_one, hkc, div_self hc.ne']
  · simp only [mul_neg, mul_one, Real.arctan_neg, hkc, neg_div, div_self hc.ne']
  · rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, mul_div_cancel₀ _ (by positivity)]
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The plane over an immersed annulus is immersed. -/
theorem injective_mfderiv_comp_exp {a : Circle × ℝ → M}
    (ha : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ a)
    (hinj : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) a p)) (u : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => a (Circle.exp u.1, u.2)) u) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.1) u
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (SmoothCover.mdifferentiableAt_circleExp u.1).hasMFDerivAt.comp u hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) u
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasFDerivAt_snd.hasMFDerivAt
  have h3 := ((ha _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u (h1.prodMk h2)
  rw [show (fun u : ℝ × ℝ => a (Circle.exp u.1, u.2)) =
    a ∘ fun q : ℝ × ℝ => (Circle.exp q.1, q.2) from rfl, h3.mfderiv]
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨hx, hy⟩ := Prod.ext_iff.1 (hinj _ h)
  exact Prod.ext ((SmoothCover.mfderiv_circleExp_bijective u.1).1 hx) hy

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The velocity of a curve of an immersed plane. -/
theorem mfderiv_comp_apply_one {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g)
    {u e : ℝ × ℝ} {L : ℝ → ℝ × ℝ} {s : ℝ} (hs : L s = u) (hL : HasDerivAt L e s) :
    (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (g ∘ L) s (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e := by
  subst hs
  have h := mfderiv_comp_apply s ((hg (L s)).mdifferentiableAt (by simp))
    hL.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv] at h
  exact h.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (L s)) (one_smul ℝ e))

/-- The determinant changes its sign with the first vector. -/
theorem spaceDet_neg (u x y : E3) : spaceDet ![-u, x, y] = -spaceDet ![u, x, y] := by
  simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

/-- A frame is positive exactly when it is not so after its first vector is reversed, if it is a
basis. -/
theorem isPositiveFrame_neg_iff {o : Manifold.Orientation (𝓡∂ 3) M} {p : M}
    (u x y : TangentSpace (𝓡∂ 3) p) :
    IsPositiveFrame o p ![-u, x, y] ↔ IsPositiveFrame o p ![u, y, x] := by
  rw [isPositiveFrame_iff_det, isPositiveFrame_iff_det]
  have h1 : frameDet ![-u, x, y] = -frameDet ![u, x, y] := spaceDet_neg u x y
  have h2 := frameDet_combine u x y 0 1 1 0
  simp only [zero_smul, one_smul, zero_add, add_zero] at h2
  rw [h1, h2]
  norm_num

/-- The sense of an immersed plane in the boundary: the sign by which outward vectors and two
velocities of the plane are a positive frame. -/
theorem exists_sense [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
    {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g) (hb : ∀ u, g u ∈ (𝓡∂ 3).boundary M)
    (hinj : ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u)) :
    ∃ σ : ℤˣ, ∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → ∀ e f : ℝ × ℝ,
      (IsPositiveFrame o (g u) ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u f] ↔ 0 < ((σ : ℤ) : ℝ) * (e.1 * f.2 - e.2 * f.1)) := by
  let D : ∀ u, ℝ × ℝ →L[ℝ] E3 := fun u => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u
  have hD : ∀ u (a : ℝ) (ha : a ≠ 0) (e : ℝ × ℝ),
      D u e = (a⁻¹ * e.1) • D u (a, 0) + e.2 • D u (0, 1) := fun u a ha e => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [ha, mul_comm]
  have key : ∀ a : ℝ, a ≠ 0 → (∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν →
      IsPositiveFrame o (g u) ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((a, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)]) →
      ∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → ∀ e f : ℝ × ℝ,
      (IsPositiveFrame o (g u) ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u f] ↔ 0 < a⁻¹ * (e.1 * f.2 - e.2 * f.1)) :=
      fun a ha h u ν hν e f => by
    have h' := isPositiveFrame_combine_iff (h u ν hν) (a := a⁻¹ * e.1) (b := e.2)
      (c := a⁻¹ * f.1) (d := f.2)
    have he : ∀ e : ℝ × ℝ, (a⁻¹ * e.1) • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((a, 0) : ℝ × ℝ) +
        e.2 • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e := fun e => (hD u a ha e).symm
    rw [he, he] at h'
    rw [h']
    ring_nf
  rcases forall_isPositiveFrame_or_reversed o hg hb hinj with h | h
  · exact ⟨1, fun u ν hν e f => (key 1 one_ne_zero h u ν hν e f).trans (by simp)⟩
  · exact ⟨-1, fun u ν hν e f => (key (-1) (by norm_num) h u ν hν e f).trans (by norm_num)⟩

/-- The annulus `a` in the boundary has the sense `σ`: this is the sign by which an outward vector,
the velocity along the circle and the velocity across the annulus are a positive frame.  The circle
may be run through in the sense `κ` and the interval by a function `ψ`. -/
def HasSense (o : Manifold.Orientation (𝓡∂ 3) M) (a : Circle × ℝ → M) (σ : ℤˣ) : Prop :=
  ∀ (z : Circle) (κ : ℤˣ) (ψ : ℝ → ℝ) (s d : ℝ), HasDerivAt ψ d s →
    ∀ (x : M) (f h : ℝ → M), x = a (z ^ (κ : ℤ), ψ s) →
      (∀ r, f r = a ((z * Circle.exp r) ^ (κ : ℤ), ψ s)) → (∀ r, h r = a (z ^ (κ : ℤ), ψ r)) →
      ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) x ν →
        (IsPositiveFrame o x ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) h s (1 : ℝ)] ↔ 0 < ((σ * κ : ℤˣ) : ℤ) * d) ∧
        (IsPositiveFrame o x ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) h s (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ)] ↔ ((σ * κ : ℤˣ) : ℤ) * d < 0)

/-- An immersed annulus in the boundary has a sense. -/
theorem exists_hasSense [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
    {a : Circle × ℝ → M}
    (ha : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ a) (hb : ∀ p, a p ∈ (𝓡∂ 3).boundary M)
    (hinj : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) a p)) :
    ∃ σ, HasSense o a σ := by
  let g : ℝ × ℝ → M := fun u => a (Circle.exp u.1, u.2)
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g :=
    ha.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  obtain ⟨σ, hσ⟩ := exists_sense o hg (fun u => hb _) (injective_mfderiv_comp_exp ha hinj)
  refine ⟨σ, fun z κ ψ s d hψ x f h hx hf hh => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hz : ∀ r : ℝ, Circle.exp r ^ (κ : ℤ) = Circle.exp ((κ : ℤ) * r) := fun r => by
    rw [Circle.exp_intCast_mul]
  obtain rfl : x = g ((κ : ℤ) * θ, ψ s) := by rw [hx, hz]
  obtain rfl : f = g ∘ fun r : ℝ => ((κ : ℤ) * (θ + r), ψ s) :=
    funext fun r => by rw [hf, ← Circle.exp_add, hz]; rfl
  obtain rfl : h = g ∘ fun r : ℝ => ((κ : ℤ) * θ, ψ r) :=
    funext fun r => by rw [hh, hz]; rfl
  intro ν hν
  have h1 := mfderiv_comp_apply_one hg (u := ((κ : ℤ) * θ, ψ s)) (e := ((κ : ℤ), 0))
    (L := fun r : ℝ => ((κ : ℤ) * (θ + r), ψ s)) (s := 0) (by simp)
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_add θ).const_mul ((κ : ℤ) : ℝ) :
      HasDerivAt (fun r : ℝ => (κ : ℤ) * (θ + r)) ((κ : ℤ) : ℝ) 0).prodMk (hasDerivAt_const _ _))
  have h2 := mfderiv_comp_apply_one hg (u := ((κ : ℤ) * θ, ψ s)) (e := (0, d))
    (L := fun r : ℝ => ((κ : ℤ) * θ, ψ r)) (s := s) rfl ((hasDerivAt_const _ _).prodMk hψ)
  have h3 := hσ ((κ : ℤ) * θ, ψ s) ν hν
  refine ⟨(iff_of_eq (congrArg₂ (fun x y : E3 => IsPositiveFrame o _ ![(ν : E3), x, y])
      h1 h2)).trans ((h3 _ _).trans ?_),
    (iff_of_eq (congrArg₂ (fun x y : E3 => IsPositiveFrame o _ ![(ν : E3), x, y])
      h2 h1)).trans ((h3 _ _).trans ?_)⟩
  · simp [mul_assoc]
  · rw [Units.val_mul, Int.cast_mul, ← neg_pos]
    simp only [zero_mul, zero_sub, mul_neg]
    ring_nf

/-- The sense of the boundary orientation of an end of an annulus.  The end `ε`, run through in the
sense `κ`, is oriented as the boundary of what lies beyond it exactly when `κ` is the product of `ε`
and the sense of the annulus, if the outward vectors are the normals of the surface, and minus this
product, if the inward ones are. -/
theorem HasSense.isPositiveFrame_end_iff {o : Manifold.Orientation (𝓡∂ 3) M} {a : Circle × ℝ → M}
    {σ : ℤˣ} (hσ : HasSense o a σ) {z : Circle} {ε κ : ℤˣ} {x : M} {f h : ℝ → M}
    (hx : x = a (z ^ (κ : ℤ), (ε : ℤ))) (hf : ∀ r, f r = a ((z * Circle.exp r) ^ (κ : ℤ), (ε : ℤ)))
    (hh : ∀ r, h r = a (z ^ (κ : ℤ), (ε : ℤ) * (1 - r))) (ν : TangentSpace (𝓡∂ 3) x) :
    (Manifold.IsOutwardPointing (𝓡∂ 3) x ν → (IsPositiveFrame o x
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) h 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ)] ↔
        κ = σ * ε)) ∧
    (Manifold.IsOutwardPointing (𝓡∂ 3) x (-ν) → (IsPositiveFrame o x
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) h 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ)] ↔
        κ = -(σ * ε))) := by
  have hψ : HasDerivAt (fun r : ℝ => ((ε : ℤ) : ℝ) * (1 - r)) (-(ε : ℤ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul ((ε : ℤ) : ℝ)
  have key := hσ z κ _ 0 _ hψ x f h (by simpa using hx) (by simpa using hf) hh
  refine ⟨fun hν => (key ν hν).2.trans ?_, fun hν => ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or κ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  · have h1 := isPositiveFrame_neg_iff (o := o) (-ν) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) h 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ))
    rw [neg_neg] at h1
    refine h1.trans ((key _ hν).1.trans ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or κ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- **The collar of a suture.**  Let `a` be an annulus in the boundary of sense `σ`, longer than
`[-1, 1]` by `b`, whose two ends lie in disjoint sets `P` and `N`, the end `η` in `P`.  Then `a` can
be squeezed and reversed to a collar, with `P` at the upper end, of positive sense. -/
theorem exists_collar {o : Manifold.Orientation (𝓡∂ 3) M} {a : Circle × ℝ → M}
    (ha : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ a) (hemb : IsEmbedding a) {σ : ℤˣ}
    (hσ : HasSense o a σ) {P N : Set M} (hPN : Disjoint P N) {b : ℝ} (hb : 0 < b) {η : ℤˣ}
    (hP : ∀ z t, 1 ≤ t → t < 1 + b → a (z, (η : ℤ) * t) ∈ P)
    (hN : ∀ z t, 1 ≤ t → t < 1 + b → a (z, (η : ℤ) * -t) ∈ N)
    (hin : ∀ z t, |t| < 1 → a (z, t) ∉ P ∪ N) :
    ∃ c : C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; 𝓡∂ 3, M⟯, IsEmbedding c ∧
      range c ⊆ a '' {p | |p.2| ≤ 1 + b} ∧
      c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = a '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ∧
      c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = a '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∧
      (∀ p, c p ∈ P ↔ 1 ≤ p.2) ∧ (∀ p, c p ∈ N ↔ p.2 ≤ -1) ∧
      ∀ (z : Circle) (t : ℝ) (ν : TangentSpace (𝓡∂ 3) (c (z, t))),
        Manifold.IsOutwardPointing (𝓡∂ 3) (c (z, t)) ν → IsPositiveFrame o (c (z, t))
          ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z * Circle.exp s, t)) 0 (1 : ℝ),
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z, s)) t (1 : ℝ)] := by
  obtain ⟨φ, hφ, hφ', h1, h1', hφb⟩ := exists_squeeze hb
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  let κ : ℤˣ := σ * η
  let Q : Circle × ℝ → Circle × ℝ := fun p => (p.1 ^ (κ : ℤ), (η : ℤ) * φ p.2)
  have hQ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Q := by
    refine ContMDiff.prodMk ?_ ?_
    · rcases Int.units_eq_one_or κ with h | h
      · simpa [h] using contMDiff_fst
      · simpa [h] using contMDiff_fst.inv
    · exact (contDiff_const.mul hφ).contMDiff.comp contMDiff_snd
  have hunit : ∀ (ε : ℤˣ) (t : ℝ), ((ε : ℤ) : ℝ) * ((ε : ℤ) * t) = t := fun ε t => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hpow : ∀ z : Circle, (z ^ (κ : ℤ)) ^ (κ : ℤ) = z := fun z => by
    rcases Int.units_eq_one_or κ with h | h <;> simp [h]
  have habs : ∀ t : ℝ, |((η : ℤ) : ℝ) * t| = |t| := fun t => by
    rcases Int.units_eq_one_or η with h | h <;> simp [h]
  have hφe : IsEmbedding φ :=
    have := (isPreconnected_range hφ.continuous).ordConnected
    hmono.isEmbedding_of_ordConnected this
  have hQe : IsEmbedding Q := by
    let S : Circle × ℝ ≃ₜ Circle × ℝ :=
      { toFun := fun p => (p.1 ^ (κ : ℤ), (η : ℤ) * p.2)
        invFun := fun p => (p.1 ^ (κ : ℤ), (η : ℤ) * p.2)
        left_inv := fun p => Prod.ext (hpow _) (hunit _ _)
        right_inv := fun p => Prod.ext (hpow _) (hunit _ _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact S.isEmbedding.comp (IsEmbedding.id.prodMap hφe)
  have hge : ∀ t, 1 ≤ φ t ↔ 1 ≤ t := fun t => by
    simpa only [h1] using hmono.le_iff_le (a := 1) (b := t)
  have hle : ∀ t, φ t ≤ -1 ↔ t ≤ -1 := fun t => by
    simpa only [h1'] using hmono.le_iff_le (a := t) (b := -1)
  have hicc : ∀ t, |φ t| ≤ 1 ↔ t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h := and_congr (hmono.le_iff_le (a := -1) (b := t)) (hmono.le_iff_le (a := t) (b := 1))
    rw [h1, h1'] at h
    exact abs_le.trans h
  have hioo : ∀ t, |φ t| < 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := fun t => by
    have h := and_congr (hmono.lt_iff_lt (a := -1) (b := t)) (hmono.lt_iff_lt (a := t) (b := 1))
    rw [h1, h1'] at h
    exact abs_lt.trans h
  have hsurj : ∀ q : Circle × ℝ, |q.2| ≤ 1 → ∃ p, Q p = q ∧ |φ p.2| = |q.2| := fun q hq => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hφ.continuous.continuousOn (show (η : ℤ) * q.2 ∈ Icc (φ (-1)) (φ 1) by
        rw [h1, h1']; exact abs_le.1 ((habs _).trans_le hq))
    exact ⟨(q.1 ^ (κ : ℤ), t), Prod.ext (hpow _) (by simp only [Q, ht, hunit]), by rw [ht, habs]⟩
  refine ⟨⟨a ∘ Q, ha.comp hQ⟩, hemb.comp hQe, ?_, ?_, ?_, fun p => ⟨fun h => ?_, fun h => ?_⟩,
    fun p => ⟨fun h => ?_, fun h => ?_⟩, fun z t ν hν => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨Q p, by simpa only [Q, mem_ofPred_eq, habs] using (hφb _).le, rfl⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Q p, abs_le.1 ((habs _).trans_le ((hicc _).2 hp)), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl, hp⟩ := hsurj q (abs_le.2 hq)
      exact ⟨p, (hicc _).1 (hp.trans_le (abs_le.2 hq)), rfl⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Q p, abs_lt.1 ((habs _).trans_lt ((hioo _).2 hp)), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl, hp⟩ := hsurj q (abs_lt.2 hq).le
      exact ⟨p, (hioo _).1 (hp.trans_lt (abs_lt.2 hq)), rfl⟩
  · by_contra hp
    rcases lt_or_ge (-1) p.2 with h' | h'
    · exact hin (p.1 ^ (κ : ℤ)) ((η : ℤ) * φ p.2)
        ((habs _).trans_lt ((hioo _).2 ⟨h', not_le.1 hp⟩)) (Or.inl h)
    · refine disjoint_left.1 hPN h ?_
      have := hN (p.1 ^ (κ : ℤ)) (-φ p.2) (by linarith [(hle _).2 h'])
        ((neg_le_abs _).trans_lt (hφb _))
      rwa [neg_neg] at this
  · exact hP _ _ ((hge _).2 h) ((le_abs_self _).trans_lt (hφb _))
  · by_contra hp
    rcases lt_or_ge p.2 1 with h' | h'
    · exact hin (p.1 ^ (κ : ℤ)) ((η : ℤ) * φ p.2)
        ((habs _).trans_lt ((hioo _).2 ⟨not_le.1 hp, h'⟩)) (Or.inr h)
    · exact disjoint_left.1 hPN (hP _ _ ((hge _).2 h') ((le_abs_self _).trans_lt (hφb _))) h
  · have := hN (p.1 ^ (κ : ℤ)) (-φ p.2) (by linarith [(hle _).2 h])
      ((neg_le_abs _).trans_lt (hφb _))
    rwa [neg_neg] at this
  · refine (hσ z κ (fun r => (η : ℤ) * φ r) t ((η : ℤ) * deriv φ t)
      ((hφ.differentiable (by simp) t).hasDerivAt.const_mul _) _ _ _ rfl (fun r => rfl)
      (fun r => rfl) ν hν).1.2 ?_
    have : (((σ * κ : ℤˣ) : ℤ) : ℝ) * ((η : ℤ) * deriv φ t) = deriv φ t := by
      rw [show σ * κ = η by rw [← mul_assoc, Int.units_mul_self, one_mul], hunit]
    exact lt_of_lt_of_eq (hφ' t) this.symm

end Sutured

end
