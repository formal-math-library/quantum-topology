/-
The orientation of the solid tori that are glued to a circle bundle by linear maps.
-/
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.FurtherTheory.SolidTorusSign
import Canon.Lemmas.Links3.Seifert.LinearGluing
import Canon.Lemmas.Links3.Seifert.SolidTorusCollar
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.Topology.LocalDegree

/-!
# The orientation of linearly glued solid tori

A solid torus is glued to a boundary torus of the product of a sphere with holes and the circle by a
linear map.  Together with a collar it makes one embedded solid torus, and the determinant of the
linear map decides whether the inclusion of the solid torus preserves orientation.

## Main results

* `Published3.exists_solidTorus_of_linear`: the solid torus with its collar.
* `Published3.hasLocalSign_of_linear`: a solid torus that is glued with determinant `1` preserves
  orientation if the circle bundle does.
-/

open Metric Set Topology Manifold3 Filter
open scoped Manifold

namespace Published3

/-- The coordinates `c + (A r + B) exp (± i (β x + b y))`, `α x + a y` of space preserve
orientation at a point `(r, 0, 0)` where their Jacobian determinant is positive. -/
theorem isOrientationPreservingAt_polar (c : ℂ) {A B ε α β a b r : ℝ}
    (h : 0 < A * (ε * (A * r + B)) * (β * a - b * α)) :
    IsOrientationPreservingAt (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[c.re + (A * p 0 + B) * Real.cos (β * p 1 + b * p 2),
        c.im + ε * ((A * p 0 + B) * Real.sin (β * p 1 + b * p 2)), α * p 1 + a * p 2] :
        EuclideanSpace ℝ (Fin 3))) !₂[r, 0, 0] := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) !₂[r, 0, 0] := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((hp 0).const_mul A).add_const B
  have h2 := ((hp 1).const_mul β).add ((hp 2).const_mul b)
  refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
    (A := !![A, 0, 0; 0, ε * (A * r + B) * β, ε * (A * r + B) * b; 0, α, a]) (fun i => ?_)
    (Eventually.of_forall fun y => Continuous.continuousAt (by fun_prop)) ?_
  · fin_cases i
    · refine ((h1.mul h2.cos).const_add c.re).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
    · refine (((h1.mul h2.sin).const_mul ε).const_add c.im).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
      ring
    · refine (((hp 1).const_mul α).add ((hp 2).const_mul a)).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    simp
    linarith

/-- The circle of a collar at the distance `r` from the core of the thickened solid torus, in polar
coordinates around the centre of the boundary circle: it runs against the boundary orientation of
the complement. -/
theorem exists_collarCircle_polar {n : ℕ} (i : Fin (n + 2)) :
    ∃ (c : ℂ) (A B ε : ℝ), A * (ε * (A * (9 / 10) + B)) < 0 ∧ ∀ r x : ℝ,
      collarCircle n i (5 / 4 * r) (Circle.exp x) =
        ⟨c.re + (A * r + B) * Real.cos x, c.im + ε * ((A * r + B) * Real.sin x)⟩ := by
  have hx : ∀ s x : ℝ, (s : ℂ) * (Circle.exp x : ℂ) = ⟨s * Real.cos x, s * Real.sin x⟩ := by
    intro s x
    rw [Circle.coe_exp, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  induction i using Fin.cases with
  | zero =>
    refine ⟨0, -5 / 2, 4, 1, by norm_num, fun r x => ?_⟩
    refine (hx _ _).trans (Complex.ext ?_ ?_) <;>
      simp only [Complex.zero_re, Complex.zero_im] <;> ring
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      refine ⟨0, 5 / 16, 0, -1, by norm_num, fun r x => ?_⟩
      show ((1 / 4 * (5 / 4 * r) : ℝ) : ℂ) * ((Circle.exp x)⁻¹ : Circle) = _
      rw [← Circle.exp_neg, hx, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> ring
    | succ j =>
      have hr := HoledAnnulus.radius_pos j
      refine ⟨holeCentre n j, HoledAnnulus.radius n * (5 / 4), 0, -1, by nlinarith, fun r x => ?_⟩
      show holeCentre n j + ((HoledAnnulus.radius n * (5 / 4 * r) : ℝ) : ℂ) *
        ((Circle.exp x)⁻¹ : Circle) = _
      rw [← Circle.exp_neg, hx, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} {i : Fin (n + 2)} {α β a b : ℤ}
  {j : holedAnnulus n × Circle → M} {g : closedBall (0 : ℂ) 1 × Circle → M}

/-- A solid torus that is glued to a boundary torus by a linear map of determinant `±1` makes one
embedded solid torus with a collar of this boundary torus. -/
theorem exists_solidTorus_of_linear (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hdet : IsUnit (α * b - β * a))
    (hb : ∀ u w, g (torusToSolidTorus (u, w)) =
      j (boundaryCircle n i (u ^ β * w ^ b), u ^ α * w ^ a))
    (hm : ∀ x, g x ∈ range j → ‖(x.1 : ℂ)‖ = 1) :
    ∃ e : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding e ∧
      (∀ x, e (innerTorus x) = g x) ∧
      ∀ (u w : Circle) (t : unitInterval) (h : _ ∈ holedAnnulus n), e (outerTorus ((u, w), t)) =
        j (⟨collarCircle n i (1 + t / 4) (u ^ β * w ^ b), h⟩, u ^ α * w ^ a) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_torus hdet
  have ht : ∀ t : unitInterval, 1 + (t : ℝ) / 4 ∈ Icc (1 : ℝ) (5 / 4) := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  let k : (Circle × Circle) × unitInterval → M := fun x =>
    j (⟨collarCircle n i (1 + x.2 / 4) (φ x.1).1, collarCircle_mem i (ht x.2) _⟩, (φ x.1).2)
  have hk : ∀ x y, k x = k y → x = y := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hj.injective h)
    obtain ⟨h3, h4⟩ := collarCircle_inj (ht x.2) (ht y.2) (congrArg Subtype.val h1)
    exact Prod.ext (φ.injective (Prod.ext h4 h2)) (Subtype.ext (by linarith))
  have hφc : Continuous fun x : (Circle × Circle) × unitInterval => φ x.1 :=
    φ.continuous.comp continuous_fst
  have hc : Continuous k := hj.continuous.comp ((((continuous_collarCircle n i).comp
    (Continuous.prodMk (by fun_prop) (continuous_fst.comp hφc))).subtype_mk _).prodMk
      (continuous_snd.comp hφc))
  have h0 : ∀ x, k (x, 0) = g (torusToSolidTorus x) := fun x => by
    refine Eq.trans ?_ (hb x.1 x.2).symm
    refine congrArg j (Prod.ext (Subtype.ext ?_)
      (show (φ x).2 = _ from congrArg Prod.snd (hφ x.1 x.2)))
    show collarCircle n i (1 + 0 / 4) (φ x).1 = _
    rw [zero_div, add_zero, collarCircle_one, hφ x.1 x.2]
  have hm' : ∀ x z, g x = k z ↔ ∃ y, x = torusToSolidTorus y ∧ z = (y, 0) := fun x z => by
    refine ⟨fun h => ?_, ?_⟩
    · let u : Circle := ⟨x.1, mem_sphere_zero_iff_norm.2 (hm x ⟨_, h.symm⟩)⟩
      exact ⟨(u, x.2), rfl, hk _ _ (h.symm.trans (h0 (u, x.2)).symm)⟩
    · rintro ⟨y, rfl, rfl⟩
      exact (h0 y).symm
  obtain ⟨e, he, hin, hout⟩ := exists_solidTorus_union hg
    (hc.isClosedEmbedding fun x y h => hk x y h) hm'
  refine ⟨e, he, hin, fun u w t h => (hout ((u, w), t)).trans (congrArg j ?_)⟩
  exact Prod.ext (Subtype.ext (congrArg (fun x => collarCircle n i (1 + t / 4) x.1) (hφ u w)))
    (show (φ (u, w)).2 = _ from congrArg Prod.snd (hφ u w))

open FurtherTheory.SolidTorus in
/-- A solid torus that is glued to a boundary torus by a linear map of determinant `1` preserves
orientation if the circle bundle does: in coordinates both inclusions have the local sign `1`. -/
theorem hasLocalSign_of_linear [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hdet : α * b - β * a = 1)
    (hb : ∀ u w, g (torusToSolidTorus (u, w)) =
      j (boundaryCircle n i (u ^ β * w ^ b), u ^ α * w ^ a))
    (hm : ∀ x, g x ∈ range j → ‖(x.1 : ℂ)‖ = 1) {f F : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ∀ y h, f y = j (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2)))
    (hs : ∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus n) → o.HasLocalSign f y 1)
    (hF : IsCoordinateMap g F) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖planePart y‖ < 1) :
    o.HasLocalSign F y 1 := by
  obtain ⟨e, he, hin, hout⟩ := exists_solidTorus_of_linear hj hg (hdet ▸ isUnit_one) hb hm
  obtain ⟨E, hE⟩ := exists_isCoordinateMap e
  -- polar coordinates of the solid torus, and of the bundle near the boundary circle
  let Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), p 2]
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[9 / 10, 0, 0]
  have hΓ : IsOrientationPreservingAt Γ p₀ := by
    have h := isOrientationPreservingAt_polar 0 (A := 1) (B := 0) (ε := 1) (α := 0) (β := 1)
      (a := 1) (b := 0) (r := 9 / 10) (by norm_num)
    simpa [Γ, p₀] using h
  obtain ⟨c, A, B, ε, hA, hcol⟩ := exists_collarCircle_polar i
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[c.re + (A * p 0 + B) * Real.cos (β * p 1 + b * p 2),
      c.im + ε * ((A * p 0 + B) * Real.sin (β * p 1 + b * p 2)), α * p 1 + a * p 2]
  have hΨ : IsOrientationPreservingAt Ψ p₀ := isOrientationPreservingAt_polar c (by
    have h : (α : ℝ) * b - β * a = 1 := by exact_mod_cast hdet
    rw [show (β : ℝ) * a - b * α = -1 by linarith]
    linarith)
  have hΨp : ⟨Ψ p₀ 0, Ψ p₀ 1⟩ ∈ interior (holedAnnulus n) := by
    have h : (⟨Ψ p₀ 0, Ψ p₀ 1⟩ : ℂ) = _ := (hcol (p₀ 0) (β * p₀ 1 + b * p₀ 2)).symm
    rw [h]
    exact collarCircle_mem_interior i ⟨by norm_num [p₀], by norm_num [p₀]⟩ _
  have hexp : ∀ (k l : ℤ) (x y : ℝ), Circle.exp x ^ k * Circle.exp y ^ l =
      Circle.exp (k * x + l * y) := fun k l x y => by
    rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul]
  have hplane : ∀ p, planePart (Γ p) = ((p 0 : ℝ) : ℂ) * Circle.exp (p 1) := fun p => by
    rw [Circle.coe_exp, Complex.exp_mul_I, planePart]
    simp only [Γ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hΨE : f ∘ Ψ =ᶠ[𝓝 p₀] E ∘ Γ := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 4 / 5 < p 0 ∧ p 0 < 1} :=
      (isOpen_lt continuous_const h0).and (isOpen_lt h0 continuous_const)
    filter_upwards [hopen.mem_nhds ⟨by norm_num [p₀], by norm_num [p₀]⟩] with p hp
    let t : unitInterval := ⟨5 * p 0 - 4, by linarith [hp.1], by linarith [hp.2]⟩
    have ht : 1 + (t : ℝ) / 4 = 5 / 4 * p 0 := by
      show 1 + (5 * p 0 - 4) / 4 = _
      ring
    have h1 : (⟨Ψ p 0, Ψ p 1⟩ : ℂ) =
        collarCircle n i (1 + t / 4) (Circle.exp (p 1) ^ β * Circle.exp (p 2) ^ b) := by
      rw [hexp, ht]
      exact (hcol (p 0) (β * p 1 + b * p 2)).symm
    have h2 := collarCircle_mem (n := n) i (s := 1 + t / 4)
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩ (Circle.exp (p 1) ^ β * Circle.exp (p 2) ^ b)
    have h3 : planePart (Γ p) ∈ closedBall (0 : ℂ) 1 := by
      rw [hplane, mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hp.1])]
      exact hp.2.le
    have h4 : planePart (Γ p) = (((4 + (5 * p 0 - 4)) / 5 : ℝ) : ℂ) * Circle.exp (p 1) := by
      rw [hplane, show (4 + (5 * p 0 - 4)) / 5 = p 0 by ring]
    have h5 : E (Γ p) = e (outerTorus ((Circle.exp (p 1), Circle.exp (p 2)), t)) :=
      (hE (Γ p) h3).trans (congrArg e (Prod.ext (Subtype.ext h4) rfl))
    exact (hf (Ψ p) (h1 ▸ h2)).trans ((congrArg j (Prod.ext (Subtype.ext h1)
      (hexp α a (p 1) (p 2)).symm)).trans ((hout _ _ t h2).symm.trans h5.symm))
  have hΓ0 : ‖planePart (Γ p₀)‖ < 1 := by
    rw [hplane, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num [p₀]
  obtain ⟨U, hU, hpU, -, hc, hi⟩ := hE.exists_injOn he hΓ0
  obtain ⟨s, hs'⟩ := o.exists_hasLocalSign (by norm_num) hU hc hi hpU
  obtain rfl : s = 1 := FurtherTheory.hasLocalSign_unique
    (hs'.comp_isOrientationPreservingAt hΓ)
    (((hs _ hΨp).comp_isOrientationPreservingAt hΨ).congr hΨE)
  -- the solid torus is the part of radius `4 / 5` of the thickened one
  let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    !₂[4 / 5 * z 0, 4 / 5 * z 1, z 2]
  have hL : IsOrientationPreservingAt L y := by
    have hp : ∀ k : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y := fun k =>
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
      (A := Matrix.diagonal ![4 / 5, 4 / 5, 1]) (fun k => ?_)
      (Eventually.of_forall fun z => Continuous.continuousAt (by fun_prop)) ?_
    · fin_cases k
      · exact ((hp 0).const_mul (4 / 5)).congr_fderiv (by ext; simp [Fin.sum_univ_three])
      · exact ((hp 1).const_mul (4 / 5)).congr_fderiv (by ext; simp [Fin.sum_univ_three])
      · exact (hp 2).congr_fderiv (by ext; simp [Fin.sum_univ_three])
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]
      show (0 : ℝ) < 4 / 5 * (4 / 5) * 1
      norm_num
  have hLp : ∀ z, planePart (L z) = ((4 / 5 : ℝ) : ℂ) * planePart z := fun z => by
    simp only [planePart, L, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  have hLn : ∀ z, ‖planePart z‖ < 1 → ‖planePart (L z)‖ < 1 := fun z hz => by
    rw [hLp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ((hE.hasLocalSign he hΓ0 (hLn y hy) hs').comp_isOrientationPreservingAt hL).congr ?_
  filter_upwards [(isOpen_lt continuous_planePart.norm continuous_const).mem_nhds hy] with z hz
  refine (hE (L z) (mem_closedBall_zero_iff.2 (hLn z hz).le)).trans (Eq.trans (congrArg e ?_)
    ((hin _).trans (hF z (mem_closedBall_zero_iff.2 (le_of_lt hz))).symm))
  exact Prod.ext (Subtype.ext (hLp z)) rfl

omit [TopologicalSpace M] [T2Space M] in
/-- Every map of the solid torus can be read in the coordinates `(Re z, Im z, x)` with
`w = exp (i x)`. -/
theorem exists_coordinateMap (T : closedBall (0 : ℂ) 1 × Circle → M) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → M,
      ∀ y h, F y = T (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2)) := by
  obtain ⟨F, hF⟩ := FurtherTheory.SolidTorus.exists_isCoordinateMap T
  have hp : ∀ z, FurtherTheory.SolidTorus.planePart z = ⟨z 0, z 1⟩ := fun z =>
    (Complex.mk_eq_add_mul_I _ _).symm
  exact ⟨F, fun y h => (hF y ((hp y).symm ▸ h)).trans
    (congrArg T (Prod.ext (Subtype.ext (hp y)) rfl))⟩

omit [T2Space M] in
/-- A solid torus of a Dehn filling meets the other piece in its boundary only. -/
theorem norm_eq_one_of_mem_range {k : ℕ} {K : Type*} [TopologicalSpace K] {j : K → M}
    {g : Fin k → closedBall (0 : ℂ) 1 × Circle → M} {T : Fin k → Set K} {γ : Fin k → Circle → K}
    (h : IsDehnFillingGluing j g T γ) {i : Fin k} {x : closedBall (0 : ℂ) 1 × Circle}
    (hx : g i x ∈ range j) : ‖(x.1 : ℂ)‖ = 1 := by
  have h1 : g i x ∈ g i '' {x | ‖(x.1 : ℂ)‖ = 1} := by
    rw [h.2.2.2.2.2.1 i, ← h.2.2.2.2.1 i]
    exact ⟨hx, x, rfl⟩
  exact ((h.2.1 i).injective.mem_set_image).1 h1

omit [T2Space M] in
/-- In a Dehn filling of a sphere with holes times the circle by linear maps of determinant `1` the
solid tori preserve orientation if the circle bundle does. -/
theorem hasLocalSign_tube [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {g : Fin (n + 2) → closedBall (0 : ℂ) 1 × Circle → M}
    {γ : Fin (n + 2) → Circle → holedAnnulus n × Circle}
    (h : IsDehnFillingGluing j g (boundaryTorus n) γ) (hdet : α * b - β * a = 1)
    (hb : ∀ u w, g i (torusToSolidTorus (u, w)) =
      j (boundaryCircle n i (u ^ β * w ^ b), u ^ α * w ^ a))
    {f F : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ∀ y h, f y = j (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2)))
    (hs : ∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus n) → o.HasLocalSign f y 1)
    (hF : ∀ y h, F y = g i (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2))) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖(⟨y 0, y 1⟩ : ℂ)‖ < 1) : o.HasLocalSign F y 1 := by
  have := h.t2Space
  have hp : ∀ z, FurtherTheory.SolidTorus.planePart z = ⟨z 0, z 1⟩ := fun z =>
    (Complex.mk_eq_add_mul_I _ _).symm
  exact hasLocalSign_of_linear h.1 (h.2.1 i) hdet hb (fun x => norm_eq_one_of_mem_range h) hf hs
    (fun z hz => (hF z (hp z ▸ hz)).trans
      (congrArg (g i) (Prod.ext (Subtype.ext (hp z).symm) rfl))) ((hp y).symm ▸ hy)

end Published3
