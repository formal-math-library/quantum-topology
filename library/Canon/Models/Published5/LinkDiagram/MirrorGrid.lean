/-
Three pairs of basepoints on the grid of three and three circles on the torus, and its reflection.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram

/-!
# Grids on the torus and their reflections

Three horizontal and three vertical circles cut the torus into nine squares.  Every permutation `τ`
of three letters gives three of them, one in every row and one in every column, and every one of
these holds a pair of basepoints.  The reflection of the torus carries the pairs of one permutation
to those of another one.  No orientation-preserving diffeomorphism that keeps the two families of
circles carries two of the three squares in the same way.

## Main results

* `Published5.LinkDiagram.Grid.rook`, `Published5.LinkDiagram.Grid.secondPoint`: the grid diagram of
  a permutation and its second basepoints.
* `Published5.LinkDiagram.Grid.exists_det_nonpos`: the map that is not orientation preserving.
-/

open Set Topology Filter HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open scoped Manifold ContDiff Real

noncomputable section

namespace Published5.LinkDiagram.Grid

/-- The grid diagram with an `O` in row `τ i` of every column `i`. -/
def rook (τ : Equiv.Perm (Fin 3)) : _root_.Grid.Diagram 3 where
  O := τ
  X := τ * finRotate 3
  O_ne_X i := τ.injective.ne (by revert i; decide)

/-- The second basepoint in column `i`: it lies below the centre of the square in row `τ i`. -/
def secondPoint (τ : Equiv.Perm (Fin 3)) (i : Fin 3) : AngleTorus :=
  gridPoint 3 ((i : ℝ) + 1 / 2, (τ i : ℝ) + 1 / 4)

/-- The second basepoint lies in the square of the first one. -/
theorem secondPoint_mem_openSquare (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    secondPoint τ i ∈ openSquare 3 i (τ i) :=
  gridPoint_mem_openSquare i (τ i) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The two basepoints of a column are distinct. -/
theorem secondPoint_ne (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    secondPoint τ i ≠ squareCentre 3 i (τ i) := fun h => by
  have hi : ∀ j : Fin 3, (0 : ℝ) ≤ j ∧ (j : ℝ) + 1 ≤ 3 := fun j =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast j.2⟩
  have := congrArg Prod.snd (gridPoint_injOn (n := 3)
    ⟨⟨by linarith [(hi i).1], by push_cast; linarith [(hi i).2]⟩,
      ⟨by linarith [(hi (τ i)).1], by push_cast; linarith [(hi (τ i)).2]⟩⟩
    ⟨⟨by linarith [(hi i).1], by push_cast; linarith [(hi i).2]⟩,
      ⟨by linarith [(hi (τ i)).1], by push_cast; linarith [(hi (τ i)).2]⟩⟩ h)
  simp only [add_right_inj] at this
  norm_num at this

/-- Two points of one square are not separated by some of the circles. -/
theorem mem_connectedComponentIn {i j : Fin 3} {p q : AngleTorus} (hp : p ∈ openSquare 3 i j)
    (hq : q ∈ openSquare 3 i j) {C : Set AngleTorus}
    (hC : C ⊆ Manifold3.circleSet (horizontal 3) ∪ Manifold3.circleSet (vertical 3)) :
    q ∈ connectedComponentIn Cᶜ p :=
  (isPreconnected_openSquare i j).subset_connectedComponentIn hp
    ((openSquare_subset_compl i j).trans (compl_subset_compl.2 hC)) hq

/-- The inverse of a point of the circle in grid coordinates. -/
theorem inv_gridAngle (x : ℝ) : (gridAngle 3 x)⁻¹ = gridAngle 3 (3 - x) := by
  rw [gridAngle, gridAngle, ← Circle.exp_neg, Circle.exp_eq_exp]
  refine ⟨-1, ?_⟩
  push_cast
  ring

/-- The reflection carries column `i` to the column `2 - i`. -/
theorem reflection_column (i : Fin 3) (s t : ℝ) (hs : s = 1 / 2) :
    TorusSymmetries.reflection (gridPoint 3 ((i : ℝ) + s, t)) =
      gridPoint 3 (((Fin.rev i : Fin 3) : ℝ) + s, t) := by
  refine Prod.ext ((inv_gridAngle _).trans (congrArg (gridAngle 3) ?_)) rfl
  rw [Fin.val_rev, Nat.cast_sub i.2]
  push_cast
  linarith

/-- The reflection keeps every horizontal circle. -/
theorem range_reflection_horizontal (a : Fin 3) :
    range (TorusSymmetries.reflection ∘ horizontal 3 a) = range (horizontal 3 a) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨u⁻¹, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u⁻¹, Prod.ext (inv_inv u) rfl⟩

/-- The reflection permutes the vertical circles. -/
theorem range_reflection_vertical :
    (range fun a => range (TorusSymmetries.reflection ∘ vertical 3 a)) =
      range (range ∘ vertical 3) := by
  have h : ∀ a : Fin 3, range (TorusSymmetries.reflection ∘ vertical 3 a) =
      range (vertical 3 (-a)) := fun a => by
    have : (gridAngle 3 a)⁻¹ = gridAngle 3 ((-a : Fin 3) : ℝ) := by
      rw [inv_gridAngle, gridAngle_eq_iff three_ne_zero]
      fin_cases a
      · exact ⟨1, by simp⟩
      · exact ⟨0, by rw [show -(⟨1, _⟩ : Fin 3) = 2 from rfl]; norm_num⟩
      · exact ⟨0, by rw [show -(⟨2, _⟩ : Fin 3) = 1 from rfl]; norm_num⟩
    exact congrArg range (funext fun u => Prod.ext this rfl)
  simp only [h]
  exact (Equiv.neg (Fin 3)).surjective.range_comp (range ∘ vertical 3)

/-- The derivative of a map of the torus in a direction, read off from the two angles. -/
theorem hasDerivAt_im_angle {f : AngleTorus → AngleTorus} {p : AngleTorus}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) (v : ℂ) :
    HasDerivAt (fun s : ℝ => ((((f (AngleTorus.mk (p.1 * Circle.exp (s * v.re))
      (p.2 * Circle.exp (s * v.im)))).1 / (f p).1 : Circle) : ℂ).im))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) v).re 0 ∧
    HasDerivAt (fun s : ℝ => ((((f (AngleTorus.mk (p.1 * Circle.exp (s * v.re))
      (p.2 * Circle.exp (s * v.im)))).2 / (f p).2 : Circle) : ℂ).im))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) v).im 0 := by
  have h1 := hf.hasMFDerivAt.2
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p
  have h0 : ∀ q : AngleTorus, chartAt ℂ q q = 0 := fun q => by
    change AngleTorus.chart q q = 0
    rw [AngleTorus.chart_apply, AngleTorus.angleChart_apply, AngleTorus.angleChart_apply]
    simp
  have hv : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v 0 := by
    simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).mul_const v
  have h2 : HasFDerivAt (fun z => chartAt ℂ (f p) (f ((chartAt ℂ p).symm z))) D 0 := by
    have := h1
    simp only [writtenInExtChartAt, extChartAt, mfld_simps] at this
    rw [h0] at this
    exact this.hasFDerivAt univ_mem
  have h3 : HasDerivAt (fun s : ℝ => chartAt ℂ (f p) (f ((chartAt ℂ p).symm (s * v)))) (D v) 0 := by
    have h2' : HasFDerivAt (fun z => chartAt ℂ (f p) (f ((chartAt ℂ p).symm z))) D
        (((0 : ℝ) : ℂ) * v) := by
      rwa [Complex.ofReal_zero, zero_mul]
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2' hv
  have hs : ∀ a : Circle, Real.sin ((a : ℂ).arg) = (a : ℂ).im := fun a => by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  have hc : ∀ s : ℝ, (chartAt ℂ p).symm (s * v) = AngleTorus.mk (p.1 * Circle.exp (s * v.re))
      (p.2 * Circle.exp (s * v.im)) := fun s => by
    change (AngleTorus.chart p).symm _ = _
    rw [AngleTorus.chart_symm_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hq : ∀ x : AngleTorus, chartAt ℂ (f p) x = (((x.1 / (f p).1 : Circle) : ℂ).arg : ℂ) +
      (((x.2 / (f p).2 : Circle) : ℂ).arg : ℂ) * Complex.I := fun x => AngleTorus.chart_apply _ _
  have hp : AngleTorus.mk (p.1 * Circle.exp ((0 : ℝ) * v.re))
      (p.2 * Circle.exp ((0 : ℝ) * v.im)) = p := by
    rw [zero_mul, zero_mul, Circle.exp_zero, mul_one, mul_one]
    rfl
  simp only [hc] at h3
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).sin
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).sin
  constructor
  · convert hre using 1
    · funext s
      rw [← hs]
      change _ = Real.sin (chartAt ℂ (f p) _).re
      rw [hq]
      simp
    · change _ = Real.cos (chartAt ℂ (f p) (f (AngleTorus.mk _ _))).re * (D v).re
      rw [hp, h0]
      simp
      rfl
  · convert him using 1
    · funext s
      rw [← hs]
      change _ = Real.sin (chartAt ℂ (f p) _).im
      rw [hq]
      simp
    · change _ = Real.cos (chartAt ℂ (f p) (f (AngleTorus.mk _ _))).im * (D v).im
      rw [hp, h0]
      simp
      rfl

/-- The determinant of a real linear map of the plane that keeps the two axes. -/
theorem det_eq_mul {L : ℂ →L[ℝ] ℂ} (h1 : (L 1).im = 0) (h2 : (L Complex.I).re = 0) :
    L.det = (L 1).re * (L Complex.I).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h1, h2]

/-- The imaginary part of the quotient of two points of the circle, by grid coordinates. -/
theorem im_gridAngle_div (x y : ℝ) :
    ((gridAngle 3 x / gridAngle 3 y : Circle) : ℂ).im = Real.sin (2 * π * (x - y) / 3) := by
  rw [gridAngle, gridAngle, ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  congr 1
  push_cast
  ring

/-- A function with values of one sign to the right of a zero has a derivative of that sign. -/
theorem deriv_nonpos_of_eventually {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (h0 : f 0 = 0)
    (h : ∀ᶠ s in 𝓝[>] 0, f s ≤ 0) : a ≤ 0 := by
  refine le_of_tendsto hf.tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hpos
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hpos)) hs

variable {g : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hl : (range fun a => range (g ∘ horizontal 3 a)) = range (range ∘ horizontal 3))
  (hu : (range fun a => range (g ∘ vertical 3 a)) = range (range ∘ vertical 3))

/-- A bijection that carries a family of circles to another one carries their unions. -/
theorem image_circleSet {X Y : Type*} {n : ℕ} {f : X → Y} {c : Fin n → Circle → X}
    {c' : Fin n → Circle → Y} (h : (range fun a => range (f ∘ c a)) = range (range ∘ c')) :
    f '' Manifold3.circleSet c = Manifold3.circleSet c' := by
  rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion, ← sUnion_range, ← sUnion_range]
  refine congrArg sUnion (Eq.trans ?_ h)
  exact congrArg range (funext fun a => (range_comp f (c a)).symm)

include hl hu in
/-- A diffeomorphism of the torus that keeps the two families of circles carries the square of a
point to the square of its image. -/
theorem image_openSquare {i j i' j' : Fin 3} {x : AngleTorus} (hx : x ∈ openSquare 3 i j)
    (hgx : g x ∈ openSquare 3 i' j') : g '' openSquare 3 i j = openSquare 3 i' j' := by
  have hC : g '' (Manifold3.circleSet (horizontal 3) ∪ Manifold3.circleSet (vertical 3))ᶜ =
      (Manifold3.circleSet (horizontal 3) ∪ Manifold3.circleSet (vertical 3))ᶜ := by
    refine (image_compl_eq (f := g) g.toEquiv.bijective).trans ?_
    rw [image_union, image_circleSet hl, image_circleSet hu]
  rw [← connectedComponentIn_eq_openSquare three_ne_zero hx,
    ← connectedComponentIn_eq_openSquare three_ne_zero hgx]
  have h := g.toHomeomorph.image_connectedComponentIn (openSquare_subset_compl i j hx)
  rw [show g.toHomeomorph '' (Manifold3.circleSet (horizontal 3) ∪
    Manifold3.circleSet (vertical 3))ᶜ = _ from hC] at h
  exact h

/-- Turning a point of the circle by a small angle, in grid coordinates. -/
theorem gridAngle_mul_exp (x y : ℝ) :
    gridAngle 3 x * Circle.exp y = gridAngle 3 (x + 3 * y / (2 * π)) := by
  rw [gridAngle, gridAngle, ← Circle.exp_add]
  congr 1
  push_cast
  field_simp

/-- The points near the vertex `(2, 1)` of the grid on one diagonal through it. -/
theorem mk_mem_openSquare {s : ℝ} (hs : s ∈ Ioo 0 (2 * π / 3)) :
    AngleTorus.mk (gridAngle 3 2 * Circle.exp s) (gridAngle 3 1 * Circle.exp (-s)) ∈
        openSquare 3 2 0 ∧
      AngleTorus.mk (gridAngle 3 2 * Circle.exp (-s)) (gridAngle 3 1 * Circle.exp s) ∈
        openSquare 3 1 1 := by
  have h : 3 * s / (2 * π) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := hs.1; positivity
    · rw [div_lt_one (by positivity)]; have := hs.2; linarith
  have hn : 3 * -s / (2 * π) = -(3 * s / (2 * π)) := by ring
  simp only [gridAngle_mul_exp, hn]
  refine ⟨⟨(_, _), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩, ⟨(_, _), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩⟩ <;>
    norm_num <;> linarith [h.1, h.2]

/-- The two squares at the vertex `(1, 1)` of the grid lie on different sides of both circles. -/
theorem im_div_of_mem_openSquare {x : AngleTorus} :
    (x ∈ openSquare 3 0 0 → ((x.1 / gridAngle 3 1 : Circle) : ℂ).im < 0 ∧
      ((x.2 / gridAngle 3 1 : Circle) : ℂ).im < 0) ∧
    (x ∈ openSquare 3 1 1 → 0 < ((x.1 / gridAngle 3 1 : Circle) : ℂ).im ∧
      0 < ((x.2 / gridAngle 3 1 : Circle) : ℂ).im) := by
  have hneg : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → Real.sin (2 * π * (u - 1) / 3) < 0 := fun u hu =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hu.2])
      (by nlinarith [Real.pi_pos, hu.1])
  have hpos : ∀ u : ℝ, u ∈ Ioo (1 : ℝ) 2 → 0 < Real.sin (2 * π * (u - 1) / 3) := fun u hu =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2])
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hu hv
    exact ⟨(im_gridAngle_div u 1).trans_lt (hneg u hu), (im_gridAngle_div v 1).trans_lt (hneg v hv)⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two] at hu hv
    exact ⟨(hpos u hu).trans_eq (im_gridAngle_div u 1).symm,
      (hpos v hv).trans_eq (im_gridAngle_div v 1).symm⟩

/-- Only one of the three circles of a family lies on the line of the circle `1`. -/
theorem eq_one_of_im_eq_zero {b : Fin 3}
    (h : ((gridAngle 3 b / gridAngle 3 1 : Circle) : ℂ).im = 0) :
    gridAngle 3 b = gridAngle 3 1 := by
  rw [im_gridAngle_div] at h
  fin_cases b
  · exact absurd h (Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num; linarith [Real.pi_pos])
      (by norm_num; linarith [Real.pi_pos])).ne
  · simp
  · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith [Real.pi_pos])
      (by norm_num; linarith [Real.pi_pos])).ne'

include hl hu in
/-- **A map that is not orientation preserving.**  Suppose that a diffeomorphism of the torus keeps
the two families of three circles, carries the square in column `2` and row `0` to that in column
`0` and row `0`, and keeps the square in column `1` and row `1`.  Then it reverses the orientation
at the vertex between the two squares. -/
theorem exists_det_nonpos (h0 : g (squareCentre 3 2 0) = squareCentre 3 0 0)
    (h1 : g (squareCentre 3 1 1) = squareCentre 3 1 1) :
    ∃ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p : ℂ →L[ℝ] ℂ).det ≤ 0 := by
  have s0 : g '' openSquare 3 2 0 = openSquare 3 0 0 := image_openSquare hl hu
    (squareCentre_mem_openSquare 2 0) (by rw [h0]; exact squareCentre_mem_openSquare 0 0)
  have s1 : g '' openSquare 3 1 1 = openSquare 3 1 1 := image_openSquare hl hu
    (squareCentre_mem_openSquare 1 1) (by rw [h1]; exact squareCentre_mem_openSquare 1 1)
  let p : AngleTorus := AngleTorus.mk (gridAngle 3 2) (gridAngle 3 1)
  have hd := fun v => hasDerivAt_im_angle ((g.contMDiff p).mdifferentiableAt (by simp)) v
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p with hD
  have hd' := hd (1 - Complex.I)
  simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, mul_one, Complex.sub_im,
    Complex.one_im, Complex.I_im, zero_sub, mul_neg] at hd'
  let K : ℝ → AngleTorus := fun s => g (AngleTorus.mk (p.1 * Circle.exp s) (p.2 * Circle.exp (-s)))
  have hK0 : K 0 = g p := by
    simp only [K, neg_zero, Circle.exp_zero, mul_one]
    rfl
  have hK : Continuous K := g.continuous.comp (AngleTorus.continuous_mk (by fun_prop) (by fun_prop))
  have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), K s ∈ openSquare 3 0 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π / 3 by positivity)] with s hs
    exact s0 ▸ mem_image_of_mem g (mk_mem_openSquare hs).1
  have hm : ∀ᶠ s in 𝓝[<] (0 : ℝ), K s ∈ openSquare 3 1 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show -(2 * π / 3) < 0 by linarith [Real.pi_pos])] with s hs
    have := (mk_mem_openSquare (s := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    rw [neg_neg] at this
    exact s1 ▸ mem_image_of_mem g this
  have hcol : ∀ a, ∃ b : Fin 3, ∀ u, (g (vertical 3 a u)).1 = gridAngle 3 b := fun a => by
    obtain ⟨b, hb⟩ : range (g ∘ vertical 3 a) ∈ range (range ∘ vertical 3) := hu ▸ mem_range_self a
    exact ⟨b, fun u => mem_range_vertical.1 (hb.ge (mem_range_self u))⟩
  have hrow : ∀ a, ∃ b : Fin 3, ∀ u, (g (horizontal 3 a u)).2 = gridAngle 3 b := fun a => by
    obtain ⟨b, hb⟩ : range (g ∘ horizontal 3 a) ∈ range (range ∘ horizontal 3) :=
      hl ▸ mem_range_self a
    exact ⟨b, fun u => mem_range_horizontal.1 (hb.ge (mem_range_self u))⟩
  have hv2 : ∀ u, vertical 3 2 u = AngleTorus.mk (gridAngle 3 2) u := fun u => by
    simp [vertical]
  have hh1 : ∀ u, horizontal 3 1 u = AngleTorus.mk u (gridAngle 3 1) := fun u => by
    simp [horizontal]
  obtain ⟨b, hb⟩ := hcol 2
  obtain ⟨c, hc⟩ := hrow 1
  simp only [hv2] at hb
  simp only [hh1] at hc
  have lim : ∀ pr : AngleTorus → Circle, Continuous pr →
      (∀ x, x ∈ openSquare 3 0 0 → ((pr x / gridAngle 3 1 : Circle) : ℂ).im < 0) →
      (∀ x, x ∈ openSquare 3 1 1 → 0 < ((pr x / gridAngle 3 1 : Circle) : ℂ).im) →
        ((pr (g p) / gridAngle 3 1 : Circle) : ℂ).im = 0 := by
    intro pr hpr h0 h1
    have hcc : Continuous fun s => ((pr (K s) / gridAngle 3 1 : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp ((hpr.comp hK).div_const _))
    have ht := hcc.tendsto' 0 _ (congrArg (fun q => ((pr q / gridAngle 3 1 : Circle) : ℂ).im) hK0)
    exact le_antisymm
      (le_of_tendsto (ht.mono_left nhdsWithin_le_nhds) (hr.mono fun s hs => (h0 _ hs).le))
      (ge_of_tendsto (ht.mono_left nhdsWithin_le_nhds) (hm.mono fun s hs => (h1 _ hs).le))
  have hq1 : (g p).1 = gridAngle 3 1 := (hb _).trans (eq_one_of_im_eq_zero (by
    rw [← hb (gridAngle 3 1)]
    exact lim _ AngleTorus.continuous_fst (fun x hx => (im_div_of_mem_openSquare.1 hx).1)
      fun x hx => (im_div_of_mem_openSquare.2 hx).1))
  have hq2 : (g p).2 = gridAngle 3 1 := (hc _).trans (eq_one_of_im_eq_zero (by
    rw [← hc (gridAngle 3 2)]
    exact lim _ AngleTorus.continuous_snd (fun x hx => (im_div_of_mem_openSquare.1 hx).2)
      fun x hx => (im_div_of_mem_openSquare.2 hx).2))
  have hx : (D (1 - Complex.I)).re ≤ 0 := deriv_nonpos_of_eventually hd'.1 (by
    simp only [neg_zero, Circle.exp_zero, mul_one]
    rw [show AngleTorus.mk p.1 p.2 = p from rfl, div_self']
    simp) (hr.mono fun s hs => by
      rw [hq1]
      exact (im_div_of_mem_openSquare.1 hs).1.le)
  have hy : (D (1 - Complex.I)).im ≤ 0 := deriv_nonpos_of_eventually hd'.2 (by
    simp only [neg_zero, Circle.exp_zero, mul_one]
    rw [show AngleTorus.mk p.1 p.2 = p from rfl, div_self']
    simp) (hr.mono fun s hs => by
      rw [hq2]
      exact (im_div_of_mem_openSquare.1 hs).2.le)
  have h0q : ∀ {a b : Circle}, a = b → ((a / b : Circle) : ℂ).im = 0 := fun h => by
    rw [h, div_self']
    rfl
  have hD1 : (D 1).im = 0 :=
    (hd 1).2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Complex.one_im, mul_zero, Circle.exp_zero, mul_one]
        exact h0q ((hc _).trans (hc p.1).symm)))
  have hDI : (D Complex.I).re = 0 :=
    (hd Complex.I).1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Complex.I_re, mul_zero, Circle.exp_zero, mul_one]
        exact h0q ((hb _).trans (hb p.2).symm)))
  refine ⟨p, ?_⟩
  change D.det ≤ 0
  rw [det_eq_mul hD1 hDI]
  rw [map_sub] at hx hy
  rw [Complex.sub_re, hDI, sub_zero] at hx
  rw [Complex.sub_im, hD1, zero_sub, neg_nonpos] at hy
  exact mul_nonpos_of_nonpos_of_nonneg hx hy

end Published5.LinkDiagram.Grid
