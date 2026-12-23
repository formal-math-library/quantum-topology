/-
A closure of a sutured manifold in which a circle of the product piece has a corner.
-/
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Sutured.Models.SolidTorusClosure

/-!
# A circle with a corner in a closure

The product piece of a closure is put in by a topological map, which may be changed by a
homeomorphism of `[-1, 1] × T` that keeps the heights, both ends and the boundary.  In the
three-torus, as a closure of the solid torus with two meridional sutures, the annulus at height `t`
is turned by an angle that grows towards the middle height and has a corner there.  Then the circle
through an interior point of the annulus has a corner, and is no smoothly embedded circle.

## Main definitions and results

* `Sutured.SuturedManifold.Closure.precomp`: the closure with another map of the product piece.
* `Sutured.SolidTorus.roughClosure`: the closure with the turned annuli.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}

/-- The closure in which the product piece is put in after a homeomorphism of `[-1, 1] × T` that
keeps the heights and moves no point at the two ends and over the boundary. -/
def precomp (C : γ.Closure oY) (f : (Icc (-1 : ℝ) 1 × C.T) ≃ₜ (Icc (-1 : ℝ) 1 × C.T))
    (hf : ∀ p : Icc (-1 : ℝ) 1 × C.T, (f p).1 = p.1)
    (hend : ∀ p : Icc (-1 : ℝ) 1 × C.T, (p.1 : ℝ) = 1 ∨ (p.1 : ℝ) = -1 → f p = p)
    (hedge : ∀ i z t, f (t, C.edge i z) = (t, C.edge i z)) : γ.Closure oY :=
  have himage : ∀ r : ℝ, r = 1 ∨ r = -1 →
      (fun p => C.inclT (f p)) '' {p : Icc (-1 : ℝ) 1 × C.T | (p.1 : ℝ) = r} =
        C.inclT '' {p | (p.1 : ℝ) = r} := fun r hr =>
    image_congr fun p hp => congrArg C.inclT (hend p (by rwa [show (p.1 : ℝ) = r from hp]))
  have hmeet : ∀ (t : Icc (-1 : ℝ) 1) (y : C.T) (x : M), (∀ y', C.inclM x = C.inclT (t, y') →
      ∃ i z, y' = C.edge i z ∧ x = γ.collar i (z, (t : ℝ))) → C.inclM x = C.inclT (f (t, y)) →
      ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ)) := fun t y x h e => by
    have e' : f (t, y) = (t, (f (t, y)).2) := Prod.ext (hf _) rfl
    obtain ⟨i, z, h1, h2⟩ := h _ (e.trans (congrArg C.inclT e'))
    exact ⟨i, z, congrArg Prod.snd (f.injective ((e'.trans (congrArg (Prod.mk t) h1)).trans
      (hedge i z t).symm)), h2⟩
  { C with
    inclT := ⟨fun p => C.inclT (f p), C.inclT.continuous.comp f.continuous⟩
    glue := fun i z t => (congrArg C.inclT (hedge i z t)).trans (C.glue i z t)
    cover := by
      exact (congrArg (range C.inclM ∪ ·) (f.surjective.range_comp C.inclT)).trans C.cover
    injOn_inclT_plus := fun p hp q hq h => f.injective (C.injOn_inclT_plus
      (show ((f p).1 : ℝ) ≠ -1 by rwa [hf]) (show ((f q).1 : ℝ) ≠ -1 by rwa [hf]) h)
    injOn_inclT_minus := fun p hp q hq h => f.injective (C.injOn_inclT_minus
      (show ((f p).1 : ℝ) ≠ 1 by rwa [hf]) (show ((f q).1 : ℝ) ≠ 1 by rwa [hf]) h)
    meet_plus := fun x hx t ht y => hmeet t y x (C.meet_plus x hx t ht)
    meet_minus := fun x hx t ht y => hmeet t y x (C.meet_minus x hx t ht)
    top_eq_bottom := by
      refine (congrArg (C.inclM '' γ.rPlus ∪ ·) (himage _ (Or.inl rfl))).trans
        (C.top_eq_bottom.trans (congrArg (C.inclM '' γ.rMinus ∪ ·) (himage _ (Or.inr rfl))).symm)
    dual_eq_one := fun y => (C.dual_eq_one y).trans
      (iff_of_eq (congrArg (y ∈ C.inclM '' γ.rPlus ∪ ·) (himage _ (Or.inl rfl)).symm))
    le_genus := by simp
    exists_nonseparating := by simp }

end Sutured.SuturedManifold.Closure

namespace Sutured.SolidTorus

/-- The annulus at height `t` turned by an angle that vanishes on its boundary, and at the heights
`±1`, and has a corner at the middle height. -/
def turnAnnuli : (Icc (-1 : ℝ) 1 × (Circle × unitInterval)) ≃ₜ
    (Icc (-1 : ℝ) 1 × (Circle × unitInterval)) where
  toFun p := (p.1, p.2.1 * Circle.exp ((1 - |(p.1 : ℝ)|) * (p.2.2 * (1 - p.2.2))), p.2.2)
  invFun p := (p.1, p.2.1 * Circle.exp (-((1 - |(p.1 : ℝ)|) * (p.2.2 * (1 - p.2.2)))), p.2.2)
  left_inv p := Prod.ext rfl (Prod.ext (by simp [mul_assoc]) rfl)
  right_inv p := Prod.ext rfl (Prod.ext (by simp [mul_assoc]) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem turnAnnuli_eq_self {t : Icc (-1 : ℝ) 1} {z : Circle} {s : unitInterval}
    (h : (1 - |(t : ℝ)|) * ((s : ℝ) * (1 - s)) = 0) : turnAnnuli (t, z, s) = (t, z, s) :=
  Prod.ext rfl (Prod.ext (by
    show z * Circle.exp ((1 - |(t : ℝ)|) * ((s : ℝ) * (1 - s))) = z
    rw [h, Circle.exp_zero, mul_one]) rfl)

/-- The closure of the solid torus with the turned annuli. -/
def roughClosure : sutures.Closure torusOrientation :=
  closure.precomp turnAnnuli (fun _ => rfl)
    (fun p hp => turnAnnuli_eq_self (by rcases hp with h | h <;> simp [h]))
    fun i z t => turnAnnuli_eq_self (by
      change Fin 2 at i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp)

/-- The middle point of the annulus at angle zero. -/
def middlePoint : Circle × unitInterval := (1, ⟨1 / 2, by norm_num, by norm_num⟩)

theorem inclT_middlePoint (t : Icc (-1 : ℝ) 1) :
    roughClosure.inclT (t, middlePoint) = mk3 (Circle.exp (Real.pi * t), Circle.exp Real.pi,
      Circle.exp ((1 - |(t : ℝ)|) / 4)) := by
  show inclT (turnAnnuli (t, middlePoint)) = _
  refine congrArg mk3 (Prod.ext rfl (Prod.ext ?_ ?_))
  · show Circle.exp (Real.pi / 2 * (1 + 2 * (1 / 2))) = _
    norm_num
  · show 1 * Circle.exp ((1 - |(t : ℝ)|) * (1 / 2 * (1 - 1 / 2))) = _
    rw [one_mul]
    norm_num [div_eq_mul_inv]

/-- A curve on the circle whose image in the plane has velocity zero has velocity zero. -/
theorem mfderiv_eq_zero_of_coe {q : ℝ → Circle} {t : ℝ}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) q t) (h : HasDerivAt (fun s => (q s : ℂ)) 0 t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ) = 0 := by
  refine HigherBord.injective_mfderiv_circle_coe (q t) ?_
  rw [map_zero]
  have h1 := DFunLike.congr_fun (mfderiv_comp t
    (contMDiff_circle_coe.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (q t)) hq) (1 : ℝ)
  refine h1.symm.trans ?_
  rw [mfderiv_eq_fderiv]
  exact h.deriv

/-- A function that moves no faster than one with velocity zero has velocity zero. -/
theorem hasDerivAt_zero_of_le {u : ℝ → ℂ} {G : ℝ → ℝ} {a K : ℝ} (hG : HasDerivAt G 0 a)
    (ha : G a = 0) (h : ∀ s, ‖u s - u a‖ ≤ K * |G s|) : HasDerivAt u 0 a := by
  refine hasDerivAt_iff_isLittleO.2 ?_
  have h1 : G =o[𝓝 a] fun s => s - a := by simpa [ha] using hasDerivAt_iff_isLittleO.1 hG
  simpa using (Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => by
    simpa using h s)).trans_isLittleO h1

/-- The distance of two points of the circle is at most that of their angles. -/
theorem norm_exp_sub_exp_le (x y : ℝ) : ‖(Circle.exp x : ℂ) - Circle.exp y‖ ≤ |x - y| := by
  have e : (Circle.exp x : ℂ) - Circle.exp y =
      (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) * Circle.exp y := by
    rw [sub_mul, one_mul, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [e, norm_mul, Circle.norm_coe, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A smooth closed curve in the circle over the middle point stands still at the middle height,
where this circle has a corner. -/
theorem mfderiv_eq_zero_of_mem_middleCircle {c : C^∞⟮𝓡 1, Circle; 𝓡∂ 3, Torus3⟯}
    (hc : range c ⊆ roughClosure.inclT '' {p | p.2 = middlePoint}) {a : ℝ}
    (ha : c (Circle.exp a) = roughClosure.inclT (⟨0, by norm_num⟩, middlePoint)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (Circle.exp s)) a (1 : ℝ) = 0 := by
  set g : ℝ → Torus3 := fun s => c (Circle.exp s) with hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ g := c.contMDiff.comp contMDiff_circleExp
  have hq := contMDiff_coord3.comp hgs
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => (coord3 (g s)).1 := contMDiff_fst.comp hq
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => (coord3 (g s)).2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp hq)
  have h3 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => (coord3 (g s)).2.2 :=
    contMDiff_snd.comp (contMDiff_snd.comp hq)
  have hcoord : ∀ s, ∃ t : ℝ, |t| ≤ 1 ∧ coord3 (g s) =
      (Circle.exp (Real.pi * t), Circle.exp Real.pi, Circle.exp ((1 - |t|) / 4)) := fun s => by
    obtain ⟨⟨t, p⟩, rfl, h⟩ := hc (mem_range_self (Circle.exp s))
    refine ⟨t, abs_le.2 t.2, ?_⟩
    rw [← coord3_mk3 (Circle.exp (Real.pi * t), _, _), ← inclT_middlePoint]
    exact congrArg coord3 h.symm
  have hcoorda : coord3 (g a) = (1, Circle.exp Real.pi, Circle.exp (1 / 4)) := by
    show coord3 (c (Circle.exp a)) = _
    rw [ha, inclT_middlePoint, coord3_mk3]
    simp
  set G : ℝ → ℝ := fun s =>
    (((coord3 (g s)).2.2 : ℂ) * (starRingEnd ℂ) (Circle.exp (1 / 4) : ℂ)).im with hG
  have hGv : ∀ s, ∃ t : ℝ, |t| ≤ 1 ∧ coord3 (g s) =
      (Circle.exp (Real.pi * t), Circle.exp Real.pi, Circle.exp ((1 - |t|) / 4)) ∧
        G s ≤ 0 ∧ |t| ≤ 2 * Real.pi * |G s| := fun s => by
    obtain ⟨t, ht, h⟩ := hcoord s
    have e : G s = -Real.sin (|t| / 4) := by
      simp only [hG, h]
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]
      ring_nf
    have hp := Real.two_le_pi
    have hs := Real.mul_le_sin (x := |t| / 4) (by positivity) (by linarith)
    have hs0 : 0 ≤ Real.sin (|t| / 4) := le_trans (by positivity) hs
    refine ⟨t, ht, h, by linarith, ?_⟩
    rw [e, abs_neg, abs_of_nonneg hs0]
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hs
    linarith
  have hGa : G a = 0 := by
    simp only [hG, hcoorda]
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, Complex.one_im]
  have hGd : HasDerivAt G 0 a := by
    have hd : ContDiff ℝ ∞ G := Complex.imCLM.contDiff.comp
      ((contMDiff_circle_coe.comp h3).contDiff.mul contDiff_const)
    have hmax : IsLocalMax G a := Eventually.of_forall fun s => by
      obtain ⟨-, -, -, h, -⟩ := hGv s
      exact h.trans hGa.ge
    exact hmax.deriv_eq_zero ▸ (hd.differentiable (by simp) a).hasDerivAt
  have v1 : HasDerivAt (fun s => ((coord3 (g s)).1 : ℂ)) 0 a :=
    hasDerivAt_zero_of_le (K := Real.pi * (2 * Real.pi)) hGd hGa fun s => by
      obtain ⟨t, ht, h, -, hb⟩ := hGv s
      rw [h, hcoorda, ← Circle.exp_zero]
      refine (norm_exp_sub_exp_le _ _).trans ?_
      rw [sub_zero, abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb Real.pi_pos.le
  have v2 : HasDerivAt (fun s => ((coord3 (g s)).2.1 : ℂ)) 0 a :=
    (hasDerivAt_const a (Circle.exp Real.pi : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        obtain ⟨t, -, h, -⟩ := hGv s
        simp only [h])
  have v3 : HasDerivAt (fun s => ((coord3 (g s)).2.2 : ℂ)) 0 a :=
    hasDerivAt_zero_of_le (K := 2 * Real.pi) hGd hGa fun s => by
      obtain ⟨t, ht, h, -, hb⟩ := hGv s
      rw [h, hcoorda]
      refine (norm_exp_sub_exp_le _ _).trans (le_trans ?_ hb)
      rw [show (1 - |t|) / 4 - 1 / 4 = -(|t| / 4) by ring, abs_neg, abs_of_nonneg (by positivity)]
      linarith [abs_nonneg t]
  have d1 := h1.mdifferentiableAt (x := a) (by simp)
  have d2 := h2.mdifferentiableAt (x := a) (by simp)
  have d3 := h3.mdifferentiableAt (x := a) (by simp)
  have hv : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (coord3 ∘ g) a (1 : ℝ) = 0 := by
    refine (DFunLike.congr_fun (mfderiv_prodMk d1 (d2.prodMk d3)) (1 : ℝ)).trans ?_
    refine Prod.ext (mfderiv_eq_zero_of_coe d1 v1) ?_
    refine (DFunLike.congr_fun (mfderiv_prodMk d2 d3) (1 : ℝ)).trans ?_
    exact Prod.ext (mfderiv_eq_zero_of_coe d2 v2) (mfderiv_eq_zero_of_coe d3 v3)
  have e : g = mk3 ∘ (coord3 ∘ g) := funext fun s => (mk3_coord3 (g s)).symm
  have h := DFunLike.congr_fun (mfderiv_comp a (contMDiff_mk3.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))) (1 : ℝ)
  rw [← e] at h
  exact h.trans ((congrArg (mfderiv ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) mk3
    ((coord3 ∘ g) a)) hv).trans (map_zero _))

/-- The circle over the middle point is no union of immersed circles: if smooth maps from the circle
cover exactly this set, then one of them stands still somewhere. -/
theorem exists_mfderiv_eq_zero_of_middleCircle {ι : Type*} {c : ι → C^∞⟮𝓡 1, Circle; 𝓡∂ 3, Torus3⟯}
    (h : roughClosure.inclT '' {p | p.2 = middlePoint} = ⋃ k, range (c k)) :
    ∃ (k : ι) (t : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) = 0 := by
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 (h.le ⟨(⟨0, by norm_num⟩, middlePoint), rfl, rfl⟩)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨k, t, mfderiv_eq_zero_of_mem_middleCircle
    ((subset_iUnion (fun k => range (c k)) k).trans h.ge) hz⟩

/-- The two ends of the segment over the middle point are identified. -/
theorem inclT_middlePoint_ends :
    roughClosure.inclT (⟨1, by norm_num⟩, middlePoint) =
      roughClosure.inclT (⟨-1, by norm_num⟩, middlePoint) := by
  rw [inclT_middlePoint, inclT_middlePoint]
  refine congrArg mk3 (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) (Prod.ext rfl ?_))
  norm_num

/-- The middle point is no boundary point of the annulus. -/
theorem middlePoint_notMem_boundary :
    (middlePoint : roughClosure.T) ∉ TopManifold.boundary 2 roughClosure.T := by
  change middlePoint ∉ TopManifold.boundary 2 (Circle × unitInterval)
  rw [TopManifold.boundary_circle_prod_unitInterval]
  rintro (h | h) <;>
    · have := congrArg Subtype.val (show middlePoint.2 = _ from h)
      norm_num [middlePoint] at this

end Sutured.SolidTorus
