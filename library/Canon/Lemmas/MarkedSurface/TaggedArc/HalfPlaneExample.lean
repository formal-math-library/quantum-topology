/-
The half-plane with three punctures and three of its arcs.
-/
import Canon.MarkedSurface.TaggedArc.Arc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Arcs on the half-plane with three punctures

The surface is the closed half-plane with three marked points `p = (1, 0)`, `q = (3, 0)`,
`r = (1, 5)`, all punctures. Two segments `p q`, `p r` and the circle through `p` around `q` are
arcs.
-/

namespace MarkedSurface

noncomputable section

open Set Metric
open scoped Manifold Real

namespace HalfPlaneExample

/-- No continuous real function on the unit circle is injective, even allowing it to take the
same value at `1` and `-1`. -/
theorem false_of_injective_on_circle {f : ℂ → ℝ} (hf : ContinuousOn f (sphere (0 : ℂ) 1))
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1,
      f z = f w → z = w ∨ (z = 1 ∧ w = -1) ∨ (z = -1 ∧ w = 1)) : False := by
  set g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I) with hg
  have hmem : ∀ t, g t ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [hg, Complex.norm_exp_ofReal_mul_I]
  have hc : Continuous (f ∘ g) :=
    hf.comp_continuous (by fun_prop) hmem
  have hinj : ∀ s t : ℝ, s ∈ Ioo 0 (2 * π) → t ∈ Ioo 0 (2 * π) → s ≠ π → f (g s) = f (g t) →
      s = t := by
    intro s t hs ht hsπ he
    have key : ∀ u v : ℝ, u ∈ Ioo 0 (2 * π) → v ∈ Ico 0 (2 * π) → g u = g v → u = v := by
      intro u v hu hv huv
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 huv
      have h2 := congrArg Complex.im hn
      simp at h2
      have hpos := Real.pi_pos
      have h3 : (-1 : ℝ) < n := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h4 : (n : ℝ) < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h5 : n = 0 := by
        have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
        have h4' : n < (1 : ℤ) := by exact_mod_cast h4
        omega
      subst h5
      simpa using h2
    have h1 : g s ≠ 1 := fun hh => by
      have := key s 0 hs ⟨le_rfl, by positivity⟩ (by simpa [hg] using hh)
      linarith [hs.1]
    have h2 : g s ≠ -1 := fun hh => by
      exact hsπ (key s π hs ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
        (hh.trans (by simp [hg, Complex.exp_pi_mul_I])))
    rcases h _ (hmem s) _ (hmem t) he with h3 | h3 | h3
    · exact key s t hs ⟨ht.1.le, ht.2⟩ h3
    · exact absurd h3.1 h1
    · exact absurd h3.1 h2
  have hpi := Real.pi_pos
  -- two points of `(0, 2π)`, one of them not `π`, with the same value
  suffices ∃ s t : ℝ, s ∈ Ioo 0 (2 * π) ∧ t ∈ Ioo 0 (2 * π) ∧ s ≠ π ∧ s ≠ t ∧
      f (g s) = f (g t) by
    obtain ⟨s, t, hs, ht, hsπ, hne, he⟩ := this
    exact hne (hinj s t hs ht hsπ he)
  have hw : f (g (π / 2)) ≠ f (g 0) := by
    intro he
    rcases h _ (hmem _) _ (hmem _) he with h3 | h3 | h3 <;>
      simp [hg, Complex.exp_pi_div_two_mul_I, Complex.ext_iff] at h3
  have hw' : f (g (π / 2)) ≠ f (g π) := by
    intro he
    rcases h _ (hmem _) _ (hmem _) he with h3 | h3 | h3 <;>
      simp [hg, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I, Complex.ext_iff] at h3
  have h2pi : g (2 * π) = g 0 := by simp [hg, Complex.exp_two_pi_mul_I]
  have ivt : ∀ (a b m : ℝ), a < b → (f (g a) < m ∧ m < f (g b) ∨ f (g b) < m ∧ m < f (g a)) →
      ∃ c ∈ Ioo a b, f (g c) = m := by
    intro a b m hab hm
    rcases hm with hm | hm
    · exact intermediate_value_Ioo hab.le hc.continuousOn hm
    · exact intermediate_value_Ioo' hab.le hc.continuousOn hm
  by_cases huv : f (g 0) = f (g π)
  · set m := (f (g 0) + f (g (π / 2))) / 2 with hm
    have hb : f (g 0) < m ∧ m < f (g (π / 2)) ∨ f (g (π / 2)) < m ∧ m < f (g 0) := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hsm⟩ := ivt 0 (π / 2) m (by linarith) hb
    obtain ⟨t, ht, htm⟩ := ivt (π / 2) π m (by linarith) (by rw [← huv]; exact hb.symm)
    exact ⟨s, t, ⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by linarith [hs.2], by linarith [hs.2, ht.1], hsm.trans htm.symm⟩
  · set m := (f (g 0) + f (g π)) / 2 with hm
    have hb : f (g 0) < m ∧ m < f (g π) ∨ f (g π) < m ∧ m < f (g 0) := by
      rcases lt_or_gt_of_ne huv with h' | h'
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hsm⟩ := ivt 0 π m hpi hb
    obtain ⟨t, ht, htm⟩ := ivt π (2 * π) m (by linarith) (by rw [h2pi]; exact hb.symm)
    exact ⟨s, t, ⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [ht.1], ht.2⟩,
      hs.2.ne, by linarith [hs.2, ht.1], hsm.trans htm.symm⟩

/-- The closed half-plane of points with first coordinate at least `0`. -/
abbrev Plane := EuclideanHalfSpace 2

/-- The point of the half-plane with coordinates `max a 0`, `b`. -/
def pt (a b : ℝ) : Plane := ⟨!₂[max a 0, b], by simp⟩

/-- The half-plane is Hausdorff. -/
theorem t2Space : T2Space Plane :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

attribute [local instance] t2Space

/-- A point of the half-plane as a complex number. -/
def toC (x : Plane) : ℂ := ⟨x.1 0, x.1 1⟩

/-- Reading a point as a complex number is continuous. -/
theorem continuous_toC : Continuous toC :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))

/-- A point is determined by its complex number. -/
theorem toC_injective : Function.Injective toC := by
  intro x y h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- For `a ≥ 0` the point `pt a b` reads `a + b i`. -/
theorem toC_pt {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : toC (pt a b) = ⟨a, b⟩ := by
  simp [toC, pt, ha]

/-- A point with continuous coordinates depends continuously. -/
theorem continuous_pt {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => pt (a x) (b x) := by
  unfold pt
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- A point with non-zero first coordinate is not on the boundary. -/
theorem notMem_boundary {x : Plane} (h : x.1 0 ≠ 0) : x ∉ (𝓡∂ 2).boundary Plane := by
  intro hx
  have hx' : (𝓡∂ 2).IsBoundaryPoint x := hx
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hx'
  simp only [mfld_simps] at hx'
  exact h hx'.symm

/-- The puncture `p`. -/
def p : Plane := pt 1 0

/-- The puncture `q`. -/
def q : Plane := pt 3 0

/-- The puncture `r`. -/
def r : Plane := pt 1 5

open Classical in
/-- The marked points. -/
def M : Finset Plane := {p, q, r}

/-- The marked points are `p`, `q` and `r`. -/
theorem mem_M {x : Plane} : x ∈ M ↔ x = p ∨ x = q ∨ x = r := by
  classical simp [M]

/-- The puncture `p` reads `1`. -/
theorem toC_p : toC p = 1 := by rw [p, toC_pt zero_le_one]; rfl
/-- The puncture `q` reads `3`. -/
theorem toC_q : toC q = 3 := by rw [q, toC_pt (by norm_num)]; rfl
/-- The puncture `r` reads `1 + 5 i`. -/
theorem toC_r : toC r = ⟨1, 5⟩ := by rw [r, toC_pt zero_le_one]

/-- The punctures `p` and `q` differ. -/
theorem p_ne_q : p ≠ q := fun h => by simpa [toC_p, toC_q] using congrArg toC h
/-- The punctures `p` and `r` differ. -/
theorem p_ne_r : p ≠ r := fun h => by
  simpa [toC_p, toC_r, Complex.ext_iff] using congrArg toC h
/-- The punctures `q` and `r` differ. -/
theorem q_ne_r : q ≠ r := fun h => by
  simpa [toC_q, toC_r, Complex.ext_iff] using congrArg toC h

/-- Every marked point is a puncture. -/
theorem isPuncture {x : Plane} (hx : x ∈ M) : IsPuncture (𝓡∂ 2) M x := by
  refine ⟨hx, ?_⟩
  rcases ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x) with h | h
  · exact h
  · refine absurd h (notMem_boundary ?_)
    rcases mem_M.1 hx with rfl | rfl | rfl <;> simp [p, q, r, pt]

/-- The segment from `p` to `q`. -/
def segPQ (t : unitInterval) : Plane := pt (1 + 2 * t) 0

/-- The segment from `p` to `r`. -/
def segPR (t : unitInterval) : Plane := pt 1 (5 * t)

/-- The circle through `p` with centre `q`, starting at `p`. -/
def loop (t : unitInterval) : Plane :=
  pt (3 - 2 * Real.cos (2 * π * t)) (2 * Real.sin (2 * π * t))

/-- The segment `p q` in complex coordinates. -/
theorem toC_segPQ (t : unitInterval) : toC (segPQ t) = ⟨1 + 2 * t, 0⟩ :=
  toC_pt (by linarith [t.2.1]) _

/-- The segment `p r` in complex coordinates. -/
theorem toC_segPR (t : unitInterval) : toC (segPR t) = ⟨1, 5 * t⟩ := toC_pt zero_le_one _

/-- The loop is the circle of radius `2` about `3` in complex coordinates. -/
theorem toC_loop (t : unitInterval) :
    toC (loop t) = ⟨3 - 2 * Real.cos (2 * π * t), 2 * Real.sin (2 * π * t)⟩ :=
  toC_pt (by linarith [Real.cos_le_one (2 * π * (t : ℝ))]) _

/-- The closed disc about `q` of radius `2`. -/
def disc (z : closedBall (0 : ℂ) 1) : Plane := pt (3 + 2 * (z : ℂ).re) (2 * (z : ℂ).im)

/-- The disc is the one of radius `2` about `3`. -/
theorem toC_disc (z : closedBall (0 : ℂ) 1) : toC (disc z) = 3 + 2 * (z : ℂ) := by
  have h : |(z : ℂ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)
  rw [disc, toC_pt (by linarith [abs_le.1 h])]
  simp [Complex.ext_iff]

/-- The disc is embedded. -/
theorem isEmbedding_disc : Topology.IsEmbedding disc :=
  ((continuous_pt (by fun_prop) (by fun_prop) : Continuous disc).isClosedEmbedding
    fun z w h => by
    have : toC (disc z) = toC (disc w) := congrArg toC h
    rw [toC_disc, toC_disc] at this
    exact Subtype.ext (by simpa using this)).isEmbedding

/-- The boundary circle of the disc is the loop. -/
theorem disc_image_circle :
    disc '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = range loop := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (π - θ) / (2 * π) - n ∈ Ico (0 : ℝ) 1 :=
      ⟨⌊(π - θ) / (2 * π)⌋, Int.fract_nonneg _, Int.fract_lt_one _⟩
    refine ⟨⟨(π - θ) / (2 * π) - n, hn.1, hn.2.le⟩, toC_injective ?_⟩
    have ha : 2 * π * ((π - θ) / (2 * π) - n) = π - θ - n * (2 * π) := by
      field_simp
    have hcos : Real.cos (2 * π * ((π - θ) / (2 * π) - n)) = -Real.cos θ := by
      rw [ha, Real.cos_sub_int_mul_two_pi, Real.cos_pi_sub]
    have hsin : Real.sin (2 * π * ((π - θ) / (2 * π) - n)) = Real.sin θ := by
      rw [ha, Real.sin_sub_int_mul_two_pi, Real.sin_pi_sub]
    rw [toC_loop, toC_disc, ← hθ]
    simp [hcos, hsin, Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro ⟨t, rfl⟩
    have hz : ‖(⟨-Real.cos (2 * π * t), Real.sin (2 * π * t)⟩ : ℂ)‖ = 1 := by
      simp [Complex.norm_def, Complex.normSq, ← pow_two, Real.cos_sq_add_sin_sq]
    refine ⟨⟨_, mem_closedBall_zero_iff.2 hz.le⟩, mem_sphere_zero_iff_norm.2 hz,
      toC_injective ?_⟩
    rw [toC_loop, toC_disc]
    simp [Complex.ext_iff, sub_eq_add_neg]

/-- A set on which an injective continuous real function is given bounds no monogon or digon
away from the boundary. -/
theorem no_circle {C : Set Plane} {π₀ : Plane → ℝ} (hπ : Continuous π₀) (hinj : InjOn π₀ C)
    {e : closedBall (0 : ℂ) 1 → Plane} (he : Continuous e)
    (hpinch : ∀ z w, e z = e w → z = w ∨ ((z : ℂ) = 1 ∧ (w : ℂ) = -1) ∨
      ((z : ℂ) = -1 ∧ (w : ℂ) = 1))
    (hC : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ C) : False := by
  classical
  let f : ℂ → ℝ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then π₀ (e ⟨z, hz⟩) else 0
  refine false_of_injective_on_circle (f := f) ?_ ?_
  · refine ContinuousOn.mono ?_ sphere_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hπ.comp he).congr fun z => ?_
    simp [f, mem_closedBall_zero_iff.1 z.2]
  · intro z hz w hw h
    have hz' := sphere_subset_closedBall hz
    have hw' := sphere_subset_closedBall hw
    simp only [f, dif_pos hz', dif_pos hw'] at h
    simpa using hpinch _ _ (hinj (hC ⟨_, hz, rfl⟩) (hC ⟨_, hw, rfl⟩) h)

/-- A curve in the interior lies on the image of a circle only when it is that whole image. -/
theorem image_circle_subset {C : Set Plane} (hcl : IsClosed C) (hne : C.Nonempty)
    (hb : Disjoint C ((𝓡∂ 2).boundary Plane)) {e : closedBall (0 : ℂ) 1 → Plane}
    (he : Continuous e) (h1 : C ⊆ e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1})
    (h2 : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ C ∪ (𝓡∂ 2).boundary Plane) :
    e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ C := by
  have hconn : IsPreconnected (e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) := by
    refine IsPreconnected.image ?_ e he.continuousOn
    have h : ({z | (z : ℂ) ∈ sphere (0 : ℂ) 1} : Set (closedBall (0 : ℂ) 1)) =
        Subtype.val ⁻¹' sphere (0 : ℂ) 1 := rfl
    rw [h, ← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_right.2 sphere_subset_closedBall]
    exact isPreconnected_sphere (Complex.rank_real_complex ▸ by norm_num) 0 1
  obtain ⟨c, hc⟩ := hne
  intro x hx
  by_contra hxC
  obtain ⟨y, -, hy1, hy2⟩ := (isPreconnected_closed_iff.1 hconn) C ((𝓡∂ 2).boundary Plane) hcl
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := Plane) (n := 1) one_ne_zero) h2
    ⟨c, h1 hc, hc⟩ ⟨x, hx, (h2 hx).resolve_left hxC⟩
  exact hb.le_bot ⟨hy1, hy2⟩

/-- The segment `p q` meets marked points only at its ends. -/
theorem segPQ_ends {t : unitInterval} : segPQ t ∈ M → t = 0 ∨ t = 1 := by
  intro h
  rcases mem_M.1 h with h | h | h <;> have h' := congrArg toC h <;>
    simp [toC_segPQ, toC_p, toC_q, toC_r, Complex.ext_iff] at h'
  · exact Or.inl h'
  · first
      | exact Or.inr h'
      | exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))

/-- The segment `p r` meets marked points only at its ends. -/
theorem segPR_ends {t : unitInterval} : segPR t ∈ M → t = 0 ∨ t = 1 := by
  intro h
  rcases mem_M.1 h with h | h | h <;> have h' := congrArg toC h <;>
    simp [toC_segPR, toC_p, toC_q, toC_r, Complex.ext_iff] at h'
  · exact Or.inl h'
  · first
      | exact Or.inr h'
      | exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))

/-- The loop meets marked points only at its ends. -/
theorem loop_ends {t : unitInterval} : loop t ∈ M → t = 0 ∨ t = 1 := by
  intro h
  have h0 := t.2.1
  have h1 := t.2.2
  have hpy := Real.sin_sq_add_cos_sq (2 * π * (t : ℝ))
  rcases mem_M.1 h with h | h | h <;> have h' := congrArg toC h <;>
    simp [toC_loop, toC_p, toC_q, toC_r, Complex.ext_iff] at h'
  · obtain ⟨hc, -⟩ := h'
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (show Real.cos (2 * π * (t : ℝ)) = 1 by linarith)
    have hn' : (n : ℝ) = t := by
      have := Real.two_pi_pos
      nlinarith
    have : n = 0 ∨ n = 1 := by
      have h3 : (0 : ℝ) ≤ n := hn' ▸ h0
      have h4 : (n : ℝ) ≤ 1 := hn' ▸ h1
      have h3' : (0 : ℤ) ≤ n := by exact_mod_cast h3
      have h4' : n ≤ (1 : ℤ) := by exact_mod_cast h4
      omega
    rcases this with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hn'.symm))
    · exact Or.inr (Subtype.ext (by simpa using hn'.symm))
  · rw [h'.1, h'.2] at hpy
    norm_num at hpy
  · obtain ⟨hc, hs⟩ := h'
    nlinarith [Real.sin_le_one (2 * π * (t : ℝ))]

/-- The loop starts at `p`. -/
theorem loop_zero : loop 0 = p :=
  toC_injective (by simp [toC_loop, toC_p, Complex.ext_iff]; norm_num)

/-- The loop ends at `p`. -/
theorem loop_one : loop 1 = p :=
  toC_injective (by simp [toC_loop, toC_p, Complex.ext_iff]; norm_num)

/-- The segment `p q` is an arc. -/
theorem isSimpleArcCurve_segPQ : IsSimpleArcCurve (𝓡∂ 2) M (range segPQ) := by
  refine ⟨?_, ?_⟩
  · refine ⟨segPQ, continuous_pt (by fun_prop) continuous_const, rfl, ?_, ?_, ?_,
      fun t h0 h1 => ⟨fun h => (segPQ_ends h).elim h0 h1, notMem_boundary ?_⟩⟩
    · exact mem_M.2 (Or.inl (toC_injective (by simp [toC_segPQ, toC_p, Complex.ext_iff])))
    · exact mem_M.2 (Or.inr (Or.inl (toC_injective
        (by simp [toC_segPQ, toC_q, Complex.ext_iff]; norm_num))))
    · intro s t h
      have := congrArg toC h
      simp [toC_segPQ, Complex.ext_iff] at this
      exact Or.inl (Subtype.ext this)
    · have := t.2.1
      simp [segPQ, pt]
      linarith
  rintro ⟨e, he, hpinch0, h1, h2, -⟩
  have hpinch := fun z w h => (hpinch0 z w h).imp_right And.right
  refine no_circle (C := range segPQ) (π₀ := fun x => (toC x).re)
    (Complex.continuous_re.comp continuous_toC) ?_ he hpinch
    (image_circle_subset ?_ (range_nonempty _) ?_ he h1 h2)
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    simp [toC_segPQ] at h
    rw [Subtype.ext h]
  · exact (isCompact_range (continuous_pt (by fun_prop) continuous_const)).isClosed
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    refine notMem_boundary ?_
    have := t.2.1
    simp [segPQ, pt]
    linarith

/-- The segment `p r` is an arc. -/
theorem isSimpleArcCurve_segPR : IsSimpleArcCurve (𝓡∂ 2) M (range segPR) := by
  refine ⟨?_, ?_⟩
  · refine ⟨segPR, continuous_pt continuous_const (by fun_prop), rfl, ?_, ?_, ?_,
      fun t h0 h1 => ⟨fun h => (segPR_ends h).elim h0 h1, notMem_boundary (by simp [segPR, pt])⟩⟩
    · exact mem_M.2 (Or.inl (toC_injective (by simp [toC_segPR, toC_p, Complex.ext_iff])))
    · exact mem_M.2 (Or.inr (Or.inr (toC_injective (by simp [toC_segPR, toC_r, Complex.ext_iff]))))
    · intro s t h
      have := congrArg toC h
      simp [toC_segPR, Complex.ext_iff] at this
      exact Or.inl (Subtype.ext this)
  rintro ⟨e, he, hpinch0, h1, h2, -⟩
  have hpinch := fun z w h => (hpinch0 z w h).imp_right And.right
  refine no_circle (C := range segPR) (π₀ := fun x => (toC x).im)
    (Complex.continuous_im.comp continuous_toC) ?_ he hpinch
    (image_circle_subset ?_ (range_nonempty _) ?_ he h1 h2)
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    simp [toC_segPR] at h
    rw [Subtype.ext h]
  · exact (isCompact_range (continuous_pt continuous_const (by fun_prop))).isClosed
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact notMem_boundary (by simp [segPR, pt])

/-- The loop stays at distance `2` from `3`. -/
theorem norm_loop_sub (t : unitInterval) : ‖toC (loop t) - 3‖ = 2 := by
  have h := Real.sin_sq_add_cos_sq (2 * π * (t : ℝ))
  rw [toC_loop, Complex.norm_eq_sqrt_sq_add_sq]
  simp
  rw [show ((2 * Real.cos (2 * π * t)) ^ 2 + (2 * Real.sin (2 * π * t)) ^ 2) = (2 : ℝ) ^ 2 by
    linear_combination 4 * h]
  simp

/-- The puncture `q` is off the loop. -/
theorem q_notMem_loop : q ∉ range loop := by
  rintro ⟨t, ht⟩
  have := norm_loop_sub t
  simp [ht, toC_q] at this

/-- The loop is an arc. -/
theorem isSimpleArcCurve_loop : IsSimpleArcCurve (𝓡∂ 2) M (range loop) := by
  refine ⟨?_, ?_⟩
  · refine ⟨loop, continuous_pt (by fun_prop) (by fun_prop), rfl, ?_, ?_, ?_,
      fun t h0 h1 => ⟨fun h => (loop_ends h).elim h0 h1, notMem_boundary ?_⟩⟩
    · exact mem_M.2 (Or.inl loop_zero)
    · exact mem_M.2 (Or.inl loop_one)
    · intro s t h
      have h' := congrArg toC h
      simp [toC_loop, Complex.ext_iff] at h'
      obtain ⟨hc, hs⟩ := h'
      obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
      have hpi := Real.two_pi_pos
      have hn' : (n : ℝ) = s - t := by nlinarith
      have h3 : (-1 : ℝ) ≤ n := by linarith [s.2.1, t.2.2]
      have h4 : (n : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
      have h3' : (-1 : ℤ) ≤ n := by exact_mod_cast h3
      have h4' : n ≤ (1 : ℤ) := by exact_mod_cast h4
      interval_cases n
      · push_cast at hn'
        exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
          Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
      · refine Or.inl (Subtype.ext ?_)
        push_cast at hn'
        linarith
      · push_cast at hn'
        exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
          Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)
    · have := Real.cos_le_one (2 * π * (t : ℝ))
      simp [loop, pt]
      linarith
  rintro ⟨e, he, hpinch0, h1, h2, hM⟩
  have hpinch := fun z w h => (hpinch0 z w h).imp_right And.right
  have hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ range loop := by
    refine image_circle_subset ?_ (range_nonempty _) ?_ he h1 h2
    · exact (isCompact_range (continuous_pt (by fun_prop) (by fun_prop))).isClosed
    · rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩
      refine notMem_boundary ?_
      have := Real.cos_le_one (2 * π * (t : ℝ))
      simp [loop, pt]
      linarith
  have hq : ∀ z, toC (e z) - 3 ≠ 0 := fun z h => by
    rw [sub_eq_zero, ← toC_q] at h
    have hzq : e z = q := toC_injective h
    exact q_notMem_loop (hzq ▸ (hM z (hzq ▸ mem_M.2 (Or.inr (Or.inl rfl)))).2)
  -- push the disc to the circle about `q` and lift to the line
  let ρ : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simp⟩
  have hρ : Continuous ρ := by
    exact (((continuous_const.max continuous_norm).inv₀ fun z : ℂ => by positivity).smul
      continuous_id).subtype_mk _
  let G : C(ℂ, Circle) := ⟨fun z => (⟨(toC (e (ρ z)) - 3) / (‖toC (e (ρ z)) - 3‖ : ℝ), by
      simp [Submonoid.unitSphere, hq]⟩ : Circle), by
      refine Continuous.subtype_mk (Continuous.div ?_ ?_ ?_) _
      · exact (continuous_toC.comp (he.comp hρ)).sub continuous_const
      · exact Complex.continuous_ofReal.comp
          ((continuous_toC.comp (he.comp hρ)).sub continuous_const).norm
      · intro z; simp [hq]⟩
  obtain ⟨θ₀, hθ₀⟩ := (⟨_, Circle.exp_arg (G 0)⟩ : ∃ θ₀, Circle.exp θ₀ = G 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 θ₀ hθ₀
  refine false_of_injective_on_circle (f := θ) θ.continuous.continuousOn ?_
  intro z hz w hw h
  have hG : G z = G w := by
    have hz' := congrFun hθ z
    have hw' := congrFun hθ w
    simp only [Function.comp_apply] at hz' hw'
    rw [← hz', ← hw', h]
  have hval : ∀ u ∈ sphere (0 : ℂ) 1, ∀ hu : u ∈ closedBall (0 : ℂ) 1,
      ρ u = ⟨u, hu⟩ ∧ ‖toC (e ⟨u, hu⟩) - 3‖ = 2 := by
    intro u hu hu'
    refine ⟨Subtype.ext (by simp [ρ, mem_sphere_zero_iff_norm.1 hu]), ?_⟩
    obtain ⟨t, ht⟩ := hcirc ⟨⟨u, hu'⟩, hu, rfl⟩
    rw [← ht, norm_loop_sub]
  obtain ⟨hρz, hnz⟩ := hval z hz (sphere_subset_closedBall hz)
  obtain ⟨hρw, hnw⟩ := hval w hw (sphere_subset_closedBall hw)
  have h' := congrArg Subtype.val hG
  change (toC (e (ρ z)) - 3) / (‖toC (e (ρ z)) - 3‖ : ℝ) =
    (toC (e (ρ w)) - 3) / (‖toC (e (ρ w)) - 3‖ : ℝ) at h'
  simp [hρz, hρw, hnz, hnw] at h'
  simpa using hpinch _ _ (toC_injective h')

/-- The arc `p q`. -/
def pq : Arc (𝓡∂ 2) M := Arc.mk _ isSimpleArcCurve_segPQ

/-- The arc `p r`. -/
def pr : Arc (𝓡∂ 2) M := Arc.mk _ isSimpleArcCurve_segPR

/-- The loop at `p` around `q`. -/
def pp : Arc (𝓡∂ 2) M := Arc.mk _ isSimpleArcCurve_loop

/-- The ends of the arc `p q` are `p` and `q`. -/
theorem ends_pq : pq.ends = {p, q} := by
  change range segPQ ∩ ↑M = {p, q}
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    rcases segPQ_ends ht with rfl | rfl
    · exact Or.inl (toC_injective (by simp [toC_segPQ, toC_p, Complex.ext_iff]))
    · exact Or.inr (toC_injective (by simp [toC_segPQ, toC_q, Complex.ext_iff]; norm_num))
  · rintro (rfl | rfl)
    · exact ⟨⟨0, toC_injective (by simp [toC_segPQ, toC_p, Complex.ext_iff])⟩,
        mem_M.2 (Or.inl rfl)⟩
    · exact ⟨⟨1, toC_injective (by simp [toC_segPQ, toC_q, Complex.ext_iff]; norm_num)⟩,
        mem_M.2 (Or.inr (Or.inl rfl))⟩

/-- The ends of the arc `p r` are `p` and `r`. -/
theorem ends_pr : pr.ends = {p, r} := by
  change range segPR ∩ ↑M = {p, r}
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    rcases segPR_ends ht with rfl | rfl
    · exact Or.inl (toC_injective (by simp [toC_segPR, toC_p, Complex.ext_iff]))
    · exact Or.inr (toC_injective (by simp [toC_segPR, toC_r, Complex.ext_iff]))
  · rintro (rfl | rfl)
    · exact ⟨⟨0, toC_injective (by simp [toC_segPR, toC_p, Complex.ext_iff])⟩,
        mem_M.2 (Or.inl rfl)⟩
    · exact ⟨⟨1, toC_injective (by simp [toC_segPR, toC_r, Complex.ext_iff])⟩,
        mem_M.2 (Or.inr (Or.inr rfl))⟩

/-- The loop has the single end `p`. -/
theorem ends_pp : pp.ends = {p} := by
  change range loop ∩ ↑M = {p}
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    rcases loop_ends ht with rfl | rfl
    · exact loop_zero
    · exact loop_one
  · rintro rfl
    exact ⟨⟨0, loop_zero⟩, mem_M.2 (Or.inl rfl)⟩

/-- The segment from `q` to `r`, which leaves the disc around `q`. -/
def segQR (t : unitInterval) : Plane := pt (3 - 2 * t) (5 * t)

/-- The segment `q r` in complex coordinates. -/
theorem toC_segQR (t : unitInterval) : toC (segQR t) = ⟨3 - 2 * t, 5 * t⟩ :=
  toC_pt (by linarith [t.2.2]) _

/-- The segment `q r` starts at `q`. -/
theorem segQR_zero : segQR 0 = q :=
  toC_injective (by simp [toC_segQR, toC_q, Complex.ext_iff])

/-- The segment `q r` ends at `r`. -/
theorem segQR_one : segQR 1 = r :=
  toC_injective (by simp [toC_segQR, toC_r, Complex.ext_iff]; norm_num)

/-- The segment `q r` is an arc. -/
theorem isSimpleArcCurve_segQR : IsSimpleArcCurve (𝓡∂ 2) M (range segQR) := by
  have hc : Continuous segQR := continuous_pt (by fun_prop) (by fun_prop)
  have hb : ∀ t, segQR t ∉ (𝓡∂ 2).boundary Plane := fun t => notMem_boundary (by
    have := t.2.2
    simp [segQR, pt]
    linarith)
  refine ⟨⟨segQR, hc, rfl, segQR_zero ▸ mem_M.2 (Or.inr (Or.inl rfl)),
    segQR_one ▸ mem_M.2 (Or.inr (Or.inr rfl)), fun s t h => Or.inl ?_,
    fun t h0 h1 => ⟨fun h => ?_, hb t⟩⟩, ?_⟩
  · have := congrArg toC h
    simp [toC_segQR, Complex.ext_iff] at this
    exact Subtype.ext this
  · rcases mem_M.1 h with h | h | h <;> have h' := congrArg toC h <;>
      simp [toC_segQR, toC_p, toC_q, toC_r, Complex.ext_iff] at h'
    · rw [h'.2] at h'
      norm_num at h'
    · exact h0 h'
    · exact h1 (Subtype.ext (show (t : ℝ) = 1 by linarith [h'.1]))
  · rintro ⟨e, he, hpinch0, h1, h2, -⟩
    have hpinch := fun z w h => (hpinch0 z w h).imp_right And.right
    refine no_circle (C := range segQR) (π₀ := fun x => (toC x).im)
      (Complex.continuous_im.comp continuous_toC) ?_ he hpinch
      (image_circle_subset (isCompact_range hc).isClosed (range_nonempty _) ?_ he h1 h2)
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
      simp [toC_segQR] at h
      rw [Subtype.ext h]
    · rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩
      exact hb t

/-- The arc `q r`. -/
def qr : Arc (𝓡∂ 2) M := Arc.mk _ isSimpleArcCurve_segQR

/-- The ends of the arc `q r` include `q` and `r`. -/
theorem q_r_mem_ends_qr : q ∈ qr.ends ∧ r ∈ qr.ends :=
  ⟨⟨⟨0, segQR_zero⟩, mem_M.2 (Or.inr (Or.inl rfl))⟩,
    ⟨⟨1, segQR_one⟩, mem_M.2 (Or.inr (Or.inr rfl))⟩⟩

/-- The arcs `p q` and `p r` are compatible. -/
theorem compatible_pq_pr : pq.Compatible pr := by
  refine Or.inr ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨⟨s, rfl⟩, t, ht⟩
  have h := congrArg toC ht
  simp [toC_segPQ, toC_segPR, Complex.ext_iff] at h
  have : s = 0 := h.1
  subst this
  exact mem_M.2 (Or.inl (toC_injective (by simp [toC_segPQ, toC_p, Complex.ext_iff])))

/-- The arcs `p q` and `p r` differ. -/
theorem pq_ne_pr : pq ≠ pr := fun h => by
  have h' : q ∈ pr.ends := h ▸ (by simp [ends_pq])
  simp [ends_pr, p_ne_q.symm, q_ne_r] at h'

/-- The only marked point inside the disc is its centre `q`. -/
theorem disc_marked : (range disc ∩ ↑M) \ range loop = {q} := by
  refine subset_antisymm ?_ ?_
  · rintro x ⟨⟨⟨z, rfl⟩, hx⟩, hxC⟩
    rcases mem_M.1 hx with h | h | h
    · exact absurd (h ▸ ⟨0, loop_zero⟩) hxC
    · exact h
    · have h' := congrArg toC h
      rw [toC_disc, toC_r] at h'
      have h2 : |(z : ℂ).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)
      have h3 := congrArg Complex.im h'
      simp at h3
      linarith [abs_le.1 h2]
  · rintro _ rfl
    exact ⟨⟨⟨⟨0, by simp⟩, toC_injective (by simp [toC_disc, toC_q])⟩,
      mem_M.2 (Or.inr (Or.inl rfl))⟩, q_notMem_loop⟩

/-- A representative of an arc with two different ends is no embedded circle. -/
theorem no_embedded_circle {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [T2Space S]
    [ChartedSpace H S] {M : Finset S} {a : Arc I M} {x y : S} (hxy : x ≠ y) (ha : a.ends = {x, y})
    {C : Set S} (hC : a.IsRepresentative C) {e : closedBall (0 : ℂ) 1 → S}
    (he : Topology.IsEmbedding e) (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C) : False := by
  have hends : a.ends = C ∩ ↑M := by
    obtain ⟨hC, rfl⟩ := hC
    rfl
  obtain ⟨hC', -⟩ := hC
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hmid⟩ := hC'.1
  have hne : γ 0 ≠ γ 1 := by
    intro h
    have hsub : a.ends ⊆ {γ 0} := by
      rw [hends, ← hr]
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      by_cases ht0 : t = 0
      · exact congrArg γ ht0
      · by_cases ht1 : t = 1
        · exact (congrArg γ ht1).trans h.symm
        · exact absurd ht (hmid t ht0 ht1).1
    rw [ha] at hsub
    exact hxy ((hsub (Or.inl rfl)).trans (hsub (Or.inr rfl)).symm)
  have hγinj : Function.Injective γ := fun s t h => by
    rcases hinj s t h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd h hne
    · exact absurd h.symm hne
  let φ := (hγ.isClosedEmbedding hγinj).isEmbedding.toHomeomorph
  classical
  let f : ℂ → ℝ := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then
    (φ.symm ⟨e ⟨z, sphere_subset_closedBall hz⟩,
      hr.symm ▸ hcirc ▸ ⟨_, hz, rfl⟩⟩ : unitInterval) else 0
  refine false_of_injective_on_circle (f := f) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : sphere (0 : ℂ) 1 => ((φ.symm ⟨e ⟨z,
      sphere_subset_closedBall z.2⟩, hr.symm ▸ hcirc ▸ ⟨_, z.2, rfl⟩⟩ : unitInterval) : ℝ)) ?_
      fun z => by simp [f, z.2]
    exact continuous_subtype_val.comp (φ.symm.continuous.comp
      (Continuous.subtype_mk (he.continuous.comp (by fun_prop)) _))
  · intro z hz w hw h
    simp only [f, dif_pos hz, dif_pos hw] at h
    have := φ.symm.injective (Subtype.ext h)
    exact Or.inl (congrArg Subtype.val (he.injective (congrArg Subtype.val this)))

end HalfPlaneExample

end

end MarkedSurface
