/-
Diagrams without coupons on the same curves whose framings are joined by a field on space.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Transversal
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Turning the framing of a diagram

A smooth family of fields on space that is added to the framing of a diagram without coupons, and
never makes it tangent, is an isotopy of the diagram: the family of maps that push space along
the field in proportion to a coordinate transverse to the ribbons fixes all ribbons and adds the
field to every framing vector.

* `RibbonGraphB.Diagram.mem_figure_rescale`: a figure contains, with a point, the points with
  rescaled tangent and framing vectors.
* `RibbonGraphB.Diagram.figure_fst_eq_of_subset_of_points`: a figure is contained in the figure of another
  diagram on the same points only if the two are equal.
* `RibbonGraphB.Diagram.isotopicB_of_framing_deform`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- A point of a figure may have its tangent vector rescaled by a positive factor, and its
framing vector rescaled by a positive factor and changed by a multiple of the tangent vector. -/
theorem mem_figure_rescale (D : Diagram A B) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    (z.1, x • z.2.1, y • z.2.2.1 + w • z.2.1, z.2.2.2) ∈ D.figure.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨r, s, hs, x * a, mul_pos hx ha, y * b, mul_pos hy hb,
    y * c + w * (a * outward (D.graph.dir r)), ?_⟩
  simp only [smul_add, smul_smul, add_smul, mul_assoc, add_assoc]

/-- The colours of the points of a figure over one point of space agree. -/
theorem colour_eq_of_mem_figure (D : Diagram A B)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hz' : z' ∈ D.figure.1) (h : z.1 = z'.1) : z.2.2.2 = z'.2.2.2 := by
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
  obtain ⟨r', s', hs', a', -, b', -, c', rfl⟩ := hz'
  obtain ⟨rfl, -, -⟩ := D.eq_of_strand_eq hs hs' h
  rfl

/-- The ribbon points of a diagram are determined by any diagram on the same points of space
whose ribbon points they contain. -/
theorem figure_fst_eq_of_subset_of_points (D : Diagram A B) (E : Diagram A' B')
    (hsub : E.figure.1 ⊆ D.figure.1) (hpts : ∀ z ∈ D.figure.1, ∃ z' ∈ E.figure.1, z'.1 = z.1) :
    E.figure.1 = D.figure.1 := by
  refine Subset.antisymm hsub fun z hz => ?_
  obtain ⟨z', hz', e⟩ := hpts z hz
  obtain ⟨⟨k, hk, e1⟩, l, w, hl, e2⟩ := D.exists_smul_of_mem_figure (hsub hz') hz e
  have h := E.mem_figure_rescale hz' hk hl w
  rwa [e, ← e1, ← e2, D.colour_eq_of_mem_figure (hsub hz') hz e] at h

/-- The points of a diagram stay away from the vertical faces of the cube. -/
theorem exists_lateral_margin (D : Diagram A B) :
    ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ ∀ p ∈ D.support, |p.1 - 1 / 2| < a ∧ |p.2.1 - 1 / 2| < a := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ × ℝ → ℝ, f = fun p => max |p.1 - 1 / 2| |p.2.1 - 1 / 2| :=
    ⟨_, rfl⟩
  have hfc : Continuous f := hf ▸ by fun_prop
  obtain ⟨m, hm⟩ := ((D.isCompact_support.image hfc).insert 0).exists_isGreatest
    (insert_nonempty _ _)
  have hm2 : m < 1 / 2 := by
    rcases hm.1 with rfl | ⟨p, hp, rfl⟩
    · norm_num
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := D.fst_mem_openSquare_of_mem_support hp
      simp only [hf, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨a, ha, ha'⟩ := exists_between hm2
  refine ⟨a, lt_of_le_of_lt (hm.2 (mem_insert _ _)) ha, ha', fun p hp => ?_⟩
  have := lt_of_le_of_lt (hm.2 (mem_insert_of_mem _ (mem_image_of_mem f hp))) ha
  simpa only [hf, max_lt_iff] using this

/-- Along a ribbon, a function that vanishes on the ribbon has derivative zero along the
velocity. -/
theorem fderiv_deriv_strand_eq_zero (D : Diagram A B) {μ : ℝ × ℝ × ℝ → ℝ} (hμ : Differentiable ℝ μ)
    {r : Fin D.graph.ribbons} (h : ∀ s ∈ Icc (0 : ℝ) 1, μ (D.strand r s) = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : fderiv ℝ μ (D.strand r s) (deriv (D.strand r) s) = 0 := by
  have h1 : HasDerivWithinAt (fun s => μ (D.strand r s))
      (fderiv ℝ μ (D.strand r s) (deriv (D.strand r) s)) (Icc 0 1) s :=
    ((hμ _).hasFDerivAt.comp_hasDerivAt s
      (((D.strand_contDiff r).differentiable (by simp)) s).hasDerivAt).hasDerivWithinAt
  exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ h1
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : ℝ)).congr h (h s hs))

/-- **Turning the framing is an isotopy.** Let `E` and `D` be diagrams without coupons on the same
points, and let a smooth family of fields on space, zero at time `0` and near the heights `0` and
`1`, be added to the framing of `E` without ever making it tangent. If the framing reached at
time `1` is that of `D`, with the same tangent vectors and colours, then `E` is isotopic to
`D`. -/
theorem isotopicB_of_framing_deform {E D : Diagram A B} (h0 : E.graph.coupons = 0)
    (h0' : D.graph.coupons = 0) {V : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (hV0 : ∀ p, V (0, p) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hVh : ∀ (u : ℝ) (p : ℝ × ℝ × ℝ), (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → V (u, p) = 0)
    (hnt : ∀ u, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ,
      E.framing r s + V (u, E.strand r s) ≠ k • deriv (E.strand r) s)
    (hsub : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (E.strand r s, outward (E.graph.dir r) • deriv (E.strand r) s,
        E.framing r s + V (1, E.strand r s), E.colouring.ribbon r) ∈ D.figure.1)
    (hpts : ∀ z ∈ D.figure.1, z.1 ∈ E.support) : E.IsotopicB D := by
  obtain ⟨μ, hμc, hμ⟩ := E.exists_transversal
  obtain ⟨a, ha, ha', hmarg⟩ := E.exists_lateral_margin
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨a, 1 / 2, ha, ha'⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      F = fun u p => p + (ψ p.1 * ψ p.2.1 * μ p) • V (u, p) := ⟨_, rfl⟩
  have hFc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => F z.1 z.2 := by
    simp only [hF]
    exact contDiff_snd.add ((((ψ.contDiff.comp contDiff_snd.fst).mul
      (ψ.contDiff.comp contDiff_snd.snd.fst)).mul (hμc.comp contDiff_snd)).smul hV)
  have hF0 : ∀ p, F 0 p = p := fun p => by simp [hF, hV0]
  have hout : ∀ u, ∀ p ∉ openCube, F u p = p := by
    intro u p hp
    simp only [hF, add_eq_left, smul_eq_zero, mul_eq_zero]
    by_cases hh : p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2
    · exact Or.inr (hVh u p hh)
    · refine Or.inl (Or.inl ?_)
      push Not at hh
      have key : ∀ x : ℝ, x ∉ Ioo (0 : ℝ) 1 → ψ x = 0 := fun x hx => by
        refine ψ.zero_of_le_dist ?_
        rw [Real.dist_eq]
        show 1 / 2 ≤ |x - 1 / 2|
        simp only [mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with hx | hx
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      by_cases hx : p.1 ∈ Ioo (0 : ℝ) 1
      · exact Or.inr (key _ fun hy => hp ⟨⟨hx, hy⟩, by linarith [hh.1], by linarith [hh.2]⟩)
      · exact Or.inl (key _ hx)
  have hface : ∀ u, ∃ η > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → F u p = p :=
    fun u => ⟨δ, hδ, fun p hp => by simp [hF, hVh u p hp]⟩
  have hz0 : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, F u (E.strand r s) = E.strand r s := fun r s hs u => by
    simp [hF, (hμ r s hs).1]
  have hsupp : ∀ u, ∀ p ∈ E.support, F u p = p := by
    intro u p hp
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, E.strand r s = p := by simpa using hp
      exact hz0 r s hs u
    · obtain ⟨c, -⟩ : ∃ c, ∃ q ∈ unitSquare, E.plaque c q = p := by simpa using hp
      exact (h0 ▸ c).elim0
  -- the derivative on the ribbons
  have hd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u w, fderiv ℝ (F u) (E.strand r s) w =
      w + fderiv ℝ μ (E.strand r s) w • V (u, E.strand r s) := by
    intro r s hs u w
    obtain ⟨h1, h2⟩ := hmarg _ (E.strand_mem_support r hs)
    have hev : F u =ᶠ[𝓝 (E.strand r s)] fun p => p + μ p • V (u, p) := by
      have ho : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| < a ∧ |p.2.1 - 1 / 2| < a} :=
        (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (continuous_snd.fst.sub continuous_const).abs continuous_const)
      filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with p hp
      have e : ∀ x : ℝ, |x - 1 / 2| < a → ψ x = 1 := fun x hx =>
        ψ.one_of_mem_closedBall (by
          show dist x (1 / 2) ≤ a
          rw [Real.dist_eq]
          exact hx.le)
      simp [hF, e _ hp.1, e _ hp.2]
    have hVu : ContDiff ℝ ∞ fun p => V (u, p) := hV.comp (contDiff_const.prodMk contDiff_id)
    have h3 := (hasFDerivAt_id (E.strand r s)).add
      (((hμc.differentiable (by simp)) _).hasFDerivAt.smul
        ((hVu.differentiable (by simp)) (E.strand r s)).hasFDerivAt)
    rw [hev.fderiv_eq, show fderiv ℝ (fun p => p + μ p • V (u, p)) (E.strand r s) = _ from h3.fderiv]
    simp [(hμ r s hs).1]
  have himg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u (x y c : ℝ),
      fderiv ℝ (F u) (E.strand r s) (x • deriv (E.strand r) s) = x • deriv (E.strand r) s ∧
      fderiv ℝ (F u) (E.strand r s) (y • E.framing r s + c • deriv (E.strand r) s) =
        y • (E.framing r s + V (u, E.strand r s)) + c • deriv (E.strand r) s := by
    intro r s hs u x y c
    have h1 := E.fderiv_deriv_strand_eq_zero (hμc.differentiable (by simp))
      (fun t ht => (hμ r t ht).1) hs
    refine ⟨?_, ?_⟩
    · rw [hd r s hs, map_smul, h1]
      simp
    · rw [hd r s hs, map_add, map_smul, map_smul, h1, (hμ r s hs).2]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one, smul_add]
      abel
  have hstrand : ∀ u, ∀ z ∈ E.figure.1,
      LinearIndependent ℝ ![fderiv ℝ (F u) z.1 z.2.1, fderiv ℝ (F u) z.1 z.2.2.1] := by
    rintro u _ ⟨r, s, hs, x, hx, y, hy, c, rfl⟩
    obtain ⟨e1, e2⟩ := himg r s hs u (x * outward (E.graph.dir r)) y c
    simp only [e1, e2]
    refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
    have hσ : x * outward (E.graph.dir r) ≠ 0 := mul_ne_zero hx.ne' (outward_ne_zero _)
    have h1 : (q * y) • (E.framing r s + V (u, E.strand r s)) =
        (-(p * (x * outward (E.graph.dir r)) + q * c)) • deriv (E.strand r) s := by
      rw [neg_smul, add_smul, eq_neg_iff_add_eq_zero, ← hpq]
      simp only [smul_add, smul_smul]
      abel
    have hq : q = 0 := by
      by_contra hq
      refine hnt u r s hs ((q * y)⁻¹ * -(p * (x * outward (E.graph.dir r)) + q * c)) ?_
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (mul_ne_zero hq hy.ne'), one_smul]
    rw [hq] at hpq
    simp only [zero_smul, add_zero, smul_smul] at hpq
    exact ⟨(mul_eq_zero.1 ((smul_eq_zero.1 hpq).resolve_right
      (E.deriv_strand_ne_zero r hs))).resolve_right hσ, hq⟩
  have hinj : ∀ u, InjOn (F u) E.support := fun u p hp p' hp' e => by
    rwa [hsupp u p hp, hsupp u p' hp'] at e
  have hcube : ∀ u, ∀ p ∈ E.support, p ∈ openCube → F u p ∈ openCube := fun u p hp hpc => by
    rwa [hsupp u p hp]
  have hE2 := (coupons_eq_zero_iff_figure E).1 h0
  have hEmp := E.isEmpty_coupons_of_figure hE2
  obtain ⟨E₁, hE₁⟩ := E.exists_map (contDiff_slice hFc 1) (hinj 1) (hface 1) (hcube 1) (hstrand 1)
    (fun c => hEmp.elim c) (fun c => hEmp.elim c)
  refine isotopic_of_maps_of_no_coupon hE2 hFc hF0 hout
    (fun u _ => ⟨hinj u, hface u, hcube u, hstrand u⟩) (Prod.ext ?_ ?_)
  · rw [← hE₁]
    refine (figure_fst_eq_of_subset_of_points D E₁ ?_ ?_).symm
    · rw [hE₁]
      rintro _ ⟨_, ⟨r, s, hs, x, hx, y, hy, c, rfl⟩, rfl⟩
      obtain ⟨e1, e2⟩ := himg r s hs 1 (x * outward (E.graph.dir r)) y c
      simp only [e1, e2, hz0 r s hs]
      have h := D.mem_figure_rescale (hsub r s hs) hx hy (c * outward (E.graph.dir r))
      simpa only [smul_smul, mul_assoc, outward_mul_self, mul_one] using h
    · intro z hz
      rcases hpts z hz with hp | hp
      · obtain ⟨r, s, hs, hrs⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, E.strand r s = z.1 := by simpa using hp
        have hmem : (E.strand r s, (1 * outward (E.graph.dir r)) • deriv (E.strand r) s,
            (1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s, E.colouring.ribbon r) ∈
              E.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
        refine ⟨(F 1 (E.strand r s), fderiv ℝ (F 1) (E.strand r s)
          ((1 * outward (E.graph.dir r)) • deriv (E.strand r) s), fderiv ℝ (F 1) (E.strand r s)
          ((1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s), E.colouring.ribbon r), ?_,
          (hz0 r s hs 1).trans hrs⟩
        rw [hE₁]
        exact ⟨_, hmem, rfl⟩
      · obtain ⟨c, -⟩ := mem_iUnion.1 hp
        exact (h0 ▸ c).elim0
  · rw [(coupons_eq_zero_iff_figure D).1 h0']
    simp [Figure.map, hE2]

end Diagram

end RibbonGraphB

end
