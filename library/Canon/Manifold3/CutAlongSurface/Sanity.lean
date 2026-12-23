/-
Tests for manifolds cut along surfaces.
-/
import Canon.Knot.AdaptedExterior.Sanity
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Fold
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Neighbourhood
import Canon.Lemmas.FurtherTheory.CutAlongSurface.TwoSided
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique
import Canon.Lemmas.Manifold3.CutAlongSurface
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Topology.CompactMoebiusBand
import Canon.Manifold.CutAlong
import Canon.Manifold3.CutAlongSurface
import Canon.Models.FurtherTheory.CutAlongSurface.Riemannian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `Manifold3.IsCutAlongSurface`

* For a properly embedded surface `S` of a compact Riemannian 3-manifold `M`, what is cut along `S`
  is the path-metric closure of `M ∖ S`, that is, its completion for the path metric.
* The exterior of the unknot cut along its spanning disc is the ball `D² × [0, 1]`, which is the
  path-metric closure for the metric of the sphere: the two sides are discs, and the parabolic
  locus is the annulus `S¹ × [0, 1]`.
* The exterior of the unknot cut along a spanning Möbius band is a solid torus: the two sides
  form one annulus, the double cover of the band, and the parabolic locus is the other annulus.
* Removing an open neighbourhood of the surface, as small as one wishes, leaves the manifold that is
  cut along it; for an exterior of a link one may also remove one from the sphere.
* For a two-sided surface, so does removing an open product neighbourhood, `Manifold3.IsCutAlong`,
  and cutting along a hypersurface in the smooth sense, `Manifold.IsCutAlong`, is a cutting.
* The three-torus cut along the torus `T² × {1}` is the thickened torus `T² × [0, 1]`, and so is
  what is left on removing an open neighbourhood of that torus.
* Two cuts along one set are homeomorphic over the space, by one homeomorphism only, so there is
  just one.  It contains the complement of the surface as a dense part; its boundary consists of the
  two sides, a double covering of the surface, and of the parabolic locus.
* A double covering does not cut along the whole space: the sides must lie in the boundary.
* Folding one end of a thickened torus onto an annulus in a solid torus is no cutting, though each
  point of the open annulus has two preimages: what we cut along is closed.
* Cut along the empty set, a compact manifold is itself.
* The identity does not cut along a non-empty set, not even one in the boundary; a double covering
  cuts along nothing; neither does a map that misses a point.
-/

namespace Manifold3.CutAlongSurfaceSanity

open Set Filter Topology TopManifold Metric
open scoped Manifold

/-- The three-torus. -/
abbrev T3 : Type := (Circle × Circle) × Circle

/-- The thickened torus. -/
abbrev Thick : Type := (Circle × Circle) × unitInterval

/-- The gluing map of the thickened torus onto the three-torus. -/
noncomputable def glue (p : Thick) : T3 := (p.1, Circle.exp (2 * Real.pi * p.2))

/-- Two numbers with one image on the circle differ by an integer. -/
theorem exists_int_of_exp_eq {a b : ℝ}
    (h : Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b)) : ∃ m : ℤ, a = b + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by nlinarith [Real.pi_pos]⟩

/-- The gluing map `Y × I → Y × S¹` that joins the two ends. -/
noncomputable def closeUp {Y : Type} (p : Y × unitInterval) : Y × Circle :=
  (p.1, Circle.exp (2 * Real.pi * p.2))

/-- For a compact surface `Y` the product `Y × I` is `Y × S¹` cut along `Y × {1}`. -/
theorem isCutAlongSurface_closeUp {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsTopologicalManifold 2 Y)
    (hb : {p : Y × unitInterval | p.2 = 0 ∨ p.2 = 1} ⊆ boundary 3 (Y × unitInterval)) :
    IsCutAlongSurface ({q : Y × Circle | q.2 = 1}) closeUp := by
  have hc : Continuous (closeUp : Y × unitInterval → Y × Circle) := by unfold closeUp; fun_prop
  refine ⟨inferInstance,
    hY.prod_one isTopologicalManifold_unitInterval, hc, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨x, w⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    let a := θ / (2 * Real.pi)
    refine ⟨(x, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩), ?_⟩
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-⌊a⌋, ?_⟩)
    have hθ : θ = 2 * Real.pi * a := by simp only [a]; field_simp
    simp only [Int.fract, Int.cast_neg]
    rw [hθ]
    ring
  · rintro ⟨x, s⟩ hs ⟨y, t⟩ ht e
    obtain rfl : x = y := congrArg Prod.fst e
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (congrArg Prod.snd e)
    have hs' : (s : ℝ) ≠ 0 ∧ (s : ℝ) ≠ 1 := ⟨fun h => hs (by simp [closeUp, h]),
      fun h => hs (by simp [closeUp, h])⟩
    have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
    have h1 : (-1 : ℝ) < m := by
      rcases lt_or_gt_of_ne hs'.1 with h | h <;> linarith
    have h2 : (m : ℝ) < 1 := by
      rcases lt_or_gt_of_ne hs'.2 with h | h <;> linarith
    have hm0 : m = 0 := by
      have a1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have a2 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    exact Prod.ext rfl (Subtype.ext (by simpa [hm0] using hm))
  · refine subset_trans ?_ hb
    rintro ⟨x, t⟩ h
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (a := t) (b := 0) (by simpa [closeUp] using h)
    have := t.2.1; have := t.2.2
    have a1 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
    have a2 : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hm))
    · exact Or.inr (Subtype.ext (by simpa using hm))
  · rintro ⟨x, w⟩ (rfl : w = 1)
    have e : closeUp ⁻¹' {(x, (1 : Circle))} = {(x, (0 : unitInterval)), (x, 1)} := by
      ext ⟨y, t⟩
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq, closeUp]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨m, hm⟩ := exists_int_of_exp_eq (a := t) (b := 0) (by simpa using h)
        have := t.2.1; have := t.2.2
        have a1 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
        have a2 : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact Or.inl ⟨rfl, Subtype.ext (by simpa using hm)⟩
        · exact Or.inr ⟨rfl, Subtype.ext (by simpa using hm)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    rw [e, ncard_pair]
    intro h
    exact zero_ne_one (congrArg Prod.snd h)
  · intro p
    refine ⟨{q | |(q.2 : ℝ) - p.2| < 1 / 2}, IsOpen.mem_nhds (isOpen_lt (by fun_prop)
      continuous_const) (by simp), ?_⟩
    rintro ⟨x, s⟩ hs ⟨y, t⟩ ht e
    obtain rfl : x = y := congrArg Prod.fst e
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (congrArg Prod.snd e)
    have hs' := abs_lt.1 (show |(s : ℝ) - p.2| < 1 / 2 from hs)
    have ht' := abs_lt.1 (show |(t : ℝ) - p.2| < 1 / 2 from ht)
    have a1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have a2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    obtain rfl : m = 0 := by omega
    exact Prod.ext rfl (Subtype.ext (by simpa using hm))

/-- The gluing map exhibits the thickened torus as the three-torus cut along a torus. -/
theorem isCutAlongSurface_glue : IsCutAlongSurface ({q : T3 | q.2 = 1}) glue :=
  isCutAlongSurface_closeUp isTopologicalManifold_torus boundary_torus_prod_unitInterval.ge

/-- Removing an open neighbourhood of the torus from the three-torus leaves the same manifold. -/
theorem nonempty_homeomorph_compl_collar :
    Nonempty (Thick ≃ₜ ↥{q : T3 | (q.2 : ℂ).re ≤ 0}) := by
  let f : Thick → ↥{q : T3 | (q.2 : ℂ).re ≤ 0} := fun p =>
    ⟨(p.1, Circle.exp (Real.pi * p.2 + Real.pi / 2)), by
      show (Circle.exp _ : ℂ).re ≤ 0
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le p.2.2.2)⟩
  have hf : Continuous f := by fun_prop
  have hinj : Function.Injective f := fun p q h => by
    have h1 := congrArg (fun x : ↥{q : T3 | (q.2 : ℂ).re ≤ 0} => x.1.1) h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (congrArg (fun x : ↥{q : T3 | (q.2 : ℂ).re ≤ 0} => x.1.2) h)
    have h2 : (p.2 : ℝ) = q.2 + 2 * m := by nlinarith [Real.pi_pos]
    have a1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [p.2.2.1, q.2.2.2])
    have a2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith [p.2.2.2, q.2.2.1])
    obtain rfl : m = 0 := by omega
    exact Prod.ext h1 (Subtype.ext (by simpa using h2))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x, w⟩, hw⟩
    have hw' : 0 ≤ ((-w : Circle) : ℂ).re := by simpa using hw
    obtain ⟨h1, h2⟩ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hw')
    have hπ := Real.pi_pos
    refine ⟨(x, ⟨(Complex.arg ((-w : Circle) : ℂ) + Real.pi / 2) / Real.pi,
      div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith)⟩),
      Subtype.ext (Prod.ext rfl ?_)⟩
    show Circle.exp (Real.pi * ((Complex.arg ((-w : Circle) : ℂ) + Real.pi / 2) / Real.pi) +
      Real.pi / 2) = w
    rw [mul_div_cancel₀ _ hπ.ne', add_assoc, add_halves, Circle.exp_add, Circle.exp_arg]
    exact Circle.ext (by simp)
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap⟩
/-- Cut along nothing, the three-torus is itself. -/
theorem isCutAlongSurface_id : IsCutAlongSurface (∅ : Set T3) id :=
  ⟨inferInstance, isTopologicalManifold_threeTorus, continuous_id, Function.surjective_id,
    injOn_id _, by simp, fun _ h => h.elim, fun _ => ⟨univ, Filter.univ_mem, injOn_id _⟩⟩

/-- The identity does not cut along a non-empty set. -/
theorem not_isCutAlongSurface_id_of_nonempty :
    ¬ IsCutAlongSurface ({q : T3 | q.2 = 1}) (id : T3 → T3) := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  simpa using h (((1 : Circle), (1 : Circle)), 1) rfl

/-- The identity of the thickened torus does not cut along its two ends. -/
theorem not_isCutAlongSurface_id_ends :
    ¬ IsCutAlongSurface ({p : Thick | p.2 = 0 ∨ p.2 = 1}) (id : Thick → Thick) := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  simpa using h (((1 : Circle), (1 : Circle)), 0) (Or.inl rfl)

/-- The double covering of the three-torus that squares the last circle. -/
noncomputable def double (p : T3) : T3 := (p.1, p.2 * p.2)

/-- A double covering does not cut along nothing. -/
theorem not_isCutAlongSurface_double : ¬ IsCutAlongSurface (∅ : Set T3) double := by
  rintro ⟨-, -, -, -, h, -⟩
  have e : ((((1 : Circle), (1 : Circle)), (1 : Circle)) : T3) = ((1, 1), -1) :=
    h (by simp) (by simp) (by simp [double])
  have h3 := congrArg (fun p : T3 => (p.2 : ℂ)) e
  norm_num at h3

/-- A map that misses a point is no cutting. -/
theorem not_isCutAlongSurface_empty :
    ¬ IsCutAlongSurface (∅ : Set T3) (Empty.elim : Empty → T3) := by
  rintro ⟨-, -, -, h, -⟩
  exact (h ((1, 1), 1)).choose.elim

/-! ### The exterior of the unknot and its spanning disc -/

/-- The exterior of the standard tube of the unknot. -/
abbrev UnknotExt : Type := ↥(Knot.SphereTube.tube 0).exterior

/-- The solid torus. -/
abbrev Solid : Type := closedBall (0 : ℂ) 1 × Circle

/-- Joining the two ends of `D² × I` cuts the solid torus along a meridian disc. -/
theorem isCutAlongSurface_meridianDisc :
    IsCutAlongSurface ({q : Solid | q.2 = 1})
      (closeUp : closedBall (0 : ℂ) 1 × unitInterval → Solid) :=
  isCutAlongSurface_closeUp isTopologicalManifold_complexClosedBall fun _ hp => by
    rw [boundary_closedBall_prod_unitInterval]
    exact Or.inr hp

/-- The homeomorphism of the solid torus with the exterior takes a meridian disc to the part of
the hemisphere spanned by the unknot. -/
theorem preimage_hemisphere :
    Surgery.Unknot.exteriorHomeo ⁻¹' (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) =
      {q : Solid | q.2 = 1} := by
  ext ⟨z, v⟩
  have hr := Complex.cliffordRadius_pos z
  show ((Complex.cliffordRadius z : ℂ) * v).im = 0 ∧ 0 ≤ ((Complex.cliffordRadius z : ℂ) * v).re
    ↔ v = 1
  simp only [Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_eq_zero, hr.ne', false_or,
    mul_nonneg_iff_of_pos_left hr]
  refine ⟨fun ⟨hi, h0⟩ => Circle.ext ?_, fun h => by simp [h]⟩
  have hn : |(v : ℂ).re| = 1 := by rw [Complex.abs_re_eq_norm.2 hi, Circle.norm_coe]
  rw [abs_of_nonneg h0] at hn
  exact Complex.ext hn hi

/-- The map of `D² × I` onto the exterior of the unknot. -/
noncomputable def discCut (p : closedBall (0 : ℂ) 1 × unitInterval) : UnknotExt :=
  Surgery.Unknot.exteriorHomeo (closeUp p)

/-- **The source's setting.**  In the exterior of the unknot adapted to its spanning hemisphere,
the ball `D² × I` is the exterior cut along the spanning surface. -/
theorem isCutAlongSurface_discCut :
    IsCutAlongSurface (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) discCut ∧
      Knot.SphereTube.greatCircle.IsExteriorAdaptedTo Knot.AdaptedExteriorSanity.hemisphere
        (Knot.SphereTube.tube 0).exterior :=
  ⟨IsCutAlongSurface.of_homeomorph Surgery.Unknot.exteriorHomeo
    (preimage_hemisphere ▸ isCutAlongSurface_meridianDisc),
    Knot.AdaptedExteriorSanity.isExteriorAdaptedTo_hemisphere⟩

/-- A point is on the boundary of the exterior exactly when it comes from the boundary torus. -/
theorem exteriorHomeo_mem_boundary_iff (q : Solid) :
    Surgery.Unknot.exteriorHomeo q ∈ boundary 3 UnknotExt ↔ ‖(q.1 : ℂ)‖ = 1 := by
  rw [← mem_preimage, preimage_boundary, boundary_solidTorus]
  rfl

/-- The two sides of the spanning disc are the ends of `D² × I`, and they are not connected. -/
theorem sides_discCut :
    discCut ⁻¹' (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) =
        {p | p.2 = 0 ∨ p.2 = 1} ∧
      ¬ IsPreconnected {p : closedBall (0 : ℂ) 1 × unitInterval | p.2 = 0 ∨ p.2 = 1} := by
  constructor
  · ext ⟨z, t⟩
    refine (Set.ext_iff.1 preimage_hemisphere (closeUp (z, t))).trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_int_of_exp_eq (a := t) (b := 0) (by simpa [closeUp] using h)
      have := t.2.1; have := t.2.2
      have a1 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
      have a2 : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · exact Or.inl (Subtype.ext (by simpa using hm))
      · exact Or.inr (Subtype.ext (by simpa using hm))
    · rintro (rfl | rfl) <;> simp [closeUp]
  · intro h
    have hc : Continuous fun p : closedBall (0 : ℂ) 1 × unitInterval => (p.2 : ℝ) := by fun_prop
    let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
    obtain ⟨p, hp, he⟩ := (h.image _ hc.continuousOn).Icc_subset
      ⟨(o, 0), Or.inl rfl, rfl⟩ ⟨(o, 1), Or.inr rfl, rfl⟩
      (show (1 / 2 : ℝ) ∈ Icc ((0 : unitInterval) : ℝ) ((1 : unitInterval) : ℝ) by norm_num)
    rcases hp with h | h <;> simp [h] at he

/-- The parabolic locus of the exterior cut along the spanning disc is the annulus `S¹ × I`, and
with the two discs it makes up the boundary. -/
theorem parabolicLocus_discCut :
    discCut ⁻¹' boundary 3 UnknotExt = {p | ‖(p.1 : ℂ)‖ = 1} :=
  Set.ext fun p => exteriorHomeo_mem_boundary_iff (closeUp p)

/-- **The parts of the boundary.**  The exterior of the unknot cut along its spanning disc is the
ball `D² × I`; its ends are the two sides of the disc, and the annulus `S¹ × I` is the parabolic
locus. -/
theorem isCutAlongSurface_discCut_and_parts :
    IsCutAlongSurface (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) discCut ∧
      discCut ⁻¹' (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) =
        {p | p.2 = 0 ∨ p.2 = 1} ∧
      discCut ⁻¹' boundary 3 UnknotExt = {p | ‖(p.1 : ℂ)‖ = 1} :=
  ⟨isCutAlongSurface_discCut.1, sides_discCut.1, parabolicLocus_discCut⟩

/-- The point `(z / √2, √(1 - |z|² / 2) e^{2πit})` in real coordinates. -/
noncomputable def discCutFormula (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1.re / √2, p.1.im / √2, √(1 - ‖p.1‖ ^ 2 / 2) * Real.cos (2 * Real.pi * p.2),
    √(1 - ‖p.1‖ ^ 2 / 2) * Real.sin (2 * Real.pi * p.2)]

/-- The map of `D² × I` onto the exterior in real coordinates. -/
theorem discCut_eq (p : closedBall (0 : ℂ) 1 × unitInterval) :
    (discCut p).1.1 = discCutFormula (p.1, p.2) := by
  show (Complex.cliffordInner (closeUp p)).1 = _
  ext i
  fin_cases i
  · exact Complex.div_ofReal_re _ _
  · exact Complex.div_ofReal_im _ _
  · refine (Complex.re_ofReal_mul _ _).trans ?_
    rw [closeUp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  · refine (Complex.im_ofReal_mul _ _).trans ?_
    rw [closeUp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The map of `D² × I` onto the exterior is Lipschitz. -/
theorem exists_lipschitzOnWith_discCutFormula :
    ∃ K, LipschitzOnWith K discCutFormula (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine ContDiffOn.exists_lipschitzOnWith (n := 1) ?_ one_ne_zero
    ((convex_closedBall _ _).prod (convex_Icc _ _)) ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hr : ContDiffOn ℝ 1 (fun p : ℂ × ℝ => √(1 - ‖p.1‖ ^ 2 / 2))
      (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine ContDiffOn.sqrt ?_ fun p hp => ?_
    · exact (contDiff_const.sub ((contDiff_fst.norm_sq ℝ).div_const 2)).contDiffOn
    · have h : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
      have := pow_le_one₀ (n := 2) (norm_nonneg p.1) h
      linarith
  refine (contDiffOn_euclidean).2 fun i => ?_
  fin_cases i
  · exact ((Complex.reCLM.contDiff.comp contDiff_fst).div_const _).contDiffOn
  · exact ((Complex.imCLM.contDiff.comp contDiff_fst).div_const _).contDiffOn
  · exact hr.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn
  · exact hr.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).contDiffOn

/-- In the exterior of the unknot, with the metric of the sphere, near points on one side of the
spanning disc are joined on this side by short paths. -/
theorem hasShortPaths_hemisphere : FurtherTheory.HasShortPaths
    (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere : Set UnknotExt) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_discCutFormula
  let D : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hD : Convex ℝ D := (convex_closedBall _ _).prod (convex_Ioo _ _)
  let f : ↥D → UnknotExt := fun p => discCut (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1.le, p.2.2.2.le⟩)
  have hf : LipschitzWith K f := fun p q => by
    show edist (f p).1.1 (f q).1.1 ≤ K * edist p.1 q.1
    rw [discCut_eq, discCut_eq]
    exact hK ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩ ⟨q.2.1, q.2.2.1.le, q.2.2.2.le⟩
  have hoff : ∀ p : closedBall (0 : ℂ) 1 × unitInterval,
      discCut p ∉ Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere →
        (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h0, h1⟩ := not_or.1 fun h => hp (sides_discCut.1.superset h)
    exact ⟨lt_of_le_of_ne p.2.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne p.2.2.2 fun h => h1 (Subtype.ext h)⟩
  refine FurtherTheory.hasShortPaths_of_isCutAlongSurface isCutAlongSurface_discCut.1
    fun x ε hε => ?_
  have h0 : Tendsto (fun p : (closedBall (0 : ℂ) 1 × unitInterval) ×
      (closedBall (0 : ℂ) 1 × unitInterval) => K * edist p.1 p.2) (𝓝 x ×ˢ 𝓝 x) (𝓝 0) := by
    rw [← nhds_prod_eq]
    exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (continuous_fst.edist continuous_snd)).tendsto' _ _ (by simp)
  obtain ⟨U, hU, h⟩ := (eventually_prod_self_iff (r := fun a b => K * edist a b < ε)).1
    (h0.eventually_lt_const hε)
  refine ⟨U, hU, fun a ha b hb haS hbS => ?_⟩
  refine (FurtherTheory.pathEDist_le_of_convex hD hf (fun p h => ?_) ⟨(a.1, a.2), a.1.2, hoff a haS⟩
    ⟨(b.1, b.2), b.1.2, hoff b hbS⟩).trans_lt (h a ha b hb)
  rcases sides_discCut.1.subset h with h | h
  · exact p.2.2.1.ne' (congrArg Subtype.val h)
  · exact p.2.2.2.ne (congrArg Subtype.val h)

/-- **The metric of the sphere.**  In the exterior of the unknot, what is cut along the spanning
disc is the path-metric closure of the complement of the disc; so it is the ball `D² × I`. -/
theorem isCutAlongSurface_hemisphere_iff {X : Type*} [TopologicalSpace X] {π : X → UnknotExt} :
    IsCutAlongSurface (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere) π ↔
      ∃ h : X ≃ₜ FurtherTheory.PathClosure
        (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere : Set UnknotExt),
        ∀ x, FurtherTheory.PathClosure.toSpace (h x) = π x := by
  have : CompactSpace UnknotExt := Surgery.Unknot.exteriorHomeo.compactSpace
  have hS : (Subtype.val ⁻¹' Knot.AdaptedExteriorSanity.hemisphere : Set UnknotExt) =
      Surgery.Unknot.exteriorHomeo '' (univ ×ˢ {1}) := by
    rw [← Homeomorph.image_preimage Surgery.Unknot.exteriorHomeo (Subtype.val ⁻¹' _),
      preimage_hemisphere]
    exact congrArg _ (ext fun q => by simp)
  refine FurtherTheory.PathClosure.isCutAlongSurface_iff hasShortPaths_hemisphere
    (FurtherTheory.exists_isSliceChart (isTopologicalManifold_solidTorus.of_homeomorph
      Surgery.Unknot.exteriorHomeo) ?_)
  rw [hS, isProperSubmanifold_image_homeomorph]
  exact isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
    (fun y => isTopologicalManifold_complexClosedBall.exists_halfSpace_chart y)
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle), mem_chart_source _ _⟩

/-! ### A one-sided spanning surface: the Möbius band -/

/-- The map of the disc onto its upper half: each vertical chord is squeezed to its upper half. -/
noncomputable def fold (u : closedBall (0 : ℂ) 1) : ℂ :=
  ⟨(u : ℂ).re, ((u : ℂ).im + √(1 - (u : ℂ).re ^ 2)) / 2⟩

/-- The chord through a point of the disc. -/
theorem chord (u : closedBall (0 : ℂ) 1) :
    |(u : ℂ).im| ≤ √(1 - (u : ℂ).re ^ 2) ∧
      √(1 - (u : ℂ).re ^ 2) ^ 2 = 1 - (u : ℂ).re ^ 2 ∧
      (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 ≤ 1 := by
  have h : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
  have h2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = ‖(u : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : ℂ)]
  exact ⟨Real.abs_le_sqrt (by linarith), Real.sq_sqrt (by nlinarith [sq_nonneg (u : ℂ).im]), h3⟩

/-- The half disc lies in the disc, above the axis. -/
theorem fold_mem (u : closedBall (0 : ℂ) 1) : ‖fold u‖ ≤ 1 ∧ 0 ≤ (fold u).im := by
  obtain ⟨h1, h2, -⟩ := chord u
  obtain ⟨hl, hr⟩ := abs_le.1 h1
  refine ⟨?_, show 0 ≤ ((u : ℂ).im + √(1 - (u : ℂ).re ^ 2)) / 2 by linarith⟩
  have h : ‖fold u‖ ^ 2 ≤ 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [fold]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) one_pos.le).1 h

/-- Squeezing the chords is one-to-one. -/
theorem fold_injective : Function.Injective fold := fun u v (h : fold u = fold v) => by
  have h1 : (u : ℂ).re = (v : ℂ).re := congrArg Complex.re (a₁ := fold u) (a₂ := fold v) h
  have h2 : ((u : ℂ).im + √(1 - (u : ℂ).re ^ 2)) / 2 =
      ((v : ℂ).im + √(1 - (v : ℂ).re ^ 2)) / 2 := congrArg Complex.im h
  rw [h1] at h2
  exact Subtype.ext (Complex.ext h1 (by linarith))

/-- Every point of the half disc is reached. -/
theorem exists_fold {r : ℂ} (hr : ‖r‖ ≤ 1) (hi : 0 ≤ r.im) : ∃ u, fold u = r := by
  have h2 : r.re ^ 2 + r.im ^ 2 ≤ 1 := by
    have h : r.re ^ 2 + r.im ^ 2 = ‖r‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg r]
  have hs := Real.sq_sqrt (show 0 ≤ 1 - r.re ^ 2 by nlinarith)
  have hle : r.im ≤ √(1 - r.re ^ 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  let u : ℂ := ⟨r.re, 2 * r.im - √(1 - r.re ^ 2)⟩
  have hu : u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [u]
    nlinarith
  refine ⟨⟨u, hu⟩, Complex.ext rfl ?_⟩
  simp only [fold, u]
  ring

/-- The flat side of the half disc comes from the lower half of the circle. -/
theorem fold_im_eq_zero_iff (u : closedBall (0 : ℂ) 1) :
    (fold u).im = 0 ↔ ‖(u : ℂ)‖ = 1 ∧ (u : ℂ).im ≤ 0 := by
  obtain ⟨h1, h2, -⟩ := chord u
  obtain ⟨hl, hr⟩ := abs_le.1 h1
  simp only [fold]
  constructor
  · intro h
    have hb : (u : ℂ).im = -√(1 - (u : ℂ).re ^ 2) := by linarith
    refine ⟨?_, by linarith⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm, Complex.normSq_apply, hb]
    linear_combination h2
  · rintro ⟨hn, hb⟩
    have hn2 := congrArg (· ^ 2) hn
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hn2
    have : (-(u : ℂ).im) ^ 2 = √(1 - (u : ℂ).re ^ 2) ^ 2 := by linear_combination hn2 - h2
    rw [sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)] at this
    linarith

/-- The round side of the half disc comes from the upper half of the circle. -/
theorem norm_fold_eq_one_iff (u : closedBall (0 : ℂ) 1) :
    ‖fold u‖ = 1 ↔ ‖(u : ℂ)‖ = 1 ∧ 0 ≤ (u : ℂ).im := by
  obtain ⟨h1, h2, -⟩ := chord u
  obtain ⟨hl, hr⟩ := abs_le.1 h1
  rw [← sq_eq_sq₀ (norm_nonneg (fold u)) one_pos.le, ← sq_eq_sq₀ (norm_nonneg (u : ℂ))
    one_pos.le, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [fold, one_pow]
  set a := (u : ℂ).re
  set b := (u : ℂ).im
  set s := √(1 - a ^ 2)
  constructor
  · intro h
    have : ((b + s) / 2) ^ 2 = s ^ 2 := by linear_combination h - h2
    rw [sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)] at this
    have hb : b = s := by linarith
    exact ⟨by linear_combination (b + s) * hb + h2, hb ▸ Real.sqrt_nonneg _⟩
  · rintro ⟨h, hb⟩
    have : b ^ 2 = s ^ 2 := by linear_combination h - h2
    rw [sq_eq_sq₀ hb (Real.sqrt_nonneg _)] at this
    rw [this]
    linear_combination h2

/-- The Möbius band `w² ∈ ℝ≥0 · ζ` in the solid torus. -/
def band : Set Solid := {q | ∃ s : ℝ, 0 ≤ s ∧ (q.1 : ℂ) ^ 2 = s * (q.2 : ℂ)}

/-- The band is a Möbius band. -/
theorem nonempty_homeomorph_band : Nonempty (↥band ≃ₜ CompactMoebiusBand) := by
  have hle : ∀ q : Solid, ∀ s : ℝ, 0 ≤ s → (q.1 : ℂ) ^ 2 = s * (q.2 : ℂ) → s ≤ 1 := by
    intro q s hs h
    have h1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
    have h2 := congrArg norm h
    rw [norm_pow, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hs] at h2
    nlinarith [norm_nonneg (q.1 : ℂ)]
  have hball : ∀ x : CompactMoebiusBand, x.1.2 ∈ closedBall (0 : ℂ) 1 := by
    rintro ⟨⟨ζ, v⟩, s, hs0, hs1, h⟩
    have h2 := congrArg norm h
    rw [norm_pow, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hs0] at h2
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg v]
  exact ⟨{
    toFun := fun q => ⟨(q.1.2, q.1.1.1), by
      obtain ⟨s, hs, h⟩ := q.2
      exact ⟨s, hs, hle _ s hs h, h⟩⟩
    invFun := fun x => ⟨(⟨x.1.2, hball x⟩, x.1.1), by
      obtain ⟨s, hs, -, h⟩ := x.2
      exact ⟨s, hs, h⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (CompactMoebiusBand.isInducing_val.continuous_iff).2 (by fun_prop)
    continuous_invFun := by
      have := CompactMoebiusBand.isInducing_val.continuous
      fun_prop }⟩

/-- The map of the solid torus that cuts along the band. -/
noncomputable def bandCut (p : Solid) : Solid :=
  (⟨(p.2 : ℂ) * fold p.1, by
    simpa [Circle.norm_coe] using (fold_mem p.1).1⟩, p.2 * p.2)

/-- The preimage of the band is the annulus over the lower half of the circle. -/
theorem bandCut_mem_band_iff (p : Solid) :
    bandCut p ∈ band ↔ ‖(p.1 : ℂ)‖ = 1 ∧ (p.1 : ℂ).im ≤ 0 := by
  rw [← fold_im_eq_zero_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    have h' : fold p.1 ^ 2 = (s : ℂ) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero p.2)) ?_
      simp only [bandCut, Circle.coe_mul] at h
      linear_combination h
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp [sq] at hre him
    by_contra hc
    have hr0 : (fold p.1).re = 0 := by
      rcases mul_eq_zero.1 (show (fold p.1).re * (fold p.1).im = 0 by linarith) with h0 | h0
      exacts [h0, absurd h0 hc]
    rw [hr0] at hre
    have := mul_self_pos.2 hc
    linarith
  · intro h
    refine ⟨(fold p.1).re ^ 2, sq_nonneg _, ?_⟩
    have e : fold p.1 = ((fold p.1).re : ℂ) := Complex.ext rfl (by simpa using h)
    simp only [bandCut, Circle.coe_mul]
    rw [e]
    push_cast
    simp only [Complex.ofReal_re]
    ring

/-- Every point of the circle is a square. -/
theorem exists_sq (ζ : Circle) : ∃ z : Circle, z * z = ζ := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  exact ⟨Circle.exp (θ / 2), by rw [← Circle.exp_add, add_halves]⟩

/-- Two circle points with one square are equal or opposite. -/
theorem eq_or_eq_neg {x y : Circle} (h : x * x = y * y) : (x : ℂ) = y ∨ (x : ℂ) = -y :=
  mul_self_eq_mul_self_iff.1 (by simpa using congrArg (fun z : Circle => (z : ℂ)) h)

/-- **One-sided surface.**  The solid torus is the solid torus cut along the Möbius band. -/
theorem isCutAlongSurface_bandCut : IsCutAlongSurface band bandCut := by
  have hfold : Continuous fold :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun u : closedBall (0 : ℂ) 1 =>
        ((u : ℂ).re, ((u : ℂ).im + √(1 - (u : ℂ).re ^ 2)) / 2) by fun_prop)
  have hc : Continuous bandCut := by unfold bandCut; fun_prop
  refine ⟨inferInstance, isTopologicalManifold_solidTorus, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨w, hw⟩, ζ⟩
    obtain ⟨z, rfl⟩ := exists_sq ζ
    have hn : ‖w / (z : ℂ)‖ ≤ 1 := by simpa [Circle.norm_coe] using hw
    rcases le_total 0 (w / (z : ℂ)).im with hi | hi
    · obtain ⟨u, hu⟩ := exists_fold hn hi
      exact ⟨(u, z), Prod.ext (Subtype.ext (by simp [bandCut, hu, mul_div_cancel₀])) rfl⟩
    · obtain ⟨u, hu⟩ := exists_fold (r := -(w / (z : ℂ))) (by simpa using hn) (by simpa using hi)
      exact ⟨(u, -z), Prod.ext (Subtype.ext (by simp [bandCut, hu, mul_div_cancel₀]))
        (Circle.ext (by simp [bandCut]))⟩
  · rintro ⟨u, z⟩ hu ⟨v, y⟩ hv e
    have hu' : (fold u).im ≠ 0 := fun h => hu ((bandCut_mem_band_iff _).2
      ((fold_im_eq_zero_iff u).1 h))
    have e1 : (z : ℂ) * fold u = y * fold v := congrArg (fun q : Solid => (q.1 : ℂ)) e
    rcases eq_or_eq_neg (congrArg Prod.snd e) with h | h <;> rw [h] at e1
    · exact Prod.ext (fold_injective (mul_left_cancel₀ (Circle.coe_ne_zero y) e1)) (Circle.ext h)
    · exfalso
      have e2 : -fold u = fold v :=
        mul_left_cancel₀ (Circle.coe_ne_zero y) (by linear_combination e1)
      have hi := congrArg Complex.im e2
      rw [Complex.neg_im] at hi
      exact hu' (by linarith [(fold_mem u).2, (fold_mem v).2])
  · intro p hp
    rw [boundary_solidTorus]
    exact ((bandCut_mem_band_iff p).1 hp).1
  · intro q hq
    obtain ⟨⟨u, z⟩, rfl⟩ : ∃ p, bandCut p = q := by
      obtain ⟨z, hz⟩ := exists_sq q.2
      obtain ⟨s, hs, h⟩ := hq
      have hn : ‖(q.1 : ℂ) / (z : ℂ)‖ ≤ 1 := by
        simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 q.1.2
      have h2 : ((q.1 : ℂ) / z) ^ 2 = (s : ℂ) := by
        rw [div_pow, h, ← hz, Circle.coe_mul]
        field_simp
      have hi : ((q.1 : ℂ) / z).im = 0 := by
        by_contra hc
        have hre := congrArg Complex.re h2
        have him := congrArg Complex.im h2
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          at hre him
        have hr0 : ((q.1 : ℂ) / z).re = 0 := by
          rcases mul_eq_zero.1 (show ((q.1 : ℂ) / z).re * ((q.1 : ℂ) / z).im = 0 by linarith)
            with h0 | h0
          exacts [h0, absurd h0 hc]
        rw [hr0] at hre
        have := mul_self_pos.2 hc
        linarith
      obtain ⟨u, hu⟩ := exists_fold hn hi.ge
      exact ⟨(u, z), Prod.ext (Subtype.ext (by simp [bandCut, hu, mul_div_cancel₀])) hz⟩
    have h0 : (fold u).im = 0 := (fold_im_eq_zero_iff u).2 ((bandCut_mem_band_iff _).1 hq)
    obtain ⟨v, hv⟩ := exists_fold (r := -fold u) (by simpa using (fold_mem u).1) (by simp [h0])
    have e : bandCut ⁻¹' {bandCut (u, z)} = {(u, z), (v, -z)} := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq]
      constructor
      · intro e
        have e1 : (y : ℂ) * fold x = z * fold u := congrArg (fun q : Solid => (q.1 : ℂ)) e
        rcases eq_or_eq_neg (congrArg Prod.snd e) with h | h <;> rw [h] at e1
        · exact Or.inl ⟨fold_injective (mul_left_cancel₀ (Circle.coe_ne_zero z) e1),
            Circle.ext h⟩
        · refine Or.inr ⟨fold_injective ?_, Circle.ext (by simpa using h)⟩
          rw [hv]
          exact mul_left_cancel₀ (Circle.coe_ne_zero z) (by linear_combination -e1)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact Prod.ext (Subtype.ext (by simp [bandCut, hv])) (Circle.ext (by simp [bandCut]))
    rw [e, ncard_pair]
    intro h
    have h3 := congrArg (fun p : Solid => (p.2 : ℂ)) h
    simp [eq_neg_iff_add_eq_zero] at h3
  · intro p
    refine ⟨{q | ‖(q.2 : ℂ) - p.2‖ < 1}, IsOpen.mem_nhds (isOpen_lt (by fun_prop)
      continuous_const) (by simp), fun q hq r hr e => ?_⟩
    have e1 : (q.2 : ℂ) * fold q.1 = r.2 * fold r.1 := congrArg (fun q : Solid => (q.1 : ℂ)) e
    rcases eq_or_eq_neg (congrArg Prod.snd e) with h | h
    · rw [h] at e1
      exact Prod.ext (fold_injective (mul_left_cancel₀ (Circle.coe_ne_zero _) e1)) (Circle.ext h)
    · exfalso
      have hq' : ‖(q.2 : ℂ) - p.2‖ < 1 := hq
      have hr' : ‖(r.2 : ℂ) - p.2‖ < 1 := hr
      have h2 : ‖(q.2 : ℂ) - r.2‖ < 2 := by
        rw [show (q.2 : ℂ) - r.2 = ((q.2 : ℂ) - p.2) - ((r.2 : ℂ) - p.2) by ring]
        exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
      rw [h, show -(r.2 : ℂ) - r.2 = -(2 * r.2) by ring, norm_neg, norm_mul] at h2
      simp [Circle.norm_coe] at h2

/-- The band pushed to the exterior of the unknot, with the collar that reaches the knot. -/
noncomputable def bandSurface : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (fun q => (Surgery.Unknot.exteriorHomeo q).1) '' band ∪
    (fun p : Circle × ℂ => Surgery.Unknot.tubeFun p.1 p.2) ''
      {p | ‖p.2‖ ≤ 1 ∧ p.2 = (‖p.2‖ : ℂ) * ((p.1 * p.1 : Circle) : ℂ)}

/-- The standard tube, read on `S¹ × ℂ`. -/
theorem tube_arg_eq (p : Circle × ℂ) :
    Knot.SphereTube.tube 0 0 (Complex.arg (p.1 : ℂ), p.2) =
      Surgery.Unknot.tubeFun p.1 p.2 := by
  conv_rhs => rw [← Circle.exp_arg p.1]
  exact Surgery.Unknot.tubeMap_zero_eq _ _

/-- A tube point of the exterior is on the boundary torus, and is a point of the solid torus. -/
theorem eq_boundary_point {z : Circle} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hE : Surgery.Unknot.tubeFun z w ∈ (Knot.SphereTube.tube 0).exterior) :
    ∃ v : Circle, (v : ℂ) = w ∧
      (Surgery.Unknot.exteriorHomeo (⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, v)).1 =
        Surgery.Unknot.tubeFun z w := by
  have h1 : ‖w‖ = 1 := by
    refine le_antisymm hw (not_lt.1 fun hlt => ?_)
    rw [Surgery.Unknot.exterior_tube_zero] at hE
    exact absurd hE (not_le.2 ((Surgery.Unknot.tubeFun_radSq_lt_iff z w).2 hlt))
  exact ⟨⟨w, by simpa [Submonoid.unitSphere] using h1⟩, rfl,
    Surgery.Unknot.coe_exteriorHomeo_circle z _⟩

/-- **The Möbius band spans the unknot**: the exterior is adapted to it, along a curve that meets
each meridian once. -/
theorem isExteriorAdaptedTo_bandSurface :
    Knot.SphereTube.greatCircle.IsExteriorAdaptedTo bandSurface
      (Knot.SphereTube.tube 0).exterior := by
  refine ⟨fun _ p => Knot.SphereTube.tube 0 0 (Complex.arg (p.1 : ℂ), p.2),
    fun _ => Knot.Tube.isOpenEmbedding_apply_arg _, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨⟨fun z => z * z, by fun_prop⟩, fun z w hw => ?_⟩, ?_⟩
  · rw [Knot.Tube.image_apply_arg_core]
    exact (iUnion_congr fun j => by rw [Subsingleton.elim j i]).trans
      (iUnion_const (ι := Fin 1) _)
  · show Knot.SphereTube.tube 0 0 (Complex.arg (z : ℂ), w) ∈ bandSurface ↔
      w = (‖w‖ : ℂ) * ((z * z : Circle) : ℂ)
    rw [tube_arg_eq (z, w)]
    refine ⟨?_, fun h => Or.inr ⟨(z, w), ⟨hw, h⟩, rfl⟩⟩
    rintro (⟨q, ⟨s, hs, hq⟩, he⟩ | ⟨⟨z', w'⟩, hw', he⟩)
    · obtain ⟨v, hv, hvq⟩ := eq_boundary_point hw
        (show Surgery.Unknot.tubeFun z w ∈ _ from he ▸ (Surgery.Unknot.exteriorHomeo q).2)
      obtain rfl := Surgery.Unknot.exteriorHomeo.injective (Subtype.ext (he.trans hvq.symm))
      have hs1 : s = 1 := by
        have h2 := congrArg norm hq
        simpa [norm_pow, Real.norm_of_nonneg hs, Circle.norm_coe, eq_comm] using h2
      rw [hs1, Complex.ofReal_one, one_mul] at hq
      rw [← hv, Circle.norm_coe, Complex.ofReal_one, one_mul, Circle.coe_mul]
      exact hq.symm.trans (sq _)
    · have he' : Surgery.Unknot.tubeFun z' w' = Surgery.Unknot.tubeFun z w := he
      rw [← tube_arg_eq (z', w'), ← tube_arg_eq (z, w)] at he'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Knot.Tube.isOpenEmbedding_apply_arg
        (Knot.SphereTube.tube 0)).injective he')
      exact hw'.2
  · rw [iUnion_const, Knot.Tube.image_apply_arg_unitTube]
    rfl

/-- In the solid torus the spanning surface is the band. -/
theorem preimage_bandSurface :
    Surgery.Unknot.exteriorHomeo ⁻¹' (Subtype.val ⁻¹' bandSurface) = band := by
  ext q
  refine ⟨?_, fun h => Or.inl ⟨q, h, rfl⟩⟩
  rintro (⟨q', hq', he⟩ | ⟨⟨z, w⟩, ⟨hw, hwz⟩, he⟩)
  · rwa [← Surgery.Unknot.exteriorHomeo.injective (Subtype.ext he)]
  · obtain ⟨v, hv, hvq⟩ := eq_boundary_point hw
      (show Surgery.Unknot.tubeFun z w ∈ (Knot.SphereTube.tube 0).exterior by
        rw [show Surgery.Unknot.tubeFun z w = _ from he]
        exact (Surgery.Unknot.exteriorHomeo q).2)
    obtain rfl := Surgery.Unknot.exteriorHomeo.injective (Subtype.ext (he.symm.trans hvq.symm))
    refine ⟨1, zero_le_one, ?_⟩
    have hn : ‖w‖ = 1 := (congrArg norm hv).symm.trans (Circle.norm_coe v)
    have hwz' : w = (z : ℂ) * z := by simpa [hn] using hwz
    simp [hv, hwz', sq]

/-- **The source's setting, one-sided.**  The exterior of the unknot cut along its spanning Möbius
band is a solid torus. -/
theorem isCutAlongSurface_unknot_band :
    IsCutAlongSurface (Subtype.val ⁻¹' bandSurface : Set UnknotExt)
      (Surgery.Unknot.exteriorHomeo ∘ bandCut) :=
  IsCutAlongSurface.of_homeomorph _ (preimage_bandSurface ▸ isCutAlongSurface_bandCut)

/-- The two sides of the band form one connected annulus, over the lower half of the circle. -/
theorem sides_band :
    bandCut ⁻¹' band = {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.1 : ℂ).im ≤ 0} ∧
      IsConnected (bandCut ⁻¹' band) ∧ IsCoveringMap (band.restrictPreimage bandCut) := by
  have e : bandCut ⁻¹' band = {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.1 : ℂ).im ≤ 0} :=
    Set.ext bandCut_mem_band_iff
  refine ⟨e, ?_, IsCutAlongSurface.isCoveringMap_preimage ?_ isCutAlongSurface_bandCut⟩
  · rw [e]
    have : Nonempty Circle := ⟨1⟩
    have hlow : ∀ t : unitInterval, ‖(Circle.exp (-(Real.pi * t)) : ℂ)‖ = 1 := fun t =>
      Circle.norm_coe _
    let g : unitInterval × Circle → Solid := fun x =>
      (⟨(Circle.exp (-(Real.pi * x.1)) : ℂ), mem_closedBall_zero_iff.2 (hlow x.1).le⟩, x.2)
    have hg : range g = {p : Solid | ‖(p.1 : ℂ)‖ = 1 ∧ (p.1 : ℂ).im ≤ 0} := by
      ext ⟨⟨u, hu⟩, z⟩
      constructor
      · rintro ⟨⟨t, y⟩, hy⟩
        rw [← hy]
        refine ⟨hlow t, ?_⟩
        show (Circle.exp (-(Real.pi * t)) : ℂ).im ≤ 0
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
          (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
      · rintro ⟨hn, hi⟩
        have hn' : ‖u‖ = 1 := hn
        have hi' : u.im ≤ 0 := hi
        have hc : |u.re| ≤ 1 := hn' ▸ Complex.abs_re_le_norm u
        obtain ⟨hc1, hc2⟩ := abs_le.1 hc
        have h0 := Real.arccos_nonneg u.re
        have h1 := Real.arccos_le_pi u.re
        refine ⟨(⟨Real.arccos u.re / Real.pi, div_nonneg h0 Real.pi_pos.le,
          (div_le_one Real.pi_pos).2 h1⟩, z), Prod.ext (Subtype.ext ?_) rfl⟩
        show (Circle.exp (-(Real.pi * (Real.arccos u.re / Real.pi))) : ℂ) = u
        rw [mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
        refine Complex.ext ?_ ?_
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hc1 hc2]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos]
          have hn2 := congrArg (· ^ 2) hn'
          simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hn2
          rw [show 1 - u.re ^ 2 = (-u.im) ^ 2 by linear_combination -hn2,
            Real.sqrt_sq (by linarith), neg_neg]
    rw [← hg]
    exact isConnected_range (show Continuous g by fun_prop)
  · rw [← image_preimage_eq band isCutAlongSurface_bandCut.2.2.2.1, e]
    exact ((isClosed_eq (show Continuous fun p : Solid => ‖(p.1 : ℂ)‖ by fun_prop)
      continuous_const).inter (isClosed_le
        (show Continuous fun p : Solid => (p.1 : ℂ).im by fun_prop)
        continuous_const)).isCompact.image isCutAlongSurface_bandCut.2.2.1 |>.isClosed

/-- The parabolic locus of the cut along the band is the annulus over the upper half of the
circle. -/
theorem parabolicLocus_band :
    (Surgery.Unknot.exteriorHomeo ∘ bandCut) ⁻¹' boundary 3 UnknotExt =
      {p | ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ (p.1 : ℂ).im} := by
  ext p
  rw [mem_preimage, Function.comp_apply, exteriorHomeo_mem_boundary_iff]
  simpa [bandCut, Circle.norm_coe] using norm_fold_eq_one_iff p.1

/-- **The parts of the boundary, for a one-sided surface.**  The exterior of the unknot cut along
its spanning Möbius band is a solid torus; over the band and over the boundary of the exterior lie
the annuli over the lower and over the upper half of the circle. -/
theorem isCutAlongSurface_unknot_band_and_parts :
    IsCutAlongSurface (Subtype.val ⁻¹' bandSurface : Set UnknotExt)
        (Surgery.Unknot.exteriorHomeo ∘ bandCut) ∧
      (Surgery.Unknot.exteriorHomeo ∘ bandCut) ⁻¹' (Subtype.val ⁻¹' bandSurface) =
        {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.1 : ℂ).im ≤ 0} ∧
      (Surgery.Unknot.exteriorHomeo ∘ bandCut) ⁻¹' boundary 3 UnknotExt =
        {p | ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ (p.1 : ℂ).im} :=
  ⟨isCutAlongSurface_unknot_band, by
    rw [preimage_comp, preimage_bandSurface]
    exact sides_band.1, parabolicLocus_band⟩

/-- A double covering does not cut along the whole space, the sides not being boundary. -/
theorem not_isCutAlongSurface_double_univ : ¬ IsCutAlongSurface (univ : Set T3) double := by
  rintro ⟨-, -, -, -, -, h, -⟩
  simpa [boundary_torus_prod_circle] using h (a := ((1, 1), 1)) (mem_univ _)

/-- Folding an end of the thickened torus is no cutting: near a fold the map is not one-to-one. -/
theorem not_isCutAlongSurface_fold :
    ¬ IsCutAlongSurface FurtherTheory.CutFold.slit FurtherTheory.CutFold.fold := fun h => by
  obtain ⟨U, hU, hi⟩ := h.2.2.2.2.2.2.2 ((1, 1), 0)
  exact FurtherTheory.CutFold.not_injOn_fold hU hi

/-! ### General properties -/

section General

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [T2Space M] {S : Set M}
  {π : X → M}

/-- **The cut is unique**: two spaces that cut `M` along `S` are homeomorphic over `M`, by one
homeomorphism only. -/
theorem existsUnique_homeomorph_of_isCutAlongSurface (hπ : IsCutAlongSurface S π) {Y : Type*}
    [TopologicalSpace Y] {ρ : Y → M} (hρ : IsCutAlongSurface S ρ) :
    ∃! h : X ≃ₜ Y, ∀ x, ρ (h x) = π x :=
  hπ.existsUnique_homeomorph hρ

/-- The cut contains the complement of the surface as a dense part. -/
theorem exists_homeomorph_compl_of_isCutAlongSurface (hπ : IsCutAlongSurface S π) :
    (∃ e : ↥(π ⁻¹' Sᶜ) ≃ₜ ↥Sᶜ, ∀ x, (e x : M) = π x) ∧ Dense (π ⁻¹' Sᶜ) :=
  ⟨hπ.nonempty_homeomorph_compl, hπ.dense_compl_preimage⟩

/-- **The boundary of the cut** consists of the parabolic locus, over the boundary of `M`, and of
the two sides, which cover the surface twice. -/
theorem boundary_of_isCutAlongSurface (hπ : IsCutAlongSurface S π) :
    boundary 3 X = π ⁻¹' S ∪ π ⁻¹' boundary 3 M ∧ IsCoveringMap (S.restrictPreimage π) ∧
      ∀ y ∈ S, (π ⁻¹' {y}).ncard = 2 :=
  ⟨hπ.boundary_eq hπ.isClosed, hπ.isCoveringMap_preimage hπ.isClosed, hπ.2.2.2.2.2.2.1⟩

/-- **Removing a neighbourhood of the surface** leaves the manifold that is cut along it, for open
neighbourhoods as small as one wishes. -/
theorem exists_homeomorph_compl_neighbourhood (hπ : IsCutAlongSurface S π) {W : Set M}
    (hW : IsOpen W) (hSW : S ⊆ W) :
    ∃ N, IsOpen N ∧ S ⊆ N ∧ N ⊆ W ∧ Nonempty (X ≃ₜ ↥Nᶜ) :=
  hπ.exists_nonempty_homeomorph_compl hW hSW

end General

/-- **Removing a neighbourhood from the sphere.**  If `E` is an exterior of the link `L` adapted to
`F`, then the exterior cut along `F` is what is left of the sphere on removing an open neighbourhood
of `F`. -/
theorem exists_homeomorph_compl_sphere {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : L.IsExteriorAdaptedTo F E)
    {X : Type*} [TopologicalSpace X] {π : X → ↥E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' F) π)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W) (hFW : F ⊆ W) :
    ∃ N, IsOpen N ∧ F ⊆ N ∧ N ⊆ W ∪ Eᶜ ∧ Nonempty (X ≃ₜ ↥Nᶜ) := by
  obtain ⟨ν, hν, -, -, -, hE⟩ := hE
  have hEc : IsClosed E := hE ▸ (isOpen_iUnion fun i =>
    (hν i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  obtain ⟨N, hN, hFN, hNW, ⟨e⟩⟩ := hπ.exists_nonempty_homeomorph_compl
    (hW.preimage continuous_subtype_val) (preimage_mono hFW)
  have hcl := hEc.isClosedEmbedding_subtypeVal
  refine ⟨(Subtype.val '' Nᶜ)ᶜ, (hcl.isClosedMap _ hN.isClosed_compl).isOpen_compl, ?_, ?_,
    ⟨(e.trans (hcl.isEmbedding.homeomorphImage _)).trans
      (Homeomorph.setCongr (compl_compl _).symm)⟩⟩
  · rintro x hx ⟨y, hy, rfl⟩
    exact hy (hFN hx)
  · intro x hx
    by_cases hxE : x ∈ E
    · have hxN : (⟨x, hxE⟩ : ↥E) ∈ N := by_contra fun h => hx ⟨⟨x, hxE⟩, h, rfl⟩
      exact Or.inl (hNW hxN)
    · exact Or.inr hxE

open Bundle in
/-- **The source's definition.**  Let `S` be a properly embedded surface of a compact Riemannian
3-manifold `M`: a closed subset, near each of its points a coordinate plane of a chart that meets
the boundary transversally.  What is cut along `S` is the path-metric closure of `M ∖ S`. -/
theorem isCutAlongSurface_iff_pathClosure {M X : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ 3) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡∂ 3) x)]
    [IsRiemannianManifold (𝓡∂ 3) M] {S : Set M} (hS : IsClosed S)
    (hch : ∀ y ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 M, y ∈ e.source ∧
      ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0) [TopologicalSpace X] {ρ : X → M} :
    IsCutAlongSurface S ρ ↔
      ∃ h : X ≃ₜ FurtherTheory.PathClosure S, ∀ x, FurtherTheory.PathClosure.toSpace (h x) = ρ x :=
  FurtherTheory.PathClosure.isCutAlongSurface_iff_of_riemannian hS hch

/-- **Two-sided surfaces.**  What is left of a compact 3-manifold on removing an open product
neighbourhood of a surface is the manifold cut along the surface. -/
theorem exists_isCutAlongSurface_of_isCutAlong {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M) {S A : Set M} (hS : IsTopologicalManifold 2 S)
    (h : IsCutAlong S A) : ∃ π : A → M, IsCutAlongSurface S π :=
  FurtherTheory.exists_isCutAlongSurface hM hS h

/-- A differentiable map with injective derivative at a point is one-to-one near the point. -/
theorem exists_injOn_of_mfderiv_injective {E H M X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] {π : X → M}
    {a : X} (hC : ContMDiffAt (𝓡∂ 3) I 1 π a)
    (hi : Function.Injective (mfderiv (𝓡∂ 3) I π a)) : ∃ U ∈ 𝓝 a, InjOn π U := by
  let p : EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡∂ 3) a a
  let G : EuclideanSpace ℝ (Fin 3) → E := writtenInExtChartAt (𝓡∂ 3) I a π
  have hp0 : p ∈ range (𝓡∂ 3) := mem_range_self _
  have hG : ContDiffWithinAt ℝ (0 + 1) G (range (𝓡∂ 3)) p := by
    rw [zero_add]
    exact (contMDiffAt_iff.1 hC).2
  obtain ⟨u, hu, -, f', hf', hc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).1 hG
  rw [insert_eq_of_mem hp0] at hu
  have hD : HasFDerivWithinAt G (mfderiv (𝓡∂ 3) I π a) (range (𝓡∂ 3)) p :=
    (hC.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hE := UniqueDiffWithinAt.eq ((𝓡∂ 3).uniqueDiffOn p hp0)
    ((hf' p (mem_of_mem_nhdsWithin hp0 hu)).mono_of_mem_nhdsWithin hu) hD
  have hi' : Function.Injective (f' p) := by
    rw [hE]
    exact hi
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith
    (f' p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hi')
  have hK' : (0 : ℝ) < K := hK
  have hcp : (0 : ℝ) < 1 / (2 * K) := by positivity
  have ht : Tendsto f' (𝓝[range (𝓡∂ 3)] p) (𝓝 (f' p)) :=
    Tendsto.mono_left hc.continuousWithinAt (nhdsWithin_le_iff.2 hu)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (ht (closedBall_mem_nhds (f' p) hcp)) hu)
  have hGi : InjOn G (ball p r ∩ range (𝓡∂ 3)) := fun x hx y hy hxy => by
    have h1 := ((convex_ball p r).inter
      (𝓡∂ 3).convex_range).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hf' z (hsub hz).2).mono fun w hw => (hsub hw).2)
      (fun z hz => mem_closedBall_iff_norm.1 (hsub hz).1) hx hy
    rw [hxy, sub_self, zero_sub, norm_neg, map_sub] at h1
    have h2 : ‖y - x‖ ≤ K * ‖f' p y - f' p x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hA.le_mul_dist y x
    have h3 : (K : ℝ) * (1 / (2 * K) * ‖y - x‖) = ‖y - x‖ / 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hK'.le
    have h5 : ‖y - x‖ ≤ 0 := by linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h5)).symm
  refine ⟨(extChartAt (𝓡∂ 3) a).source ∩ extChartAt (𝓡∂ 3) a ⁻¹' ball p r,
    inter_mem (extChartAt_source_mem_nhds a) (continuousAt_extChartAt a (ball_mem_nhds p hr)),
    fun b hb c hc' hbc => (extChartAt (𝓡∂ 3) a).injOn hb.1 hc'.1
      (hGi ⟨hb.2, mem_range_self _⟩ ⟨hc'.2, mem_range_self _⟩ ?_)⟩
  show extChartAt I (π a) (π ((extChartAt (𝓡∂ 3) a).symm (extChartAt (𝓡∂ 3) a b))) =
    extChartAt I (π a) (π ((extChartAt (𝓡∂ 3) a).symm (extChartAt (𝓡∂ 3) a c)))
  rw [(extChartAt (𝓡∂ 3) a).left_inv hb.1, (extChartAt (𝓡∂ 3) a).left_inv hc'.1, hbc]

/-- A compact manifold which is cut along a hypersurface in the smooth sense is cut along it. -/
theorem isCutAlongSurface_of_smooth {E H EY HY M X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [TopologicalSpace Y] [ChartedSpace HY Y]
    {e : Y → M} {π : X → M} {jp jm : Y → X} (h : Manifold.IsCutAlong I (𝓡∂ 3) J e π jp jm) :
    IsCutAlongSurface (range e) π := by
  obtain ⟨-, ⟨-, he, -⟩, ⟨-, hjp, -⟩, ⟨-, hjm, -⟩, hd, ⟨hπ, hp, hs, hπ'⟩,
    ⟨hep, hem, hpre, hinj⟩, hb⟩ := h
  have hloc : ∀ a, ∃ U ∈ 𝓝 a, InjOn π U := fun a =>
    exists_injOn_of_mfderiv_injective (I := I)
      ((hπ a).of_le (by first | exact le_rfl | exact mod_cast le_top | simp))
      (by first | exact hπ' a | exact (hπ' a).1 | exact (hπ' a).injective)
  have hcl : IsClosed (range e) := by
    refine isClosed_iff_ultrafilter.2 fun x u hu hmem => by_contra fun hx => ?_
    let v : Ultrafilter Y := u.comap he.injective hmem
    have hv : Tendsto e v (𝓝 x) := (tendsto_comap (f := e) (x := (u : Filter M))).mono_right hu
    have hlim : ∀ j : Y → X, π ∘ j = e → ∃ a, π a = x ∧ Tendsto j v (𝓝 a) := fun j hj =>
      (isProperMap_iff_ultrafilter.1 hp).2 (𝒰 := v.map j)
        (show Tendsto π (map j (v : Filter Y)) (𝓝 x) from tendsto_map'_iff.2 (hj ▸ hv))
    obtain ⟨a, ha, hva⟩ := hlim jp hep
    obtain ⟨b, hb', hvb⟩ := hlim jm hem
    have ha' : π a ∉ range e := by rwa [ha]
    have hb'' : π b ∉ range e := by rwa [hb']
    obtain rfl : a = b := hinj ha' hb'' (ha.trans hb'.symm)
    obtain ⟨U, hU, hUi⟩ := hloc a
    have h1 : ∀ᶠ y in (v : Filter Y), jp y ∈ U := hva hU
    have h2 : ∀ᶠ y in (v : Filter Y), jm y ∈ U := hvb hU
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    have hy : jp y = jm y := hUi hy1 hy2 ((congrFun hep y).trans (congrFun hem y).symm)
    exact Set.disjoint_left.1 hd ⟨y, rfl⟩ ⟨y, hy.symm⟩
  have hX : CompactSpace X := ⟨by simpa using hp.isCompact_preimage isCompact_univ⟩
  have hY : CompactSpace Y := ⟨by
    rw [he.isInducing.isCompact_iff, image_univ]
    exact hcl.isCompact⟩
  have hbij : ∀ j : Y → X, π ∘ j = e → BijOn π (range j) (range e) := fun j hj => by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y, (congrFun hj y).symm⟩
    · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hyz
      exact congrArg j (he.injective ((congrFun hj y).symm.trans (hyz.trans (congrFun hj z))))
    · rintro _ ⟨y, rfl⟩
      exact ⟨j y, ⟨y, rfl⟩, congrFun hj y⟩
  refine FurtherTheory.isCutAlongSurface_of_copies ?_ hp.continuous hs hinj
    (isCompact_range hjp.continuous).isClosed (isCompact_range hjm.continuous).isClosed hd hpre
    (hbij jp hep) (hbij jm hem) ?_
  · exact isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  · rw [boundary_eq_modelBoundary, hb]
    exact subset_union_right

end Manifold3.CutAlongSurfaceSanity
