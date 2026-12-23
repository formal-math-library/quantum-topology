import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfTangentField
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Links from oriented arcs

A compact set that is locally a straight line in smooth coordinates, with at each point a convex
set of allowed velocities that has smooth local sections, is a link running along allowed
velocities.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth map with invertible differential at a point is a smooth chart about it. -/
lemma exists_chart_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) {x : E}
    (hx : Bijective (fderiv ℝ f x)) :
    ∃ ψ : OpenPartialHomeomorph E F, x ∈ ψ.source ∧ (∀ y, ψ y = f y) ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  let e : E ≃L[ℝ] F := .ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.2 hx.1)
    (LinearMap.range_eq_top.2 hx.2)
  have he : HasFDerivAt f (e : E →L[ℝ] F) x :=
    ((hf.differentiable (by simp) x).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [e])
  set P := hf.contDiffAt.toOpenPartialHomeomorph f he (by simp)
  have hs : x ∈ P.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
  have hO : IsOpen (fderiv ℝ f ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap) :=
    ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  refine ⟨P.restrOpen _ hO, ⟨hs, e, he.fderiv.symm⟩, fun y => rfl, fun z hz => ?_⟩
  obtain ⟨hzt, e', he'⟩ := hz
  exact (P.contDiffAt_symm hzt (f₀' := e')
    (((hf.differentiable (by simp) _).hasFDerivAt).congr_fderiv he'.symm)
    hf.contDiffAt).contDiffWithinAt

/-- A chart of a set kills the velocity, in its second coordinate, of a curve in the set. -/
lemma fderiv_chart_velocity {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : OpenPartialHomeomorph E (ℝ × F)} {S : Set E}
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source) (hmem : ∀ y ∈ ψ.source, y ∈ S ↔ (ψ y).2 = 0)
    {c : ℝ → E} {v : E} {t : ℝ} (hc : HasDerivAt c v t) (hS : ∀ᶠ u in 𝓝 t, c u ∈ S)
    (ht : c t ∈ ψ.source) : (fderiv ℝ ψ (c t) v).2 = 0 := by
  have hd : HasDerivAt (fun u => (ψ (c u)).2) (fderiv ℝ ψ (c t) v).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt.comp_hasDerivAt t
      ((((hψ.contDiffAt (ψ.open_source.mem_nhds ht)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t hc)
  refine hd.unique ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq ?_)
  filter_upwards [hS, hc.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds ht)] with u hu hu'
  exact (hmem _ hu').1 hu

namespace Link

/-- Near each of its points a link is a straight line in smooth coordinates. -/
theorem exists_straightChart (L : Link) {x : E3} (hx : x ∈ L.image) :
    ∃ ψ : OpenPartialHomeomorph E3 (ℝ × ℂ), x ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ∀ y ∈ ψ.source, y ∈ L.image ↔ (ψ y).2 = 0 := by
  obtain ⟨f, hf, hc, hg⟩ := L.exists_tubeMaps
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← hc i] at hi
  obtain ⟨z, rfl⟩ := hi
  obtain ⟨g, hgs, hgq, hgb⟩ := hg i
  have hz : Circle.exp (2 * Real.pi * ((z : ℂ).arg / (2 * Real.pi))) = z := by
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  set t := (z : ℂ).arg / (2 * Real.pi)
  have hgt : g (t, 0) = f i (z, 0) := by rw [← hgq, hz]
  obtain ⟨P, hP, hPe, hPs⟩ := exists_chart_of_bijective_fderiv hgs (hgb (t, 0))
  have hx' : f i (z, 0) ∈ P.target := by
    rw [← hgt, ← hPe]
    exact P.map_source hP
  refine ⟨P.symm, hx', hPs,
    hgs.contDiffOn.congr fun a _ => hPe a, fun y hy => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, g a = y := ⟨P.symm y, by rw [← hPe, P.right_inv hy]⟩
  constructor
  · intro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    rw [← hc j] at hj
    obtain ⟨w, hw⟩ := hj
    have e := hf.injective (a₁ := (i, Circle.exp (2 * Real.pi * (P.symm (g a)).1),
      (P.symm (g a)).2)) (a₂ := (j, w, 0))
      (by show f i _ = f j (w, 0); rw [hgq, ← hPe, P.right_inv hy]; exact hw.symm)
    exact (Prod.mk.inj (Prod.mk.inj e).2).2
  · intro h0
    refine mem_iUnion.2 ⟨i, hc i ▸ ⟨Circle.exp (2 * Real.pi * (P.symm (g a)).1), ?_⟩⟩
    show f i (_, 0) = g a
    rw [show ((Circle.exp (2 * Real.pi * (P.symm (g a)).1), (0 : ℂ)) : Circle × ℂ) =
      (Circle.exp (2 * Real.pi * (P.symm (g a)).1), (P.symm (g a)).2) by rw [h0], hgq, ← hPe,
      P.right_inv hy]

/-- A chart of a link kills, in its second coordinate, the velocity of the link. -/
lemma fderiv_velocity (L : Link) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : OpenPartialHomeomorph E3 (ℝ × F)} (hψ : ContDiffOn ℝ ∞ ψ ψ.source)
    (hmem : ∀ y ∈ ψ.source, y ∈ L.image ↔ (ψ y).2 = 0) (i : Fin L.numComponents) (t : ℝ)
    (ht : L.curve i t ∈ ψ.source) : (fderiv ℝ ψ (L.curve i t) (deriv (L.curve i) t)).2 = 0 :=
  fderiv_chart_velocity hψ hmem ((L.smooth i).differentiable (by simp) t).hasDerivAt
    (Eventually.of_forall fun u => mem_iUnion.2 ⟨i, u, rfl⟩) ht

/-- Equal points of a link have equal velocities. -/
lemma deriv_eq_of_curve_eq (L : Link) {i j : Fin L.numComponents} {s t : ℝ}
    (h : L.curve i s = L.curve j t) : deriv (L.curve i) s = deriv (L.curve j) t := by
  obtain ⟨rfl, k, rfl⟩ := L.eq_imp i j s t h
  have hp : (fun u => L.curve i (u + k)) = L.curve i :=
    funext fun u => by simpa using (L.periodic i).int_mul k u
  rw [← deriv_comp_add_const (L.curve i) (k : ℝ) s, hp]

/-- Near each point of a link the velocity is the restriction of a smooth field. -/
theorem exists_local_velocity (L : Link) {x : E3} (hx : x ∈ L.image) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ W : E3 → E3, ContDiffOn ℝ ∞ W U ∧
      ∀ i t, L.curve i t ∈ U → W (L.curve i t) = deriv (L.curve i) t := by
  obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨U, hU, τ, hτ, hτU⟩ := (L.componentKnot i).exists_local_parameter t₀
  rw [componentKnot_curve] at hU hτU
  set O := interior U ∩ (⋃ j : {j // j ≠ i}, range (L.curve j))ᶜ
  refine ⟨O, isOpen_interior.inter (isCompact_iUnion fun j : {j // j ≠ i} =>
      L.isCompact_range_curve j).isClosed.isOpen_compl, ⟨mem_interior_iff_mem_nhds.2 hU, ?_⟩,
    fun y => deriv (L.curve i) (τ y), ?_, fun j t ht => ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range]
    rintro ⟨j, hj⟩ t ht
    exact hj (L.eq_imp j i t t₀ ht).1
  · exact ((contDiff_infty_iff_deriv.1 (L.smooth i)).2).comp_contDiffOn
      (hτ.mono (inter_subset_left.trans interior_subset))
  · obtain rfl : j = i := by
      by_contra hj
      exact ht.2 (mem_iUnion.2 ⟨⟨j, hj⟩, t, rfl⟩)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp (hτU t (interior_subset ht.1)))
    refine L.deriv_eq_of_curve_eq ?_
    rw [show τ (L.curve j t) = t + ((-k : ℤ) : ℝ) by push_cast; simp at hk; linarith]
    simpa using (L.periodic j).int_mul (-k) t

/-- A compact set that is a straight line in smooth coordinates near each of its points, with a
convex set of nonzero allowed velocities at each point that is tangent to it and has smooth local
sections, is a link that runs along allowed velocities. -/
theorem exists_of_orientedArcs {S : Set E3} (hS : IsCompact S) {T : E3 → Set E3}
    (hT : ∀ x ∈ S, Convex ℝ (T x)) (h0 : ∀ x ∈ S, (0 : E3) ∉ T x)
    (hchart : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph E3 (ℝ × ℂ), x ∈ ψ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ y ∈ ψ.source, y ∈ S ↔ (ψ y).2 = 0) ∧
      ∀ y ∈ ψ.source, y ∈ S → ∀ v ∈ T y, (fderiv ℝ ψ y v).2 = 0)
    (hsec : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ W : E3 → E3, ContDiffOn ℝ ∞ W U ∧
      ∀ y ∈ U, y ∈ S → W y ∈ T y) :
    ∃ L : Link, L.image = S ∧
      ∀ i t, ∃ r : ℝ, 0 < r ∧ ∃ v ∈ T (L.curve i t), deriv (L.curve i) t = r • v := by
  classical
  have hc : ∀ x, Convex ℝ {v : E3 | x ∈ S → v ∈ T x} := fun x v hv w hw a b ha hb hab hx =>
    hT x hx (hv hx) (hw hx) ha hb hab
  have hloc : ∀ x : E3, ∃ U ∈ 𝓝 x, ∃ g : E3 → E3,
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ g U ∧ ∀ y ∈ U, g y ∈ {v : E3 | y ∈ S → v ∈ T y} := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨U, hU, W, hW, hWT⟩ := hsec x hx
      exact ⟨U, hU, W, contMDiffOn_iff_contDiffOn.2 hW, hWT⟩
    · exact ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy hy' => absurd hy' hy⟩
  obtain ⟨V₀, hV₀⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E3) hc hloc
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : E3) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  set V : E3 → E3 := fun x => χ x • V₀ x
  have hV : ∀ x ∈ S, V x = V₀ x := fun x hx => by
    show χ x • V₀ x = V₀ x
    rw [χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hR hx)), one_smul]
  obtain ⟨L, hL, hLd⟩ := Link.exists_of_tangentField (F := ℂ) hS (V := V)
    (χ.contDiff.smul (contMDiff_iff_contDiff.1 V₀.contMDiff)) χ.hasCompactSupport.smul_right
    (fun x hx hx' => h0 x hx (by rw [← hx', hV x hx]; exact hV₀ x hx))
    (fun x hx => by
      obtain ⟨ψ, hxψ, h1, h2, h3, h4⟩ := hchart x hx
      exact ⟨ψ, hxψ, h1, h2, h3, fun y hy hyS => h4 y hy hyS _ (hV y hyS ▸ hV₀ y hyS)⟩)
  refine ⟨L, hL, fun i t => ?_⟩
  have hm : L.curve i t ∈ S := hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨r, hr, h⟩ := hLd i t
  exact ⟨r, hr, V₀ (L.curve i t), hV₀ _ hm, by rw [h, hV _ hm]⟩

end Link

end Canon
