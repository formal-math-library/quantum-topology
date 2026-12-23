/-
The doubles of some surfaces of the solid torus and of slices of products with the circle.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.EssentialDoubleCriteria
import Canon.Lemmas.Manifold3.MoebiusRetract
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.TubularBoundaryModels
import Canon.Lemmas.SingularHomology.ParallelSlices
import Canon.Lemmas.Surface.ThickeningDoubleCover
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.ProdCircle

/-!
# Doubles of model surfaces

## Main results

* `Manifold3.TubularBoundary.isIncompressible_diameterAnnulus`,
  `Manifold3.TubularBoundary.isIncompressible_moebiusBand`: every boundary of a tubular
  neighbourhood of these surfaces is incompressible.
* `Manifold3.isProperSubmanifold_slice_double`, `Manifold3.isProperSubmanifold_meridian_double`:
  two parallel slices are properly embedded.
* `Manifold3.isProperSubmanifold_torus_double`, `Manifold3.not_isLoopContractible_torus_double`:
  the two tori of radii `3/4` and `5/4` are properly embedded, and compressible.
-/

open Set Metric Topology

namespace Manifold3

theorem exp_one_ne_exp_neg_one : Circle.exp 1 ≠ Circle.exp (-1) := fun h => by
  have := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
    ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ h
  norm_num at this

/-- Two parallel slices of the product of a surface without boundary with the circle. -/
theorem isProperSubmanifold_slice_double {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source) :
    TopManifold.IsProperSubmanifold 3 2
      ((univ : Set X) ×ˢ {Circle.exp 1, Circle.exp (-1)}) := by
  rw [insert_eq, prod_union]
  exact (isProperSubmanifold_slice hX _).union (isProperSubmanifold_slice hX _)
    (disjoint_left.2 fun p h1 h2 => exp_one_ne_exp_neg_one (h1.2.symm.trans h2.2))

/-- Two meridian discs. -/
theorem isProperSubmanifold_meridian_double :
    TopManifold.IsProperSubmanifold 3 2
      ((univ : Set (closedBall (0 : ℂ) 1)) ×ˢ {Circle.exp 1, Circle.exp (-1)}) := by
  have h : ∀ u : Circle, TopManifold.IsProperSubmanifold 3 2
      ((univ : Set (closedBall (0 : ℂ) 1)) ×ˢ ({u} : Set Circle)) := fun u =>
    isProperSubmanifold_closedBall_prod_singleton (m := 1) (TopManifold.exists_chart_circle u)
  rw [insert_eq, prod_union]
  exact (h _).union (h _)
    (disjoint_left.2 fun p h1 h2 => exp_one_ne_exp_neg_one (h1.2.symm.trans h2.2))

/-- The scaling of the open solid torus by a nonzero number. -/
noncomputable def scaleTorus (r : ℂ) (hr : r ≠ 0) : ℂ × Circle ≃ₜ ℂ × Circle :=
  (Homeomorph.mulLeft₀ r hr).prodCongr (Homeomorph.refl _)

/-- The two tori of radii `3/4` and `5/4`. -/
theorem isProperSubmanifold_torus_double :
    TopManifold.IsProperSubmanifold 3 2
      {p : ℂ × Circle | ‖p.1‖ = 3 / 4 ∨ ‖p.1‖ = 5 / 4} := by
  have h : ∀ r : ℝ, 0 < r → TopManifold.IsProperSubmanifold 3 2 {p : ℂ × Circle | ‖p.1‖ = r} := by
    intro r hr
    have hr' : (r : ℂ) ≠ 0 := by simpa using hr.ne'
    convert StandardTorus.isProperSubmanifold.image_homeomorph (scaleTorus (r : ℂ) hr') using 1
    rw [Homeomorph.image_eq_preimage_symm]
    ext p
    show ‖p.1‖ = r ↔ ‖(r : ℂ)⁻¹ * p.1‖ = 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_one₀ hr.ne']
    exact eq_comm
  exact (h _ (by norm_num)).union (h _ (by norm_num))
    (disjoint_left.2 fun p (h1 : ‖p.1‖ = 3 / 4) (h2 : ‖p.1‖ = 5 / 4) => by linarith)

/-- The two tori are compressed by a meridian disc of the inner one. -/
theorem not_isLoopContractible_torus_double :
    ¬ IsLoopContractible {p : ℂ × Circle | ‖p.1‖ = 3 / 4 ∨ ‖p.1‖ = 5 / 4} := by
  intro h
  set T : Set (ℂ × Circle) := {p | ‖p.1‖ = 3 / 4 ∨ ‖p.1‖ = 5 / 4}
  let e : C(closedBall (0 : ℂ) 1, ℂ × Circle) :=
    ⟨fun z => ((3 / 4 : ℂ) * z, 1), by fun_prop⟩
  have he : IsEmbedding e := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (e.continuous.isClosedEmbedding fun z w h => Subtype.ext
      (mul_left_cancel₀ (by norm_num) (congrArg Prod.fst h))).isEmbedding
  have hpre : e ⁻¹' T = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    have := mem_closedBall_zero_iff.1 z.2
    show ‖(3 / 4 : ℂ) * z‖ = 3 / 4 ∨ ‖(3 / 4 : ℂ) * z‖ = 5 / 4 ↔ ‖(z : ℂ)‖ = 1
    rw [norm_mul, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    exact ⟨fun h => h.elim (fun h => by linarith) fun h => by linarith, fun h => by simp [h]⟩
  obtain ⟨g, hg, hgT, hgd⟩ := h e he hpre
  let G : C(closedBall (0 : ℂ) 1, T) :=
    ⟨fun z => ⟨g z, hgT ⟨z, rfl⟩⟩, Continuous.subtype_mk hg _⟩
  have hpos : ∀ p : T, (0 : ℝ) < ‖(p : ℂ × Circle).1‖ := fun p => by
    rcases p.2 with h | h <;> rw [h] <;> norm_num
  let ρ : C(T, Circle) :=
    ⟨fun p => Circle.ofNormOne ((p : ℂ × Circle).1 / (‖(p : ℂ × Circle).1‖ : ℂ))
      (by simp [(hpos p).ne']), Continuous.subtype_mk ((by fun_prop : Continuous fun p : T =>
        (p : ℂ × Circle).1).div (by fun_prop) fun p => by simpa using (hpos p).ne') _⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (G.comp Circle.toClosedBall) ρ ?_
    (Circle.nullhomotopic_of_extends_closedBall G)
  intro u
  refine Circle.ext ?_
  change (g (Circle.toClosedBall u)).1 / (‖(g (Circle.toClosedBall u)).1‖ : ℂ) = u
  rw [hgd _ (Circle.norm_coe u)]
  show (3 / 4 : ℂ) * (u : ℂ) / (‖(3 / 4 : ℂ) * (u : ℂ)‖ : ℂ) = u
  rw [norm_mul, Circle.norm_coe, mul_one, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
  push_cast
  field_simp

/-- The Möbius band of the open solid torus is covered by the plane. -/
theorem exists_covering_moebiusBand :
    ∃ q : ↥(univ : Set ℂ) → moebiusBand, IsCoveringMap q ∧ Function.Surjective q := by
  let f : moebiusBand → Circle := fun b => (b : ℂ × Circle).2
  have hf : Continuous f := continuous_snd.comp continuous_subtype_val
  have hroot : ∀ (r : ℝ) (u : Circle) (θ : ℝ), Circle.exp θ = u ^ 2 →
      (u : ℂ) = (Circle.exp (θ / 2) : ℂ) ∨ (u : ℂ) = -(Circle.exp (θ / 2) : ℂ) := by
    intro r u θ h
    have h2 : (u : ℂ) ^ 2 = (Circle.exp (θ / 2) : ℂ) ^ 2 := by
      rw [← Circle.coe_pow, ← Circle.coe_pow, ← h, sq, ← Circle.exp_add, add_halves]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  have hre : ∀ (r : ℝ) (θ : ℝ),
      ((r : ℂ) * (Circle.exp (θ / 2) : ℂ) * (Circle.exp (-(θ / 2)) : ℂ)).re = r := fun r θ => by
    rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    simp
  let e : ↥(univ : Set ℂ) ≃ₜ {q : moebiusBand × ℝ // Circle.exp q.2 = f q.1} :=
    { toFun := fun z => ⟨(⟨(((z : ℂ).re : ℂ) * (Circle.exp ((z : ℂ).im / 2) : ℂ),
          Circle.exp (z : ℂ).im), mem_moebiusBand_iff.2 ⟨(z : ℂ).re, Circle.exp ((z : ℂ).im / 2),
            rfl, by rw [sq, ← Circle.exp_add, add_halves]⟩⟩, (z : ℂ).im), rfl⟩
      invFun := fun q => ⟨⟨((q.1.1 : ℂ × Circle).1 * (Circle.exp (-(q.1.2 / 2)) : ℂ)).re, q.1.2⟩,
        mem_univ _⟩
      left_inv := fun z => Subtype.ext (Complex.ext (hre _ _) rfl)
      right_inv := fun ⟨⟨⟨⟨b, w⟩, hb⟩, θ⟩, h⟩ => by
        obtain ⟨r, u, rfl, rfl⟩ := mem_moebiusBand_iff.1 hb
        refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ h)) rfl)
        show ((((r : ℂ) * (u : ℂ) * (Circle.exp (-(θ / 2)) : ℂ)).re : ℝ) : ℂ) *
          (Circle.exp (θ / 2) : ℂ) = r * u
        rcases hroot r u θ h with hu | hu <;> rw [hu]
        · rw [hre]
        · rw [mul_neg, neg_mul, Complex.neg_re, hre, Complex.ofReal_neg, neg_mul]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have : Continuous fun q : {q : moebiusBand × ℝ // Circle.exp q.2 = f q.1} =>
            ((((q.1.1 : ℂ × Circle).1 * (Circle.exp (-(q.1.2 / 2)) : ℂ)).re : ℝ) : ℂ) +
              ((q.1.2 : ℝ) : ℂ) * Complex.I := by fun_prop
        exact (this.congr fun q => (Complex.mk_eq_add_mul_I _ _).symm).subtype_mk _ }
  refine ⟨_, (Circle.isCoveringMap_exp.isCoveringMap_pullback_fst hf).comp_homeomorph e,
    Function.Surjective.comp (fun b => ?_) e.surjective⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (f b)
  exact ⟨⟨(b, θ), hθ⟩, rfl⟩

/-- The annulus `{re z = 0}` is covered by a strip. -/
theorem exists_covering_diameterAnnulus :
    ∃ q : {z : ℂ | |z.im| ≤ 1} → BoundaryArcs.diameterAnnulus,
      IsCoveringMap q ∧ Function.Surjective q := by
  let e : {z : ℂ | |z.im| ≤ 1} ≃ₜ ℝ × Icc (-1 : ℝ) 1 :=
    { toFun := fun z => ((z : ℂ).re, ⟨(z : ℂ).im, abs_le.1 z.2⟩)
      invFun := fun p => ⟨⟨p.1, p.2⟩, abs_le.2 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have : Continuous fun p : ℝ × Icc (-1 : ℝ) 1 =>
            ((p.1 : ℝ) : ℂ) + (((p.2 : ℝ)) : ℂ) * Complex.I := by fun_prop
        exact (this.congr fun q => (Complex.mk_eq_add_mul_I _ _).symm).subtype_mk _ }
  have hc : IsCoveringMap (Prod.map Circle.exp (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1)) :=
    Circle.isCoveringMap_exp.prodMap IsCoveringMap.id
  exact ⟨_, (hc.homeomorph_comp BoundaryArcs.diameterAnnulusHomeomorph.symm).comp_homeomorph e,
    (BoundaryArcs.diameterAnnulusHomeomorph.symm.surjective.comp
      (Circle.exp_surjective.prodMap Function.surjective_id)).comp e.surjective⟩

namespace TubularBoundary

/-- Every boundary of a tubular neighbourhood of the Möbius band of the open solid torus is
incompressible. -/
theorem isIncompressible_moebiusBand {D : Set (ℂ × Circle)}
    (hD : TopManifold.IsProperSubmanifold 3 2 D) (h : IsTubularBoundary moebiusBand D) :
    IsIncompressible D := by
  obtain ⟨q, hq, hqs⟩ := exists_covering_moebiusBand
  exact isIncompressible_of_covering TopManifold.isTopologicalManifold_complex_prod_circle hD h
    isPi1Injective_moebiusBand convex_univ (noncompact_univ ℂ) hq hqs

/-- Every boundary of a tubular neighbourhood of the annulus `{re z = 0}` of the solid torus is
incompressible. -/
theorem isIncompressible_diameterAnnulus {D : Set (closedBall (0 : ℂ) 1 × Circle)}
    (hD : TopManifold.IsProperSubmanifold 3 2 D)
    (h : IsTubularBoundary BoundaryArcs.diameterAnnulus D) : IsIncompressible D := by
  obtain ⟨q, hq, hqs⟩ := exists_covering_diameterAnnulus
  refine isIncompressible_of_covering TopManifold.isTopologicalManifold_solidTorus hD h
    (isPi1Injective_of_retraction BoundaryArcs.diameterRetract
      BoundaryArcs.continuous_diameterRetract BoundaryArcs.diameterRetract_mem
      fun p hp => BoundaryArcs.diameterRetract_of_mem hp) ?_ (fun hK => ?_) hq hqs
  · rw [show {z : ℂ | |z.im| ≤ 1} = Complex.imLm ⁻¹' Icc (-1) 1 from
    ext fun z => (abs_le : |z.im| ≤ 1 ↔ _)]
    exact (convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm
  · obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    have := hC ((C + 1 : ℝ) : ℂ) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self (C + 1)]

end TubularBoundary

end Manifold3
