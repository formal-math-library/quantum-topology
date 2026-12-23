/-
A positive square in a page runs with the binding at one end and against it at the other.
-/
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.FloerApplications.Contact.StripSign
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.Orientation.IntervalBasis
import Canon.Lemmas.Manifold.Orientation.PositiveFrame
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.StatementNotions.ContactElement.AbstractBook

/-!
# Squares at the boundary of a page

The binding of a supporting open book has the orientation of the boundary of the pages.  So a
positive square in the page with two opposite sides in the boundary runs with the binding along one
of them and against it along the other.  The comparison takes place in a tube about the binding,
where the page is a half plane.

## Main definitions

* `StatementNotions.AbstractOpenBook.squareOrientation`,
  `StatementNotions.AbstractOpenBook.planeOrientation`: the standard orientations.

## Main results

* `StatementNotions.AbstractOpenBook.exists_deriv_lift_pos`: the speed along the binding at one side.
* `StatementNotions.AbstractOpenBook.exists_strictMonoOn_and_strictAntiOn`: the directions at both
  sides.
-/

open Set Function Topology Module
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace StatementNotions.AbstractOpenBook

/-- The directions of the two coordinates are a positive basis at every point of the square. -/
theorem exists_basis_square (p : I × I) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      (b.reindex (finCongr (by simp))).orientation =
        ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).toFun p ∧
      b 0 = ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) ∧
      b 1 = ((0 : TangentSpace (𝓡∂ 1) p.1), (1 : TangentSpace (𝓡∂ 1) p.2)) := by
  obtain ⟨c, hc, hc1⟩ := Manifold.Orientation.exists_basis_one p.1
  obtain ⟨d, hd, hd1⟩ := Manifold.Orientation.exists_basis_one p.2
  obtain ⟨B, hB, hl, hr⟩ := Manifold.Orientation.exists_basis_prod (Manifold.Orientation.icc 0 1)
    (Manifold.Orientation.icc 0 1) p.1 p.2 c hc d hd
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp
  let B' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := B
  refine ⟨B'.reindex (finCongr h2), ?_, ?_, ?_⟩
  · exact (congrArg _ (Basis.eq_of_apply_eq fun i => by simp; rfl)).trans hB
  · rw [Basis.reindex_apply]
    exact (hl (Fin.cast finrank_euclideanSpace_fin.symm 0) _ rfl).trans (congrArg (·, 0) (hc1 _))
  · rw [Basis.reindex_apply]
    exact (hr (Fin.cast finrank_euclideanSpace_fin.symm 0) _ (by simp)).trans
      (congrArg ((0 : TangentSpace (𝓡∂ 1) p.1), ·) (hd1 _))

/-- The directions of the three coordinates are a positive basis at every point of the cube. -/
theorem exists_basis_cube (p : (I × I) × I) :
    ∃ b : Basis (Fin 3) ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1)),
      (b.reindex (finCongr (by simp))).orientation =
        (((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).prod
          (Manifold.Orientation.icc 0 1)).toFun p ∧
      b 0 = (((1 : TangentSpace (𝓡∂ 1) p.1.1), (0 : TangentSpace (𝓡∂ 1) p.1.2)),
        (0 : TangentSpace (𝓡∂ 1) p.2)) ∧
      b 1 = (((0 : TangentSpace (𝓡∂ 1) p.1.1), (1 : TangentSpace (𝓡∂ 1) p.1.2)),
        (0 : TangentSpace (𝓡∂ 1) p.2)) ∧
      b 2 = (((0 : TangentSpace (𝓡∂ 1) p.1.1), (0 : TangentSpace (𝓡∂ 1) p.1.2)),
        (1 : TangentSpace (𝓡∂ 1) p.2)) := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp
  obtain ⟨c, hc, hc0, hc1⟩ := exists_basis_square p.1
  have hcr : ∀ i, c.reindex (finCongr h2.symm) i = c (Fin.cast h2 i) := fun i => by simp
  obtain ⟨d, hd, hd1⟩ := Manifold.Orientation.exists_basis_one p.2
  obtain ⟨B, hB, hl, hr⟩ := Manifold.Orientation.exists_basis_prod
    ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1))
    (Manifold.Orientation.icc 0 1) p.1 p.2 (c.reindex (finCongr h2.symm)) hc d hd
  have h3 : finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  let B' : Basis (Fin (finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1)))) ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1)) := B
  refine ⟨B'.reindex (finCongr h3), ?_, ?_, ?_, ?_⟩
  · exact (congrArg _ (Basis.eq_of_apply_eq fun i => by simp; rfl)).trans hB
  · rw [Basis.reindex_apply]
    exact (hl (Fin.cast h2.symm 0) _ rfl).trans (congrArg (·, 0) ((hcr _).trans hc0))
  · rw [Basis.reindex_apply]
    exact (hl (Fin.cast h2.symm 1) _ rfl).trans (congrArg (·, 0) ((hcr _).trans hc1))
  · rw [Basis.reindex_apply]
    exact (hr (Fin.cast finrank_euclideanSpace_fin.symm 0) _ (by simp)).trans
      (congrArg ((0 : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p.1), ·) (hd1 _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The derivative of a map along a curve over the segment. -/
theorem hasDerivWithinAt_comp_projIcc {G : X → V} {c : I → X} {z : I}
    (hG : MDifferentiableAt J 𝓘(ℝ, V) G (c z)) (hc : MDifferentiableAt (𝓡∂ 1) J c z) {v : E}
    (hv : mfderiv (𝓡∂ 1) J c z 1 = v) :
    HasDerivWithinAt (fun t => G (c (projIcc (0 : ℝ) 1 zero_le_one t)))
      (mfderiv J 𝓘(ℝ, V) G (c z) v) (Icc 0 1) z := by
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, V) (G ∘ c) z := hG.comp z hc
  have h2 := mdifferentiableWithinAt_comp_projIcc_iff.2 h1
  have h3 := mdifferentiableWithinAt_iff_differentiableWithinAt.1 h2
  refine h3.hasDerivWithinAt.congr_deriv ?_
  have h4 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((G ∘ c) ∘ projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) z 1 =
    mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (G ∘ c) z 1 := mfderivWithin_comp_projIcc_one
  rw [mfderivWithin_eq_fderivWithin, mfderiv_comp z hG hc] at h4
  exact h4.trans (congrArg (mfderiv J 𝓘(ℝ, V) G (c z)) hv)

/-- At a point where it is least near by, a function on the segment does not decrease in the
directions into the segment. -/
theorem mul_deriv_nonneg {f : I → ℝ} {z : I} {D : ℝ}
    (hf : HasDerivWithinAt (fun t => f (projIcc (0 : ℝ) 1 zero_le_one t)) D (Icc 0 1) z)
    (h : ∀ᶠ t in 𝓝 z, f z ≤ f t) (w : I) : 0 ≤ ((w : ℝ) - z) * D := by
  have h1 : IsLocalMinOn (fun t => f (projIcc (0 : ℝ) 1 zero_le_one t)) (Icc 0 1) z := by
    have h2 : Filter.Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝 z) (𝓝 z) := by
      simpa using (continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto (z : ℝ)
    refine (h2.eventually h).filter_mono nhdsWithin_le_nhds |>.mono fun t ht => ?_
    simpa using ht
  simpa using h1.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 1).segment_subset z.2 w.2))

/-- The orientation of the square. -/
abbrev squareOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 1)) (I × I) :=
  (Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)

/-- The orientation of the plane. -/
abbrev planeOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
    ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- A positive map of the cube that turns in the positive direction off the plane is positive on the
square. -/
theorem preservesAt_plane {Q : (I × I) × I → ℝ × ℂ} {g : I × I → ℝ × ℝ} {p : I × I}
    (hQ : (squareOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) Q (p, 0))
    (hQd : MDifferentiableAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) Q (p, 0))
    (hg : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g p)
    (hgQ : ∀ᶠ y in 𝓝 p, Q (y, 0) = ((g y).1, ((g y).2 : ℂ)))
    (him : ∀ᶠ t in 𝓝 (0 : I), 0 ≤ (Q (p, t)).2.im) :
    squareOrientation.PreservesAt planeOrientation g p := by
  obtain ⟨b, hb, hb0, hb1, hb2⟩ := exists_basis_cube (p, 0)
  obtain ⟨c, hc, hc0, hc1⟩ := exists_basis_square p
  refine (Manifold.Orientation.preservesAt_ofModel_iff_det_pos (by simp) (by simp) c hc
    (Basis.finTwoProd ℝ)).2 ?_
  rw [Manifold3.stdOrientationRealComplex_eq] at hQ
  have h1 := (Manifold.Orientation.preservesAt_ofModel_iff_det_pos (by simp)
    Manifold3.finrank_real_prod_complex b hb Manifold3.realComplexBasis).1 hQ
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    ℝ × ℂ := mfderiv (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) Q (p, 0)
  let D' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g p
  have hD : ∀ v, D (v, 0) = ((D' v).1, ((D' v).2 : ℂ)) := fun v => by
    let ι : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have h2 : (Q ∘ fun y => (y, 0)) =ᶠ[𝓝 p] ι ∘ g := hgQ
    have h3 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) (Q ∘ fun y => (y, 0)) p
        (D.comp ((ContinuousLinearMap.id ℝ _).prod 0)) :=
      hQd.hasMFDerivAt.comp p ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const 0 p))
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3
      ((ι.hasFDerivAt.hasMFDerivAt.comp p hg.hasMFDerivAt).congr_of_eventuallyEq h2)) v
  have h2 : 0 ≤ (D (0, (1 : TangentSpace (𝓡∂ 1) (0 : I)))).2.im := by
    have h3 := hasDerivWithinAt_comp_projIcc (c := fun t : I => (p, t)) (z := 0) hQd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      (DFunLike.congr_fun (mfderiv_prod_right (x₀ := p)) 1)
    let im := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have h4 := im.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h3
    have h5 : 0 ≤ ((1 : ℝ) - 0) * (D (0, (1 : TangentSpace (𝓡∂ 1) (0 : I)))).2.im :=
      mul_deriv_nonneg (f := fun t => (Q (p, t)).2.im) (z := 0) h4
        (him.mono fun t ht => by rwa [hgQ.self_of_nhds, Complex.ofReal_im]) 1
    rwa [sub_zero, one_mul] at h5
  have e0 : D (b 0) = ((D' (c 0)).1, ((D' (c 0)).2 : ℂ)) := by
    rw [hb0, hc0]
    exact hD _
  have e1 : D (b 1) = ((D' (c 1)).1, ((D' (c 1)).2 : ℂ)) := by
    rw [hb1, hc1]
    exact hD _
  have h3 : 0 < Manifold3.realComplexBasis.det fun i => D (b i) := h1
  show 0 < (Basis.finTwoProd ℝ).det fun i => D' (c i)
  rw [Basis.det_apply, Matrix.det_fin_three] at h3
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, e0, e1,
    Complex.ofReal_re, Complex.ofReal_im, Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h3 ⊢
  have h4 : 0 ≤ (D (b 2)).2.im := by rwa [hb2]
  by_contra! h5
  have := mul_nonpos_of_nonpos_of_nonneg h5 h4
  linarith

/-- A positive map of the square to the half plane that takes the side `1` to the boundary runs
along the boundary in the positive direction. -/
theorem exists_deriv_pos {g : I × I → ℝ × ℝ} {u₀ : I}
    (hg : squareOrientation.PreservesAt planeOrientation g (1, u₀))
    (hgd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g (1, u₀))
    (h0 : ∀ᶠ y in 𝓝 ((1, u₀) : I × I), 0 ≤ (g y).2) (h1 : ∀ᶠ u in 𝓝 u₀, (g (1, u)).2 = 0) :
    ∃ D > 0, HasDerivWithinAt (fun u => (g (1, projIcc (0 : ℝ) 1 zero_le_one u)).1) D (Icc 0 1)
      u₀ := by
  obtain ⟨c, hc, hc0, hc1⟩ := exists_basis_square (1, u₀)
  have hdet := (Manifold.Orientation.preservesAt_ofModel_iff_det_pos (by simp) (by simp) c hc
    (Basis.finTwoProd ℝ)).1 hg
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g (1, u₀)
  have h2 : HasDerivWithinAt (fun s => g (projIcc (0 : ℝ) 1 zero_le_one s, u₀)) (D (c 0)) (Icc 0 1)
      ((1 : I) : ℝ) := by
    rw [hc0]
    exact hasDerivWithinAt_comp_projIcc (c := fun s : I => (s, u₀)) (z := 1) hgd
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      (DFunLike.congr_fun (mfderiv_prod_left (y₀ := u₀)) 1)
  have h3 : HasDerivWithinAt (fun u => g (1, projIcc (0 : ℝ) 1 zero_le_one u)) (D (c 1)) (Icc 0 1)
      u₀ := by
    rw [hc1]
    exact hasDerivWithinAt_comp_projIcc (c := fun u : I => (1, u)) (z := u₀) hgd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      (DFunLike.congr_fun (mfderiv_prod_right (x₀ := (1 : I))) 1)
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h4 : (D (c 1)).2 = 0 := by
    refine (uniqueDiffOn_Icc zero_lt_one _ u₀.2).eq_deriv _
      (snd.hasFDerivAt.comp_hasDerivWithinAt (u₀ : ℝ) h3)
      ((hasDerivWithinAt_const (u₀ : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq ?_ ?_)
    · have h5 : Filter.Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝 u₀) (𝓝 u₀) := by
        simpa using (continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto (u₀ : ℝ)
      exact (h5.eventually h1).filter_mono nhdsWithin_le_nhds
    · exact (congrArg (fun u => (g (1, u)).2) (projIcc_val zero_le_one u₀)).trans h1.self_of_nhds
  have h5 : 0 ≤ ((0 : ℝ) - 1) * (D (c 0)).2 :=
    mul_deriv_nonneg (f := fun s => (g (s, u₀)).2) (z := 1)
      (snd.hasFDerivAt.comp_hasDerivWithinAt (1 : ℝ) h2) (by
        rw [h1.self_of_nhds]
        exact ((Continuous.prodMk_left u₀).tendsto (1 : I)).eventually h0) 0
  refine ⟨(D (c 1)).1, ?_, fst.hasFDerivAt.comp_hasDerivWithinAt (u₀ : ℝ) h3⟩
  have h6 : 0 < (Basis.finTwoProd ℝ).det fun i => D (c i) := hdet
  rw [Basis.det_apply, Matrix.det_fin_two] at h6
  simp only [Basis.toMatrix_apply, Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, h4, mul_zero, zero_sub] at h6
  by_contra! h7
  have := mul_nonneg_of_nonpos_of_nonpos h7 (show (D (c 0)).2 ≤ 0 by linarith)
  linarith

variable {B : AbstractOpenBook} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A positive square in the page runs with the binding at its side `1`. -/
theorem exists_deriv_lift_pos {o : Manifold.Orientation (𝓡 3) M} {q : B.Page × I → M}
    (hqs : ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ q)
    (hqi : ∀ x t, Injective (mfderiv (𝓡∂ 2) (𝓡 3) (fun x => q (x, t)) x))
    (hqo : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t,
      (B.orientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o q (x, t))
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} (hT : T.PreservesOrientation o)
    (hρT : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hL : ∀ x t, q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t))
    {N : I × I → B.Page} (hN : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ N)
    (hNo : squareOrientation.Preserves B.orientation N)
    (hNb : ∀ p, N p ∈ (𝓡∂ 2).boundary B.Page ↔ p.1 = 0 ∨ p.1 = 1) {j : Fin n} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hφL : ∀ u : I, q (N (1, u), 0) = L j (φ u)) (u₀ : I) :
    ∃ D > 0, HasDerivWithinAt φ D (Icc 0 1) u₀ := by
  have hloc := T.isLocalDiffeomorphAt_self j (φ u₀, 0)
  let Ψ := hloc.localInverse
  let Q : (I × I) × I → ℝ × ℂ := fun y => Ψ (q (N y.1, y.2))
  let g : I × I → ℝ × ℝ := fun y => ((Q (y, 0)).1, (Q (y, 0)).2.re)
  have hq0 : q (N (1, u₀), 0) = T j (φ u₀, 0) := (hφL u₀).trans (T.core j _).symm
  have hNq : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (𝓡 3) ∞
      fun y : (I × I) × I => q (N y.1, y.2) :=
    hqs.comp ((hN.comp contMDiff_fst).prodMk contMDiff_snd)
  have hTQ : ∀ y : (I × I) × I, q (N y.1, y.2) ∈ Ψ.source → T j (Q y) = q (N y.1, y.2) :=
    fun y hy => hloc.localInverse_right_inv hy
  have hQs : ∀ y : (I × I) × I, q (N y.1, y.2) ∈ Ψ.source →
      ContMDiffAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) ∞ Q y := fun y hy =>
    (hloc.localInverse_contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hy)).comp y hNq.contMDiffAt
  -- the disc coordinate at the binding and off it
  have hend : ∀ (u t : I), q (N (1, u), t) ∈ Ψ.source → (Q ((1, u), t)).2 = 0 := fun u t hy => by
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 ((hL _ t).2 ((hNb (1, u)).2 (Or.inr rfl)))
    exact (T.injective ((hTQ ((1, u), t) hy).trans (hs.symm.trans (T.core k s).symm))).2.1
  have hint : ∀ (y : I × I) (t : I), y.1 ≠ 0 → y.1 ≠ 1 → q (N y, t) ∈ Ψ.source →
      (Q (y, t)).2 ≠ 0 ∧ (Q (y, t)).2 = ‖(Q (y, t)).2‖ * Circle.exp (2 * Real.pi * t) := by
    intro y t h0 h1 hy
    have h2 : N y ∉ (𝓡∂ 2).boundary B.Page := fun h => ((hNb y).1 h).elim h0 h1
    have h3 : (Q (y, t)).2 ≠ 0 := fun h => h2 ((hL _ t).1 (mem_iUnion.2 ⟨j, (Q (y, t)).1, by
      rw [← T.core, ← h]
      exact hTQ (y, t) hy⟩))
    refine ⟨h3, ?_⟩
    rw [← hρ _ (by rwa [← mem_compl_iff, ModelWithCorners.compl_boundary] at h2), ← hTQ (y, t) hy,
      hρT j _ _ h3, mul_div_cancel₀]
    simpa using h3
  -- the page near the point
  let U : Set (I × I) := {y | q (N y, 0) ∈ Ψ.source ∧ y.1 ≠ 0}
  have hU : IsOpen U := (Ψ.open_source.preimage (f := fun y => q (N y, 0))
    (hNq.continuous.comp (Continuous.prodMk_left 0))).inter (isOpen_ne.preimage continuous_fst)
  have hU1 : (1, u₀) ∈ U := by
    refine ⟨?_, one_ne_zero⟩
    rw [hq0]
    exact hloc.localInverse_mem_source
  have hgQ : ∀ y ∈ U, Q (y, 0) = ((g y).1, ((g y).2 : ℂ)) ∧ 0 ≤ (g y).2 := fun y hy => by
    obtain ⟨r, hr, hQr⟩ : ∃ r : ℝ, 0 ≤ r ∧ (Q (y, 0)).2 = r := by
      by_cases h1 : y.1 = 1
      · refine ⟨0, le_rfl, ?_⟩
        obtain ⟨s, u⟩ := y
        obtain rfl : s = 1 := h1
        exact (hend u 0 hy.1).trans Complex.ofReal_zero.symm
      · exact ⟨‖(Q (y, 0)).2‖, norm_nonneg _, (hint y 0 hy.2 h1 hy.1).2.trans (by simp)⟩
    have h2 : (g y).2 = r := (congrArg Complex.re hQr).trans (Complex.ofReal_re r)
    exact ⟨Prod.ext rfl (by rw [hQr, h2]), h2 ▸ hr⟩
  have hgs : ∀ y ∈ U, ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ g y := fun y hy => by
    let π : ℝ × ℂ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    exact π.contMDiff.contMDiffAt.comp y (ContMDiffAt.comp (f := fun y => (y, (0 : I))) y
      (hQs (y, 0) hy.1) (contMDiff_id.prodMk contMDiff_const).contMDiffAt)
  have hpos : ∀ y ∈ U, y.1 ≠ 1 → squareOrientation.PreservesAt planeOrientation g y := by
    intro y hy h1
    refine preservesAt_plane (Q := Q) ?_ ((hQs (y, 0) hy.1).mdifferentiableAt (by simp))
      ((hgs y hy).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (hgQ z hz).1) ?_
    · have h2 : N y ∈ (𝓡∂ 2).interior B.Page := by
        rw [← ModelWithCorners.compl_boundary]
        exact fun h => ((hNb y).1 h).elim hy.2 h1
      have h3 : (squareOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o
          (q ∘ Prod.map N id) (y, 0) :=
        Manifold.Orientation.PreservesAt.comp (hqo _ h2 0)
          ((hNo y).prodMap (Manifold.Orientation.preservesAt_id _ 0)
            (hN.mdifferentiable (by simp) y) mdifferentiableAt_id)
          (hqs.mdifferentiable (by simp) _)
          ((hN.mdifferentiable (by simp) y).prodMap mdifferentiableAt_id)
      refine Manifold.Orientation.PreservesAt.of_comp_left (hT j (Q (y, 0)))
        (h3.congr_of_eventuallyEq ?_)
        ((T.contMDiff_self j).mdifferentiable (by simp) _)
        ((hQs (y, 0) hy.1).mdifferentiableAt (by simp))
      filter_upwards [hNq.continuous.continuousAt.eventually (Ψ.open_source.mem_nhds hy.1)]
        with z hz using (hTQ z hz).symm
    · have h2 : ∀ᶠ t in 𝓝 (0 : I), q (N y, t) ∈ Ψ.source :=
        (hNq.continuous.comp (Continuous.prodMk_right y)).continuousAt.eventually
          (Ψ.open_source.mem_nhds hy.1)
      have h3 : ∀ᶠ t : I in 𝓝 0, (t : ℝ) < 1 / 2 :=
        (continuous_subtype_val.tendsto (0 : I)).eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [h2, h3] with t ht ht'
      rw [(hint y t hy.2 h1 ht).2, Complex.im_ofReal_mul, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
      have h4 := Real.pi_pos
      have h5 := t.2.1
      exact mul_nonneg (norm_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  have hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g (1, u₀)) := by
    let ι : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
      mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) g (1, u₀)
    have h1 : (T j ∘ ι ∘ g) =ᶠ[𝓝 (1, u₀)] (fun x => q (x, 0)) ∘ N := by
      filter_upwards [hU.mem_nhds hU1] with y hy
      exact (congrArg (T j) (hgQ y hy).1.symm).trans (hTQ (y, 0) hy.1)
    have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 3) (T j ∘ ι ∘ g) (1, u₀) _ :=
      ((T.contMDiff_self j).mdifferentiable (by simp) _).hasMFDerivAt.comp (1, u₀)
        (ι.hasFDerivAt.hasMFDerivAt.comp (1, u₀)
          ((hgs _ hU1).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h3 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 3) ((fun x => q (x, 0)) ∘ N) (1, u₀) _ :=
      (((hqs.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
        (N (1, u₀))).hasMFDerivAt).comp (1, u₀) (hN.mdifferentiable (by simp) _).hasMFDerivAt
    have h4 := hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq h1)
    obtain ⟨A, hA, -⟩ := hNo (1, u₀)
    have h5 : Injective D := fun v w e => by
      have h6 : ∀ z, mfderiv (𝓡∂ 2) (𝓡 3) (fun x => q (x, 0)) (N (1, u₀)) (A z) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (ι (g (1, u₀))) (ι (D z)) := fun z => by
        rw [hA]
        exact (DFunLike.congr_fun h4 z).symm
      exact A.injective (hqi _ 0 ((h6 v).trans ((congrArg (fun z =>
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (ι (g (1, u₀))) (ι z)) e).trans (h6 w).symm)))
    exact ⟨h5, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by
      simp)).1 h5⟩
  have hpos1 : squareOrientation.PreservesAt planeOrientation g (1, u₀) := by
    refine Manifold.Orientation.preservesAt_of_mem_closure ((hgs _ hU1).of_le (by simp)) hbij ?_
    have h1 : (1, u₀) ∈ closure (Prod.fst ⁻¹' {(1 : I)}ᶜ : Set (I × I)) :=
      (dense_compl_singleton (1 : I)).preimage isOpenMap_fst _
    exact closure_mono (fun y hy => hpos y hy.1 hy.2) (hU.inter_closure ⟨hU1, h1⟩)
  obtain ⟨D, hD, hgD⟩ := exists_deriv_pos hpos1 ((hgs _ hU1).mdifferentiableAt (by simp))
    (Filter.eventually_of_mem (hU.mem_nhds hU1) fun y hy => (hgQ y hy).2) <|
      (((Continuous.prodMk_right (1 : I)).tendsto u₀).eventually (hU.mem_nhds hU1)).mono fun u hu =>
        (congrArg Complex.re (hend u 0 hu.1)).trans Complex.zero_re
  have hval : ∀ u : I, (φ u, (0 : ℂ)) ∈ Ψ.target → φ u = (g (1, u)).1 := fun u hu => by
    have h1 : Q ((1, u), 0) = (φ u, 0) :=
      (congrArg Ψ ((hφL u).trans (T.core j _).symm)).trans (hloc.localInverse_left_inv hu)
    exact (congrArg Prod.fst h1).symm
  refine ⟨D, hD, hgD.congr_of_eventuallyEq ?_ ?_⟩
  · have h1 : ∀ᶠ u in 𝓝[Icc 0 1] (u₀ : ℝ), (φ u, (0 : ℂ)) ∈ Ψ.target :=
      ((hφ u₀ u₀.2).prodMk continuousWithinAt_const).eventually
        (Ψ.open_target.mem_nhds hloc.localInverse_mem_target)
    filter_upwards [h1, self_mem_nhdsWithin] with u hu huI
    rw [projIcc_of_mem zero_le_one huI]
    exact hval ⟨u, huI⟩ hu
  · rw [projIcc_val]
    exact hval u₀ hloc.localInverse_mem_target

variable [T2Space M]

/-- A curve in a link over the segment has a parameter along one component. -/
theorem exists_link_lift {n : ℕ} (L : Knot.Link (𝓡 3) M n) {e : I → M} (he : Continuous e)
    (h : ∀ u, e u ∈ ⋃ i, range (L i)) :
    ∃ (j : Fin n) (φ : ℝ → ℝ), Continuous φ ∧ ∀ u : I, e u = L j (φ u) := by
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier (isPreconnected_range he)
    (range_nonempty e) (range_subset_iff.2 h)
  have hemb := (L.isSmoothEmbedding_toCircle j).isEmbedding
  have h1 : ∀ u, ∃ z, L.toCircle j z = e u := fun u => by
    rw [← mem_range, L.range_toCircle]
    exact hj (mem_range_self u)
  choose τ hτ using h1
  have hτc : Continuous τ := hemb.continuous_iff.2 (he.congr fun u => (hτ u).symm)
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨τ, hτc⟩ (Complex.arg (τ 0))
    (Circle.exp_arg _).symm
  refine ⟨j, fun t => Γ (projIcc 0 1 zero_le_one t), Γ.continuous.comp continuous_projIcc,
    fun u => ?_⟩
  show e u = L j (Γ (projIcc 0 1 zero_le_one u))
  rw [projIcc_val, ← L.toCircle_exp, ← hτ u]
  exact congrArg _ (congrFun hΓ u).symm

/-- **A positive square in a page runs with the binding** at its side `1` and against it at its side
`0`. -/
theorem exists_strictMonoOn_and_strictAntiOn {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {q : B.Page × I → M}
    (hqs : ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ q)
    (hqi : ∀ x t, Injective (mfderiv (𝓡∂ 2) (𝓡 3) (fun x => q (x, t)) x))
    (hqo : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t,
      (B.orientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o q (x, t))
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} (hLρ : Manifold3.IsSupportingOpenBook o α L ρ)
    (hL : ∀ x t, q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t))
    {N : I × I → B.Page} (hN : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ N)
    (hNo : squareOrientation.Preserves B.orientation N)
    (hNb : ∀ p, N p ∈ (𝓡∂ 2).boundary B.Page ↔ p.1 = 0 ∨ p.1 = 1) :
    (∃ (j : Fin n) (φ : ℝ → ℝ), StrictMonoOn φ (Icc 0 1) ∧
      ∀ u : I, q (N (1, u), 0) = L j (φ u)) ∧
    ∃ (j : Fin n) (φ : ℝ → ℝ), StrictAntiOn φ (Icc 0 1) ∧ ∀ u : I, q (N (0, u), 0) = L j (φ u) := by
  obtain ⟨-, ⟨-, -, T, hT, hρT⟩, -⟩ := id hLρ
  have key : ∀ {N : I × I → B.Page}, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ N →
      squareOrientation.Preserves B.orientation N →
      (∀ p, N p ∈ (𝓡∂ 2).boundary B.Page ↔ p.1 = 0 ∨ p.1 = 1) →
      ∃ (j : Fin n) (φ : ℝ → ℝ), StrictMonoOn φ (Icc 0 1) ∧
        ∀ u : I, q (N (1, u), 0) = L j (φ u) := by
    intro N hN hNo hNb
    obtain ⟨j, φ, hφ, hφL⟩ := exists_link_lift L (e := fun u => q (N (1, u), 0))
      (hqs.continuous.comp ((hN.continuous.comp (by fun_prop)).prodMk continuous_const))
      fun u => (hL _ _).2 ((hNb _).2 (Or.inr rfl))
    refine ⟨j, φ, strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ.continuousOn fun u hu => ?_, hφL⟩
    rw [interior_Icc] at hu
    obtain ⟨D, hD, hφD⟩ := exists_deriv_lift_pos hqs hqi hqo hT hρT hL hρ hN hNo hNb
      hφ.continuousOn hφL ⟨u, Ioo_subset_Icc_self hu⟩
    rwa [(hφD.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
  refine ⟨key hN hNo hNb, ?_⟩
  let f : I × I → I × I := Prod.map BordismB.intervalFlip BordismB.intervalFlip
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ f :=
    BordismB.intervalFlip.contMDiff.prodMap BordismB.intervalFlip.contMDiff
  have hfo : squareOrientation.Preserves squareOrientation f := fun p => by
    have h1 := Manifold.Orientation.PreservesAt.prodMap (BordismB.reverses_intervalFlip p.1)
      (BordismB.reverses_intervalFlip p.2) (BordismB.intervalFlip.mdifferentiable (by simp) _)
      (BordismB.intervalFlip.mdifferentiable (by simp) _)
    rwa [Manifold.Orientation.neg_prod_neg] at h1
  obtain ⟨j, φ, hφ, hφL⟩ := key (N := N ∘ f) (hN.comp hf)
    (fun p => Manifold.Orientation.PreservesAt.comp (hNo _) (hfo p) (hN.mdifferentiable (by simp) _)
      (hf.mdifferentiable (by simp) _)) fun p => (hNb (f p)).trans
        ((or_congr unitInterval.symm_eq_zero unitInterval.symm_eq_one).trans or_comm)
  refine ⟨j, fun u => φ (1 - u), fun u hu v hv huv => hφ ⟨sub_nonneg.2 hv.2, by linarith [hv.1]⟩
    ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩ (sub_lt_sub_left huv 1), fun u => ?_⟩
  have h1 : f (1, unitInterval.symm u) = (0, u) :=
    Prod.ext unitInterval.symm_one (unitInterval.symm_symm u)
  rw [← h1]
  exact hφL (unitInterval.symm u)

end StatementNotions.AbstractOpenBook
