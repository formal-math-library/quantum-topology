/-
Smooth arcs of the closed annulus: radial arcs and arcs of a boundary circle.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.AnnulusTopCharts

/-!
# Smooth arcs of the closed annulus

The closed annulus `Surface.CutExamples.Annulus`, the product of the circle and the interval
`[0, 1]` charted over the closed half-plane, is a compact surface whose boundary has two
components, the circles `circle × {0}` and `circle × {1}`. This file provides smooth arcs in it,
as maps of the interval `[0, 1]`, for tests about arcs in compact surfaces with boundary.

## Main definitions

* `Surface.CutExamples.annulusRadialArc u`: the radial arc `t ↦ (exp (i u), t)` from the point at
  the angle `u` of the circle `circle × {0}` to the point at the angle `u` of the circle
  `circle × {1}`.
* `Surface.CutExamples.annulusCircleArc c`: the arc `t ↦ (exp (i c t), 0)` of the circle
  `circle × {0}`, from the angle `0` to the angle `c`.

## Main statements

* `Surface.CutExamples.contMDiff_annulusRadialArc`, `injective_mfderiv_annulusRadialArc`,
  `injective_annulusRadialArc`, `annulusRadialArc_notMem_boundary`: a radial arc is a smooth
  injective immersion whose points other than the two ends are interior points.
* `Surface.CutExamples.contMDiff_annulusCircleArc`, `injective_mfderiv_annulusCircleArc`: an arc
  of the boundary circle is smooth, and an immersion for `c ≠ 0`;
  `Surface.CutExamples.injective_annulusCircleArc`: it is injective for `0 < c ≤ 6`;
  `Surface.CutExamples.annulusCircleArc_two_pi_eq_iff`: once around the circle, it is injective
  except that its two ends coincide.
* `Surface.CutExamples.exists_mem_connectedComponentIn_boundary_annulus`: a set with a point on
  each of the two boundary circles meets every component of the boundary.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Surface.CutExamples

/-! ### The identity of the product onto the annulus -/

/-- A smooth map into the product `circle × [0, 1]` is a smooth map into the annulus. -/
theorem contMDiff_annulus_mk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {g : M → Circle × Icc (0 : ℝ) 1}
    (hg : ContMDiff J ((𝓡 1).prod (𝓡∂ 1)) ∞ g) :
    ContMDiff J (𝓡∂ 2) ∞ fun p =>
      (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (g p) : Annulus) :=
  (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1) ∞).contMDiff.comp hg

/-- A map into the product `circle × [0, 1]` with injective differential at a point has, as a
map into the annulus, injective differential at this point. -/
theorem injective_mfderiv_annulus_mk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {g : M → Circle × Icc (0 : ℝ) 1} {p : M}
    (hg : MDifferentiableAt J ((𝓡 1).prod (𝓡∂ 1)) g p)
    (hp : Function.Injective (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) g p)) :
    Function.Injective (mfderiv J (𝓡∂ 2) (fun q =>
      (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (g q) : Annulus)) p) := by
  let F := Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1) ∞
  have h1 : mfderiv J (𝓡∂ 2) (F ∘ g) p =
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) F (g p)).comp (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) g p) :=
    mfderiv_comp p (F.mdifferentiable (by simp) (g p)) hg
  have h2 : (mfderiv J (𝓡∂ 2) (F ∘ g) p : TangentSpace J p → TangentSpace (𝓡∂ 2) (F (g p))) =
      (F.mfderivToContinuousLinearEquiv (by simp) (g p)) ∘
        (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) g p) := by
    rw [h1]
    rfl
  change Function.Injective (mfderiv J (𝓡∂ 2) (F ∘ g) p)
  rw [h2]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (g p)).injective.comp hp

/-! ### Radial arcs -/

/-- The radial arc of the annulus at the angle `u`: the map `t ↦ (exp (i u), t)` of the interval
`[0, 1]`, from the circle `circle × {0}` to the circle `circle × {1}`. -/
def annulusRadialArc (u : ℝ) (t : Icc (0 : ℝ) 1) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (Circle.exp u, t)

/-- The radial arc at the angle `u` starts at the point at the angle `u` of `circle × {0}`. -/
theorem annulusRadialArc_bot (u : ℝ) : annulusRadialArc u ⊥ = annulusPt u :=
  rfl

/-- The radial arc at the angle `u` ends at the point at the angle `u` of `circle × {1}`. -/
theorem annulusRadialArc_top (u : ℝ) : annulusRadialArc u ⊤ = annulusTopPt u :=
  rfl

/-- The height of the point at the parameter `t` of a radial arc is `t`. -/
theorem annulusHeight_annulusRadialArc (u : ℝ) (t : Icc (0 : ℝ) 1) :
    annulusHeight (annulusRadialArc u t) = t :=
  annulusHeight_equiv _

/-- A radial arc is a smooth map of the interval into the annulus. -/
theorem contMDiff_annulusRadialArc (u : ℝ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (annulusRadialArc u) :=
  contMDiff_annulus_mk (contMDiff_const.prodMk contMDiff_id)

/-- The differential of a radial arc is injective at every point, end points included. -/
theorem injective_mfderiv_annulusRadialArc (u : ℝ) (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (annulusRadialArc u) t) := by
  have hc : MDifferentiableAt (𝓡∂ 1) (𝓡 1) (fun _ : Icc (0 : ℝ) 1 => Circle.exp u) t :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc (0 : ℝ) 1 => s) t :=
    mdifferentiableAt_id
  refine injective_mfderiv_annulus_mk (hc.prodMk hi) ?_
  rw [mfderiv_prodMk hc hi]
  intro v w h
  have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc (0 : ℝ) 1 => s) t v =
      mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc (0 : ℝ) 1 => s) t w := congrArg Prod.snd h
  have h3 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc (0 : ℝ) 1 => s) t =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) t) := mfderiv_id
  rw [h3] at h2
  exact h2

/-- A radial arc is injective. -/
theorem injective_annulusRadialArc (u : ℝ) : Function.Injective (annulusRadialArc u) :=
  fun s t h => Subtype.ext (by
    rw [← annulusHeight_annulusRadialArc u s, ← annulusHeight_annulusRadialArc u t, h])

/-- The points of a radial arc other than its two ends are not boundary points of the annulus. -/
theorem annulusRadialArc_notMem_boundary (u : ℝ) (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t)
    (h1 : (t : ℝ) < 1) : annulusRadialArc u t ∉ (𝓡∂ 2).boundary Annulus := fun h => by
  rcases annulusHeight_eq_of_mem_boundary h with h2 | h2
  · rw [annulusHeight_annulusRadialArc] at h2
    exact h0.ne' h2
  · rw [annulusHeight_annulusRadialArc] at h2
    exact h1.ne h2

/-! ### Arcs of the boundary circle -/

/-- The arc of the boundary circle `circle × {0}` of the annulus from the angle `0` to the angle
`c`: the map `t ↦ (exp (i c t), 0)` of the interval `[0, 1]`. -/
def annulusCircleArc (c : ℝ) (t : Icc (0 : ℝ) 1) : Annulus :=
  annulusPt (c * t)

/-- The arc of the boundary circle to the angle `c` starts at the angle `0`. -/
theorem annulusCircleArc_bot (c : ℝ) : annulusCircleArc c ⊥ = annulusPt 0 := by
  change annulusPt (c * 0) = annulusPt 0
  rw [mul_zero]

/-- The arc of the boundary circle to the angle `c` ends at the angle `c`. -/
theorem annulusCircleArc_top (c : ℝ) : annulusCircleArc c ⊤ = annulusPt c := by
  change annulusPt (c * 1) = annulusPt c
  rw [mul_one]

/-- An arc of the boundary circle is a smooth map of the interval into the annulus. -/
theorem contMDiff_annulusCircleArc (c : ℝ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (annulusCircleArc c) :=
  contMDiff_annulus_mk ((contMDiff_circleExp.comp
    (Manifold.contMDiff_comp_subtypeVal_Icc (γ := fun s : ℝ => c * s)
      (contDiff_const.mul contDiff_id))).prodMk contMDiff_const)

/-- A nonzero continuous linear map from the line is injective. -/
theorem injective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {L : ℝ →L[ℝ] V} (hL : L ≠ 0) : Function.Injective L := by
  have h1 : L 1 ≠ 0 := fun h => hL (ContinuousLinearMap.ext_ring (by simpa using h))
  intro x y hxy
  have h2 : (x - y) • L 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hxy, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 h1

/-- For `c ≠ 0` the differential of the arc of the boundary circle to the angle `c` is injective
at every point, end points included. -/
theorem injective_mfderiv_annulusCircleArc {c : ℝ} (hc : c ≠ 0) (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (annulusCircleArc c) t) := by
  have hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) :=
    Manifold.contMDiff_comp_subtypeVal_Icc (γ := fun s : ℝ => c * s)
      (contDiff_const.mul contDiff_id)
  have hγd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) t :=
    (hγ t).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * (t : ℝ)) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have h1 : MDifferentiableAt (𝓡∂ 1) (𝓡 1)
      (fun s : Icc (0 : ℝ) 1 => Circle.exp (c * (s : ℝ))) t :=
    he.comp t hγd
  have h2 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (fun _ : Icc (0 : ℝ) 1 => (⊥ : Icc (0 : ℝ) 1)) t := mdifferentiableAt_const
  refine injective_mfderiv_annulus_mk (h1.prodMk h2) ?_
  rw [mfderiv_prodMk h1 h2]
  have h3 : Function.Injective (mfderiv (𝓡∂ 1) (𝓡 1)
      (fun s : Icc (0 : ℝ) 1 => Circle.exp (c * (s : ℝ))) t) := by
    have h4 : mfderiv (𝓡∂ 1) (𝓡 1) (Circle.exp ∘ fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) t =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * (t : ℝ))).comp
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) t) :=
      mfderiv_comp t he hγd
    change Function.Injective
      (mfderiv (𝓡∂ 1) (𝓡 1) (Circle.exp ∘ fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) t)
    rw [h4]
    have h5 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * (t : ℝ))) :=
      injective_of_ne_zero (Manifold.mfderiv_circleExp_ne_zero (c * (t : ℝ)))
    have h6 : Function.Injective
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => c * (s : ℝ)) t) :=
      Manifold.injective_mfderiv_comp_subtypeVal_Icc (γ := fun s : ℝ => c * s) t
        ((differentiableAt_const c).mul differentiableAt_id)
        (by rw [deriv_const_mul_field]; simpa using hc)
    exact h5.comp h6
  intro v w h
  exact h3 (congrArg Prod.fst h)

/-- Two parameters of the arc once around the boundary circle give the same point exactly when
they are equal or are the two ends of the interval. -/
theorem annulusCircleArc_two_pi_eq_iff (s t : Icc (0 : ℝ) 1) :
    annulusCircleArc (2 * π) s = annulusCircleArc (2 * π) t ↔
      s = t ∨ (s = ⊥ ∧ t = ⊤) ∨ (s = ⊤ ∧ t = ⊥) := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h1 : Circle.exp (2 * π * (s : ℝ)) = Circle.exp (2 * π * (t : ℝ)) :=
      congrArg Prod.fst
        ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h2 : (s : ℝ) - t = m := by
      have h3 : 2 * π * ((s : ℝ) - t) = 2 * π * m := by linarith
      exact mul_left_cancel₀ (by positivity) h3
    have h4 : (m : ℝ) ≤ 1 := by rw [← h2]; linarith [s.2.2, t.2.1]
    have h5 : (-1 : ℝ) ≤ m := by rw [← h2]; linarith [s.2.1, t.2.2]
    have h6 : m ≤ 1 := by exact_mod_cast h4
    have h7 : -1 ≤ m := by exact_mod_cast h5
    have h8 : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases h8 with rfl | rfl | rfl
    · refine Or.inr (Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
      · change (s : ℝ) = 0
        push_cast at h2
        linarith [s.2.1, t.2.2]
      · change (t : ℝ) = 1
        push_cast at h2
        linarith [s.2.1, t.2.2]
    · exact Or.inl (Subtype.ext (by push_cast at h2; linarith))
    · refine Or.inr (Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
      · change (s : ℝ) = 1
        push_cast at h2
        linarith [s.2.2, t.2.1]
      · change (t : ℝ) = 0
        push_cast at h2
        linarith [s.2.2, t.2.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [annulusCircleArc_bot, annulusCircleArc_top]
      unfold annulusPt
      rw [Circle.exp_zero, Circle.exp_two_pi]
    · rw [annulusCircleArc_bot, annulusCircleArc_top]
      unfold annulusPt
      rw [Circle.exp_zero, Circle.exp_two_pi]

/-- The arc once around the boundary circle ends where it starts. -/
theorem annulusCircleArc_two_pi_top : annulusCircleArc (2 * π) ⊤ = annulusPt 0 :=
  ((annulusCircleArc_two_pi_eq_iff ⊤ ⊥).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans
    (annulusCircleArc_bot _)

/-- For `0 < c ≤ 6`, less than once around, the arc of the boundary circle to the angle `c` is
injective. -/
theorem injective_annulusCircleArc {c : ℝ} (h0 : 0 < c) (h6 : c ≤ 6) :
    Function.Injective (annulusCircleArc c) := fun s t h => by
  have hs : c * (s : ℝ) ∈ Icc (0 : ℝ) 6 :=
    ⟨mul_nonneg h0.le s.2.1, (mul_le_of_le_one_right h0.le s.2.2).trans h6⟩
  have ht : c * (t : ℝ) ∈ Icc (0 : ℝ) 6 :=
    ⟨mul_nonneg h0.le t.2.1, (mul_le_of_le_one_right h0.le t.2.2).trans h6⟩
  exact Subtype.ext (mul_left_cancel₀ h0.ne' (injOn_annulusPt hs ht h))

/-! ### The components of the boundary -/

/-- A finite set of points of the annulus with a point on each of its two boundary circles has
a point in the component of every boundary point. -/
theorem exists_mem_connectedComponentIn_boundary_annulus {V : Finset Annulus} {u u' : ℝ}
    (hu : annulusPt u ∈ V) (hu' : annulusTopPt u' ∈ V) :
    ∀ x ∈ (𝓡∂ 2).boundary Annulus,
      ∃ v ∈ V, v ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) x := by
  intro x hx
  rw [boundary_annulus_eq] at hx
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨annulusPt u, hu, ?_⟩
    rw [connectedComponentIn_boundary_annulusPt]
    exact mem_range_self u
  · refine ⟨annulusTopPt u', hu', ?_⟩
    rw [connectedComponentIn_boundary_annulusTopPt]
    exact mem_range_self u'

end Surface.CutExamples
