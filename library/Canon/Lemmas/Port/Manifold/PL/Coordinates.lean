import Canon.Lemmas.Port.Manifold.PL
import Canon.Lemmas.Port.Manifold.PL.Cells
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinates of piecewise-linear manifolds near a compact set

Charts, faded out piecewise linearly, give a piecewise-linear map from a piecewise-linear manifold
to a Euclidean space which is injective against a compact neighbourhood of a given compact set
and has affine inverses on finitely many pieces. When the model is a convex polyhedron, such as a
half-space, the image of this neighbourhood is a finite union of convex polyhedra.
-/

open Set Topology Metric
open scoped Manifold

namespace Port

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The maximum of two real piecewise-affine functions is piecewise affine. -/
theorem IsPiecewiseAffineOn.max {f g : E → ℝ} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun y ↦ max (f y) (g y)) s := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    (hf.1.domRestrict.max hg.1.domRestrict), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  rcases max_choice (f y) (g y) with h | h <;> simp only [h]
  · obtain ⟨a, ha, hya⟩ := hUA y hy.1
    exact ⟨a, .inl ha, hya⟩
  · obtain ⟨b, hb, hyb⟩ := hVB y hy.2
    exact ⟨b, .inr hb, hyb⟩

/-- The minimum of two real piecewise-affine functions is piecewise affine. -/
theorem IsPiecewiseAffineOn.min {f g : E → ℝ} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun y ↦ min (f y) (g y)) s := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    (hf.1.domRestrict.min hg.1.domRestrict), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  rcases min_choice (f y) (g y) with h | h <;> simp only [h]
  · obtain ⟨a, ha, hya⟩ := hUA y hy.1
    exact ⟨a, .inl ha, hya⟩
  · obtain ⟨b, hb, hyb⟩ := hVB y hy.2
    exact ⟨b, .inr hb, hyb⟩

/-- A map into a finite power of the line is piecewise affine when its components are. -/
theorem isPiecewiseAffineOn_pi {ι : Type*} [Fintype ι] {f : E → ι → ℝ}
    (hf : ∀ i, IsPiecewiseAffineOn (fun y ↦ f y i) s) : IsPiecewiseAffineOn f s := by
  refine ⟨continuousOn_pi.2 fun i ↦ (hf i).1, fun x hx ↦ ?_⟩
  choose U hU A hA hUA using fun i ↦ (hf i).2 x hx
  refine ⟨⋂ i, U i, Filter.iInter_mem.2 hU,
    (fun a : ι → E →ᴬ[ℝ] ℝ ↦ ContinuousAffineMap.mk (AffineMap.pi fun i ↦ (a i : E →ᵃ[ℝ] ℝ))
      (continuous_pi fun i ↦ (a i).continuous)) '' Set.pi univ A,
    (Set.Finite.pi hA).image _, fun y hy ↦ ?_⟩
  choose a ha hya using fun i ↦ hUA i y (mem_iInter.1 hy i)
  exact ⟨_, mem_image_of_mem _ fun i _ ↦ ha i, funext hya⟩

end Affine

/-- The piecewise-linear cut-off on `ℝᵈ`: `1` on the unit cube, `0` outside its double. -/
noncomputable def cubeFade {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (2 - ‖u‖))

/-- The `j`-th coordinate faded out by `cubeFade`. -/
noncomputable def cubeCoord {d : ℕ} (j : Fin d) (u : Fin d → ℝ) : ℝ :=
  max (-cubeFade u) (min (cubeFade u) (u j))

/-- The cut-off and the faded coordinates together. -/
noncomputable def cubeChart {d : ℕ} (o : Option (Fin d)) (u : Fin d → ℝ) : ℝ :=
  o.elim (cubeFade u) fun j ↦ cubeCoord j u

/-- On the unit cube the cut-off is one. -/
theorem cubeChart_none {d : ℕ} {u : Fin d → ℝ} (hu : ‖u‖ ≤ 1) : cubeChart none u = 1 := by
  simp [cubeChart, cubeFade, min_eq_left (show (1 : ℝ) ≤ 2 - ‖u‖ by linarith)]

/-- The cut-off is one only on the unit cube. -/
theorem norm_le_one_of_cubeChart_none {d : ℕ} {u : Fin d → ℝ} (hu : cubeChart none u = 1) :
    ‖u‖ ≤ 1 := by
  by_contra! h
  have : cubeFade u < 1 := max_lt one_pos ((min_le_right _ _).trans_lt (by linarith))
  exact this.ne hu

/-- On the unit cube the faded coordinates are the coordinates. -/
theorem cubeChart_some {d : ℕ} (j : Fin d) {u : Fin d → ℝ} (hu : ‖u‖ ≤ 1) :
    cubeChart (some j) u = u j := by
  have h := abs_le.1 ((Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm u j).trans hu))
  have h1 : cubeFade u = 1 := cubeChart_none hu
  change max (-cubeFade u) (min (cubeFade u) (u j)) = u j
  rw [h1, min_eq_right h.2, max_eq_right h.1]

/-- Outside the double cube the cut-off and faded coordinates vanish. -/
theorem cubeChart_of_two_le {d : ℕ} (o : Option (Fin d)) {u : Fin d → ℝ} (hu : 2 ≤ ‖u‖) :
    cubeChart o u = 0 := by
  have h0 : cubeFade u = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rcases o with - | j
  · exact h0
  · simp [cubeChart, cubeCoord, h0]

/-- The sup norm of a finite power of the line takes at each point the value of one of finitely
many linear functions. -/
theorem exists_finite_selection_norm (d : ℕ) :
    ∃ A : Set ((Fin d → ℝ) →ᴬ[ℝ] ℝ), A.Finite ∧ ∀ u, ∃ a ∈ A, ‖u‖ = a u := by
  let p : Fin d → (Fin d → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap
  refine ⟨insert (ContinuousAffineMap.const ℝ (Fin d → ℝ) (0 : ℝ)) (range p ∪ range fun j ↦ -p j),
    ((finite_range _).union (finite_range _)).insert _, fun u ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · exact ⟨_, mem_insert _ _, by simp [Subsingleton.elim u 0]⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |u j|) Finset.univ_nonempty
  have : ‖u‖ = |u j| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ hj i (Finset.mem_univ i))
    ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm u j))
  rcases abs_choice (u j) with h | h
  · exact ⟨_, mem_insert_of_mem _ (.inl ⟨j, rfl⟩), by simp [p, this, h]⟩
  · exact ⟨_, mem_insert_of_mem _ (.inr ⟨j, rfl⟩), by simp [p, this, h]⟩

/-- The cut-off and the faded coordinates are piecewise affine. -/
theorem isPiecewiseAffineOn_cubeChart {d : ℕ} (o : Option (Fin d)) (s : Set (Fin d → ℝ)) :
    IsPiecewiseAffineOn (cubeChart o) s := by
  let p : Fin d → (Fin d → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap
  have hnorm : IsPiecewiseAffineOn (fun u : Fin d → ℝ ↦ 2 - ‖u‖) s := by
    obtain ⟨A, hA, hAu⟩ := exists_finite_selection_norm d
    refine isPiecewiseAffineOn_of_selection (by fun_prop)
      ((fun a ↦ ContinuousAffineMap.const ℝ (Fin d → ℝ) (2 : ℝ) - a) '' A) (hA.image _) fun u _ ↦ ?_
    obtain ⟨a, ha, hua⟩ := hAu u
    exact ⟨_, mem_image_of_mem _ ha, by simp [hua]⟩
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : Fin d → ℝ ↦ c) s := fun c ↦
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ c) s).congr
      fun _ _ ↦ rfl
  have hfade : IsPiecewiseAffineOn (cubeFade (d := d)) s := (hc 0).max ((hc 1).min hnorm)
  rcases o with - | j
  · exact hfade
  have hneg : IsPiecewiseAffineOn (fun u ↦ -cubeFade u) s :=
    (isPiecewiseAffineOn_continuousAffineMap
      (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp hfade (mapsTo_univ _ _)
  exact hneg.max (hfade.min (isPiecewiseAffineOn_continuousAffineMap (p j) s))

end Port
