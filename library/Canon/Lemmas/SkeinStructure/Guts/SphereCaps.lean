/-
Jordan caps of the 2-sphere.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Jordan caps of the sphere

An injective map of the sphere to itself is onto.  An embedded circle in the sphere and a point
off it give a closed disc bounded by the circle, with any parametrisation of its rim, which
avoids every connected set that holds the point and misses the circle.

## Main results

* `SkeinStructure.Guts.surjective_of_injective_sphere`.
* `SkeinStructure.Guts.exists_cap`.
-/

open Set Metric Topology Jordan

noncomputable section

namespace SkeinStructure.Guts

/-- The sphere less a point is the plane. -/
theorem exists_planeChart (o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ,
      Φ.source = {o}ᶜ ∧ Φ.target = univ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  refine ⟨(stereographic' 2 o).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_⟩
  · simp
  · simp

/-- The point of a hemisphere above a point of the disc. -/
def hemispherePoint (σ : ℝ) (hσ : σ ^ 2 = 1) (z : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)], by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [mul_pow, hσ, Real.sq_sqrt h1]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring⟩

/-- The map to a hemisphere is continuous. -/
theorem continuous_hemispherePoint (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Continuous (hemispherePoint σ hσ) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The map to a hemisphere is injective. -/
theorem injective_hemispherePoint (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Function.Injective (hemispherePoint σ hσ) := by
  intro z w h
  have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 0) h
  have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 1) h
  simp [hemispherePoint] at h0 h1
  exact Subtype.ext (Complex.ext h0 h1)

/-- An injective map of the sphere to itself is onto. -/
theorem surjective_of_injective_sphere
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : Continuous f) (hinj : Function.Injective f) : Function.Surjective f := by
  intro o
  classical
  by_contra! ho
  obtain ⟨Φ, hΦ, -⟩ := exists_planeChart o
  have hmem : ∀ p, f p ∈ Φ.source := fun p => hΦ ▸ ho p
  -- the two hemispheres give two discs in the plane with one rim
  let g : ∀ σ : ℝ, σ ^ 2 = 1 → ℂ → ℂ := fun σ hσ z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then Φ (f (hemispherePoint σ hσ ⟨z, hz⟩)) else 0
  have hg : ∀ σ hσ, ContinuousOn (g σ hσ) (closedBall 0 1) ∧ InjOn (g σ hσ) (closedBall 0 1) := by
    intro σ hσ
    refine ⟨?_, fun z hz w hw h => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (Φ.continuousOn.comp_continuous (hf.comp (continuous_hemispherePoint σ hσ))
        fun z => hmem _).congr fun z => ?_
      simp only [g, domRestrict_apply, dif_pos z.2]
      rfl
    · simp only [g, dif_pos hz, dif_pos hw] at h
      exact congrArg Subtype.val
        (injective_hemispherePoint σ hσ (hinj (Φ.injOn (hmem _) (hmem _) h)))
  have heq : g 1 (by norm_num) '' sphere 0 1 = g (-1) (by norm_num) '' sphere 0 1 := by
    refine image_congr fun z hz => ?_
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    simp only [g, dif_pos (sphere_subset_closedBall hz)]
    congr 2
    exact Subtype.ext (by simp [hemispherePoint, h1])
  have hin := inside_image_sphere (hg 1 (by norm_num)).1 (hg 1 (by norm_num)).2
  rw [heq, inside_image_sphere (hg (-1) (by norm_num)).1 (hg (-1) (by norm_num)).2] at hin
  obtain ⟨z, hz, h⟩ := hin ▸ mem_image_of_mem (g (-1) (by norm_num))
    (mem_ball_self (zero_lt_one' ℝ) : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  simp only [g, dif_pos hz', dif_pos (mem_closedBall_self (zero_le_one' ℝ))] at h
  have h2 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 2)
    (hinj (Φ.injOn (hmem _) (hmem _) h))
  simp [hemispherePoint] at h2
  nlinarith [Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]

/-- An embedded circle in the sphere and a point off it give a disc with the given rim, which
avoids the connected sets through the point that miss the circle. -/
theorem exists_cap {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (ho : o ∉ range γ) :
    ∃ f : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ (∀ u : Circle, f u = γ u) ∧
      ∀ C, IsPreconnected C → o ∈ C → Disjoint C (range γ) →
        ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ C := by
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart o
  have hmem : ∀ u, γ u ∈ Φ.source := fun u => hΦ ▸ fun h => ho ⟨u, h⟩
  have hc : Continuous fun u => Φ (γ u) := Φ.continuousOn.comp_continuous hγ hmem
  have hi : Function.Injective fun u => Φ (γ u) := fun u v h =>
    hinj (Φ.injOn (hmem u) (hmem v) h)
  obtain ⟨H, hHc, hHi, hHim, hHb⟩ := Jordan.schoenflies
    (γ := fun ζ : Circle => (ζ : ℂ)) continuous_subtype_val Circle.coe_injective hc hi
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [cell, range_coe_circle, inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hHc hHi hHim
  have hsym : ∀ y : ℂ, Φ.symm y ∈ ({o}ᶜ : Set _) := fun y => hΦ ▸ Φ.map_target (by simp [hΦt])
  refine ⟨fun z => Φ.symm (H z), ?_, ?_, fun u => ?_, fun C hC hoC hCγ z hz hzC => ?_⟩
  · refine (Φ.continuousOn_symm.comp hHc fun z _ => ?_)
    simp [hΦt]
  · exact fun z hz w hw h => hHi hz hw (Φ.symm.injOn (by simp [hΦt]) (by simp [hΦt]) h)
  · simp only [hHb]
    exact Φ.left_inv (hmem u)
  -- the open cap and the complement of the closed cap separate
  have hJ : IsClosed (range fun u => Φ (γ u)) := (isCompact_range hc).isClosed
  set A := Φ.symm '' inside (range fun u => Φ (γ u)) with hA
  have hAo : IsOpen A :=
    Φ.symm.isOpen_image_of_subset_source (isOpen_inside hJ) (by simp [hΦt])
  set K := Φ.symm '' cell (range fun u => Φ (γ u)) with hK
  have hKc : IsClosed K := (hHim ▸ (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hHc
    ).image_of_continuousOn (Φ.continuousOn_symm.mono (by simp [hΦt])))).isClosed
  have hCK : C ⊆ A ∪ Kᶜ := by
    intro x hx
    refine or_iff_not_imp_right.2 fun hxK => ?_
    rw [mem_compl_iff, not_not] at hxK
    obtain ⟨y, hy | ⟨u, rfl⟩, rfl⟩ := hxK
    · exact mem_image_of_mem _ hy
    · exact absurd ⟨u, (Φ.left_inv (hmem u)).symm⟩ (disjoint_left.1 hCγ hx)
  have hoK : o ∉ K := fun ⟨y, _, hy⟩ => hsym y hy
  obtain ⟨x, -, hxA, hxK⟩ := hC A Kᶜ hAo hKc.isOpen_compl hCK ⟨Φ.symm (H z), hzC, by
    refine (hCK hzC).resolve_right fun h => h ?_
    exact mem_image_of_mem _ (hHim ▸ mem_image_of_mem H hz)⟩ ⟨o, hoC, hoK⟩
  obtain ⟨y, hy, rfl⟩ := hxA
  exact hxK (mem_image_of_mem _ (Or.inl hy))

end SkeinStructure.Guts

end
