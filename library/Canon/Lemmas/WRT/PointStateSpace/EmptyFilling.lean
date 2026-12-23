/-
The vectors of the empty 3-manifolds in the space of the empty surface without banded points.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.Skein.RelativeClosed
import Canon.WRT.BandedPoints

/-!
# The empty surface and its empty fillings

The empty 3-manifold of weight `n` is a 3-manifold with boundary the empty surface without banded
points.  Pairing with the empty 3-manifold of weight `0` is a linear functional on `V_p` which
sends its vector to `κ ^ n`, so the vector of the weight `0` is not zero.

## Main results

* `WRT.PointFilling.emptyFilling n`: the empty 3-manifold of weight `n`.
* `WRT.PointStateSpace.exists_linearMap_mk_of_isEmpty`,
  `WRT.PointStateSpace.exists_linearMap_mk_emptyFilling`: the functional.
* `WRT.PointStateSpace.exists_isGluing_emptyFilling_mappingCylinder`: a gluing with a mapping
  cylinder.
* `WRT.PointStateSpace.mk_emptyFilling_ne_zero`: the vector of weight `0` is not zero.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

/-- With no banded points the empty set is a tangle of every collared manifold. -/
theorem BandedPoints.isTangle_empty {S : ExtendedSurface} {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] (c : EuclideanHalfSpace 1 × S.surface.carrier → X) :
    (BandedPoints.empty S).IsTangle c ∅ := by
  refine ⟨(∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X).isDirectedRelLink_univ _, 1, one_pos,
    fun q _ => ⟨False.elim, ?_⟩⟩
  rintro ⟨j, -⟩
  exact (finSigmaFinEquiv.symm j).1.elim0

/-- The empty 3-manifold of weight `n`, with boundary the empty surface without banded points. -/
def PointFilling.emptyFilling (n : ℤ) :
    PointFilling (BandedPoints.empty ExtendedSurface.empty) :=
  ⟨⟨ExtendedSurface.empty, inferInstance⟩, ⟨emptyBordism _ _, n⟩, ∅,
    BandedPoints.isTangle_empty _⟩

namespace PointStateSpace

variable (p : ℕ) (A : ℂˣ)

/-- Pairing with the empty 3-manifold of weight `0` sends the vector of every 3-manifold without
points of weight `n` to `κ ^ n`. -/
theorem exists_linearMap_mk_of_isEmpty :
    ∃ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
      ∀ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
        IsEmpty F.2.1.toBordismB.carrier → φ (mk p A F) = kappa p A ^ F.2.1.weight := by
  classical
  let E₀ : {E : ExtendedSurface // IsEmpty E.surface.carrier} :=
    ⟨ExtendedSurface.empty, inferInstance⟩
  let N : ExtendedBordismB ExtendedSurface.empty E₀.1 := ⟨emptyBordism _ _, 0⟩
  let z : PointFilling (BandedPoints.empty ExtendedSurface.empty) → ℂ := fun F =>
    if h : ∃ v, F.IsGluedValue p A N ∅ v then h.choose else 0
  have hz : ∀ F, F.IsGluedValue p A N ∅ (z F) ∨
      ((¬ ∃ v, F.IsGluedValue p A N ∅ v) ∧ z F = 0) := fun F => by
    by_cases h : ∃ v, F.IsGluedValue p A N ∅ v
    · exact Or.inl (by simpa only [z, dif_pos h] using h.choose_spec)
    · exact Or.inr ⟨h, dif_neg h⟩
  have hle : pointKernel p A (BandedPoints.empty ExtendedSurface.empty) ⊔
      turnbackSpan (BandedPoints.empty ExtendedSurface.empty) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ z) := by
    refine sup_le (fun a ha => ?_) fun a ha => ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      exact ha E₀ N ⟨∅, BandedPoints.isTangle_empty _⟩ ⟨z, hz⟩
    · have ha0 : a = 0 := by
        ext F
        by_contra hF
        obtain ⟨i, -⟩ := (Finsupp.mem_supported ℂ _).1 ha (Finsupp.mem_support_iff.2 hF)
        exact i.elim0
      rw [ha0]
      exact zero_mem _
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination ℂ z) hle, fun F hM => ?_⟩
  let E := F.1.1
  have hE : IsEmpty E.surface.carrier := F.1.2
  let M := F.2.1
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  have hμ : ∀ β : LinearMap.BilinForm ℝ (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1),
      β.maslovIndexB (M.toBordismB.pushLagrangian E.lagrangian) ExtendedSurface.empty.lagrangian
        (N.toBordismB.pullLagrangian E₀.1.lagrangian) = 0 := fun β => by
    rw [Subsingleton.elim (N.toBordismB.pullLagrangian E₀.1.lagrangian)
      ExtendedSurface.empty.lagrangian]
    exact LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
      rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]
  have hNe : IsEmpty N.toBordismB.carrier :=
    isEmpty_emptyBordism_carrier (M := ExtendedSurface.empty.surface)
      (N := ExtendedSurface.empty.surface)
  have hval : ∀ v, F.IsGluedValue p A N ∅ v → v = kappa p A ^ M.weight := by
    rintro v ⟨X, LX, j₁, j₂, ⟨hg, β, hβ, hw⟩, -, -, -, k, U, u, hconn, -, -, -, rfl⟩
    have hX : IsEmpty X.toBordismB.carrier := ⟨fun x => by
      rcases hg.range_union ▸ mem_univ x with ⟨y, -⟩ | ⟨y, -⟩
      · exact hM.false y
      · exact hNe.false y⟩
    have hk : IsEmpty (Fin k) := ⟨fun i => hX.false (hconn i).nonempty.choose⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hw, hμ]
    show kappa p A ^ (M.weight + 0 - 0) = _
    simp
  have hex : ∃ v, F.IsGluedValue p A N ∅ v := by
    obtain ⟨X, j₁, j₂, hX⟩ := BordismB.exists_isGluing M.toBordismB N.toBordismB
    have hXe : IsEmpty X.carrier := ⟨fun x => by
      rcases hX.range_union ▸ mem_univ x with ⟨y, -⟩ | ⟨y, -⟩
      · exact hM.false y
      · exact hNe.false y⟩
    obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
    let w : ℤ := M.weight + 0 - β.maslovIndexB (M.toBordismB.pushLagrangian E.lagrangian)
      ExtendedSurface.empty.lagrangian (N.toBordismB.pullLagrangian E₀.1.lagrangian)
    exact ⟨kappa p A ^ w * ∏ i : Fin 0, i.elim0, ⟨X, w⟩, ∅, j₁, j₂, ⟨hX, β, hβ, rfl⟩,
      Set.ext fun x => (hXe.false x).elim, hE, ExtendedSurface.isEmpty_surface_empty, 0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      Set.eq_univ_of_forall fun x => (hXe.false x).elim, fun i => i.elim0, rfl⟩
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact hval _ (by simpa only [z, dif_pos hex] using hex.choose_spec)

/-- Pairing with the empty 3-manifold of weight `0` sends the vector of the empty 3-manifold of
weight `n` to `κ ^ n`. -/
theorem exists_linearMap_mk_emptyFilling :
    ∃ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
      ∀ n : ℤ, φ (mk p A (PointFilling.emptyFilling n)) = kappa p A ^ n := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_of_isEmpty p A
  exact ⟨φ, fun n => hφ _ (isEmpty_emptyBordism_carrier (M := ExtendedSurface.empty.surface)
    (N := ExtendedSurface.empty.surface))⟩

/-- A gluing of the empty 3-manifold of weight `w` with the mapping cylinder of weight `k` of the
identity of the empty surface: a manifold without points, of weight `w + k`. -/
theorem exists_isGluing_emptyFilling_mappingCylinder
    (h : ExtendedSurface.empty.surface.orientation.Preserves
      ExtendedSurface.empty.surface.orientation (Diffeomorph.refl _ _ _)) (w k : ℤ) :
    ∃ (X : ExtendedBordismB (PointFilling.emptyFilling w).1.1 ExtendedSurface.empty)
      (j₁ : (PointFilling.emptyFilling w).2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder ExtendedSurface.empty.surface).carrier → X.toBordismB.carrier),
      (PointFilling.emptyFilling w).2.1.IsGluing
        { ExtendedBordismB.mappingCylinder (Diffeomorph.refl _ _ _) h with weight := k } X j₁ j₂ ∧
        X.weight = w + k ∧ IsEmpty X.toBordismB.carrier := by
  obtain ⟨X, j₁, j₂, hX⟩ := BordismB.exists_isGluing
    (PointFilling.emptyFilling w).2.1.toBordismB
    (ExtendedBordismB.mappingCylinder (S' := ExtendedSurface.empty)
      (Diffeomorph.refl _ _ _) h).toBordismB
  obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  refine ⟨⟨X, w + k⟩, j₁, j₂, ⟨hX, β, hβ, ?_⟩, rfl, ⟨fun x => ?_⟩⟩
  · rw [Subsingleton.elim (BordismB.pullLagrangian _ _) ExtendedSurface.empty.lagrangian,
      LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
        rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]]
    show w + k = w + k - 0
    ring
  · rcases hX.range_union ▸ mem_univ x with ⟨y, -⟩ | ⟨y, -⟩
    · exact (isEmpty_emptyBordism_carrier (M := ExtendedSurface.empty.surface)
        (N := ExtendedSurface.empty.surface)).false y
    · exact ExtendedSurface.isEmpty_surface_empty.false
        (cylinderDiffeomorph ExtendedSurface.empty.surface y).2

/-- The vector of the empty 3-manifold of weight `0` is not zero. -/
theorem mk_emptyFilling_ne_zero : mk p A (PointFilling.emptyFilling 0) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_emptyFilling p A
  intro h
  have h0 := hφ 0
  rw [h, map_zero, zpow_zero] at h0
  exact zero_ne_one h0

end PointStateSpace

end WRT
