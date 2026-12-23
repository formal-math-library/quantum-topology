/-
The coefficients of the series sewn from a vacuum are killed by the families of smoothed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnCoefficients
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.FamilySewing

/-!
# The sewn series and the functions of smoothed curves

For a vacuum of a curve at the node the coefficients of the sewn series form a formal series of
forms of the glued surface.  It pairs to zero with the relations of the families of functions of
the smoothed curves.

## Main results

* `FarTopology.ConformalBlocks.curvePairing_sewnCoeff_eq_zero`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent
  ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

/-- **The pairings at the branches are killed by the families**: read on other modules at the
other points through intertwiners, they form a series killed by the families. -/
theorem curvePairing_branchForm_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g]
    [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
    {ℓ : ℂ} {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    {ρ : ∀ j, LevelModule hκ hκs ℓ (H j)} {Q : InsertionData X (Option (Option ι))}
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {τ : ∀ i, LevelModule hκ hκs ℓ (W i)} (hτ : ∀ i, IsSmoothModule (τ i))
    {e : ∀ i, H (some (some i)) ≃ₗ[ℂ] W i}
    (he : ∀ i u w, e i ((ρ (some (some i))).toLieHom u w) = (τ i).toLieHom u (e i w))
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ (conformalRelations Q ρ).dualAnnihilator)
    (hA : IsSmoothModule (ρ (some none))) (hB : IsSmoothModule (ρ none))
    {γ : ℤ → H (some none) ⊗[ℂ] H none} (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ m d x, (modeMap (ρ (some none)) m x).rTensor (H none) (γ (d + m)) +
      (modeMap (ρ none) (-m) x).lTensor (H (some none)) (γ d) = 0)
    {r s r₀ : ℝ} (hr : IsDiscRadius Q r) (hs : 0 ≤ s) (hr₀ : 0 < r₀) (hr₀s : r₀ * s < 1)
    {F : (⨂[ℂ] i, W i) →ₗ[ℂ] PowerSeries ℂ}
    (hF : ∀ v (D : ℕ), PowerSeries.coeff D (F v) = branchForm φ e (γ D) v) :
    ∀ f ∈ nodalFamilies Q r s r₀, ∀ x v,
      curvePairing (taylorHom hr₀) F (familyAction hτ x f (constCurve _ v)) = 0 := by
  rintro f ⟨u, hu, hf⟩ x v
  refine PowerSeries.ext fun D => ?_
  rw [map_zero, coeff_curvePairing_familyAction hτ (taylorHom hr₀) F x f
    (e := fun k => otherExpansions Q (u k)) (fun k i n => ?_) v D,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) (hu.sum_branchInsert_eq_zero hφ hA hB
      hneg hsew x ((PiTensorProduct.congr e).symm v) D)
    rw [hF, branchForm_apply, congr_symm_tupleAction τ (fun i => ρ (some (some i))) e he,
      Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  · rw [taylorHom_apply]
    simp only [hf]
    rw [(hu.analyticOnNhd_coeff hr hs hr₀s (by simp) (by simp) n).2 hr₀, PowerSeries.coeff_mk]
    rfl

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- Sewing elements read in modules of equal weights exchange the modes and start at degree
zero. -/
theorem map_moduleCast_exchanges {w w' v v' : Weight N K} (hw : w = v) (hw' : w' = v')
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ) :
    (∀ d < 0, TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap
      (γ d) = 0) ∧
    ∀ n d x, (modeMap (slRep hN v) n x).rTensor (slModule hN v')
        (TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap
          (γ (d + n))) +
      (modeMap (slRep hN v') (-n) x).lTensor (slModule hN v)
        (TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap
          (γ d)) = 0 := by
  subst hw hw'
  simp only [moduleCast, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_coe,
    id_eq]
  exact ⟨h.1, h.2.2.2⟩

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ} [DecidableEq (PointIndex S' m)]

/-- **The sewn series is killed by the functions of the smoothed curves.**  The formal series of
the coefficients sewn from a vacuum pairs to zero with the relations of the families. -/
theorem curvePairing_sewnCoeff_eq_zero (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (c : PointedCurve S m) {r s r₀ : ℝ}
    (hr : IsDiscRadius (c.insertion.reindex (branchPointEquiv G)) r) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hr₀s : r₀ * s < 1)
    {Ψ : Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)}
    (hΨ : Ψ ∈ vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))))
    {F : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m →ₗ[ℂ] PowerSeries ℂ}
    (hF : ∀ w (D : ℕ), PowerSeries.coeff D (F w) = sewnCoeff G γ l μ D Ψ w) :
    ∀ f ∈ nodalFamilies (c.insertion.reindex (branchPointEquiv G)) r s r₀, ∀ x v,
      curvePairing (taylorHom hr₀) F
        (familyAction (ι := PointIndex S' m) (ρ := fun i : PointIndex S' m => slRep hN
            (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
          (fun _ => isSmoothModule_slRep hN _) x f (constCurve _ v)) = 0 := by
  obtain ⟨hneg, hsew⟩ := map_moduleCast_exchanges (branchWeight_some_none (m := m) G l μ).symm
    (branchWeight_none (m := m) G l μ).symm (hγ μ)
  have hφ := mem_dualAnnihilator_conformalRelations_congr
    (H := fun j => slModule hN (branchWeight (m := m) G l μ j)) _ inferInstance _ _
    (branchValue_mem G c l μ hΨ)
  have key := @fun F' => curvePairing_branchForm_eq_zero
    (H := fun j => slModule hN (branchWeight (m := m) G l μ j))
    (W := fun i : PointIndex S' m => slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
    (e := fun i => moduleCast hN (branchWeight_some_some G l μ i))
    (τ := fun i : PointIndex S' m => slRep hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
    (ρ := fun j => slRep hN (branchWeight (m := m) G l μ j))
    (fun _ => isSmoothModule_slRep hN _)
    (fun i => moduleCast_apply_slRep (branchWeight_some_some G l μ i)) hφ
    (isSmoothModule_slRep hN _) (isSmoothModule_slRep hN _) hneg hsew hr hs hr₀ hr₀s (F := F')
  refine key F fun v D => (hF v D).trans ?_
  rw [sewnCoeff]
  congr!

end FarTopology.ConformalBlocks

end
