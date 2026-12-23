import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Degrees of chains whose sections count with the opposite degree

The chains on the moduli spaces of open surfaces with coefficients in the `d`-th and in the `-d`-th
power of the determinant lines are the same, apart from their degrees. So the degrees of the latter
are a second grading of the former, which agrees with the boundary and the composition as well.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace Supplements.OpenModuli

open StatementNotions.OpenModuli StatementNotions.OpenModuli.ModuliChains SurfaceChains
  OrientedSimplicialSet

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

/-- The chains with the dual lines as coefficients are the same, apart from their degrees. -/
def dual (X : OrientedSimplicialSet.{u}) : X.Chains K d ≃ₗ[K] X.Chains K (-d) :=
  Submodule.quotEquivOfEq _ _ (by simp only [relations, Int.negOnePow_neg])

theorem dual_chain {X : OrientedSimplicialSet.{u}} {n : ℕ} (σ : X.simplices.obj (.op (.mk n))) :
    dual X (chain K d σ) = chain K (-d) σ := rfl

theorem dual_boundary {X : OrientedSimplicialSet.{u}} (x : X.Chains K d) :
    dual X (OrientedSimplicialSet.boundary K d X x) =
      OrientedSimplicialSet.boundary K (-d) X (dual X x) := by
  refine LinearMap.congr_fun (f := (dual X).toLinearMap ∘ₗ OrientedSimplicialSet.boundary K d X)
    (g := OrientedSimplicialSet.boundary K (-d) X ∘ₗ (dual X).toLinearMap)
    (chains_ext fun {n} σ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dual_chain, boundary_chain]
  cases n with
  | zero => exact map_zero _
  | succ n => simp only [OrientedSimplicialSet.faceSum, map_sum, map_smul, dual_chain]

theorem dual_cross {X Y Z : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z)
    (x : X.Chains K d) (y : Y.Chains K d) :
    dual Z (P.cross K d x y) = P.cross K (-d) (dual X x) (dual Y y) := by
  refine LinearMap.congr_fun (f := (dual Z).toLinearMap ∘ₗ (P.cross K d).flip y)
    (g := (P.cross K (-d)).flip (dual Y y) ∘ₗ (dual X).toLinearMap) (chains_ext fun σ => ?_) x
  refine LinearMap.congr_fun (f := (dual Z).toLinearMap ∘ₗ P.cross K d (chain K d σ))
    (g := P.cross K (-d) (dual X (chain K d σ)) ∘ₗ (dual Y).toLinearMap)
    (chains_ext fun τ => ?_) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dual_chain, OrientedPairing.cross_chain,
    OrientedPairing.shuffle, map_sum, map_smul, neg_mul, Int.negOnePow_neg]

/-- The same for the chains on the moduli spaces. -/
def toDual (α β : OpenBoundary L) :
    SurfaceChains (det K d α β) ≃ₗ[K] SurfaceChains (det K (-d) α β) :=
  (equiv K d α β).trans ((dual _).trans (equiv K (-d) α β).symm)

variable {α β γ : OpenBoundary L}

theorem equiv_toDual (f : SurfaceChains (det K d α β)) :
    equiv K (-d) α β (toDual α β f) = dual _ (equiv K d α β f) :=
  (equiv K (-d) α β).apply_symm_apply _

theorem toDual_boundary (f : SurfaceChains (det K d α β)) :
    toDual α β (SurfaceChains.boundary _ f) = SurfaceChains.boundary _ (toDual α β f) :=
  (equiv K (-d) α β).injective (by
    rw [equiv_toDual, equiv_boundary, equiv_boundary, equiv_toDual, dual_boundary])

theorem toDual_comp (g : SurfaceChains (det K d β γ)) (f : SurfaceChains (det K d α β)) :
    toDual α γ (SurfaceChains.comp K d α β γ g f) =
      SurfaceChains.comp K (-d) α β γ (toDual β γ g) (toDual α β f) :=
  (equiv K (-d) α γ).injective (by
    rw [equiv_toDual, equiv_comp, equiv_comp, equiv_toDual, equiv_toDual, dual_cross])

theorem toDual_strips (e : BoundaryIso α.1 β.1) :
    toDual α β (strips K d e) = strips K (-d) e :=
  (equiv K (-d) α β).injective (by
    rw [equiv_toDual, equiv_strips, equiv_strips]
    rfl)

/-- The chains of degree `m` if a section of degree `e` counts `-e`. -/
def dualDegree (α β : OpenBoundary L) (m : ℤ) : Submodule K (SurfaceChains (det K d α β)) :=
  (ofDegree (det K (-d) α β) m).comap (toDual α β).toLinearMap

theorem mem_dualDegree {m : ℤ} {f : SurfaceChains (det K d α β)} :
    f ∈ dualDegree α β m ↔ toDual α β f ∈ ofDegree (det K (-d) α β) m := Iff.rfl

theorem strips_mem_dualDegree (e : BoundaryIso α.1 β.1) :
    strips K d e ∈ dualDegree α β 0 := by
  rw [mem_dualDegree, toDual_strips]
  exact strips_mem e

theorem boundary_mem_dualDegree {m : ℤ} {f : SurfaceChains (det K d α β)}
    (hf : f ∈ dualDegree α β m) : SurfaceChains.boundary _ f ∈ dualDegree α β (m - 1) := by
  rw [mem_dualDegree, toDual_boundary]
  exact SurfaceChains.boundary_mem hf

theorem comp_mem_dualDegree {m n : ℤ} {g : SurfaceChains (det K d β γ)}
    {f : SurfaceChains (det K d α β)} (hg : g ∈ dualDegree β γ m) (hf : f ∈ dualDegree α β n) :
    SurfaceChains.comp K d α β γ g f ∈ dualDegree α γ (m + n) := by
  rw [mem_dualDegree, toDual_comp]
  exact SurfaceChains.comp_mem hg hf

theorem boundary_comp_of_mem_dualDegree {m : ℤ} {g : SurfaceChains (det K d β γ)}
    (hg : g ∈ dualDegree β γ m) (f : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d α γ) (SurfaceChains.comp K d α β γ g f) =
      SurfaceChains.comp K d α β γ (SurfaceChains.boundary (det K d β γ) g) f +
        m.negOnePow • SurfaceChains.comp K d α β γ g
          (SurfaceChains.boundary (det K d α β) f) :=
  (toDual α γ).injective (by
    simp only [toDual_boundary, toDual_comp, boundary_comp (mem_dualDegree.1 hg), map_add,
      SurfaceChains.negOnePow_smul, map_smul])

theorem isInternal_dualDegree (α β : OpenBoundary L) :
    DirectSum.IsInternal (dualDegree (K := K) (d := d) α β) := by
  obtain ⟨h₁, h₂⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (DirectSum.Decomposition.isInternal (ofDegree (det K (-d) α β)))
  let f := (Submodule.orderIsoMapComap (toDual (K := K) (d := d) α β)).symm
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h₁.map_orderIso f, (f.map_iSup _).symm.trans ((congrArg f h₂).trans f.map_top)⟩

end Supplements.OpenModuli

end
