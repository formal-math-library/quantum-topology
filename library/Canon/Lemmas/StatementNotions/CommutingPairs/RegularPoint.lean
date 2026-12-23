/-
Semisimple points of a reductive group are conjugate into a maximal torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Generic
import Canon.Lemmas.GroupRing.ConeSeries.Separation
import Canon.Lemmas.SatakeTheory.PinningPart2.LowestWeightLine
import Canon.Lemmas.StatementNotions.CommutingPairs.FixedTorus
import Canon.Lemmas.StatementNotions.CommutingPairs.RegularElement

/-!
# Semisimple points and maximal tori

Let `G` be a connected reductive group over `ℂ` with a torus `T` that has a root decomposition.  A
point `y` of `G` whose adjoint action is semisimple is conjugate to a point of `T`.  A maximal torus
`S` that `y` fixes has a regular point, and the tangent vectors that this point fixes are the Lie
algebra of a maximal torus of `G`.  Maximal tori are conjugate, so a conjugation moves the Lie
algebra of `S` into that of `T`, and no root vanishes on the image.  The conjugate of `y` fixes a
vector of the image with nonzero integral roots, so it lies in `T`.

## Main results

* `StatementNotions.CommutingPairs.exists_eq_torusPoints`: the centraliser of a regular vector.
* `StatementNotions.CommutingPairs.exists_adjoint_map_mem_range`: maximal tori are conjugate.
* `StatementNotions.CommutingPairs.exists_conj_eq_torusPoints`: semisimple points.
-/

noncomputable section

open AffineGroup
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {X : Type}
  [AddCommGroup X] {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}

/-- A point of a torus fixes the vectors of weight zero. -/
theorem adjoint_torusPoints_of_mem_zero {v : PointDerivation ℂ H}
    (hv : v ∈ FDComod.weightSpace φ (adjointComodule ℂ H) 0)
    (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    PointDerivation.adjoint (torusPoints φ τ).hom v = v := by
  obtain ⟨σ, hσ⟩ := (AddMonoidAlgebra.lift ℂ ℂ X).surjective τ.hom
  obtain rfl : .of (AddMonoidAlgebra.lift ℂ ℂ X σ) = τ := Points.ext fun f ↦ DFunLike.congr_fun hσ f
  rw [adjoint_torusPoints σ hv, ofAdd_zero, map_one, one_smul]

/-- The adjoint action of a point of a torus is semisimple. -/
theorem isSemisimple_adjoint_torusPoints (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) (torusPoints φ τ).hom) := by
  obtain ⟨σ, hσ⟩ := (AddMonoidAlgebra.lift ℂ ℂ X).surjective τ.hom
  obtain rfl : .of (AddMonoidAlgebra.lift ℂ ℂ X σ) = τ := Points.ext fun f ↦ DFunLike.congr_fun hσ f
  exact Module.End.isSemisimple_of_top_le_iSup_eigenspace fun v _ ↦
    (iSup_le fun χ ξ hξ ↦ Submodule.mem_iSup_of_mem (σ (.ofAdd χ))
      (Module.End.mem_eigenspace_iff.2 (adjoint_torusPoints σ hξ)) :
        ⨆ χ, FDComod.weightSpace φ (adjointComodule ℂ H) χ ≤ _)
      ((FDComod.iSup_weightSpace φ (adjointComodule ℂ H)).ge trivial)

variable [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y}
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (F : RootDecomposition φ₀ R)

include F

/-- A point that fixes a regular integral vector of the torus lies in the torus. -/
theorem exists_eq_torusPoints [R.IsReduced] {z : Points ℂ H ℂ}
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ Λ)}
    (hx : ∀ i, ∃ n : ℤ, n ≠ 0 ∧ characterDifferential (R.root i) x = n)
    (hz : PointDerivation.adjoint z.hom (PointDerivation.map φ₀ x) = PointDerivation.map φ₀ x) :
    ∃ τ, z = torusPoints φ₀ τ := by
  obtain ⟨τ, hτ⟩ := FurtherTheory.mem_range_torusPointHom_of_apply_eq F (h := x) (fun i ↦ by
    obtain ⟨n, hn, h⟩ := hx i
    exact h ▸ Int.cast_ne_zero.2 hn) (fun σ hσ ↦ F.eq_one_of_fixes_regular hσ hx) hz
  exact ⟨τ, hτ.symm⟩

variable (hH : IsReductive ℂ H)
include hH

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- **Maximal tori are conjugate.** -/
theorem exists_adjoint_map_mem_range [Module.Free ℤ X] [Module.Finite ℤ X]
    (hφ : IsFixedTorus 1 1 φ) : ∃ g : Points ℂ H ℂ, ∀ x,
      PointDerivation.adjoint g.hom (PointDerivation.map φ x) ∈ (PointDerivation.map φ₀).range := by
  obtain ⟨κ, _, R', -, -, ⟨F'⟩⟩ := hH.exists_rootDecomposition hφ.surjective fun ξ h ↦ by
    rw [range_torusLieHom]
    refine hφ.mem_range ξ ⟨PointDerivation.adjoint_one ξ, PointDerivation.adjoint_one ξ⟩ fun x ↦ ?_
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [map_torusVector, h]
  obtain ⟨g, hg⟩ := F'.isRootSpanned.exists_map_eq hasExponentials_adjointRepresentation
    (fun g ↦ PointDerivation.adjoint_bracket g.ofConv) F.isRootSpanned
  exact ⟨g, fun x ↦ hg _ ⟨x, rfl⟩⟩

/-- **Semisimple points are conjugate into the torus of a root decomposition.** -/
theorem exists_conj_eq_torusPoints [R.IsReduced] {y : Points ℂ H ℂ}
    (hy : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) y.hom)) :
    ∃ g τ, g * y * g⁻¹ = torusPoints φ₀ τ := by
  classical
  -- a maximal torus that `y` fixes, and a regular point of it
  obtain ⟨X, _, _, _, φ, hφ⟩ := exists_isFixedTorus hH (Commute.refl y) hy hy
  have hφ' : IsFixedTorus y 1 φ := ⟨hφ.surjective, fun x ↦ ⟨(hφ.map_mem x).1,
    PointDerivation.adjoint_one _⟩, fun ξ hξ ↦ hφ.mem_range ξ ⟨hξ.1, hξ.1⟩⟩
  obtain ⟨τ, hτ⟩ := exists_isLieAbelian_fixedLie hH (Commute.one_right y)
    (map_one (torusPoints (R := ℂ) φ) ▸ isSemisimple_adjoint_torusPoints 1) hφ'
  rw [one_mul] at hτ
  set x := torusPoints φ τ
  -- the maximal torus of the regular point
  obtain ⟨X', _, _, _, φ', hx⟩ := exists_isFixedTorus hH (Commute.refl x)
    (isSemisimple_adjoint_torusPoints τ) (isSemisimple_adjoint_torusPoints τ)
  have hφx : ∀ v, PointDerivation.map φ v ∈ fixedLie x x := fun v ↦
    ⟨adjoint_comp_map_eq_self τ.hom v, adjoint_comp_map_eq_self τ.hom v⟩
  have hx' : ∀ ξ ∈ fixedLie x x, ξ ∈ (PointDerivation.map φ').range := fun ξ hξ ↦
    hx.mem_range ξ hξ fun v ↦ congrArg Subtype.val
      (LieModule.IsTrivial.trivial (⟨_, hx.map_mem v⟩ : fixedLie x x) (⟨ξ, hξ⟩ : fixedLie x x))
  have h0 : ∀ ξ ∈ FDComod.weightSpace φ (adjointComodule ℂ H) 0,
      ξ ∈ (PointDerivation.map φ').range := fun ξ hξ ↦
    hx' ξ ⟨adjoint_torusPoints_of_mem_zero hξ τ, adjoint_torusPoints_of_mem_zero hξ τ⟩
  obtain ⟨g, hg⟩ := exists_adjoint_map_mem_range F hH (φ := φ') ⟨hx.surjective,
    fun v ↦ ⟨PointDerivation.adjoint_one _, PointDerivation.adjoint_one _⟩, fun ξ _ h ↦
      h0 ξ (mem_weightSpace_adjointComodule_iff.2 fun l ↦ by
        obtain ⟨w, hw⟩ := hx' _ (hφx (torusVector ℂ X l))
        rw [map_zero, zero_smul, ← map_torusVector, ← hw]
        exact h w)⟩
  -- a vector of the first torus that separates its weights
  obtain ⟨ψ, hψ⟩ := GroupRing.exists_injOn_addMonoidHom
    (insert 0 (FDComod.finite_setOf_weightSpace_ne_bot φ (adjointComodule ℂ H)).toFinset)
  let l : X →+ ℂ := (Int.castAddHom ℂ).comp ψ
  obtain ⟨w, hw⟩ := hx' _ (hφx (torusVector ℂ X l))
  obtain ⟨t, ht⟩ := hg w
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  have h2 : PointDerivation.map φ₀ t = ρ g (torusLie φ l) :=
    ht.trans (congrArg (ρ g) (hw.trans (map_torusVector φ l)))
  refine ⟨g, exists_eq_torusPoints F (x := t) (fun i ↦ ?_) ?_⟩
  · -- a root vector, moved back, has an integral weight
    set e := ρ g⁻¹ (F.rootVec i)
    have he : ρ g e = F.rootVec i := Representation.self_inv_apply ρ g _
    have h3 : ⁅torusLie φ l, e⁆ = characterDifferential (R.root i) t • e := by
      have h5 := PointDerivation.adjoint_bracket g.hom (torusLie φ l) e
      change ρ g _ = ⁅ρ g _, ρ g _⁆ at h5
      rw [← h2, he, F.lie_map_rootVec, ← he, ← map_smul] at h5
      exact (Representation.inv_self_apply ρ g _).symm.trans ((congrArg (ρ g⁻¹) h5).trans
        (Representation.inv_self_apply ρ g _))
    have h4 := SatakeTheory.mem_iSup_weightSpace_of_lieAction_eq φ (adjointComodule ℂ H)
      ((lieAction_adjointComodule _ _).trans h3)
    obtain ⟨χ, hχ⟩ : ∃ χ, l χ = characterDifferential (R.root i) t := by
      by_contra! h
      refine F.rootVec_ne_zero i (he.symm.trans ((congrArg (ρ g) ?_).trans (map_zero _)))
      exact (Submodule.mem_bot ℂ).1 ((iSup₂_le fun χ hχ ↦ (h χ hχ).elim :
        _ ≤ (⊥ : Submodule ℂ (adjointComodule ℂ H))) h4)
    refine ⟨ψ χ, fun hχ0 ↦ ?_, hχ.symm⟩
    -- a root vector of weight zero would lie in the torus
    obtain ⟨w', hw'⟩ := h0 e ((iSup₂_le fun χ' hχ' ↦ (by
      by_cases hb : FDComod.weightSpace φ (adjointComodule ℂ H) χ' = ⊥
      · exact hb.trans_le bot_le
      · have h5 : (ψ χ' : ℂ) = ψ χ := hχ'.trans hχ.symm
        rw [hψ (Finset.mem_coe.2 (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hb)))
          (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
          ((Int.cast_injective h5).trans (hχ0.trans (map_zero ψ).symm))]) :
      _ ≤ FDComod.weightSpace φ (adjointComodule ℂ H) 0) h4)
    obtain ⟨t', ht'⟩ := hg w'
    have h7 : PointDerivation.map φ₀ t' = F.rootVec i :=
      (ht'.trans (congrArg (ρ g) hw')).trans he
    have h8 := F.lie_map_rootVec (torusVector ℂ Λ (corootMap ℂ R i)) i
    rw [characterDifferential_root_coroot, ← h7, lie_map_map, h7] at h8
    exact F.rootVec_ne_zero i ((smul_eq_zero.1 h8.symm).resolve_left two_ne_zero)
  · change ρ (g * y * g⁻¹) _ = _
    rw [h2, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    exact congrArg (ρ g) (map_torusVector φ l ▸ (hφ.map_mem _).1)

end StatementNotions.CommutingPairs

end
