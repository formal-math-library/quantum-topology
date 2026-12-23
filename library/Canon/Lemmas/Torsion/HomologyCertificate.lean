/-
A basis of homology from cycles and functionals that kill boundaries.
-/
import Canon.Lemmas.Torsion.Bridge

/-!
# Homology bases from certificates

Cycles `z k` with functionals `φ k` on chains that vanish on boundaries, `φ k (z l) = δ`, such
that every cycle differs from `∑ φ k • z k` by a boundary, give a basis of homology.

* `Torsion.exists_basis_homology`: the basis.
* `Torsion.subsingleton_homology`: the case without cycles.
-/

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] (C : ChainComplex (ModuleCat.{v} F) ℕ) (i : ℕ)

/-- Cycles with dual functionals killing boundaries, spanning the cycles modulo boundaries,
represent a basis of homology. -/
theorem exists_basis_homology {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → C.cycles i)
    (φ : κ → C.X i →ₗ[F] F) (hbd : ∀ k x, φ k ((C.d (i + 1) i).hom x) = 0)
    (hdual : ∀ k l, φ k ((C.iCycles i).hom (z l)) = if k = l then 1 else 0)
    (hgen : ∀ y : C.cycles i, (C.iCycles i).hom y -
      ∑ k, φ k ((C.iCycles i).hom y) • (C.iCycles i).hom (z k) ∈
        LinearMap.range (C.d (i + 1) i).hom) :
    ∃ h : Module.Basis κ F (C.homology i), ∀ k, h k = (C.homologyπ i).hom (z k) := by
  have hli : LinearIndependent F fun k => (C.homologyπ i).hom (z k) := by
    refine Fintype.linearIndependent_iff.2 fun g hg l => ?_
    have h0 : (C.homologyπ i).hom (∑ k, g k • z k) = 0 := by simpa [map_sum] using hg
    obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff C i _).1 h0
    have := congrArg (φ l) hx
    rw [hbd, map_sum, map_sum] at this
    simpa [map_smul, hdual] using this.symm
  have hsp : ⊤ ≤ Submodule.span F (Set.range fun k => (C.homologyπ i).hom (z k)) := fun c _ => by
    obtain ⟨y, rfl⟩ := homologyπ_surjective C i c
    have h0 : (C.homologyπ i).hom (y - ∑ k, φ k ((C.iCycles i).hom y) • z k) = 0 := by
      refine (homologyπ_eq_zero_iff C i _).2 ?_
      simpa [map_sum] using hgen y
    rw [map_sub, sub_eq_zero, map_sum] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun k _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun k => Module.Basis.mk_apply hli hsp k⟩

/-- When every cycle is a boundary, the homology vanishes. -/
theorem subsingleton_homology (h : ∀ y : C.cycles i,
    (C.iCycles i).hom y ∈ LinearMap.range (C.d (i + 1) i).hom) :
    Subsingleton (C.homology i) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, rfl⟩ := homologyπ_surjective C i a
  obtain ⟨y', rfl⟩ := homologyπ_surjective C i b
  exact ((homologyπ_eq_zero_iff C i y).2 (h y)).trans
    ((homologyπ_eq_zero_iff C i y').2 (h y')).symm

end Torsion
