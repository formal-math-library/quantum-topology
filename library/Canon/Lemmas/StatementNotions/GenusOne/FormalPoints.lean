/-
Points near a tuple of points of an affine group.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Lemmas.RingTheory.CompletionPoints

/-!
# Points near a tuple of points

Let `χ` be a tuple of complex points of an affine group with noetherian functions.  Homomorphisms
from the completion of the functions on tuples at `χ` to a complete algebra are the tuples of
points that reduce to `χ`.

## Main definitions

* `StatementNotions.GenusOne.FormalRing`: the completion.
* `StatementNotions.GenusOne.formalPoint`: its tautological points.

## Main results

* `StatementNotions.GenusOne.existsUnique_map_formalPoint`: homomorphisms from the completion.
* `StatementNotions.GenusOne.exists_residue`: the completion is a local algebra.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- Maps out of the functions on tuples of points agree when they agree on the tautological
points. -/
theorem framedRing_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B] {φ ψ : FramedRing H g →ₐ[ℂ] B}
    (h : ∀ i, Points.map φ (universalPoint H g i) = Points.map ψ (universalPoint H g i)) : φ = ψ :=
  PiTensorProduct.algHom_ext fun i ↦ congrArg Points.hom (h i)

variable (χ : FramedRing H g →ₐ[ℂ] ℂ)

/-- The completion of the functions on tuples of points at a tuple of complex points. -/
abbrev FormalRing : Type :=
  AdicCompletion (RingHom.ker χ) (FramedRing H g)

/-- The tautological points with values in the completion. -/
def formalPoint (i : Loops g) : Points ℂ H (FormalRing χ) :=
  Points.map (IsScalarTower.toAlgHom ℂ _ _) (universalPoint H g i)

variable {χ} [IsNoetherianRing (FramedRing H g)]

/-- **Points near a tuple of points**: the homomorphisms from the completion to a complete algebra
are the tuples of points that reduce to the given one. -/
theorem existsUnique_map_formalPoint {T : Type*} [CommRing T] [Algebra ℂ T] {I : Ideal T}
    [IsAdicComplete I T] {x : Loops g → Points ℂ H T}
    (hx : ∀ i, Points.map (Ideal.Quotient.mkₐ ℂ I) (x i) =
      Points.map ((Algebra.ofId ℂ (T ⧸ I)).comp χ) (universalPoint H g i)) :
    ∃! F : FormalRing χ →ₐ[ℂ] T, ∀ i, Points.map F (formalPoint χ i) = x i := by
  have h1 : (Ideal.Quotient.mkₐ ℂ I).comp (framedLift x) = (Algebra.ofId ℂ (T ⧸ I)).comp χ :=
    framedRing_algHom_ext fun i ↦ by rw [Points.map_comp, map_framedLift_universalPoint, hx]
  obtain ⟨F, hF, hF'⟩ := AdicCompletion.existsUnique_algHom (χ := χ) (I := I) (f := framedLift x)
    fun a ha ↦ by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      refine (DFunLike.congr_fun h1 a).trans ?_
      rw [AlgHom.comp_apply, show χ a = 0 from ha, map_zero]
  have h2 (F : FormalRing χ →ₐ[ℂ] T) :
      (∀ i, Points.map F (formalPoint χ i) = x i) ↔ ∀ a, F (algebraMap _ _ a) = framedLift x a := by
    refine ⟨fun h ↦ DFunLike.congr_fun (framedRing_algHom_ext (φ := F.comp
      (IsScalarTower.toAlgHom ℂ _ _)) fun i ↦ ?_), fun h i ↦ ?_⟩
    · rw [map_framedLift_universalPoint, ← h]
      rfl
    · rw [← map_framedLift_universalPoint x i]
      exact Points.ext fun f ↦ h _
  exact ⟨F, (h2 F).2 hF, fun F' h ↦ hF' F' ((h2 F').1 h)⟩

variable (χ) in
/-- The completion is a noetherian local algebra with one complex point. -/
theorem exists_residue : IsNoetherianRing (FormalRing χ) ∧ IsLocalRing (FormalRing χ) ∧
    ∃ e : FormalRing χ →ₐ[ℂ] ℂ, (∀ i, Points.map e (formalPoint χ i) =
        Points.map χ (universalPoint H g i)) ∧
      RingHom.ker e = (RingHom.ker χ).map (algebraMap _ (FormalRing χ)) ∧
      IsAdicComplete (RingHom.ker e) (FormalRing χ) ∧ ∀ e' : FormalRing χ →ₐ[ℂ] ℂ, e' = e := by
  have hfg : (RingHom.ker χ).FG := IsNoetherian.noetherian _
  have hmax (R : Type) [CommRing R] [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ) : (RingHom.ker e).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective e fun c ↦ ⟨algebraMap ℂ R c, e.commutes c⟩
  have := hmax _ χ
  have hM := AdicCompletion.isMaximal_map_of_le _ (RingHom.ker χ) le_rfl hfg
  have hc : IsAdicComplete ((RingHom.ker χ).map (algebraMap _ (FormalRing χ))) (FormalRing χ) :=
    AdicCompletion.isAdicComplete_self _ hfg
  have := isLocalRing_of_isAdicComplete_maximal
    ((RingHom.ker χ).map (algebraMap _ (FormalRing χ)))
  obtain ⟨e, he, -⟩ := AdicCompletion.existsUnique_algHom (χ := χ) (T := ℂ) (I := ⊥) (f := χ) le_rfl
  have hker (e' : FormalRing χ →ₐ[ℂ] ℂ) : RingHom.ker e' =
      (RingHom.ker χ).map (algebraMap _ (FormalRing χ)) :=
    (IsLocalRing.eq_maximalIdeal (hmax _ e')).trans (IsLocalRing.eq_maximalIdeal hM).symm
  refine ⟨AdicCompletion.isNoetherianRing _, this, e, fun i ↦ Points.ext fun f ↦ he _, hker e,
    hker e ▸ hc, fun e' ↦ AlgHom.ext fun s ↦ ?_⟩
  have h : s - algebraMap ℂ _ (e s) ∈ RingHom.ker e' := by
    rw [hker, ← hker e, RingHom.sub_mem_ker_iff]
    exact (e.commutes _).symm
  rw [RingHom.sub_mem_ker_iff] at h
  exact h.trans (e'.commutes _)

section Residue

variable {e : FormalRing χ →ₐ[ℂ] ℂ}

/-- Homomorphisms from the completion are known from their values at the tautological points. -/
theorem formalRing_algHom_ext
    (he : ∀ i, Points.map e (formalPoint χ i) = Points.map χ (universalPoint H g i))
    {T : Type*} [CommRing T] [Algebra ℂ T] (I : Ideal T) [IsAdicComplete I T]
    {F F' : FormalRing χ →ₐ[ℂ] T} (hF : RingHom.ker e ≤ I.comap F)
    (h : ∀ i, Points.map F (formalPoint χ i) = Points.map F' (formalPoint χ i)) : F = F' := by
  refine (existsUnique_map_formalPoint (I := I) (x := fun i ↦ Points.map F (formalPoint χ i))
    fun i ↦ ?_).unique (fun i ↦ rfl) fun i ↦ (h i).symm
  rw [Points.map_comp, ← he, ← Points.map_comp, ← Points.map_comp]
  refine congrArg (fun f ↦ Points.map f (formalPoint χ i)) (AlgHom.ext fun s ↦ ?_)
  have hs : s - algebraMap ℂ _ (e s) ∈ RingHom.ker e := by
    rw [RingHom.sub_mem_ker_iff]
    exact (e.commutes _).symm
  have h1 := hF hs
  rw [Ideal.mem_comap, map_sub, F.commutes] at h1
  exact Ideal.Quotient.eq.2 h1

/-- **Endomorphisms of the completion** are tuples of points that reduce to the given one. -/
theorem exists_map_formalPoint [IsAdicComplete (RingHom.ker e) (FormalRing χ)]
    {x : Loops g → Points ℂ H (FormalRing χ)}
    (hx : ∀ i, Points.map e (x i) = Points.map χ (universalPoint H g i)) :
    ∃ F : FormalRing χ →ₐ[ℂ] FormalRing χ, ∀ i, Points.map F (formalPoint χ i) = x i := by
  refine (existsUnique_map_formalPoint (I := RingHom.ker e) fun i ↦ ?_).exists
  rw [Points.map_comp, ← hx, ← Points.map_comp]
  refine congrArg (fun f ↦ Points.map f (x i)) (AlgHom.ext fun s ↦ Ideal.Quotient.eq.2 ?_)
  rw [RingHom.sub_mem_ker_iff]
  exact (e.commutes _).symm

end Residue

/-- **Krull's intersection theorem** for a quotient of a noetherian local ring. -/
theorem mem_of_forall_mem_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M J : Ideal R} (hM : M ≠ ⊤) {s : R} (h : ∀ n, s ∈ J ⊔ M ^ n) : s ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) M hM, Submodule.mem_iInf]
  intro n
  obtain ⟨j, hj, m, hm, rfl⟩ := Submodule.mem_sup.1 (h n)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, ← mul_one m]
  exact Submodule.smul_mem_smul (N := (⊤ : Submodule R (R ⧸ J))) hm (n := 1) trivial

end StatementNotions.GenusOne

end
