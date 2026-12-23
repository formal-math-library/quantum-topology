/-
Roots of infinitesimal automorphisms on associated bundles over a divisor.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact

/-!
# Roots on associated bundles over a divisor

If an infinitesimal automorphism of the torsor at a rational point of the parameters acts with
integral generalised eigenvalues on the sections of an associated bundle over the overlap of the
charts, then an element of the Atiyah algebra over it has the same roots on the restriction of the
bundle to a divisor, modulo the maximal ideal of the point.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.applyRoots_evalModule₀_mem`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

open Point

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- A section over a divisor that vanishes at a rational point of the parameters lies in the ideal
of the point times the sections. -/
theorem EvalModule.mem_ker_smul_top {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] {z : R →ₐ[k] k} {P : AffineTorsor k H (R ⊗[k] A)}
    {F : AffineTorsor k H (k ⊗[k] A)}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map z (AlgHom.id k A)) P F)
    (hc : FDComod.IsComatrix (k := k) c) {I : Ideal A} {e : EvalModule P c I}
    (he : EvalModule.map g e = 0) :
    e ∈ (RingHom.ker z • ⊤ : Submodule R (EvalModule P c I)) := by
  let : Algebra R k := z.toRingHom.toAlgebra
  have : IsScalarTower k R k := IsScalarTower.of_algHom z
  obtain ⟨φ, hφ⟩ := EvalModule.exists_baseChangeEquiv (R' := k) (g : AffineTorsor.Hom
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R k) (AlgHom.id k A)) P F) hc I
  have h₁ : (1 : k) ⊗ₜ[R] e = 0 :=
    φ.injective (by rw [hφ, map_zero]; exact (one_smul k _).trans he)
  let ε : (R ⧸ RingHom.ker (Algebra.ofId R k)) ≃ₐ[R] k :=
    Ideal.quotientKerAlgEquivOfSurjective fun t ↦ ⟨algebraMap k R t, z.commutes t⟩
  have h₂ : (ε.toLinearEquiv.rTensor (EvalModule P c I)) (1 ⊗ₜ[R] e) =
      (ε.toLinearEquiv.rTensor (EvalModule P c I)) 0 :=
    (congrArg (· ⊗ₜ[R] e) (map_one ε)).trans (h₁.trans (map_zero _).symm)
  exact (LinearMap.ker_tensorProductMk (Q := EvalModule P c I)
    (I := RingHom.ker (Algebra.ofId R k))).le (LinearEquiv.injective _ h₂)

namespace FamilyDerivation

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {F : TwoChartTorsor H C k} {z : R →ₐ[k] k} {h : TwoChartTorsor.Hom z T F} {x : Atiyah T}
  {s : Atiyah F}

/-- **Roots on a bundle over a divisor** in the first chart are those on the sections over the
overlap of the charts. -/
theorem applyRoots_evalModule₀_mem (hc : FDComod.IsComatrix (k := k) c)
    (hx : ofSource h x = ofTarget h s) {l : List ℤ}
    (hl : ∀ v : F.P.rows c, applyRoots s.mapRows.toAddMonoidHom l v = 0) {I : Ideal C.A₀}
    (e : EvalModule T.P₀ c I) :
    applyRoots (lieHom (EvalModule T.P₀ c I) x) l e ∈
      (RingHom.ker z • ⊤ : Submodule R (EvalModule T.P₀ c I)) := by
  refine EvalModule.mem_ker_smul_top h.hom₀ hc ?_
  have hl₀ (v : F.P₀.rows c) :
      applyRoots s.isDerivation₀.mapRows.toAddMonoidHom l v = 0 := by
    have h₁ := map_applyRoots (T := s.isDerivation₀.mapRows.toAddMonoidHom)
      (T' := s.mapRows.toAddMonoidHom) (f := (F.ι₀.mapRows (c := c)).toAddMonoidHom)
      (fun w ↦ Subtype.ext (funext fun j ↦ (s.map_ι₀ _).symm)) l v
    exact Subtype.ext (funext fun j ↦ F.ι₀.injective (C.res₀_injective k)
      ((congrFun (congrArg Subtype.val (h₁.trans (hl _))) j).trans (map_zero _).symm))
  have h₂ := map_applyRoots (T := lieHom (EvalModule T.P₀ c I) x) (T' := s.eval₀)
    (f := (EvalModule.map h.hom₀).toAddMonoidHom)
    (fun w ↦ (ofSource_eval₀ x w).symm.trans ((congrArg (fun y ↦ y.eval₀ w) hx).trans
      (ofTarget_eval₀ s w))) l e
  refine h₂.trans ?_
  obtain ⟨v, hv⟩ := EvalModule.mk_surjective F.P₀ c I (EvalModule.map h.hom₀ e)
  have h₃ := map_applyRoots (T := s.isDerivation₀.mapRows.toAddMonoidHom) (T' := s.eval₀)
    (f := (EvalModule.mk F.P₀ c I).toAddMonoidHom) (fun _ ↦ rfl) l v
  exact (congrArg _ hv.symm).trans (h₃.symm.trans
    ((congrArg (EvalModule.mk F.P₀ c I) (hl₀ v)).trans (map_zero _)))

end FamilyDerivation

end SatakeTheory.CoarseFunctor
