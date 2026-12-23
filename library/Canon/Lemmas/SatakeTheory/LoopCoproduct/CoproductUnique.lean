/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.PrimitiveClass.PrimitiveElements

/-!
# Coproducts of classes on the affine Grassmannian are unique

For a connected reductive group the cohomology ring of the affine Grassmannian acts faithfully on
the cohomology of the Satake category, so a class has at most one coproduct.

## Main results

* `SatakeTheory.injective_of_isActionOf`
* `SatakeTheory.IsCoproduct.unique`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra WithConv LanglandsSatake
  FurtherNotions.PrimitiveClass
open scoped DirectSum TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {O : Type u} [CommRing O] [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)]
  (hGd : IsReductive k O) {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd)
  {ρ : MatrixRealisation k H} {j : Fin ρ.count} (hj : ρ.IsAdjointRepresentation j)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hGd hdual hj hγ in
/-- **The classes on the affine Grassmannian of a reductive group act faithfully** on the cohomology
of the Satake category. -/
theorem injective_of_isActionOf {act : TotalCohomology ρ γ →ₗ[k]
      (ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ)}
    (hact : ∀ a x, IsActionOf ρ γ P.toBorelTorus x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x))) :
    Function.Injective act := by
  obtain ⟨_, -, _, _, -, hwtmon, hder, hswap, hpair⟩ :=
    exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨_, hbr, ⟨S, _, β, hS, hIC⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
    γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
    (hwtmon _ fun _ _ => rfl) hder hswap
  let _ : (ρ.cohomology P.toBorelTorus γ).Braided := { braided := hbr }
  obtain ⟨φ, hφ⟩ := exists_functionals hγ hact β
  have hinj : Function.Injective φ :=
    injective_functionals (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd hdual hγ
      (fun _ _ => rfl) hS (fun a x η hη A B => (hpair j a x η hη A B).1) hIC
      (reachesSchubert_add_of_isDual hG hGd hdual hj hγ) hact hφ
  refine fun y y' h => hinj (ofConv_injective (FDComod.act_injective fun V => ?_))
  rw [hφ, hφ, h]

include hG hGd hdual hj hγ in
/-- **A class on the affine Grassmannian of a reductive group has at most one coproduct.** -/
theorem IsCoproduct.unique [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    [(ρ.cohomology P.toBorelTorus γ).Monoidal] {y : TotalCohomology ρ γ}
    {t t' : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ}
    (h : IsCoproduct ρ γ P.toBorelTorus y t) (h' : IsCoproduct ρ γ P.toBorelTorus y t') :
    t = t' := by
  obtain ⟨-, act, hact, h⟩ := h
  obtain ⟨-, act', hact', h'⟩ := h'
  have h₀ (a : ℕ) (x : grassmannianCohomology ρ γ a) :
      act' (DirectSum.lof k ℕ _ a x) = act (DirectSum.lof k ℕ _ a x) :=
    ((isActionOf_iff _).1 (hact' a x)).unique hγ ((isActionOf_iff _).1 (hact a x))
  obtain rfl : act' = act := DirectSum.linearMap_ext k fun a => LinearMap.ext (h₀ a)
  let F := ρ.cohomology P.toBorelTorus γ
  let f (i : Σ A : ρ.SatakeCategory P.toBorelTorus, F.obj A × Module.Dual k (F.obj A)) :
      TotalCohomology ρ γ →ₗ[k] k := i.2.2 ∘ₗ cupWith act' i.2.1
  have hf (x : TotalCohomology ρ γ) (hx : ∀ i, f i x = 0) : x = 0 := by
    refine injective_of_isActionOf hG hGd hdual hj hγ hact (Eq.trans ?_ (map_zero act').symm)
    refine NatTrans.ext (funext fun A => ModuleCat.hom_ext (LinearMap.ext fun u => ?_))
    exact (Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => hx ⟨A, u, ξ⟩
  have hμ (A B : ρ.SatakeCategory P.toBorelTorus) :
      Function.Injective (Functor.LaxMonoidal.μ F A B).hom :=
    (ConcreteCategory.bijective_of_isIso (Functor.LaxMonoidal.μ F A B)).1
  refine eq_of_forall_map_eq (V := TotalCohomology ρ γ) (W := TotalCohomology ρ γ) hf hf
    fun i i' => ?_
  have e := hμ _ _ ((h i.1 i'.1 i.2.1 i'.2.1).symm.trans (h' i.1 i'.1 i.2.1 i'.2.1))
  rw [TensorProduct.map_comp, LinearMap.comp_apply, e]
  rfl

end SatakeTheory

end
