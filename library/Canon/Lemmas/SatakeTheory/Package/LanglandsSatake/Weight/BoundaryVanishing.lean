import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundarySplitting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundarySucc
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.SliceExtension

/-!
# Vanishing one degree beyond the strict bound without extensions by boundary modules

When `IC_m` has no extensions by holonomic modules on the boundary of its cell, the extensions by
the delta modules of the zero sections of the slices at smaller coweights split, and the extensions
by `O` with supports in the boundary strata vanish one degree beyond the strict bound.

## Main results

* `LanglandsSatake.vanishBelow_boundary_stratum_of_subsingleton_ext`: the vanishing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  SatakePackage.Semipurity Abelian TopologicalSpace Topology LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- When the extensions of the sections on a slice chart by the delta module of the orbit split,
the modules along the slice split. -/
theorem sliceSplits_of_split {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U)
    {d p : ℕ} (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))
    (A : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hsplit : ∀ (E : Type u) [AddCommGroup E] [Module (differentialOperatorsOn X U) E]
      (q : E →ₗ[differentialOperatorsOn X U] sectionsModule X A U), Function.Surjective q →
        Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU (sliceCoordinates e)
          (Set.range fun l => finSumFinEquiv (Sum.inr l))) ≃ₗ[differentialOperatorsOn X U]
            LinearMap.ker q) →
          ∃ t : sectionsModule X A U →ₗ[differentialOperatorsOn X U] E, q ∘ₗ t = LinearMap.id) :
    SliceSplits hU e A := by
  intro r s hgen hkill
  let : Module (WeylAlgebra k (Fin p)) (sectionsModule X A U) :=
    Module.compHom (sectionsModule X A U) (sliceWeylHom e hU).toRingHom
  intro E _ _ q hq hN
  let M₀ := Submodule.span (WeylAlgebra k (Fin p)) (Set.range s)
  have : Module.Finite (WeylAlgebra k (Fin p)) M₀ :=
    Module.Finite.span_of_finite _ (Set.finite_range s)
  let ι : M₀ →+ sectionsModule X A U := M₀.subtype.toAddMonoidHom
  refine exists_section_of_slice_chart (M := A) (M₀ := M₀) hU e hgen hsplit ι
    M₀.injective_subtype ?_ ?_ ?_ E q hq hN
  · exact fun _ _ => rfl
  · exact fun a x => sliceField_smul_span_eq_zero hU e hkill a x.2
  · exact fun i => ⟨⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} {ν : X →+ ℤ}

omit hG [ConnectedSpace (PrimeSpectrum H)] in
/-- Without extensions by holonomic modules on `C`, the modules along the slices with zero
section inside `C` split. -/
theorem cellSliceSplits_of_subsingleton_ext (hA : IsHolonomicDModule A)
    {C : Set (ρ.latticeAmbient N k).left} (hC : IsClosed C)
    (hext : ∀ Q, IsHolonomicDModule Q → IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ →
      Subsingleton (Ext.{u} A Q 1)) :
    CellSliceSplits P ρ ν C A := zeta% clean% by
  intro F d p e hσ
  refine sliceSplits_of_split _ e A fun E _ _ q' hq' hi => ?_
  obtain ⟨i⟩ := hi
  refine exists_rightInverse_of_delta_kernel _ _ _ hA (fun y hy hyC => ?_) hext q' hq' i.symm
  by_contra h
  refine hyC (hσ y hy fun l hl => h ⟨_, ⟨l, rfl⟩, ?_⟩)
  beta_reduce
  rwa [sliceCoordinates_coord]

/-- **Vanishing one degree beyond the strict bound on every boundary stratum**, when `IC_m` has no
extensions by holonomic modules on the boundary of its cell. -/
theorem vanishBelow_boundary_stratum_of_subsingleton_ext {m l : X →+ ℤ} (hm : P.IsDominant m)
    (hA : ρ.IsIntersectionCohomology P N m A)
    (hext : ∀ Q, IsHolonomicDModule Q → IsZeroOn Q
      ⟨(closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m))ᶜ,
        isClosed_closure.isOpen_compl⟩ → Subsingleton (Ext.{u} A Q 1))
    (hν : P.IsDominant ν) (hle : P.DominanceLE ν m) (hne : ν ≠ m) (n q : ℕ)
    (hq : (q : ℤ) = n - l P.twoRho) (Y : Set (ρ.latticeAmbient N k).left) (hY : IsLocallyClosed Y)
    (hsub : Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
      (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν)) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 2) Y :=
  vanishBelow_boundary_stratum_succ hG P ρ hm hA hν hle hne hq
    (cellSliceSplits_of_subsingleton_ext P ρ hA.2.isHolonomic isClosed_closure hext) hY hsub

end SatakePackage.LanglandsSatake

end
