import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Canon.Lemmas.RefinedNotions.ModuleComparison.InitialCylinder
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionAdjunction
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.Family
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ModuleFamily

/-!
# Modules over dg algebras are modules over commutative algebras

Let `k` be a field of characteristic zero.  The derived categories of the modules over commutative
dg `k`-algebras, with their tensor products and base changes, are the infinity-categories of the
modules over the underlying commutative algebras in the complexes over `k`.

## Main results

* `RefinedNotions.exists_isEquivalenceOver_moduleFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace RefinedNotions

variable (k : Type u) [Field k] [CharZero k]

/-- Restriction of scalars gives Cartesian edges to single dg modules. -/
theorem exists_isCartesianEdge_moduleFamily (x : (moduleFamily k) _⦋0⦌) (f : (DGAlgebra k) _⦋1⦌)
    (hx : (moduleFamilyProj k).app _ x = ((DGAlgebra k).δ 0 f, NFin.pt 1)) :
    ∃ e : (moduleFamily k) _⦋1⦌, (moduleFamily k).δ 0 e = x ∧
      (moduleFamilyProj k).app _ e = (f, NFin.{u + 1}.σ 0 (NFin.pt 1)) ∧
      SSet.IsCartesianEdge (moduleFamilyProj k) e := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 1 f)
  obtain ⟨T, hT⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 0 f)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (Edge.mk f hR.symm hT.symm)
  rw [← hT] at hx
  let d : (moduleCategory T) _⦋0⦌ := ⟨⟨x, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hx)⟩,
    (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hx)⟩
  obtain ⟨e, h₁, h₂, h₀, h, -⟩ := exists_cartesianEdge_moduleCategory φ d
  exact ⟨e, h₀, Prod.ext (h₁.trans hφ) h₂, h⟩

/-- **The projection formula for dg modules** over every map of dg algebras. -/
theorem hasProjectionFormula_moduleFamilyProj {R T : (DGAlgebra k) _⦋0⦌} (f : Edge R T) :
    HasProjectionFormula (moduleFamilyProj k) f.edge := by
  have := quasicategory_dgAlgebra k
  have hp := SatakeTheory.isModuleFamily_moduleFamilyProj k
  refine hasProjectionFormula_of_adjunction hp.family f (fun x hx =>
    exists_isCartesianEdge_moduleFamily k x f.edge (by rw [hx, f.tgt_eq])) fun F hF G adj => ?_
  have hP (s : (DGAlgebra k) _⦋0⦌) : IsPresentablySymmetricMonoidal.{u}
      ⟨_, familyFibreProj (moduleFamilyProj k) s, hp.family.2 s⟩ :=
    have := (hp.compactlyGenerated s).1
    isPresentablySymmetricMonoidal_of_compatible _ (hp.compactlyGenerated s).isPresentable
      (hp.tensor s)
  have hd (s : (DGAlgebra k) _⦋0⦌)
      (x : (underlying (familyFibreProj (moduleFamilyProj k) s) : SSet.{u + 1}) _⦋0⦌)
      (hx : IsDualisable (familyFibreProj (moduleFamilyProj k) s) x) :
      SSet.IsCardinalCompact (ℵ₀ : Cardinal.{u}) x := by
    have := (hp.compactlyGenerated s).1
    refine Operators.isCardinalCompact_of_isDualisable (hP s) (fun z hz => ?_) hx
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
    exact Operators.isCardinalCompact_of_isUnitObject_of_isUnitObject
      (isUnitObject_unitObject R _) hz (isCardinalCompact_unitObject R)
  exact Operators.satisfiesProjectionFormula_of_perfect hF (hp.compactlyGenerated R)
    (fun x => ⟨hp.dualisable R x, hd R x⟩) (hp.compactlyGenerated T) (hd T) (hp.stable R)
    (hp.stable T) adj (hP R) (hP T)

/-- **Modules over commutative dg algebras are modules over commutative algebras** in the complexes
over `k` with their tensor product: restriction of scalars to `k` sends a dg algebra `R` to a
commutative algebra `Φ R` and a tuple `x` of modules over `R` to one `Ψ x` of modules over `Φ R`,
and this identifies the family of dg modules, with its tensor products and base changes, with the
pullback along `Φ` of the family of all modules over commutative algebras. -/
theorem exists_isEquivalenceOver_moduleFamily :
    ∃ (Φ : DGAlgebra k ⟶ InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k))
      (Ψ : moduleFamily k ⟶ commutativeModules (vectProj k))
      (h : Ψ ≫ commutativeModules.proj (vectProj k) = moduleFamilyProj k ≫ Φ ▷ NFin.{u + 1}),
      -- the family is the pullback of `Mod(C)^⊗ ⟶ CAlg(C) × N(Fin_*)` along `Φ × id`
      IsEquivalenceOver (moduleFamilyProj k)
        (pullback.snd (commutativeModules.proj (vectProj k)) (Φ ▷ NFin.{u + 1}))
        (pullback.lift Ψ (moduleFamilyProj k) h) ∧
      -- the underlying complex of `Ψ x` is the restriction of scalars of `x`
      (∀ x : (moduleFamily k) _⦋0⦌, ∃ e : Edge
          ((commutativeModules.forget (vectProj k)).app _ (Ψ.app _ x)).1 x,
        SSet.IsCartesianEdge (moduleFamilyProj k) e.edge ∧
          ((moduleFamilyProj k).app _ e.edge).2 =
            NFin.{u + 1}.σ 0 ((moduleFamilyProj k).app _ x).2) ∧
      -- the algebra `Φ R` is the restriction of scalars of the unit algebra of the `R`-modules
      ∀ R : (DGAlgebra k) _⦋0⦌, ∃ H : NFin.{u + 1} ⊗ Δ[1] ⟶ moduleFamily k,
        H ≫ moduleFamilyProj k ≫ snd _ _ = fst _ _ ∧
        ι₀ ≫ H = algebraSection (vectProj k) (Φ.app _ R) ≫
          (DerivedGeometry.Mod (algebraVertex (groundSemifree k))).ι ∧
        ι₁ ≫ H ≫ moduleFamilyProj k = lift (SSet.const R) (𝟙 _) ∧
        (∀ e, IsCoCartesianEdge (moduleFamilyProj k) ((ι₁ ≫ H).app (op ⦋1⦌) e)) ∧
        ∀ n : NFin.{u + 1} _⦋0⦌, SSet.IsCartesianEdge (moduleFamilyProj k)
          (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ H)) := by
  have := quasicategory_dgAlgebra k
  have hp := SatakeTheory.isModuleFamily_moduleFamilyProj k
  refine exists_isEquivalenceOver_modules hp.family (isStronglyInitial_groundSemifree k)
    (simplicialNerve_cylinder_ext_of_start (C := (semifreeAlgebras k).Obj)
      (i := groundSemifree k) (fun T d => ?_) rfl)
    (fun s => hp.tensor s _ (small_NDelta_obj 1)) (exists_isCartesianEdge_moduleFamily k)
    (hasProjectionFormula_moduleFamilyProj k) fun f h₀ h => ?_
  · exact (uniqueMapsOfScalars (R := groundAlgebra k) T Function.bijective_id d).instSubsingleton
  · obtain ⟨F, G, hF, hA, hG, hGc⟩ := hp.adjunction f h₀ h
    exact ⟨F, G, hF, hA, hG _ (small_NDelta_obj 1), hGc⟩

end RefinedNotions
