import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.InvariantExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInvariant

/-!
# The extension of `IC_m` across the boundary of its cell

Let `D` be the complement of the closure of the boundary of a Schubert cell in an ambient variety.
The action and the projection of the jets are flat and open and pull the cell, hence `D`, back to
the same set, so the extension from `D` of `IC_m` is an object of the Satake category with `IC_m`.
If the objects at the levels are sums of modules `IC`, the unit into this extension has a
retraction, so the sections of `IC_m` are determined on `D`.

## Main results

* `LanglandsSatake.isSatakeModule_extendFromOpen`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  Opposite TopologicalSpace LanglandsStatement SatakePackage.LanglandsStatement

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG in
/-- **The extension of `IC_m` from the complement of the boundary of its cell** is an object of
the Satake category. -/
theorem isSatakeModule_extendFromOpen (hm : P.IsDominant m)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsIntersectionCohomology P N m M) :
    ρ.IsSatakeModule P N ((extendFromOpen
      ⟨(closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m))ᶜ,
        isClosed_closure.isOpen_compl⟩
      (differentialOperatorSheaf (ρ.latticeAmbient N k))).obj M) := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * N)
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := {}
  let D : (ρ.latticeAmbient N k).left.Opens :=
    ⟨(closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m))ᶜ,
      isClosed_closure.isOpen_compl⟩
  have : QuasiCompact D.ι := inferInstance
  have hS := MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hm hM
  obtain ⟨S, hS'⟩ := hS.2.1
  refine ⟨isHolonomicDModule_extendFromOpen D hS.1, ⟨S, fun V hV W hW => ?_⟩, ?_⟩
  · exact (⟨fun a b => Subsingleton.elim (h := hS' V hV (D ⊓ W) (inf_le_right.trans hW)) a b⟩ :
      Subsingleton (dSections M (D ⊓ W)))
  let K := JetAlgebra k H (2 * N)
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K)
  have : Smooth Z.hom := ρ.smooth_latticeAmbient_of_smooth N K
  let a := ρ.ambientAction (k := k) N
  let p := ρ.ambientProjection N K
  have : Smooth a.left := ρ.smooth_familyAction N _ fun j => ρ.jetMatrix_rightInverse j N
  have : Smooth p.left := ρ.smooth_projection N K
  have hcl : ∀ (f : Z ⟶ ρ.latticeAmbient N k) [Smooth f.left] (T : Set (ρ.latticeAmbient N k).left),
      closure (f.left ⁻¹' T) = f.left ⁻¹' closure T := fun f _ T =>
    (f.left.isOpenMap.preimage_closure_eq_closure_preimage f.left.continuous T).symm
  have hcell := ρ.preimage_ambientAction_schubertCell hG P (N := N) hm
  refine isInvariantAlong_extendFromOpen hS.1.isQuasicoherent D (Opens.ext ?_) hS.2.2
  refine congrArg compl ?_
  change a.left ⁻¹' closure _ = p.left ⁻¹' closure _
  rw [← hcl a, ← hcl p, Set.preimage_sdiff, Set.preimage_sdiff, ← hcl a, ← hcl p, hcell]

end SatakePackage.LanglandsSatake

end
