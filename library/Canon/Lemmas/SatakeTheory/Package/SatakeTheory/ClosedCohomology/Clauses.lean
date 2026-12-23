import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Primitive

/-!
# The clauses on primitive classes, in both descriptions

What geometric Satake says about the primitive classes on the affine Grassmannian and their images
in the Lie algebra of the dual group holds in one description of the cohomology of closed subsets
when it holds in the other.

## Main results

* `SatakeTheory.clauses_of_paired`
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  [(ρ.cohomology P γ).Monoidal] (hconv : ρ.IsConvolutionProduct P (fun A B => A ⊗ B))
  {A : Type v} [CommRing A] [HopfAlgebra k A] {S : FDComod k A ⥤ ρ.SatakeCategory P} [S.Monoidal]
  {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule} (hS : S.IsEquivalence)
  (hβ : β.hom.IsMonoidal)

include hG hγ hconv hS hβ

/-- Primitive classes with their images, in both descriptions. -/
theorem isPrimitiveClass_and_isLieAlgebraImage_iff {a : ℕ} {x : LevelClasses ρ a}
    {ξ : HopfAlgebra.PointDerivation k A} :
    IsPrimitiveClass ρ γ P x ∧ IsLieAlgebraImage ρ γ P S β x ξ ↔
      Paired.IsPrimitiveClass ρ γ P (pairedLevels ρ a x) ∧
        Paired.IsLieAlgebraImage ρ γ P S β (pairedLevels ρ a x) ξ := by
  rw [isLieAlgebraImage_iff hG hγ, isPrimitiveClass_iff hG hγ]
  tauto

/-- **The clauses on primitive classes from those in the other description.** -/
theorem clauses_of_paired {c : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    {e : HopfAlgebra.PointDerivation k A}
    (h₁ : ∃ x : Paired.LevelClasses ρ 2, Paired.IsPrimitiveClass ρ γ P x ∧
      Paired.IsActionOf ρ γ P x c ∧ Paired.IsLieAlgebraImage ρ γ P S β x e)
    (h₂ : (∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
        ∃ η, Paired.IsActionOf ρ γ P x η) ∧
      (∀ (a : ℕ) (x : Paired.LevelClasses ρ a), Paired.IsPrimitiveClass ρ γ P x →
        ∃ ξ, Paired.IsLieAlgebraImage ρ γ P S β x ξ) ∧
      (∀ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a)
          (ξ : ℕ → HopfAlgebra.PointDerivation k A),
        (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P (x a) ∧
          Paired.IsLieAlgebraImage ρ γ P S β (x a) (ξ a)) →
        ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
      ∀ ζ : HopfAlgebra.PointDerivation k A, ⁅ζ, e⁆ = 0 ↔
        ∃ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a)
          (ξ : ℕ → HopfAlgebra.PointDerivation k A),
          (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P (x a) ∧
            Paired.IsLieAlgebraImage ρ γ P S β (x a) (ξ a)) ∧
          ζ = ∑ a ∈ s, ξ a) :
    (∃ x : LevelClasses ρ 2, IsPrimitiveClass ρ γ P x ∧ IsActionOf ρ γ P x c ∧
      IsLieAlgebraImage ρ γ P S β x e) ∧
    (∀ (a : ℕ), ∀ x ∈ grassmannianCohomology ρ γ a, ∃ η, IsActionOf ρ γ P x η) ∧
    (∀ (a : ℕ) (x : LevelClasses ρ a), IsPrimitiveClass ρ γ P x →
      ∃ ξ, IsLieAlgebraImage ρ γ P S β x ξ) ∧
    (∀ (s : Finset ℕ) (x : ∀ a, LevelClasses ρ a) (ξ : ℕ → HopfAlgebra.PointDerivation k A),
      (∀ a ∈ s, IsPrimitiveClass ρ γ P (x a) ∧ IsLieAlgebraImage ρ γ P S β (x a) (ξ a)) →
      ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
    ∀ ζ : HopfAlgebra.PointDerivation k A, ⁅ζ, e⁆ = 0 ↔
      ∃ (s : Finset ℕ) (x : ∀ a, LevelClasses ρ a) (ξ : ℕ → HopfAlgebra.PointDerivation k A),
        (∀ a ∈ s, IsPrimitiveClass ρ γ P (x a) ∧ IsLieAlgebraImage ρ γ P S β (x a) (ξ a)) ∧
        ζ = ∑ a ∈ s, ξ a := by
  have iff := fun (a : ℕ) (x : LevelClasses ρ a) (ξ : HopfAlgebra.PointDerivation k A) =>
    isPrimitiveClass_and_isLieAlgebraImage_iff (x := x) (ξ := ξ) hG hγ hconv hS hβ
  obtain ⟨x, hx, hxc, hxe⟩ := h₁
  obtain ⟨hact, himage, hinj, hsurj⟩ := h₂
  refine ⟨?_, fun a x hx => ?_, fun a x hx => ?_, fun s x ξ h h0 a ha => ?_, fun ζ => ?_⟩
  · obtain ⟨y, rfl⟩ := (pairedLevels ρ 2).surjective x
    exact ⟨y, ((iff 2 y e).2 ⟨hx, hxe⟩).1, (isActionOf_iff P).2 hxc, ((iff 2 y e).2 ⟨hx, hxe⟩).2⟩
  · exact (hact a _ ((mem_grassmannianCohomology_iff hG P hγ).1 hx)).imp
      fun η => (isActionOf_iff P).2
  · have hx' := ((isPrimitiveClass_iff hG hγ).1 hx).2
    exact (himage a _ hx').imp fun ξ hξ => ((iff a x ξ).2 ⟨hx', hξ⟩).2
  · exact (pairedLevels ρ a).map_eq_zero_iff.1
      (hinj s (fun a => pairedLevels ρ a (x a)) ξ (fun a ha => (iff a _ _).1 (h a ha)) h0 a ha)
  · refine (hsurj ζ).trans (exists_congr fun s => ?_)
    refine (Equiv.piCongrRight fun a => (pairedLevels ρ a).toEquiv).surjective.exists.trans
      (exists_congr fun x => exists_congr fun ξ => and_congr_left' ?_)
    exact forall₂_congr fun a _ => (iff a (x a) (ξ a)).symm

end SatakePackage.SatakeTheory

end
