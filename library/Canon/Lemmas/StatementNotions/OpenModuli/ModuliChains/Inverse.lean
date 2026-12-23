/-
Chains on moduli spaces as chains on classes of families, as a functor.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison

/-!
# From chains on moduli spaces to chains on classes

The category of chains on the moduli spaces of surfaces maps isomorphically to the category of
chains on the oriented simplicial sets of classes of families.  Its symmetries are strips, so each
object has finitely many of them and modules on the category have flat resolutions.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.toClasses`: the functor, with its `toClassesSplitting`.
-/

open CategoryTheory ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

open SurfaceChains OrientedCategory DerivedExtension

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The functor from the chains on moduli spaces to the chains on classes of families. -/
def toClasses : DGSymmetricMonoidalFunctor K (ModuliChains K d L)
    (ChainCategory (surfaceCategory L) K d) where
  obj X := ⟨X.boundary⟩
  map {X Y} := equiv K d X.boundary Y.boundary
  map_id X := equiv_strips (α := X.boundary) (β := X.boundary) (.refl _)
  map_comp {X Y Z} f g := equiv_comp (α := X.boundary) (β := Y.boundary) (γ := Z.boundary) g f
  map_add {X Y} := map_add (equiv K d X.boundary Y.boundary)
  map_smul {X Y} := map_smul (equiv K d X.boundary Y.boundary)
  map_mem hf := mem_ofDegree_iff.1 hf
  map_d {X Y} f := equiv_boundary (α := X.boundary) (β := Y.boundary) f
  μ X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ChainCategory (surfaceCategory L) K d)
  μ_mem _ _ := (closedDegZero (R := K) (ChainCategory (surfaceCategory L) K d)).id_mem _
  μ_natural {X X' Y Y'} f g := comp_id_eq_id_comp (C := ChainCategory (surfaceCategory L) K d)
    ⟨X.boundary.union Y.boundary⟩ ⟨X'.boundary.union Y'.boundary⟩
    (equiv_union (α := X.boundary) (α' := X'.boundary) (β := Y.boundary) (β' := Y'.boundary) f g)
  associativity X Y Z := tensorHom_id_comp_eq (C := ChainCategory (surfaceCategory L) K d)
    ⟨X.boundary⟩ ⟨Y.boundary⟩ ⟨Z.boundary⟩ (equiv_strips (α := (X.boundary.union Y.boundary).union
      Z.boundary) (β := X.boundary.union (Y.boundary.union Z.boundary)) (.assoc _ _ _))
  symmetry X Y := comp_id_eq_id_comp (C := ChainCategory (surfaceCategory L) K d)
    ⟨X.boundary.union Y.boundary⟩ ⟨Y.boundary.union X.boundary⟩
    (equiv_strips (α := X.boundary.union Y.boundary) (β := Y.boundary.union X.boundary) (.swap _ _))

/-- The comparison maps of the functor are identities. -/
def toClassesSplitting : DerivedExtension.Splitting (toClasses K d L) where
  ν X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ChainCategory (surfaceCategory L) K d)
  ν_mem _ _ := (closedDegZero (R := K) (ChainCategory (surfaceCategory L) K d)).id_mem _
  μ_ν _ _ := Category.comp_id _
  ν_μ _ _ := Category.comp_id _

theorem surjective_toClasses_obj : Function.Surjective (toClasses K d L).obj :=
  fun X => ⟨⟨X.boundary⟩, rfl⟩

theorem isQuasiFullyFaithful_toClasses : IsQuasiFullyFaithful (toClasses K d L) := fun X Y =>
  IsHomologyIso.of_bijective (LinearMap.ext fun f => equiv_boundary f)
    (equiv K d X.boundary Y.boundary).bijective

variable {K d L}

/-- A symmetry of the chains on moduli spaces consists of strips. -/
theorem exists_strips {X Y : ModuliChains K d L} {φ : X ⟶ Y} (h : Symm φ) :
    ∃ e : BoundaryIso X.boundary.1 Y.boundary.1, φ = strips K d e := by
  induction h with
  | id X => exact ⟨.refl _, rfl⟩
  | comp _ _ ih ih' =>
    obtain ⟨e, rfl⟩ := ih
    obtain ⟨f, rfl⟩ := ih'
    exact ⟨e.trans f, strips_comp_strips e f⟩
  | assoc X Y Z => exact ⟨.assoc X.boundary.1 Y.boundary.1 Z.boundary.1, rfl⟩
  | assoc_inv X Y Z => exact ⟨(BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1).symm, rfl⟩
  | braid X Y => exact ⟨.swap X.boundary.1 Y.boundary.1, rfl⟩
  | whiskerRight Z _ ih =>
    obtain ⟨e, rfl⟩ := ih
    exact ⟨e.union (.refl _), union_strips _ _⟩
  | whiskerLeft Z _ ih =>
    obtain ⟨e, rfl⟩ := ih
    exact ⟨(BoundaryIso.refl _).union e, union_strips _ _⟩

instance : HasFiniteSymm K (ModuliChains K d L) where
  finite X := by
    refine Finite.of_injective (fun p : Σ Y, {φ : X ⟶ Y // Symm φ} =>
      (⟨p.1.boundary.1, (exists_strips p.2.2).choose⟩ : Σ β, BoundaryIso X.boundary.1 β)) ?_
    rintro ⟨⟨β⟩, φ, hφ⟩ ⟨⟨β'⟩, φ', hφ'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    obtain rfl : β = β' := Subtype.ext h₁
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    exact (exists_strips hφ).choose_spec.trans
      ((congrArg _ (eq_of_heq h₂)).trans (exists_strips hφ').choose_spec.symm)

end StatementNotions.OpenModuli.ModuliChains
