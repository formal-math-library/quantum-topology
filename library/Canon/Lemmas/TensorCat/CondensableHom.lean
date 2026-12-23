import Canon.Lemmas.Ostrik.RigidAlgebra.RestrictAlong
import Canon.Lemmas.Ostrik.RigidAlgebra.RightModules
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# Morphisms out of a connected étale algebra

* `TensorCat.IsCondensable.mono_of_isMonHom`: a morphism of algebras out of a connected étale
  algebra of a braided fusion category into an algebra with non-zero unit is a monomorphism.
* `TensorCat.isIso_of_mono_of_FPdim_eq`: a monomorphism between objects of equal
  Frobenius–Perron dimension is an isomorphism.
* `TensorCat.IsCondensable.isIso_of_isMonHom_of_FPdim_eq`: hence a morphism of connected étale
  algebras of equal dimension is an isomorphism.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- A monomorphism between objects of a fusion category of the same Frobenius–Perron dimension is
an isomorphism. -/
theorem isIso_of_mono_of_FPdim_eq {X Y : C} (f : X ⟶ Y) [Mono f] (h : FPdim X = FPdim Y) :
    IsIso f := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hT : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      inferInstance inferInstance
  have hz : IsZero (cokernel f) := by
    by_contra hz
    have h1 := FrobeniusPerron.FPdim_shortExact k hT
    change FPdim Y = FPdim X + FPdim (cokernel f) at h1
    have h2 := FrobeniusPerron.one_le_FPdim k (cokernel f) hz
    linarith
  have : Epi f := Preadditive.epi_of_cokernel_zero (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi f

variable [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace IsCondensable

variable {k} {A B : C} [MonObj A] [MonObj B]

/-- A morphism of algebras out of a connected étale algebra into an algebra with non-zero unit is
a monomorphism: it is a non-zero morphism out of the regular module, which is simple. -/
theorem mono_of_isMonHom (hA : IsCondensable k A) (f : A ⟶ B) [IsMonHom f] (hB : η[B] ≠ 0) :
    Mono f := by
  obtain ⟨hfa, hss⟩ := RightMod.isFiniteAbelian_and_isSemisimple k hA
  have := RightMod.simple_regular (A := A) hA.2.2
  let F : RightMod.regular A ⟶ (RightMod.restrictAlong f).obj (RightMod.regular B) :=
    ⟨f, by
      change μ[A] ≫ f = f ▷ A ≫ B ◁ f ≫ μ[B]
      rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]⟩
  have hF : F ≠ 0 := fun h => hB <| by
    have h' : f = 0 := congrArg Subtype.val h
    have h'' : η[A] ≫ f = η[B] := IsMonHom.one_hom f
    rw [h', comp_zero] at h''
    exact h''.symm
  have := IsLocallyFinite.hasKernels k (RightMod A)
  have : Mono F := mono_of_nonzero_from_simple hF
  refine ⟨fun {X} g h hgh => ?_⟩
  have hfree : RightMod.freeDesc (RightMod.regular A) g =
      RightMod.freeDesc (RightMod.regular A) h := by
    refine (cancel_mono F).1 (RightMod.hom_ext ?_)
    change (g ▷ A ≫ μ[A]) ≫ f = (h ▷ A ≫ μ[A]) ≫ f
    simp only [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      ← comp_whiskerRight_assoc]
    rw [hgh]
  have h₀ : g ▷ A ≫ μ[A] = h ▷ A ≫ μ[A] := congrArg Subtype.val hfree
  have hg := RightMod.unit_whiskerRight_act (RightMod.regular A) g
  have hh := RightMod.unit_whiskerRight_act (RightMod.regular A) h
  exact hg.symm.trans ((congrArg (FreeMod.unit A X ≫ ·) h₀).trans hh)

/-- A morphism of connected étale algebras of the same Frobenius–Perron dimension is an
isomorphism. -/
theorem isIso_of_isMonHom_of_FPdim_eq (hA : IsCondensable k A) (hB : IsCondensable k B)
    (f : A ⟶ B) [IsMonHom f] (h : FPdim A = FPdim B) : IsIso f := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) B
  have : Mono f := hA.mono_of_isMonHom f fun h0 => by
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (hB.2.2 ▸ Nat.one_pos :
      0 < Module.finrank k (𝟙_ C ⟶ B))
    refine hv ?_
    calc v = v ≫ (ρ_ B).inv ≫ B ◁ η[B] ≫ μ[B] := by simp
      _ = 0 := by rw [h0, MonoidalPreadditive.whiskerLeft_zero]; simp
  exact isIso_of_mono_of_FPdim_eq k f h

end IsCondensable

end TensorCat
