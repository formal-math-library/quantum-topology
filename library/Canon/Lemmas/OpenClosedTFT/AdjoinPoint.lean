/-
Adjoining a boundary condition supported at a point of the bulk spectrum.
-/
import Canon.Lemmas.OpenClosedTFT.SemisimpleBoundary
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Adjoining a point to a category of boundary conditions

A linear category is enlarged by one object with scalar endomorphisms and no morphisms to or from
the old objects.  When no old object is supported at the point `i` of the bulk spectrum, the new
object, with trace a square root of the weight of `i`, gives boundary conditions again; it is
isomorphic to no old object.

## Main statements

* `OpenClosedTFT.AdjoinPoint.boundaryHyp`: the enlarged category satisfies the axioms.
* `OpenClosedTFT.AdjoinPoint.isEmpty_iso`: the new object is isomorphic to no old one.
-/

open CategoryTheory Module

namespace OpenClosedTFT

universe u v w

variable (k : Type) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]

/-- The objects of `B` and one more, `none`. -/
structure AdjoinPoint (k : Type) (B : Type u) : Type u where
  /-- An old object, or `none` for the new one. -/
  val : Option B

namespace AdjoinPoint

variable {k B}

/-- The morphism spaces of the enlarged category. -/
abbrev Hom : AdjoinPoint k B → AdjoinPoint k B → Type v
  | ⟨some a⟩, ⟨some b⟩ => a ⟶ b
  | ⟨none⟩, ⟨none⟩ => ULift.{v} k
  | ⟨some _⟩, ⟨none⟩ => PUnit
  | ⟨none⟩, ⟨some _⟩ => PUnit

/-- The morphism spaces are abelian groups. -/
noncomputable instance addCommGroupHom : ∀ x y : AdjoinPoint k B, AddCommGroup (Hom x y)
  | ⟨some a⟩, ⟨some b⟩ => inferInstanceAs (AddCommGroup (a ⟶ b))
  | ⟨none⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup (ULift.{v} k))
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})
  | ⟨none⟩, ⟨some _⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})

/-- The morphism spaces are vector spaces. -/
noncomputable instance moduleHom : ∀ x y : AdjoinPoint k B, Module k (Hom x y)
  | ⟨some a⟩, ⟨some b⟩ => inferInstanceAs (Module k (a ⟶ b))
  | ⟨none⟩, ⟨none⟩ => inferInstanceAs (Module k (ULift.{v} k))
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (Module k PUnit.{v + 1})
  | ⟨none⟩, ⟨some _⟩ => inferInstanceAs (Module k PUnit.{v + 1})

/-- Composition: that of `B`, multiplication of scalars, and zero otherwise. -/
noncomputable def comp : ∀ {x y z : AdjoinPoint k B}, Hom x y → Hom y z → Hom x z
  | ⟨some _⟩, ⟨some _⟩, ⟨some _⟩, f, g => f ≫ g
  | ⟨none⟩, ⟨none⟩, ⟨none⟩, f, g => ⟨f.down * g.down⟩
  | _, _, _, _, _ => 0

/-- The identities. -/
def id : ∀ x : AdjoinPoint k B, Hom x x
  | ⟨some a⟩ => 𝟙 a
  | ⟨none⟩ => ⟨1⟩

/-- The enlarged category. -/
noncomputable instance category : Category.{v} (AdjoinPoint k B) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ f
    · exact ULift.ext _ _ (one_mul f.down)
    · rfl
    · rfl
    · exact Category.id_comp f
  comp_id := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ f
    · exact ULift.ext _ _ (mul_one f.down)
    · rfl
    · rfl
    · exact Category.comp_id f
  assoc := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ ⟨_ | d⟩ f g h <;>
      simp [comp, Category.assoc, mul_assoc] <;> rfl

omit [Linear k B] in
/-- A zero morphism is the sum of two zero morphisms. -/
private theorem zero_eq_add {x y : AdjoinPoint k B} : (0 : Hom x y) = 0 + 0 :=
  (add_zero 0).symm

/-- A zero morphism is any multiple of itself. -/
private theorem zero_eq_smul (r : k) {x y : AdjoinPoint k B} : (0 : Hom x y) = r • 0 :=
  (smul_zero r).symm

/-- The enlarged category is preadditive. -/
noncomputable instance preadditive : Preadditive (AdjoinPoint k B) where
  homGroup := addCommGroupHom
  add_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f f' g
    · exact ULift.ext _ _ (add_mul f.down f'.down g.down)
    iterate 6 exact zero_eq_add
    exact Preadditive.add_comp (C := B) _ _ _ f f' g
  comp_add := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f g g'
    · exact ULift.ext _ _ (mul_add f.down g.down g'.down)
    iterate 6 exact zero_eq_add
    exact Preadditive.comp_add (C := B) _ _ _ f g g'

/-- The enlarged category is linear. -/
noncomputable instance linear : Linear k (AdjoinPoint k B) where
  homModule := moduleHom
  smul_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ r f g
    · exact ULift.ext _ _ (smul_mul_assoc r f.down g.down)
    iterate 6 exact zero_eq_smul r
    exact Linear.smul_comp (C := B) _ _ _ r f g
  comp_smul := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f r g
    · exact ULift.ext _ _ (mul_smul_comm r f.down g.down)
    iterate 6 exact zero_eq_smul r
    exact Linear.comp_smul (C := B) _ _ _ f r g

variable (k B) in
/-- The inclusion of the old objects. -/
def inclusion : B ⥤ AdjoinPoint k B where
  obj b := ⟨some b⟩
  map f := f

instance : (inclusion k B).Full where map_surjective f := ⟨f, rfl⟩

instance : (inclusion k B).Faithful where map_injective h := h

instance : (inclusion k B).Additive where

instance : (inclusion k B).Linear k where

omit [Linear k B] in
/-- The new object is isomorphic to no old one. -/
theorem isEmpty_iso (b : B) : IsEmpty ((⟨none⟩ : AdjoinPoint k B) ≅ ⟨some b⟩) :=
  ⟨fun e => one_ne_zero (α := k) (congrArg ULift.down e.hom_inv_id).symm⟩

variable {C : Type w} [CommRing C] [Algebra k C] {θC : C →ₗ[k] k}
  {θ : ∀ a : B, (a ⟶ a) →ₗ[k] k} {ι : ∀ a : B, C →ₗ[k] (a ⟶ a)}
  {adj : ∀ a : B, (a ⟶ a) →ₗ[k] C}

/-- The traces of the enlarged category, `t` on the new object. -/
noncomputable def pointForm (θ : ∀ a : B, (a ⟶ a) →ₗ[k] k) (t : k) :
    ∀ x : AdjoinPoint k B, (x ⟶ x) →ₗ[k] k
  | ⟨some a⟩ => θ a
  | ⟨none⟩ => t • (ULift.moduleEquiv (R := k) (M := k)).toLinearMap

/-- The bulk-boundary maps of the enlarged category, the character `χ` on the new object. -/
noncomputable def unit (ι : ∀ a : B, C →ₗ[k] (a ⟶ a)) (χ : C →ₐ[k] k) :
    ∀ x : AdjoinPoint k B, C →ₗ[k] (x ⟶ x)
  | ⟨some a⟩ => ι a
  | ⟨none⟩ => (ULift.moduleEquiv (R := k) (M := k)).symm.toLinearMap ∘ₗ χ.toLinearMap

/-- The adjoints in the enlarged category, the multiples of `e` on the new object. -/
noncomputable def adjointMap (adj : ∀ a : B, (a ⟶ a) →ₗ[k] C) (e : C) :
    ∀ x : AdjoinPoint k B, (x ⟶ x) →ₗ[k] C
  | ⟨some a⟩ => adj a
  | ⟨none⟩ => LinearMap.smulRight (ULift.moduleEquiv (R := k) (M := k)).toLinearMap e

variable {X : Type*} [DecidableEq X] (φ : C ≃ₐ[k] (X → k))

/-- If no object of `B` is supported at the point `i`, adjoining an object with trace `t`, where
`t * t` is the weight of `i`, gives boundary conditions again. -/
theorem boundaryHyp (H : BoundaryHyp k C B θC θ ι adj) {i : X}
    (hi : ∀ b, ι b (φ.symm (Pi.single i 1)) = 0) {t : k}
    (ht : t * t = θC (φ.symm (Pi.single i 1))) :
    BoundaryHyp k C (AdjoinPoint k B) θC (pointForm θ t)
      (unit ι ((Pi.evalAlgHom k (fun _ : X => k) i).comp φ.toAlgHom))
      (adjointMap adj ((t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1))) := by
  have hw := weight_ne_zero φ H.bulk_nondegenerate i
  have ht0 : t ≠ 0 := fun h => hw (by rw [← ht, h, zero_mul])
  have hvan : ∀ (b : B) c, ι b (c * φ.symm (Pi.single i 1)) = 0 := fun b c => by
    rw [H.map_mul, hi, Limits.comp_zero]
  refine ⟨H.bulk_nondegenerate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | a⟩ ⟨_ | b⟩
    · exact inferInstanceAs (FiniteDimensional k (ULift.{v} k))
    · exact inferInstanceAs (FiniteDimensional k PUnit.{v + 1})
    · exact inferInstanceAs (FiniteDimensional k PUnit.{v + 1})
    · exact H.finite a b
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ ψ φ'
    · exact congrArg (t * ·) (mul_comm ψ.down φ'.down)
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_zero _).trans (map_zero _).symm
    · exact H.cyclic a b ψ φ'
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ ψ hψ
    · refine ULift.ext _ _ (?_ : ψ.down = 0)
      have h : t * (ψ.down * 1) = 0 := hψ ⟨1⟩
      simpa [ht0] using h
    · rfl
    · rfl
    · exact H.nondegenerate a b ψ hψ
  · rintro ⟨_ | a⟩
    · exact ULift.ext _ _ (congrFun (map_one φ) i)
    · exact H.map_one a
  · rintro ⟨_ | a⟩ c d
    · exact ULift.ext _ _ (congrFun (map_mul φ c d) i)
    · exact H.map_mul a c d
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ c ψ
    · exact ULift.ext _ _ (mul_comm _ _)
    · rfl
    · rfl
    · exact H.central a b c ψ
  · rintro ⟨_ | a⟩ ψ c
    · show θC ((ψ.down • (t / _) • φ.symm (Pi.single i 1)) * c) = t * (ψ.down * φ c i)
      rw [smul_smul, smul_mul_assoc, mul_comm _ c, mul_symm_single, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      field_simp
    · exact H.adjoint a ψ c
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ n ψ ψ' hd χ
    · have hn : n = 1 := by
        rw [← Fintype.card_fin n, ← finrank_eq_card_basis ψ]
        exact (LinearEquiv.finrank_eq (ULift.moduleEquiv (R := k) (M := k))).trans
          (finrank_self k)
      subst hn
      have h : t * ((ψ' 0).down * (ψ 0).down) = 1 := (hd 0 0).trans (if_pos rfl)
      rw [Fin.sum_univ_one]
      refine ULift.ext _ _ ?_
      show (ψ' 0).down * (χ.down * (ψ 0).down) =
        φ (χ.down • (t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1)) i
      rw [map_smul, map_smul, AlgEquiv.apply_symm_apply, ← ht]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      field_simp
      linear_combination χ.down * h
    · refine (Finset.sum_eq_zero fun μ _ => rfl).trans (Eq.symm ?_)
      show ι b (χ.down • (t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1)) = 0
      rw [map_smul, map_smul, hi, smul_zero, smul_zero]
    · refine (Finset.sum_eq_zero fun μ _ => rfl).trans (Eq.symm ?_)
      refine ULift.ext _ _ ?_
      show φ (adj a χ) i = 0
      have h : θC (adj a χ * φ.symm (Pi.single i 1)) = 0 := by
        rw [H.adjoint, hi, Limits.comp_zero, map_zero]
      rw [mul_symm_single, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hw
    · exact H.cardy a b n ψ ψ' hd χ

end AdjoinPoint

end OpenClosedTFT
