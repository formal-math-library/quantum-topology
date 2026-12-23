import Canon.Other.Proofs.Category.GradedModule
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Restriction of graded modules along a multiplicative map

A linear multiplicative map `φ : A → B` sends `1` to an idempotent. A `B`-module `N` restricts to
the `A`-module `φ 1 • N`, and a graded one to a graded one when `φ` keeps degrees.
-/

noncomputable section

open CategoryTheory

namespace Canon.GradedLeftModule

universe w v u u'

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {B : Type u'} [Ring B]
  [Algebra k B] {G : Type*} [AddCommGroup G] {𝒜 : G → Submodule k A} {ℬ : G → Submodule k B}
  (φ : A →ₙₐ[k] B)

lemma map_one_smul_smul (N : GradedLeftModule.{w} ℬ) (a : A) (x : N.carrier) :
    φ 1 • φ a • x = φ a • x := by
  rw [smul_smul, ← map_mul, one_mul]

/-- The elements fixed by the idempotent `φ 1`. -/
def fixedPart (N : GradedLeftModule.{w} ℬ) : Submodule k N.carrier where
  carrier := {x | φ 1 • x = x}
  add_mem' {x y} hx hy := (smul_add (φ 1) x y).trans (congrArg₂ (· + ·) hx hy)
  zero_mem' := smul_zero _
  smul_mem' c x hx := (smul_comm (φ 1) c x).trans (congrArg (c • ·) hx)

/-- The image of an element of `A` maps into the fixed elements. -/
lemma smul_mem_fixedPart (N : GradedLeftModule.{w} ℬ) (a : A) (x : fixedPart φ N) :
    φ a • x.1 ∈ fixedPart φ N :=
  map_one_smul_smul φ N a x.1

/-- The idempotent `φ 1` fixes the fixed elements. -/
lemma map_one_smul_fixedPart (N : GradedLeftModule.{w} ℬ) (x : fixedPart φ N) :
    φ 1 • x.1 = x.1 :=
  x.2

/-- Maps of modules keep fixed elements fixed. -/
lemma map_mem_fixedPart {N N' : GradedLeftModule.{w} ℬ} (f : N ⟶ N') (x : fixedPart φ N) :
    f.toLinearMap x.1 ∈ fixedPart φ N' := by
  show φ 1 • f.toLinearMap x.1 = f.toLinearMap x.1
  rw [← map_smul, map_one_smul_fixedPart]

/-- The action of `A` on the fixed elements. -/
@[implicit_reducible] def fixedPartModule (N : GradedLeftModule.{w} ℬ) :
    Module A (fixedPart φ N) where
  smul a x := ⟨φ a • x.1, smul_mem_fixedPart φ N a x⟩
  one_smul x := Subtype.ext (map_one_smul_fixedPart φ N x)
  mul_smul a a' x := Subtype.ext (by
    show φ (a * a') • x.1 = φ a • φ a' • x.1
    rw [map_mul, mul_smul])
  smul_zero a := Subtype.ext (smul_zero (φ a))
  smul_add a x y := Subtype.ext (smul_add (φ a) x.1 y.1)
  add_smul a a' x := Subtype.ext (by
    show φ (a + a') • x.1 = φ a • x.1 + φ a' • x.1
    rw [map_add, add_smul])
  zero_smul x := Subtype.ext (by
    show φ 0 • x.1 = 0
    rw [map_zero, zero_smul])

variable {φ} [SetLike.GradedOne 𝒜] (hφ : ∀ i, ∀ a ∈ 𝒜 i, φ a ∈ ℬ i)

include hφ in
lemma map_one_smul_mem (N : GradedLeftModule.{w} ℬ) {i : G} {x : N.carrier} (hx : x ∈ N.piece i) :
    φ 1 • x ∈ N.piece i := by
  simpa using N.smul_mem (hφ 0 1 SetLike.GradedOne.one_mem) hx

include hφ in
lemma iSup_comap_eq_top (N : GradedLeftModule.{w} ℬ) :
    ⨆ i, (N.piece i).comap (fixedPart φ N).subtype = ⊤ := by
  classical
  have key : ∀ y : N.carrier, (⟨φ 1 • y, map_one_smul_smul φ N 1 y⟩ : fixedPart φ N) ∈
      ⨆ i, (N.piece i).comap (fixedPart φ N).subtype := fun y => by
    have hy : y ∈ ⨆ i, N.piece i := by simp [N.isInternal.submodule_iSup_eq_top]
    refine Submodule.iSup_induction _ (motive := fun y => (⟨φ 1 • y, map_one_smul_smul φ N 1 y⟩ :
      fixedPart φ N) ∈ ⨆ i, (N.piece i).comap (fixedPart φ N).subtype) hy
      (fun i z hz => Submodule.mem_iSup_of_mem i (map_one_smul_mem hφ N hz)) ?_ fun y z h h' => ?_
    · simp only [smul_zero]; exact Submodule.zero_mem _
    · convert Submodule.add_mem _ h h' using 1
      exact Subtype.ext (smul_add _ _ _)
  refine eq_top_iff.2 fun x _ => ?_
  have hx : φ 1 • x.1 = x.1 := x.2
  simpa [hx] using key x.1

/-- The restriction of a graded module along `φ`: the elements fixed by `φ 1`, on which `a` acts
as `φ a`, with the degrees they had.



-/
def restrict (N : GradedLeftModule.{w} ℬ) : GradedLeftModule.{w} 𝒜 where
  carrier := fixedPart φ N
  algebraModule := fixedPartModule φ N
  isScalarTower := letI := fixedPartModule φ N
    ⟨fun c a x => Subtype.ext (show φ (c • a) • x.1 = c • φ a • x.1 by rw [map_smul, smul_assoc])⟩
  piece i := (N.piece i).comap (fixedPart φ N).subtype
  isInternal := by
    classical
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨?_, iSup_comap_eq_top hφ N⟩
    refine iSupIndep_def.2 fun i => disjoint_iff_inf_le.2 fun x hx => ?_
    obtain ⟨hi, hne⟩ := hx
    have h : (fixedPart φ N).subtype x ∈ ⨆ (j) (_ : j ≠ i), N.piece j := by
      have := Submodule.mem_map_of_mem (f := (fixedPart φ N).subtype) hne
      simp only [Submodule.map_iSup] at this
      exact (iSup₂_mono fun j _ => Submodule.map_comap_le _ _) this
    exact Subtype.ext ((Submodule.mem_bot _).1
      ((N.isInternal.submodule_iSupIndep i).le_bot ⟨hi, h⟩))
  smul_mem ha hx := N.smul_mem (hφ _ _ ha) hx

/-- Restriction as a functor. -/
def restrictFunctor : GradedLeftModule.{w} ℬ ⥤ GradedLeftModule.{w} 𝒜 where
  obj N := restrict hφ N
  map {N N'} f :=
    { toLinearMap :=
        { toFun := fun x => ⟨f.toLinearMap x.1, map_mem_fixedPart φ f x⟩
          map_add' := fun x y => Subtype.ext (map_add f.toLinearMap x.1 y.1)
          map_smul' := fun a x => Subtype.ext (map_smul f.toLinearMap _ x.1) }
      map_mem := fun h => f.map_mem h }

instance : (restrictFunctor.{w} hφ).Additive where

instance : Functor.Linear k (restrictFunctor.{w} hφ) where

variable (φ) in
/-- Restriction of finite dimensional modules along a map that keeps degrees: a module `N` goes
to `φ 1 • N` and a map to its restriction.



-/
def finiteRestrictFunctor [IsNoetherianRing k] :
    (finiteDimensional.{w} ℬ).FullSubcategory ⥤ (finiteDimensional.{w} 𝒜).FullSubcategory :=
  (finiteDimensional.{w} 𝒜).lift ((finiteDimensional.{w} ℬ).ι ⋙ restrictFunctor hφ) fun N =>
    haveI : Module.Finite k N.obj.carrier := N.property
    Module.Finite.of_fg (IsNoetherian.noetherian (R := k) (M := N.obj.carrier) _)

end Canon.GradedLeftModule
