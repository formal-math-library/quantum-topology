import Canon.Lemmas.Tilting.Filtration
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Induction along filtrations with prescribed subquotients

An induction principle for `Tilting.HasFiltration` and consequences: a change of the family of
subquotients, projectivity of a module filtered by projective modules, and vanishing of a module
filtered by modules on which a scalar that kills it acts faithfully enough.
-/

universe u v w

namespace Tilting

variable {A : Type u} [Ring A] {ι : Type w} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)]

/-- Induction along a filtration: a property of `A`-modules that is invariant under isomorphism,
holds for the zero modules and passes from a submodule `N` to `V` whenever `V / N` is isomorphic
to a member of the family, holds for every module that has a filtration with subquotients in the
family. -/
theorem HasFiltration.induction {motive : ∀ (V : Type v) [AddCommGroup V] [Module A V], Prop}
    (equiv : ∀ (V V' : Type v) [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V'],
      (V ≃ₗ[A] V') → motive V → motive V')
    (zero : ∀ (V : Type v) [AddCommGroup V] [Module A V] [Subsingleton V], motive V)
    (extension : ∀ (V : Type v) [AddCommGroup V] [Module A V] (N : Submodule A V) (i : ι),
      ((V ⧸ N) ≃ₗ[A] W i) → motive N → motive V)
    {V : Type v} [AddCommGroup V] [Module A V] (h : HasFiltration A W V) : motive V := by
  rw [hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule A V,
      Relation.ReflTransGen (IsFiltrationStep W) ⊥ N → motive N from
    equiv _ _ Submodule.topEquiv (H ⊤ h)
  intro N hN
  induction hN with
  | refl => exact zero _
  | @tail N N' _ hstep ih =>
    obtain ⟨hle, i, ⟨e⟩⟩ := hstep
    exact extension N' (N.submoduleOf N') i e
      (equiv _ _ (Submodule.submoduleOfEquivOfLe hle).symm ih)

/-- A filtration with subquotients in a family is one with subquotients in any family that
contains its members up to isomorphism. -/
theorem HasFiltration.mono {ι' : Type*} {W' : ι' → Type*} [∀ j, AddCommGroup (W' j)]
    [∀ j, Module A (W' j)] (hW : ∀ i, ∃ j, Nonempty (W i ≃ₗ[A] W' j))
    {V : Type v} [AddCommGroup V] [Module A V] (h : HasFiltration A W V) :
    HasFiltration A W' V := by
  rw [hasFiltration_iff_reflTransGen] at h ⊢
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro N N' ⟨hle, i, ⟨e⟩⟩
  obtain ⟨j, ⟨e'⟩⟩ := hW i
  exact ⟨hle, j, ⟨e.trans e'⟩⟩

/-- A module with a finite filtration whose subquotients are projective is projective. -/
theorem HasFiltration.projective (hW : ∀ i, Module.Projective A (W i))
    {V : Type v} [AddCommGroup V] [Module A V] (h : HasFiltration A W V) :
    Module.Projective A V := by
  refine HasFiltration.induction (motive := fun V _ _ => Module.Projective A V)
    (fun V V' _ _ _ _ e hV => Module.Projective.of_equiv e) (fun V _ _ _ => inferInstance)
    (fun V _ _ N i e hN => ?_) h
  have hQ : Module.Projective A (V ⧸ N) := Module.Projective.of_equiv e.symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id
    (Submodule.mkQ_surjective N)
  have hmem : ∀ x : V, x - s (N.mkQ x) ∈ N := fun x => by
    have := LinearMap.congr_fun hs (N.mkQ x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, this, sub_self]
  let p : V →ₗ[A] N := (LinearMap.id - s ∘ₗ N.mkQ).codRestrict N hmem
  refine Module.Projective.of_split (M := N × (V ⧸ N)) (p.prod N.mkQ)
    (N.subtype.coprod s) ?_
  ext x
  simp [p]

/-- Let `a` be a scalar such that every member of the family on which `a` acts by zero is zero.
Then a module with a filtration by the family on which `a` acts by zero is zero. -/
theorem HasFiltration.subsingleton_of_smul_eq_zero (a : A)
    (hW : ∀ i, (∀ w : W i, a • w = 0) → Subsingleton (W i))
    {V : Type v} [AddCommGroup V] [Module A V] (h : HasFiltration A W V)
    (hV : ∀ x : V, a • x = 0) : Subsingleton V := by
  revert hV
  refine HasFiltration.induction
    (motive := fun V _ _ => (∀ x : V, a • x = 0) → Subsingleton V)
    (fun V V' _ _ _ _ e hV hV' => ?_) (fun V _ _ _ _ => inferInstance)
    (fun V _ _ N i e hN hV => ?_) h
  · have := hV fun x => e.injective (by rw [map_smul, hV', map_zero])
    exact e.symm.injective.subsingleton
  · have h1 : Subsingleton N := hN fun x => Subtype.ext (hV x)
    have h2 : Subsingleton (W i) := hW i fun w => by
      obtain ⟨q, rfl⟩ := e.surjective w
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      rw [← map_smul, ← map_smul, hV, map_zero, map_zero]
    have h3 : Subsingleton (V ⧸ N) := e.injective.subsingleton
    refine ⟨fun x y => ?_⟩
    have hx : x - y ∈ N := (Submodule.Quotient.eq N).1 (Subsingleton.elim _ _)
    have := congrArg Subtype.val (Subsingleton.elim (⟨x - y, hx⟩ : N) 0)
    exact sub_eq_zero.1 this

end Tilting
