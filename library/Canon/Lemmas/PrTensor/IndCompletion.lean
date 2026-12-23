/-
Lemmas on vector spaces as filtered colimits of finite-dimensional spaces, and on finitely
presentable vector spaces.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Ind-completions: supporting lemmas

Every vector space over a field is the colimit of the filtered diagram of the spans of the
finite subsets of a basis, a diagram of finite-dimensional spaces. Hence a finitely
presentable vector space is finite-dimensional; conversely every finite-dimensional space is
finitely presentable.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

section FilteredColimit

variable (k : Type u) [Field k]

variable {k} in
theorem ofHom_inclusion_comp {V : ModuleCat.{u} k} {A B C : Submodule k V} [Module.Finite k A]
    [Module.Finite k B] [Module.Finite k C] (h : A ≤ B) (h' : B ≤ C) :
    FGModuleCat.ofHom (Submodule.inclusion (h.trans h')) =
      FGModuleCat.ofHom (Submodule.inclusion h) ≫ FGModuleCat.ofHom (Submodule.inclusion h') :=
  rfl

/-- Every vector space is the colimit, in the category of all vector spaces, of a small
filtered diagram of finite-dimensional spaces: the spans of the finite subsets of a basis,
with the inclusions. -/
theorem exists_filtered_isColimit_fgModuleCat (V : ModuleCat.{u} k) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ FGModuleCat.{u} k)
      (c : Cocone (F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))),
      Nonempty (IsColimit c) ∧ c.pt = V := by
  classical
  let b := Module.Free.chooseBasis k V
  let W : Finset (Module.Free.ChooseBasisIndex k V) → Submodule k V := fun s =>
    Submodule.span k (b '' (s : Set (Module.Free.ChooseBasisIndex k V)))
  have hW : ∀ s, Module.Finite k (W s) := fun s =>
    Module.Finite.span_of_finite k (Set.Finite.image _ s.finite_toSet)
  have hmono : ∀ {s t : Finset (Module.Free.ChooseBasisIndex k V)}, s ≤ t → W s ≤ W t :=
    fun h => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))
  have hb : ∀ (s : Finset (Module.Free.ChooseBasisIndex k V)) (i), i ∈ s → b i ∈ W s :=
    fun s i hi => Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩
  let F : Finset (Module.Free.ChooseBasisIndex k V) ⥤ FGModuleCat.{u} k :=
    { obj := fun s => FGModuleCat.of k (W s)
      map := fun {s t} h => FGModuleCat.ofHom (Submodule.inclusion (hmono (leOfHom h)))
      map_id := fun s => by ext x; rfl
      map_comp := fun f g => ofHom_inclusion_comp _ _ }
  let c : Cocone (F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
    { pt := V
      ι :=
        { app := fun s => ModuleCat.ofHom (W s).subtype
          naturality := fun s t h => by ext x; rfl } }
  refine ⟨Finset (Module.Free.ChooseBasisIndex k V), inferInstance, inferInstance, F, c, ⟨?_⟩, rfl⟩
  refine
    { desc := fun t => ModuleCat.ofHom (b.constr k (fun i => (t.ι.app {i}).hom
        ⟨b i, hb {i} i (Finset.mem_singleton_self i)⟩))
      fac := fun t s => ?_
      uniq := fun t m hm => ?_ }
  · have key : ∀ i (hi : i ∈ s), (t.ι.app s).hom ⟨b i, hb s i hi⟩ =
        (t.ι.app {i}).hom ⟨b i, hb {i} i (Finset.mem_singleton_self i)⟩ := by
      intro i hi
      have hw := t.w (homOfLE (Finset.singleton_subset_iff.2 hi : ({i} : Finset _) ≤ s))
      exact congrArg (fun g => g.hom ⟨b i, hb {i} i (Finset.mem_singleton_self i)⟩) hw
    apply ModuleCat.hom_ext
    refine LinearMap.ext_on (Submodule.span_span_coe_preimage (R := k)
      (s := b '' (s : Set (Module.Free.ChooseBasisIndex k V)))) ?_
    rintro ⟨_, hx⟩ ⟨i, hi, rfl⟩
    exact (b.constr_basis k _ i).trans (key i (Finset.mem_coe.1 hi)).symm
  · apply ModuleCat.hom_ext
    refine b.ext (fun i => ?_)
    have h1 := congrArg (fun g => g.hom ⟨b i, hb {i} i (Finset.mem_singleton_self i)⟩) (hm {i})
    rw [ModuleCat.hom_ofHom, b.constr_basis]
    exact h1

/-- A finitely presentable vector space is finite-dimensional: its identity factors through
one of the finite-dimensional spaces of a filtered diagram with colimit the space. -/
theorem finite_of_isFinitelyPresentable (V : ModuleCat.{u} k)
    (h : IsFinitelyPresentable.{u} V) : Module.Finite k V := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, rfl⟩ := exists_filtered_isColimit_fgModuleCat k V
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 c.pt)
  have hinj : Function.Injective p.hom := by
    intro x y hxy
    have hx := congrArg (fun g => g.hom x) hp
    have hy := congrArg (fun g => g.hom y) hp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at hx hy
    rw [← hx, ← hy, hxy]
  have : Module.Finite k ((F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj j) :=
    inferInstanceAs (Module.Finite k (F.obj j))
  exact Module.Finite.of_injective p.hom hinj

/-- A finite-dimensional vector space is finitely presentable. -/
theorem isFinitelyPresentable_of_finite (V : ModuleCat.{u} k) [Module.Finite k V] :
    IsFinitelyPresentable.{u} V :=
  isFinitelyPresentable_of_preservesColimits_linearCoyoneda k V
    (preservesColimits_linearCoyoneda_of_finite k V)

end FilteredColimit

end PrTensorLemmas
