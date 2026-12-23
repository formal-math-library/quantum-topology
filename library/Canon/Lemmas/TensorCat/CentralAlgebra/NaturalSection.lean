/-
Sections of the evaluation of internal Homs, natural in the object.
-/
import Canon.Lemmas.Ostrik.Functor
import Canon.Lemmas.Ostrik.Representable

/-!
# Natural sections of the evaluation of internal Homs

* `TensorCat.exists_natural_section`: on a semisimple locally finite linear category over an
  algebraically closed field, a natural transformation from a linear endofunctor to the identity
  that splits at every object splits naturally: a section at each representative of a class of
  simple objects extends along decompositions, because a morphism between representatives is a
  scalar or zero.
* `TensorCat.Ostrik.exists_natural_section_ev`: in a category acted on bilinearly in which
  every object is a retract of some `X ⊙ₗ m`, the evaluations `Hom(m, n) ⊙ₗ m ⟶ n` have
  sections that are natural in `n`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {N : Type u₂} [Category.{v₂} N] [Preadditive N]
  [Linear k N] [IsLocallyFinite k N] [IsSemisimple N]

include k in
/-- A natural transformation `H ⟶ 𝟭 N` from a linear endofunctor of a semisimple category that
splits at every object has sections that are natural in the object. -/
theorem exists_natural_section (H : N ⥤ N) [H.Additive] [H.Linear k] (e : H ⟶ 𝟭 N)
    (he : ∀ n : N, ∃ s : n ⟶ H.obj n, s ≫ e.app n = 𝟙 n) :
    ∃ q : 𝟭 N ⟶ H, q ≫ e = 𝟙 (𝟭 N) := by
  classical
  have hfin : ∀ x y : N, Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom
  have hker : HasKernels N := IsLocallyFinite.hasKernels k N
  choose s hs using fun a : SimpleClass N => he a.out
  have key : ∀ (a b : SimpleClass N) (g : a.out ⟶ b.out), s a ≫ H.map g = g ≫ s b := by
    intro a b g
    by_cases hg : g = 0
    · rw [hg, H.map_zero, comp_zero, zero_comp]
    · have : IsIso g := isIso_of_hom_simple hg
      obtain rfl := SimpleClass.eq_of_nonempty_out_iso ⟨asIso g⟩
      obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k g
      rw [Functor.map_smul, H.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
        Category.id_comp]
  choose p a ι π hsum using exists_simpleClass_decomposition (C := N) k
  have hnat : ∀ {n n' : N} (f : n ⟶ n'),
      f ≫ ∑ u, π n' u ≫ s (a n' u) ≫ H.map (ι n' u) =
        (∑ t, π n t ≫ s (a n t) ≫ H.map (ι n t)) ≫ H.map f := by
    intro n n' f
    have h : ∀ t, ι n t ≫ f = ∑ u, (ι n t ≫ f ≫ π n' u) ≫ ι n' u := fun t => by
      simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]
    have hr : (∑ t, π n t ≫ s (a n t) ≫ H.map (ι n t)) ≫ H.map f =
        ∑ t, ∑ u, π n t ≫ (ι n t ≫ f ≫ π n' u) ≫ s (a n' u) ≫ H.map (ι n' u) := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Category.assoc, Category.assoc, ← H.map_comp, h t, H.map_sum, Preadditive.comp_sum,
        Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [H.map_comp, ← Category.assoc (s (a n t)), key]
      simp only [Category.assoc]
    rw [hr, Finset.sum_comm, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc f ≫ π n' u ≫ s (a n' u) ≫ H.map (ι n' u)
        = (∑ t, π n t ≫ ι n t) ≫ f ≫ π n' u ≫ s (a n' u) ≫ H.map (ι n' u) := by
          rw [hsum, Category.id_comp]
      _ = _ := by rw [Preadditive.sum_comp]; simp only [Category.assoc]
  refine ⟨{ app := fun n => ∑ t, π n t ≫ s (a n t) ≫ H.map (ι n t)
            naturality := fun _ _ f => hnat f }, ?_⟩
  ext n
  rw [NatTrans.comp_app, NatTrans.id_app, Preadditive.sum_comp]
  refine Eq.trans ?_ (hsum n)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, Category.assoc, e.naturality, Functor.id_map, reassoc_of% (hs (a n t))]

namespace Ostrik

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E N] [ActionLinear k E N] {m : N}

include k in
/-- When every object is a retract of some `X ⊙ₗ m`, the evaluations `Hom(m, n) ⊙ₗ m ⟶ n` have
sections that are natural in `n`. -/
theorem exists_natural_section_ev (ih : ∀ n : N, InternalHom E m n)
    (hgen : ∀ n : N, ∃ (X : E) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    ∃ q : ∀ n, n ⟶ (ih n).obj ⊙ₗ m,
      (∀ {n n' : N} (f : n ⟶ n'), f ≫ q n' = q n ≫ ihomMap ih f ⊵ₗ m) ∧
        ∀ n, q n ≫ (ih n).ev = 𝟙 n := by
  have := ihom_additive (k := k) ih
  have := ihom_linear (k := k) ih
  have : (actionRight E m).Additive := ⟨fun {_ _ f g} => by
    change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
    exact ActionLinear.add_actionHomLeft (k := k) f g m⟩
  have : (actionRight E m).Linear k := ⟨fun {_ _} f r => by
    change (r • f) ⊵ₗ m = r • f ⊵ₗ m
    exact ActionLinear.smul_actionHomLeft r f m⟩
  obtain ⟨q, hq⟩ := exists_natural_section k (ihom ih ⋙ actionRight E m)
    { app := fun n => (ih n).ev, naturality := fun _ _ f => ihomMap_ev ih f }
    fun n => by
      obtain ⟨X, i, r, hir⟩ := hgen n
      refine ⟨i ≫ (ih n).homEquiv X r ⊵ₗ m, ?_⟩
      change (i ≫ (ih n).homEquiv X r ⊵ₗ m) ≫ (ih n).ev = 𝟙 n
      rw [Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev, hir]
  exact ⟨fun n => q.app n, fun {n n'} f => q.naturality f, fun n => congrArg (fun t => t.app n) hq⟩

end Ostrik

end TensorCat
