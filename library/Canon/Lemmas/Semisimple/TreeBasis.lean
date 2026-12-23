import Canon.Lemmas.Semisimple.SplitDimension
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Trees through a direct sum decomposition form a basis

Let `C` be a linear category over a field `k`, `X : I → C` a Hom-orthogonal family of objects
with scalar endomorphisms and `Z` a finite direct sum of members of the family
(`CategoryTheory.Semisimple.Decomposition X Z`). Let `F : C ⥤ D` be a `k`-linear functor and `d`
an object of `D`. Given a basis `B i` of every space `Z ⟶ X i` and a basis `W i` of every space
`F.obj (X i) ⟶ d`, the *trees* `F.map (B i u) ≫ W i v` form a basis of `F.obj Z ⟶ d`.

For `F` the tensor product with a fixed object on the left or on the right, this is the statement
that the two pair-of-pants decompositions of the sphere with four punctures give bases of
`Hom(a ⊗ (b ⊗ c), d)` and of `Hom((a ⊗ b) ⊗ c, d)` in a fusion category.

* `Decomposition.exists_comp_eq_smul_id`: every linear form on `Z ⟶ X i` is composition with a
  morphism `X i ⟶ Z`.
* `Decomposition.linearIndependent_tree`, `Decomposition.span_tree`: the trees are linearly
  independent and span.
-/

open CategoryTheory

namespace CategoryTheory.Semisimple

universe v u w v' u'

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

/-- In a decomposition over a Hom-orthogonal family with scalar endomorphisms, every linear form
`φ` on the morphisms `Z ⟶ X i` is represented by a morphism `q : X i ⟶ Z`: `q ≫ g = φ g • 𝟙`. -/
theorem Decomposition.exists_comp_eq_smul_id (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I) (φ : (Z ⟶ X i) →ₗ[k] k) :
    ∃ q : X i ⟶ Z, ∀ g : Z ⟶ X i, q ≫ g = φ g • 𝟙 (X i) := by
  classical
  refine ⟨∑ t, φ (D.proj i t) • D.incl i t, fun g => ?_⟩
  obtain ⟨c, rfl⟩ := D.exists_eq_sum_smul_proj o hs g
  rw [Preadditive.sum_comp, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Linear.smul_comp, Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [Linear.comp_smul, D.incl_proj, if_pos rfl, map_smul, smul_smul, smul_eq_mul, mul_comm]
  · intro t' _ ht'
    rw [Linear.comp_smul, D.incl_proj, if_neg (Ne.symm ht'), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] {d : D}
  {ι κ : I → Type*} (B : ∀ i, Module.Basis (ι i) k (Z ⟶ X i))
  (W : ∀ i, Module.Basis (κ i) k (F.obj (X i) ⟶ d))

/-- The trees `F.map (B i u) ≫ W i v` through a direct sum decomposition of `Z` are linearly
independent. -/
theorem Decomposition.linearIndependent_tree (Dz : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) :
    LinearIndependent k
      (fun j : Σ i, ι i × κ i => F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j₀ hj₀
  obtain ⟨i₀, u₀, v₀⟩ := j₀
  obtain ⟨q, hq⟩ := Dz.exists_comp_eq_smul_id o hs i₀ ((B i₀).coord u₀)
  have key : ∀ j : Σ i, ι i × κ i,
      (W i₀).coord v₀ (F.map q ≫ F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) =
        if j = ⟨i₀, u₀, v₀⟩ then 1 else 0 := by
    rintro ⟨i, u, v⟩
    by_cases hi : i = i₀
    · subst hi
      rw [← Category.assoc, ← F.map_comp, hq, F.map_smul, F.map_id, Linear.smul_comp,
        Category.id_comp, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      by_cases hu : u = u₀
      · subst hu
        by_cases hv : v = v₀
        · subst hv
          simp
        · have hne : (⟨i, u, v⟩ : Σ i, ι i × κ i) ≠ ⟨i, u, v₀⟩ := by
            intro h
            simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
            exact hv h
          rw [if_neg hne, Finsupp.single_eq_of_ne (Ne.symm hv), mul_zero]
      · have hne : (⟨i, u, v⟩ : Σ i, ι i × κ i) ≠ ⟨i, u₀, v₀⟩ := by
          intro h
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
          exact hu h.1
        rw [if_neg hne, Finsupp.single_eq_of_ne (Ne.symm hu), zero_mul]
    · have h0 : q ≫ B i u = 0 := o.eq_zero (Ne.symm hi) _
      have hne : (⟨i, u, v⟩ : Σ i, ι i × κ i) ≠ ⟨i₀, u₀, v₀⟩ := fun h =>
        hi (congrArg Sigma.fst h)
      rw [← Category.assoc, ← F.map_comp, h0, F.map_zero, Limits.zero_comp, map_zero,
        if_neg hne]
  have h2 := congrArg (fun f => (W i₀).coord v₀ (F.map q ≫ f)) hg
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, key, Limits.comp_zero,
    map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj₀, if_true] at h2
  exact h2

/-- The trees `F.map (B i u) ≫ W i v` through a direct sum decomposition of `Z` span the
morphisms `F.obj Z ⟶ d`. -/
theorem Decomposition.span_tree (Dz : Decomposition X Z) :
    ⊤ ≤ Submodule.span k
      (Set.range fun j : Σ i, ι i × κ i => F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) := by
  intro f _
  have key : ∀ (i : I) (p : Z ⟶ X i) (g : F.obj (X i) ⟶ d), F.map p ≫ g ∈ Submodule.span k
      (Set.range fun j : Σ i, ι i × κ i => F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) := by
    intro i p g
    have hp := (B i).mem_span p
    have hg := (W i).mem_span g
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hg using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨i, u, v⟩, rfl⟩
      | zero =>
        rw [Limits.comp_zero]
        exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        rw [Preadditive.comp_add]
        exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [Linear.comp_smul]
        exact Submodule.smul_mem _ c hy
    | zero =>
      rw [F.map_zero, Limits.zero_comp]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [F.map_add, Preadditive.add_comp]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [F.map_smul, Linear.smul_comp]
      exact Submodule.smul_mem _ c hx
  have hf : f = ∑ j, F.map (Dz.π j) ≫ F.map (Dz.ι j) ≫ f := by
    simp only [← Category.assoc, ← F.map_comp]
    rw [← Preadditive.sum_comp, ← F.map_sum, Dz.total, F.map_id, Category.id_comp]
  rw [hf]
  exact Submodule.sum_mem _ fun j _ => key _ _ _

end CategoryTheory.Semisimple
