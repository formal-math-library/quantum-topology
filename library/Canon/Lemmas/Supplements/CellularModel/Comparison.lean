/-
Quasi-isomorphisms of modules over different categories.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.HomologyInverse

/-!
# Comparison of modules

Two differential graded categories may be compared by maps of their morphisms that respect
composition up to boundaries only.  Modules over them are compared in the same way.

## Main definitions

* `Supplements.CellularModel.IsModuleComparison`

## Main results

* `Supplements.CellularModel.IsModuleComparison.comp`,
  `Supplements.CellularModel.IsModuleComparison.exists_symm`: composites and inverses.
-/

universe u v

namespace Supplements.CellularModel

open CategoryTheory ChainFactorization DerivedExtension ChainDGCategory StatementNotions.OpenModuli

variable {K : Type u} [Field K] {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [ChainDGCategory K B] {C : Type u} [Category.{u} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C] {ι : Type v} {X : ContravariantFunctor.{u, u, u, u} K A}
  {Y : ContravariantFunctor.{u, u, u, u} K B} {Z : ContravariantFunctor.{u, u, u, u} K C}
  {a : ι → A} {b : ι → B} {c : ι → C}

variable (X Y) in
/-- The maps `t` between the values of two modules are quasi-isomorphisms that keep degrees and, up
to boundaries, respect the actions, where `φ` compares the morphisms of the two categories. -/
structure IsModuleComparison (φ : ∀ i j, (a i ⟶ a j) →ₗ[K] (b i ⟶ b j))
    (t : ∀ i, X.obj (a i) →ₗ[K] Y.obj (b i)) : Prop where
  isHomologyIso i : IsHomologyIso (X.d (a i)) (Y.d (b i)) (t i)
  mem i n : ∀ x ∈ X.deg (a i) n, t i x ∈ Y.deg (b i) n
  act i j q (f : a i ⟶ a j) (x : X.obj (a j)) : ChainDGCategory.d _ _ f = 0 → x ∈ X.deg (a j) q →
    X.d (a j) x = 0 → t i (X.act f x) - Y.act (φ i j f) (t j x) ∈ LinearMap.range (Y.d (b i))

/-- Quasi-isomorphisms that respect the actions. -/
theorem IsModuleComparison.of_act_eq {φ : ∀ i j, (a i ⟶ a j) →ₗ[K] (b i ⟶ b j)}
    {t : ∀ i, X.obj (a i) →ₗ[K] Y.obj (b i)}
    (h : ∀ i, IsHomologyIso (X.d (a i)) (Y.d (b i)) (t i))
    (h' : ∀ i n, ∀ x ∈ X.deg (a i) n, t i x ∈ Y.deg (b i) n)
    (h'' : ∀ i j f x, t i (X.act f x) = Y.act (φ i j f) (t j x)) : IsModuleComparison X Y φ t where
  isHomologyIso := h
  mem := h'
  act i j _ f x _ _ _ := by
    rw [h'', sub_self]
    exact zero_mem _

theorem act_closed {i j : A} {f : i ⟶ j} {x : X.obj j} {q : ℤ} (hf : ChainDGCategory.d _ _ f = 0)
    (hq : x ∈ X.deg j q) (hx : X.d j x = 0) : X.d i (X.act f x) = 0 := by
  rw [X.d_act f hq, hx, hf]
  simp

/-- The action of a cycle keeps boundaries. -/
theorem act_mem_range {i j : A} {f : i ⟶ j} {x : X.obj j} (hf : ChainDGCategory.d _ _ f = 0)
    (hx : x ∈ LinearMap.range (X.d j)) : X.act f x ∈ LinearMap.range (X.d i) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨X.act f y, ?_⟩
  refine LinearMap.congr_fun (f := X.d i ∘ₗ X.act f) (g := X.act f ∘ₗ X.d j)
    ((GComplex.ofFamily X.toComplexFamily j).hom_ext fun n y hy => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, X.d_act f hy, hf]
  simp

/-- The action of a boundary on a cycle. -/
theorem act_mem_range' {i j : A} {f : i ⟶ j} {x : X.obj j} {q : ℤ}
    (hf : f ∈ LinearMap.range (ChainDGCategory.d (R := K) i j)) (hq : x ∈ X.deg j q)
    (hx : X.d j x = 0) : X.act f x ∈ LinearMap.range (X.d i) := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨q.negOnePow • X.act g x, ?_⟩
  rw [Units.smul_def, map_zsmul, X.d_act g hq, hx, map_zero, zero_add, ← Units.smul_def, smul_smul,
    Int.units_mul_self, one_smul]

namespace IsModuleComparison

variable {φ : ∀ i j, (a i ⟶ a j) →ₗ[K] (b i ⟶ b j)} {t : ∀ i, X.obj (a i) →ₗ[K] Y.obj (b i)}

theorem d_eq_zero (h : IsModuleComparison X Y φ t) {i : ι} {x : X.obj (a i)}
    (hx : X.d (a i) x = 0) : Y.d (b i) (t i x) = 0 :=
  d_eq_zero_of_isHomologyIso (h.isHomologyIso i) hx

theorem mem_range (h : IsModuleComparison X Y φ t) {i : ι} {x : X.obj (a i)}
    (hx : x ∈ LinearMap.range (X.d (a i))) : t i x ∈ LinearMap.range (Y.d (b i)) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨t i y, (LinearMap.congr_fun (h.isHomologyIso i).1 y).symm⟩

/-- Composites of comparisons. -/
theorem comp {φ' : ∀ i j, (b i ⟶ b j) →ₗ[K] (c i ⟶ c j)} {t' : ∀ i, Y.obj (b i) →ₗ[K] Z.obj (c i)}
    (h : IsModuleComparison X Y φ t) (h' : IsModuleComparison Y Z φ' t')
    (hφ : ∀ {i j} {f : a i ⟶ a j}, ChainDGCategory.d _ _ f = 0 →
      ChainDGCategory.d _ _ (φ i j f) = 0) :
    IsModuleComparison X Z (fun i j => φ' i j ∘ₗ φ i j) fun i => t' i ∘ₗ t i where
  isHomologyIso i := (h.isHomologyIso i).comp (h'.isHomologyIso i)
  mem i n x hx := h'.mem i n _ (h.mem i n x hx)
  act i j q f x hf hq hx := by
    have h1 := h'.mem_range (h.act i j q f x hf hq hx)
    rw [map_sub] at h1
    have h2 := add_mem h1 (h'.act i j q _ _ (hφ hf) (h.mem j q x hq) (h.d_eq_zero hx))
    rwa [sub_add_sub_cancel] at h2

/-- Inverses of comparisons. -/
theorem exists_symm (h : IsModuleComparison X Y φ t) (s : ∀ i j, (b i ⟶ b j) →ₗ[K] (a i ⟶ a j))
    (hs : ∀ {i j} {f : b i ⟶ b j}, ChainDGCategory.d _ _ f = 0 →
      ChainDGCategory.d _ _ (s i j f) = 0 ∧ AreHomologous (φ i j (s i j f)) f) :
    ∃ u, IsModuleComparison Y X s u := by
  choose u hu hu' hu'' using fun i => exists_homologyInverse (M := X.toComplexFamily) (a := a i)
    (N := Y.toComplexFamily) (b := b i) (g := t i) (h.mem i _ _) (h.isHomologyIso i)
  refine ⟨u, hu', fun i n x hx => hu i hx, fun i j q f y hf hq hy => ?_⟩
  have hu0 {i y} (hy : Y.d (b i) y = 0) : X.d (a i) (u i y) = 0 :=
    d_eq_zero_of_isHomologyIso (hu' i) hy
  obtain ⟨hsf, hsf'⟩ := hs hf
  refine (h.isHomologyIso i).2.1 _ ?_ ?_
  · rw [map_sub, hu0 (act_closed hf hq hy), act_closed hsf (hu j hq) (hu0 hy), sub_zero]
  · rw [map_sub]
    have h1 := hu'' i _ (act_closed hf hq hy)
    have h2 := h.act i j q _ _ hsf (hu j hq) (hu0 hy)
    have h3 := act_mem_range' (X := Y) hsf' (h.mem j q _ (hu j hq)) (h.d_eq_zero (hu0 hy))
    have h4 := act_mem_range hf (hu'' j y hy)
    rw [map_sub, LinearMap.sub_apply] at h3
    rw [map_sub] at h4
    have h5 := sub_mem h1 (add_mem (add_mem h2 h3) h4)
    convert h5 using 1
    abel

end IsModuleComparison

end Supplements.CellularModel
