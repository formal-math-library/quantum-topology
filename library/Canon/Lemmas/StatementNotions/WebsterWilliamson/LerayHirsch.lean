import Canon.Lemmas.StatementNotions.WebsterWilliamson.SphereBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialCircleBundle

/-!
# The cohomology of sphere bundles

If the derived direct image of the constant sheaf along `π : Y ⟶ X` is the sum of the constant sheaf
and of its shift by `-d`, by a class `h` of degree `d`, then every cohomology class of `Y` is in a
unique way the sum of one that comes from `X` and of a multiple of `h` by one that comes from `X`.

## Main results

* `StatementNotions.WebsterWilliamson.existsUnique_pullClass_add`.
-/

universe w u

open CategoryTheory Limits Pretriangulated Opposite TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ] {A B D : C} {d m n : ℤ}

/-- Composition with a morphism from the shifted source. -/
theorem comp_map_lower (b : ShiftedHom A (B⟦-d⟧) n) (h : ShiftedHom B D d) (hm : -d + n = m)
    (hn : d + m = n) :
    b ≫ (lower h)⟦n⟧' = ShiftedHom.comp (b ≫ (shiftFunctorAdd' C (-d) n m hm).inv.app B) h hn := by
  have h₁ := (shiftFunctorAdd' C (-d) n m hm).inv.naturality h
  have h₂ := shiftFunctorAdd'_assoc_inv_app d (-d) n 0 m n (add_neg_cancel d) hm (by simp) D
  dsimp at h₁
  simp only [ShiftedHom.comp, Category.assoc, lower, Functor.map_comp]
  rw [← reassoc_of% h₁, ← h₂, shiftFunctorAdd'_zero_add_inv_app]
  simp [shiftFunctorCompIsoId]

variable [Preadditive C] [HasBinaryBiproducts C] [∀ n : ℤ, (shiftFunctor C n).Additive] {G : C}
  {u : B ⟶ G} {y : ShiftedHom D G d}

/-- Morphisms to the sum of an object and a shifted one. -/
theorem existsUnique_comp_add (hu : IsIso (biprod.desc u (lower y))) (hn : d + m = n)
    (x : ShiftedHom A G n) :
    ∃! z : ShiftedHom A B n × ShiftedHom A D m, z.1 ≫ u⟦n⟧' + z.2.comp y hn = x := by
  let S := shiftFunctor C n
  let e := asIso (biprod.desc u (lower y))
  have hm : -d + n = m := by rw [← hn, neg_add_cancel_left]
  let t : D⟦m⟧ ≅ S.obj (D⟦-d⟧) := (shiftFunctorAdd' C (-d) n m hm).app D
  let i₁ : S.obj B ⟶ S.obj (B ⊞ D⟦-d⟧) := S.map biprod.inl
  let i₂ : S.obj (D⟦-d⟧) ⟶ S.obj (B ⊞ D⟦-d⟧) := S.map biprod.inr
  let p₁ : S.obj (B ⊞ D⟦-d⟧) ⟶ S.obj B := S.map biprod.fst
  let p₂ : S.obj (B ⊞ D⟦-d⟧) ⟶ S.obj (D⟦-d⟧) := S.map biprod.snd
  have h₁₁ : i₁ ≫ p₁ = 𝟙 _ := by simp [i₁, p₁, ← Functor.map_comp]
  have h₁₂ : i₁ ≫ p₂ = 0 := by simp [i₁, p₂, ← Functor.map_comp]
  have h₂₁ : i₂ ≫ p₁ = 0 := by simp [i₂, p₁, ← Functor.map_comp]
  have h₂₂ : i₂ ≫ p₂ = 𝟙 _ := by simp [i₂, p₂, ← Functor.map_comp]
  have ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
    simp [i₁, i₂, p₁, p₂, ← Functor.map_comp, ← Functor.map_add]
  have he (a : A ⟶ S.obj B) (b : A ⟶ D⟦m⟧) :
      (a ≫ i₁ + b ≫ t.hom ≫ i₂) ≫ S.map e.hom = a ≫ S.map u + ShiftedHom.comp b y hn := by
    have h := comp_map_lower (b ≫ t.hom) y hm hn
    have h' : (b ≫ t.hom) ≫ (shiftFunctorAdd' C (-d) n m hm).inv.app D = b := by simp [t]
    rw [h'] at h
    rw [← h, Preadditive.add_comp, Category.assoc, ← Functor.map_comp, Category.assoc,
      Category.assoc, Category.assoc, ← Functor.map_comp]
    simp [e, S]
  have he' (a : A ⟶ S.obj B) (b : A ⟶ D⟦m⟧) : a ≫ S.map u + ShiftedHom.comp b y hn = x ↔
      a ≫ i₁ + b ≫ t.hom ≫ i₂ = x ≫ S.map e.inv := by
    have h : (x ≫ S.map e.inv) ≫ S.map e.hom = x := by
      rw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id x
    rw [← he, ← cancel_mono (S.map e.hom), h]
  refine ⟨(x ≫ S.map e.inv ≫ p₁, x ≫ S.map e.inv ≫ p₂ ≫ t.inv), (he' _ _).2 ?_, ?_⟩
  · simp [← Preadditive.comp_add, ht]
  · rintro ⟨a, b⟩ hab
    have h := (he' a b).1 hab
    refine Prod.ext ?_ ?_
    · simp [← reassoc_of% h, h₁₁, h₂₁]
    · simp [← reassoc_of% h, reassoc_of% h₁₂, reassoc_of% h₂₂]

end Shift

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- **The cohomology of a sphere bundle.** -/
theorem existsUnique_pullClass_add {π : Y ⟶ X} {d m n : ℤ} {h : CohomologyClass k Y d}
    (hπ : IsIso (biprod.desc ((directImageAdjunction k π).unit.app (constantPlus k X))
      (lower (classEquiv π d h)))) (hn : d + m = n) (σ : CohomologyClass k Y n) :
    ∃! z : CohomologyClass k X n × CohomologyClass k X m,
      pullClass π z.1 + (pullClass π z.2).comp h hn = σ := by
  refine (existsUnique_congr fun z ↦ ?_).1 (existsUnique_comp_add hπ hn (classEquiv π n σ))
  rw [← classEquiv_pullClass, ← classEquiv_comp, ← classEquiv_add]
  exact (classEquiv π n).injective.eq_iff

end StatementNotions.WebsterWilliamson
