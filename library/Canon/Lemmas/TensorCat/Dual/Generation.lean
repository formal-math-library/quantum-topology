/-
Every object of a Deligne tensor product of finite linear abelian categories is a quotient
of an object `m ⊠ n`, and the cokernel of a morphism between two such objects.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneHom

/-!
# Generation of a Deligne tensor product by the objects `m ⊠ n`

Let `M` and `N` be finite linear abelian categories over a field `k` and let
`T : M × N → P` exhibit `P` as their Deligne tensor product.

* `IsDeligneTensorProduct.exists_epi`: every object of `P` is a quotient of an object
  `T (m, n)`.
* `IsDeligneTensorProduct.exists_cokernel`: every object of `P` is the cokernel of a
  morphism `T (m₁, n₁) ⟶ T (m₀, n₀)`.

The proofs use the model of `T` as the tensor product of modules over two
finite-dimensional algebras: a finitely generated module over `A ⊗ B` is a quotient of a
free module of finite rank, which is the image of the pair of the free `A`-module of that
rank and `B`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v

namespace FiniteModules

/-- Every finitely generated module receives finitely many morphisms from the ring that
are jointly epimorphic. -/
theorem exists_jointly_epi_ring {R : Type v} [Ring R] (X : FGModuleCat.{v} R) :
    ∃ (r : ℕ) (g : Fin r → (FGModuleCat.of R R ⟶ X)),
      ∀ {W : FGModuleCat.{v} R} (h h' : X ⟶ W), (∀ i, g i ≫ h = g i ≫ h') → h = h' := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R X
  have hepi : Epi (FGModuleCat.ofHom p) := epi_of_surjective _ hp
  refine ⟨r, fun i => freeι R r i ≫ FGModuleCat.ofHom p, fun {W} h h' hh => ?_⟩
  rw [← cancel_epi (FGModuleCat.ofHom p)]
  have key : ∀ t : X ⟶ W, FGModuleCat.ofHom p ≫ t =
      ∑ i, freeπ R r i ≫ (freeι R r i ≫ FGModuleCat.ofHom p) ≫ t := by
    intro t
    have h1 : FGModuleCat.ofHom p ≫ t =
        (∑ i, freeπ R r i ≫ freeι R r i) ≫ FGModuleCat.ofHom p ≫ t := by
      rw [free_total, Category.id_comp]
    rw [h1, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp only [Category.assoc]
  rw [key h, key h']
  exact Finset.sum_congr rfl fun i _ => by rw [hh i]

end FiniteModules

section Generation

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

namespace IsDeligneTensorProduct

/-- In a Deligne tensor product of finite linear abelian categories, every object receives
finitely many morphisms from one object `T (m, n)` that are jointly epimorphic. -/
theorem exists_jointly_epi {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) (p : P) :
    ∃ (m : M) (n : N) (r : ℕ) (g : Fin r → ((T.obj m).obj n ⟶ p)),
      ∀ {q : P} (h h' : p ⟶ q), (∀ i, g i ≫ h = g i ≫ h') → h = h' := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := hT.exists_equivalence_fgModuleCat
  obtain ⟨r, g₀, hg₀⟩ := FiniteModules.exists_jointly_epi_ring (e.inverse.obj p)
  let m₀ : M := e₁.inverse.obj (FGModuleCat.of A A)
  let n₀ : N := e₂.inverse.obj (FGModuleCat.of B B)
  let j : ((FiniteModules.tensorFunctor k).obj (e₁.functor.obj m₀)).obj (e₂.functor.obj n₀) ≅
      FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B) :=
    ((FiniteModules.tensorFunctor k).mapIso (e₁.counitIso.app (FGModuleCat.of A A))).app _ ≪≫
      ((FiniteModules.tensorFunctor k).obj (FGModuleCat.of A A)).mapIso
        (e₂.counitIso.app (FGModuleCat.of B B)) ≪≫ FiniteModules.tensorRingIso k A B
  let i₀ : (T.obj m₀).obj n₀ ≅ e.functor.obj (FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) :=
    ((θ.app m₀).app n₀).symm ≪≫ e.functor.mapIso j
  refine ⟨m₀, n₀, r, fun i => i₀.hom ≫ e.functor.map (g₀ i) ≫ e.counit.app p,
    fun {q} h h' hh => ?_⟩
  apply e.inverse.map_injective
  refine hg₀ _ _ fun i => ?_
  apply e.functor.map_injective
  rw [← cancel_mono (e.counit.app q), ← cancel_epi i₀.hom]
  have key : ∀ t : p ⟶ q, i₀.hom ≫ e.functor.map (g₀ i ≫ e.inverse.map t) ≫ e.counit.app q =
      (i₀.hom ≫ e.functor.map (g₀ i) ≫ e.counit.app p) ≫ t := by
    intro t
    have hn : e.functor.map (e.inverse.map t) ≫ e.counit.app q = e.counit.app p ≫ t :=
      e.counit.naturality t
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [hn]
  rw [key h, key h']
  exact hh i

/-- In a Deligne tensor product of finite linear abelian categories, every object is a
quotient of an object `T (m, n)`. -/
theorem exists_epi {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) (p : P) :
    ∃ (m : M) (n : N) (π : (T.obj m).obj n ⟶ p), Epi π := by
  obtain ⟨m, n, r, g, hg⟩ := hT.exists_jointly_epi p
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have hadd : (T.flip.obj n).Additive := (hT.isRightExactBilinear.2 n).1
  let f : Fin r → M := fun _ => m
  have hbi : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  let π : (T.obj (⨁ f)).obj n ⟶ p := ∑ i, (T.map (biproduct.π f i)).app n ≫ g i
  have hπ : ∀ i, (T.map (biproduct.ι f i)).app n ≫ π = g i := by
    intro i
    change (T.map (biproduct.ι f i)).app n ≫ ∑ j, (T.map (biproduct.π f j)).app n ≫ g j = g i
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Category.assoc, ← NatTrans.comp_app, ← T.map_comp, biproduct.ι_π_self, T.map_id]
      exact Category.id_comp _
    · intro j _ hji
      rw [← Category.assoc, ← NatTrans.comp_app, ← T.map_comp, biproduct.ι_π_ne f hji.symm]
      have h0 : (T.map (0 : f i ⟶ f j)).app n = 0 := (T.flip.obj n).map_zero _ _
      rw [h0, zero_comp]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine ⟨⨁ f, n, π, ⟨fun {q} h h' hh => hg h h' fun i => ?_⟩⟩
  rw [← hπ i, Category.assoc, Category.assoc, hh]

/-- In a Deligne tensor product of finite linear abelian categories, every object is the
cokernel of a morphism between two objects of the form `T (m, n)`. -/
theorem exists_cokernel {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) (p : P) :
    ∃ (m₁ : M) (n₁ : N) (m₀ : M) (n₀ : N) (f : (T.obj m₁).obj n₁ ⟶ (T.obj m₀).obj n₀)
      (π : (T.obj m₀).obj n₀ ⟶ p) (w : f ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨m₀, n₀, π, hπ⟩ := hT.exists_epi p
  obtain ⟨m₁, n₁, ρ, hρ⟩ := hT.exists_epi (kernel π)
  refine ⟨m₁, n₁, m₀, n₀, ρ ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero],
    ⟨isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) ρ rfl⟩⟩

end IsDeligneTensorProduct

end Generation

end TensorCat
