import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Splittings into a family with finitely many non-zero members

An object `B` of a preadditive category may split into a family of objects, of which all but
finitely many are zero. The family need not be finite, so that `B` is its biproduct without choosing
the non-zero members. Functionals on the maps `A ⟶ B` are then families of functionals.

## Main definitions

* `CategoryTheory.FiniteSplitting`
* `CategoryTheory.FiniteSplitting.dualEquiv`

## Main results

* `CategoryTheory.FiniteSplitting.nonempty_iso_of_duals`
* `CategoryTheory.FiniteSplitting.nonempty_ι_comp_iso`
-/

universe u v t

noncomputable section

namespace CategoryTheory

open Limits Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type t}

/-- An object split into a family of objects, finitely many of them non-zero. -/
structure FiniteSplitting (B : C) (a : ι → C) where
  /-- The inclusions. -/
  incl (i : ι) : a i ⟶ B
  /-- The projections. -/
  proj (i : ι) : B ⟶ a i
  incl_proj (i : ι) : incl i ≫ proj i = 𝟙 (a i)
  incl_proj_of_ne (i j : ι) : i ≠ j → incl i ≫ proj j = 0
  /-- A finite set of members outside which all are zero. -/
  support : Finset ι
  sum_proj_incl : ∑ i ∈ support, proj i ≫ incl i = 𝟙 B

namespace FiniteSplitting

variable {B : C} {a : ι → C} (s : FiniteSplitting B a)

/-- Additive functors keep splittings. -/
def map {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    FiniteSplitting (F.obj B) fun i => F.obj (a i) where
  incl i := F.map (s.incl i)
  proj i := F.map (s.proj i)
  incl_proj i := by rw [← F.map_comp, s.incl_proj, F.map_id]
  incl_proj_of_ne i j h := by rw [← F.map_comp, s.incl_proj_of_ne i j h, F.map_zero]
  support := s.support
  sum_proj_incl := by
    rw [← F.map_id, ← s.sum_proj_incl, F.map_sum]
    exact Finset.sum_congr rfl fun i _ => (F.map_comp _ _).symm

/-- Splittings are carried along isomorphisms. -/
def ofIso {B' : C} {a' : ι → C} (e : B ≅ B') (e' : ∀ i, a i ≅ a' i) : FiniteSplitting B' a' where
  incl i := (e' i).inv ≫ s.incl i ≫ e.hom
  proj i := e.inv ≫ s.proj i ≫ (e' i).hom
  incl_proj i := by simp [reassoc_of% s.incl_proj i]
  incl_proj_of_ne i j h := by simp [reassoc_of% s.incl_proj_of_ne i j h]
  support := s.support
  sum_proj_incl := by
    have : ∀ i, (e.inv ≫ s.proj i ≫ (e' i).hom) ≫ (e' i).inv ≫ s.incl i ≫ e.hom =
        e.inv ≫ (s.proj i ≫ s.incl i) ≫ e.hom := fun i => by simp
    simp only [this]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, s.sum_proj_incl, Category.id_comp,
      e.inv_hom_id]

variable {k : Type*} [CommRing k] [Linear k C]

/-- Functionals on the maps to a split object are families of functionals. -/
def dualEquiv (A : C) : Module.Dual k (A ⟶ B) ≃ₗ[k] ∀ i, Module.Dual k (A ⟶ a i) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i => LinearMap.lcomp k k (Linear.rightComp k A (s.incl i))) <| by
    classical
    have hsum : ∀ z : A ⟶ B, ∑ i ∈ s.support, (z ≫ s.proj i) ≫ s.incl i = z := fun z => by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, s.sum_proj_incl, Category.comp_id]
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => LinearMap.ext fun z => ?_, fun ψ =>
      ⟨∑ i ∈ s.support, LinearMap.comp (ψ i) (Linear.rightComp k A (s.proj i)),
        funext fun j => LinearMap.ext fun y => ?_⟩⟩
    · rw [← hsum z, map_sum]
      exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (congrFun hφ i) (z ≫ s.proj i)
    · have hj : ∀ i ≠ j, ψ i ((y ≫ s.incl j) ≫ s.proj i) = 0 := fun i hi => by
        rw [Category.assoc, s.incl_proj_of_ne j i hi.symm, comp_zero, map_zero]
      have hy : ψ j ((y ≫ s.incl j) ≫ s.proj j) = ψ j y := by
        rw [Category.assoc, s.incl_proj, Category.comp_id]
      change (∑ i ∈ s.support, LinearMap.comp (ψ i) (Linear.rightComp k A (s.proj i)))
        (y ≫ s.incl j) = ψ j y
      rw [LinearMap.sum_apply]
      refine (Finset.sum_eq_single j (fun i _ hi => hj i hi) fun hj' => ?_).trans hy
      have h0 : y = 0 := by
        rw [← Category.comp_id y, ← s.incl_proj j, ← Category.assoc, ← hsum (y ≫ s.incl j),
          Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Category.assoc, s.incl_proj_of_ne i j (fun h => hj' (h ▸ hi)), comp_zero]
      simp [h0]

/-- Two functors to modules are isomorphic when, naturally, the first is dual to the maps into the
members of a split object `B`, the maps into `B` are the maps into an object `T`, and the second
functor is dual to these. -/
theorem nonempty_iso_of_duals {k : Type u} [CommRing k] {M D H : Type*} [Category M] [Category D]
    [Category H] [Preadditive D] [Preadditive H] [Linear k D] [Linear k H]
    {F G : M ⥤ ModuleCat.{v} k} {A : M ⥤ D} {L : M ⥤ H} {B : D} {T : H} {a : ι → D}
    (s : FiniteSplitting B a)
    (e : ∀ m, F.obj m ≃ₗ[k] ∀ n, Module.Dual k (A.obj m ⟶ a n))
    (he : ∀ {m m'} (f : m ⟶ m') (x : F.obj m) (n : ι) (y : A.obj m' ⟶ a n),
      e m' ((F.map f).hom x) n y = e m x n (A.map f ≫ y))
    (Θ : ∀ m, (A.obj m ⟶ B) ≃ₗ[k] (L.obj m ⟶ T))
    (hΘ : ∀ {m m'} (f : m ⟶ m') (y : A.obj m' ⟶ B), Θ m (A.map f ≫ y) = L.map f ≫ Θ m' y)
    (π : ∀ m, G.obj m ≃ₗ[k] Module.Dual k (L.obj m ⟶ T))
    (hπ : ∀ {m m'} (f : m ⟶ m') (x : G.obj m) (y : L.obj m' ⟶ T),
      π m' ((G.map f).hom x) y = π m x (L.map f ≫ y)) : Nonempty (F ≅ G) := by
  let ε : ∀ m, G.obj m ≃ₗ[k] ∀ n, Module.Dual k (A.obj m ⟶ a n) := fun m =>
    (π m).trans ((Θ m).dualMap.trans (s.dualEquiv (A.obj m)))
  have hε : ∀ {m m'} (f : m ⟶ m') (x : G.obj m) (n : ι) (y : A.obj m' ⟶ a n),
      ε m' ((G.map f).hom x) n y = ε m x n (A.map f ≫ y) := fun {m m'} f x n y => by
    change π m' ((G.map f).hom x) (Θ m' (y ≫ s.incl n)) = π m x (Θ m ((A.map f ≫ y) ≫ s.incl n))
    rw [hπ, Category.assoc, hΘ]
  refine ⟨NatIso.ofComponents (fun m => ((e m).trans (ε m).symm).toModuleIso) fun {m m'} f =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (ε m').injective (funext fun n =>
      LinearMap.ext fun y => ?_))⟩
  change ε m' ((ε m').symm (e m' ((F.map f).hom x))) n y =
    ε m' ((G.map f).hom ((ε m).symm (e m x))) n y
  rw [hε, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, he]

/-- `nonempty_iso_of_duals` for composites of functors, restricted to a full subcategory. -/
theorem nonempty_ι_comp_iso {k : Type u} [CommRing k] {C D D' H C' : Type*} [Category C]
    [Category D] [Category D'] [Category H] [Category.{v} C'] [Preadditive D] [Preadditive H]
    [Preadditive C'] [Linear k D] [Linear k H] [Linear k C'] {Q : ObjectProperty C}
    {Q' : ObjectProperty H} {F : C ⥤ ModuleCat.{v} k} {E : C ⥤ C} {S : C ⥤ D} {f : D ⥤ D'}
    {g : D' ⥤ H} {h : H ⥤ C'} {P : C'} {B : D} {T : H} {a : ι → D}
    (s : FiniteSplitting B a)
    (e : ∀ M, F.obj M ≃ₗ[k] ∀ n, Module.Dual k (S.obj (E.obj M) ⟶ a n))
    (he : ∀ ⦃M N⦄ (φ : M ⟶ N) (x : F.obj M) (n : ι) (y : S.obj (E.obj N) ⟶ a n),
      e N ((F.map φ).hom x) n y = e M x n (S.map (E.map φ) ≫ y))
    (Θ : ∀ M : Q.FullSubcategory,
      (S.obj (E.obj M.obj) ⟶ B) ≃ₗ[k] (g.obj (f.obj (S.obj M.obj)) ⟶ T))
    (hΘ : ∀ ⦃M N : Q.FullSubcategory⦄ (φ : M ⟶ N) (y : S.obj (E.obj N.obj) ⟶ B),
      Θ M (S.map (E.map φ.hom) ≫ y) = g.map (f.map (S.map φ.hom)) ≫ Θ N y)
    (π : ∀ V, Q' V → (P ⟶ h.obj V) ≃ₗ[k] Module.Dual k (V ⟶ T))
    (hπ : ∀ ⦃V W⦄ (hV : Q' V) (hW : Q' W) (φ : V ⟶ W) (x : P ⟶ h.obj V) (y : W ⟶ T),
      π W hW (x ≫ h.map φ) y = π V hV x (φ ≫ y))
    (hQ : ∀ M, Q M → Q' (g.obj (f.obj (S.obj M)))) :
    Nonempty (Q.ι ⋙ F ≅ Q.ι ⋙ S ⋙ f ⋙ g ⋙ h ⋙ (linearCoyoneda k C').obj (op P)) :=
  s.nonempty_iso_of_duals (F := Q.ι ⋙ F) (A := Q.ι ⋙ E ⋙ S) (L := Q.ι ⋙ S ⋙ f ⋙ g)
    (G := Q.ι ⋙ S ⋙ f ⋙ g ⋙ h ⋙ (linearCoyoneda k C').obj (op P))
    (fun M => e M.obj) (fun φ x n y => he φ.hom x n y) Θ (fun φ y => hΘ φ y)
    (fun M => π _ (hQ _ M.property)) fun _ x y => hπ _ _ _ x y

end FiniteSplitting

end CategoryTheory
