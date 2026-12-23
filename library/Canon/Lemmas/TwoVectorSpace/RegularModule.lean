/-
Additive functors on finitely generated free modules and their value at the ring.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Field.Equiv
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Additive functors on finite free modules are determined at the ring

Let `R` be a ring all of whose finitely generated modules are free (a field, for instance) and
`D` a preadditive category. Every finitely generated module is then a retract of a finite power
of `R`, so that for additive functors `F`, `G` from finitely generated `R`-modules to `D`
evaluation at the module `R` is injective on natural transformations `F ⟶ G`, and its image
consists of the morphisms `F(R) ⟶ G(R)` that commute with the endomorphisms of `R`.

* `FGModuleCat.sum_coord_comp_toSpanSingleton`: the identity of a module with a finite basis is
  the sum of the projections onto the lines of the basis.
* `FGModuleCat.natTrans_ext_of_app_regular`, `FGModuleCat.exists_natTrans_app_regular`:
  injectivity of evaluation at `R`, and its image.
* `FGModuleCat.free_of_fin_one_fun`, `FGModuleCat.exists_natTrans_app_fin_one_fun`: the case of
  the ring `k¹` of functions on one point with values in a field `k`, where evaluation at the
  ring is also surjective for `k`-linear functors.
-/

namespace FGModuleCat

open CategoryTheory

universe u v w

variable {R : Type u} [Ring R]

/-- The identity of a module with a finite basis is the sum, over the basis, of the coordinate
followed by the inclusion of the line through the basis vector. -/
theorem sum_coord_comp_toSpanSingleton {ι : Type*} [Fintype ι] (N : FGModuleCat.{u} R)
    (b : Module.Basis ι R N) :
    ∑ i, (FGModuleCat.ofHom (b.coord i) : N ⟶ FGModuleCat.of R R) ≫
      FGModuleCat.ofHom (LinearMap.toSpanSingleton R N (b i)) = 𝟙 N := by
  have h : ∀ (f : ι → (N ⟶ N)) (x : N), (∑ i, f i).hom.hom x = ∑ i, (f i).hom.hom x :=
    fun f x => by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  ext x
  rw [h]
  exact b.sum_repr x

/-- A finitely generated free module is a retract of a finite power of the ring: its identity
is a finite sum of morphisms that factor through the ring. -/
theorem exists_sum_comp_eq_id (N : FGModuleCat.{u} R) [Module.Free R N] :
    ∃ (n : ℕ) (π : Fin n → (N ⟶ FGModuleCat.of R R)) (ι : Fin n → (FGModuleCat.of R R ⟶ N)),
      ∑ i, π i ≫ ι i = 𝟙 N :=
  ⟨_, _, _, sum_coord_comp_toSpanSingleton N
    ((Module.Free.chooseBasis R N).reindex (Fintype.equivFin _))⟩

variable {D : Type w} [Category.{v} D] [Preadditive D]

/-- A natural transformation out of an additive functor on finitely generated modules, all of
them free, is determined by its component at the ring. -/
theorem natTrans_ext_of_app_regular (hfree : ∀ N : FGModuleCat.{u} R, Module.Free R N)
    {F G : FGModuleCat.{u} R ⥤ D} [F.Additive] {η θ : F ⟶ G}
    (h : η.app (FGModuleCat.of R R) = θ.app (FGModuleCat.of R R)) : η = θ := by
  ext N
  have := hfree N
  obtain ⟨n, π, ι, hsum⟩ := exists_sum_comp_eq_id N
  have key : ∀ ζ : F ⟶ G, ζ.app N =
      ∑ i, F.map (π i) ≫ ζ.app (FGModuleCat.of R R) ≫ G.map (ι i) := fun ζ => by
    calc ζ.app N = F.map (𝟙 N) ≫ ζ.app N := by rw [F.map_id, Category.id_comp]
      _ = ∑ i, F.map (π i ≫ ι i) ≫ ζ.app N := by
        rw [← hsum, F.map_sum, Preadditive.sum_comp]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [F.map_comp, Category.assoc, ζ.naturality]
  rw [key η, key θ, h]

/-- A morphism `F(R) ⟶ G(R)` between the values at the ring of additive functors on finitely
generated modules, all of them free, is the component of a natural transformation as soon as it
commutes with the endomorphisms of the module `R`. -/
theorem exists_natTrans_app_regular (hfree : ∀ N : FGModuleCat.{u} R, Module.Free R N)
    {F G : FGModuleCat.{u} R ⥤ D} [F.Additive] [G.Additive]
    (f : F.obj (FGModuleCat.of R R) ⟶ G.obj (FGModuleCat.of R R))
    (hf : ∀ c : FGModuleCat.of R R ⟶ FGModuleCat.of R R, F.map c ≫ f = f ≫ G.map c) :
    ∃ η : F ⟶ G, η.app (FGModuleCat.of R R) = f := by
  have hex := fun N : FGModuleCat.{u} R => haveI := hfree N; exists_sum_comp_eq_id N
  choose n π ι hsum using hex
  have hnat : ∀ {N N' : FGModuleCat.{u} R} (g : N ⟶ N'),
      F.map g ≫ (∑ j, F.map (π N' j) ≫ f ≫ G.map (ι N' j)) =
        (∑ i, F.map (π N i) ≫ f ≫ G.map (ι N i)) ≫ G.map g := by
    intro N N' g
    calc F.map g ≫ ∑ j, F.map (π N' j) ≫ f ≫ G.map (ι N' j)
        = ∑ j, ∑ i, F.map (π N i) ≫ f ≫ G.map (ι N i ≫ g ≫ π N' j) ≫ G.map (ι N' j) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Category.assoc, ← F.map_comp]
          conv_lhs => rw [← Category.id_comp g, ← hsum N]
          rw [Preadditive.sum_comp, Preadditive.sum_comp, F.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Category.assoc, Category.assoc, F.map_comp, Category.assoc, ← Category.assoc _ f,
            hf, Category.assoc]
      _ = ∑ i, F.map (π N i) ≫ f ≫ G.map (ι N i) ≫ G.map g := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : ∑ j, (ι N i ≫ g ≫ π N' j) ≫ ι N' j = ι N i ≫ g := by
            simp only [Category.assoc, ← Preadditive.comp_sum]
            rw [hsum, Category.comp_id]
          simp only [← G.map_comp, ← Preadditive.comp_sum, ← G.map_sum]
          rw [h2]
      _ = _ := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
  refine ⟨⟨fun N => ∑ i, F.map (π N i) ≫ f ≫ G.map (ι N i), fun N N' g => hnat g⟩, ?_⟩
  show ∑ i, F.map (π _ i) ≫ f ≫ G.map (ι _ i) = f
  calc ∑ i, F.map (π _ i) ≫ f ≫ G.map (ι _ i)
      = ∑ i, f ≫ G.map (π _ i ≫ ι _ i) := Finset.sum_congr rfl fun i _ => by
        rw [← Category.assoc, hf, Category.assoc, G.map_comp]
    _ = f := by
        rw [← Preadditive.comp_sum, ← G.map_sum, hsum, G.map_id, Category.comp_id]

section FinOne

variable {k : Type u} [Field k]

/-- The ring `k¹` of functions on one point with values in a field is a field: all its modules
are free. -/
theorem free_of_fin_one_fun (M : Type*) [AddCommGroup M] [Module (Fin 1 → k) M] :
    Module.Free (Fin 1 → k) M :=
  @Module.Free.of_divisionRing (Fin 1 → k) M
    (MulEquiv.isField (Field.toIsField k) (MulEquiv.funUnique (Fin 1) k)).toField.toDivisionRing
    _ _

/-- An endomorphism of the module `k¹` over itself is multiplication by a scalar of `k`. -/
theorem exists_eq_smul_id_fin_one_fun
    (c : FGModuleCat.of (Fin 1 → k) (Fin 1 → k) ⟶ FGModuleCat.of (Fin 1 → k) (Fin 1 → k)) :
    ∃ a : k, c = a • 𝟙 _ := by
  refine ⟨(show Fin 1 → k from c.hom.hom (1 : Fin 1 → k)) 0, ?_⟩
  ext x
  have hx : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hx
  exact (mul_one _).symm

/-- Evaluation at the ring is surjective on natural transformations between `k`-linear functors
on the finitely generated modules over `k¹`. -/
theorem exists_natTrans_app_fin_one_fun [Linear k D] {F G : FGModuleCat.{u} (Fin 1 → k) ⥤ D}
    [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (f : F.obj (FGModuleCat.of (Fin 1 → k) (Fin 1 → k)) ⟶
      G.obj (FGModuleCat.of (Fin 1 → k) (Fin 1 → k))) :
    ∃ η : F ⟶ G, η.app (FGModuleCat.of (Fin 1 → k) (Fin 1 → k)) = f :=
  exists_natTrans_app_regular (fun N => free_of_fin_one_fun N) f fun c => by
    obtain ⟨a, rfl⟩ := exists_eq_smul_id_fin_one_fun c
    rw [F.map_smul, G.map_smul, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]

end FinOne

end FGModuleCat
