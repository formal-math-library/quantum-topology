/-
Functors from the category of framed tangles to the modules over a topological ribbon Hopf algebra.
-/
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Published3.Hadic.ModuleBraiding
import Canon.QuantumInvariant.KillingLinkValue.RibbonModule

/-!
# Ribbon functors into the modules over a topological ribbon Hopf algebra

Let `A` be a topological ribbon Hopf algebra over `k⟦X⟧` with the R-matrix `R` and the ribbon
element `v`. A braided functor from the category of framed tangles to the topologically free modules
over `A`, braided by `R`, whose values have finite rank and which sends the twist to the action of
`v⁻¹`, is the same as a ribbon functor to the ribbon category
`QuantumInvariant.RibbonModule` of the modules of finite rank.

## Main results

* `CategoryTheory.ObjectProperty.liftBraided`: braided functors into a full monoidal subcategory.
* `QuantumInvariant.RibbonModule.exists_isRibbonFunctor`: from the first form to the second.
* `QuantumInvariant.RibbonModule.exists_braided`: from the second form to the first.
-/

open CategoryTheory MonoidalCategory PowerSeries Hadic TangleB
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v v₁ u₁ v₂ u₂

namespace CategoryTheory.ObjectProperty

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) (h : ∀ X, P (F.obj X))

/-- A monoidal functor whose values have a monoidal property is monoidal as a functor to the full
subcategory. -/
def liftCoreMonoidal [F.Monoidal] : (P.lift F h).CoreMonoidal where
  εIso := P.isoMk (Functor.Monoidal.εIso F)
  μIso X Y := P.isoMk (Functor.Monoidal.μIso F X Y)
  μIso_hom_natural_left f Z := ObjectProperty.hom_ext _ (by exact μ_natural_left F f Z)
  μIso_hom_natural_right Z f := ObjectProperty.hom_ext _ (by exact μ_natural_right F Z f)
  associativity X Y Z := ObjectProperty.hom_ext _ (by exact associativity F X Y Z)
  left_unitality X := ObjectProperty.hom_ext _ (by exact left_unitality F X)
  right_unitality X := ObjectProperty.hom_ext _ (by exact right_unitality F X)

/-- A braided functor whose values have a monoidal property is braided as a functor to the full
subcategory. -/
abbrev liftBraided [BraidedCategory C] [BraidedCategory D] [F.Braided] : (P.lift F h).Braided where
  toMonoidal := (P.liftCoreMonoidal F h).toMonoidal
  braided X Y := ObjectProperty.hom_ext _ (by exact Functor.LaxBraided.braided (F := F) X Y)

end CategoryTheory.ObjectProperty

/-- Multiplication by a power series commutes with every series of linear maps. -/
theorem FormalHom.comp_smul_id {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : ℕ → (V →ₗ[k] W)) (y : k⟦X⟧) :
    comp g (fun n => coeff n y • LinearMap.id) = comp (fun n => coeff n y • LinearMap.id) g := by
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
  rfl

/-- Multiplication by a power series is unchanged by a change of the module. -/
theorem FormalHom.comp_smul_id_comp {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {g : ℕ → (V →ₗ[k] W)} {f : ℕ → (W →ₗ[k] V)}
    (h : comp g f = const LinearMap.id) (y : k⟦X⟧) :
    comp (comp g (fun n => coeff n y • LinearMap.id)) f = fun n => coeff n y • LinearMap.id := by
  rw [comp_smul_id, comp_assoc, h, comp_const_id]

namespace QuantumInvariant.RibbonModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

section Standard

variable {R : completedTensor k A A} {hΔ : IsBialgebra k Δ ε}

/-- The standard monoidal structure on the topologically free modules is the only one. -/
theorem eq_monoidalCategory {M : MonoidalCategory (TopologicallyFreeModule k A)}
    {B : BraidedCategory (TopologicallyFreeModule k A)}
    (h : Published3.IsRMatrixBraiding hΔ R M B) :
    M = TopologicallyFreeModule.monoidalCategory hΔ := by
  have e := h.2.1
  cases M
  subst e
  rfl

/-- The standard braiding of the topologically free modules is the only one. -/
theorem eq_braidedCategory (hR : IsUniversalRMatrix k Δ R)
    {B : @BraidedCategory (TopologicallyFreeModule k A) _
      (TopologicallyFreeModule.monoidalCategory hΔ)}
    (h : Published3.IsRMatrixBraiding hΔ R _ B) :
    B = TopologicallyFreeModule.braidedCategory hΔ hR := by
  have e : B.braiding = (TopologicallyFreeModule.braidedCategory hΔ hR).braiding := by
    funext V W
    exact Iso.ext (eq_of_heq (h.2.2 V W))
  cases B
  cases e
  rfl

end Standard

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {v : A} (hS : IsAntipode k Δ ε S) (hv : IsRibbonElement k Δ ε S R v)

/-- A braided functor from the category of framed tangles to the topologically free modules whose
values have finite rank and which sends the twist to the action of `v⁻¹` is a ribbon functor to the
modules of finite rank. -/
theorem exists_isRibbonFunctor {M : MonoidalCategory (TopologicallyFreeModule k A)}
    {B : BraidedCategory (TopologicallyFreeModule k A)}
    (hMB : Published3.IsRMatrixBraiding hS.isBialgebra R M B)
    (F : FT ⥤ TopologicallyFreeModule k A) [F.Braided]
    (hF : ∀ w, Module.Finite k (F.obj w).V ∧ (F.map (FT.twist.hom.app w)).1 =
      FormalHom.ofSeries (FormalSeries.toPowerSeries ((F.obj w).ρ (Ring.inverse v)))) :
    ∃ (G : FT ⥤ RibbonModule hS hv) (_ : G.Braided),
      TensorCat.IsRibbonFunctor G FT.twist (twist hS hv) ∧ (∀ w, (G.obj w).obj = F.obj w) ∧
        ∀ (f : FT.of [] ⟶ FT.of []) (y : k⟦X⟧), (∀ n, (F.map f).1 n = coeff n y • LinearMap.id) →
          scalar hS hv (Functor.LaxMonoidal.ε G ≫ G.map f ≫ η G) = y := by
  obtain rfl := eq_monoidalCategory hMB
  obtain rfl := eq_braidedCategory hv.toIsUniversalRMatrix hMB
  let := TopologicallyFreeModule.monoidalCategory hS.isBialgebra
  let := TopologicallyFreeModule.braidedCategory hS.isBialgebra hv.toIsUniversalRMatrix
  have := isMonoidal_finite hS.isBialgebra
  let P : ObjectProperty (TopologicallyFreeModule k A) := fun M => Module.Finite k M.V
  let : (P.lift F fun w => (hF w).1).Braided := P.liftBraided F fun w => (hF w).1
  refine ⟨P.lift F fun w => (hF w).1, P.liftBraided F fun w => (hF w).1, ⟨FT.isRibbon_twist,
    isRibbon_twist hS hv, fun w => ObjectProperty.hom_ext _ (Subtype.ext (hF w).2)⟩,
    fun w => rfl, fun f y hy => PowerSeries.ext fun n => ?_⟩
  have e : (Functor.LaxMonoidal.ε F ≫ F.map f ≫ η F).1 =
      fun n => coeff n y • (LinearMap.id : k →ₗ[k] k) := by
    change FormalHom.comp (FormalHom.comp (η F).1 (F.map f).1) (Functor.LaxMonoidal.ε F).1 = _
    rw [funext hy]
    exact FormalHom.comp_smul_id_comp (congrArg Subtype.val (Functor.Monoidal.ε_η F)) y
  rw [scalar, coeff_mk]
  exact (LinearMap.congr_fun (congrFun e n) (1 : k)).trans (mul_one (coeff n y))

/-- An endomorphism of the unit object is the multiplication by its series. -/
theorem hom_eq_scalar (f : 𝟙_ (RibbonModule hS hv) ⟶ 𝟙_ (RibbonModule hS hv)) :
    f.hom.1 = fun n => coeff n (scalar hS hv f) • (LinearMap.id : k →ₗ[k] k) := by
  funext n
  refine LinearMap.ext_ring ?_
  rw [scalar, coeff_mk]
  exact (mul_one ((show k →ₗ[k] k from f.hom.1 n) 1)).symm

/-- A ribbon functor from the category of framed tangles to the modules of finite rank is a braided
functor to the topologically free modules whose values have finite rank and which sends the twist to
the action of `v⁻¹`. -/
theorem exists_braided (G : FT ⥤ RibbonModule hS hv) [G.Braided]
    (hG : TensorCat.PreservesTwist G FT.twist (twist hS hv)) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k A))
      (B : BraidedCategory (TopologicallyFreeModule k A)) (F : FT ⥤ TopologicallyFreeModule k A)
      (_ : F.Braided), Published3.IsRMatrixBraiding hS.isBialgebra R M B ∧
        (∀ w, Module.Finite k (F.obj w).V ∧ (F.map (FT.twist.hom.app w)).1 =
          FormalHom.ofSeries (FormalSeries.toPowerSeries ((F.obj w).ρ (Ring.inverse v)))) ∧
        (∀ w, F.obj w = (G.obj w).obj) ∧ ∀ (f : FT.of [] ⟶ FT.of []) n, (F.map f).1 n =
          coeff n (scalar hS hv (Functor.LaxMonoidal.ε G ≫ G.map f ≫ η G)) • LinearMap.id := by
  let M := TopologicallyFreeModule.monoidalCategory hS.isBialgebra
  let B := TopologicallyFreeModule.braidedCategory hS.isBialgebra hv.toIsUniversalRMatrix
  have := isMonoidal_finite hS.isBialgebra
  let P : ObjectProperty (TopologicallyFreeModule k A) := fun M => Module.Finite k M.V
  let G' : FT ⥤ P.FullSubcategory := G
  let b : G'.Braided := ‹G.Braided›
  refine ⟨M, B, G' ⋙ P.ι, inferInstance, ⟨hv.toIsUniversalRMatrix, rfl, fun _ _ => HEq.rfl⟩,
    fun w => ⟨(G.obj w).property, congrArg (fun f => f.hom.1) (hG w)⟩, fun w => rfl,
    fun f => congrFun ?_⟩
  have e : G.map f = η G ≫ (Functor.LaxMonoidal.ε G ≫ G.map f ≫ η G) ≫ Functor.LaxMonoidal.ε G := by
    simp only [Category.assoc, Functor.Monoidal.η_ε, Functor.Monoidal.η_ε_assoc]
    exact (Category.comp_id _).symm
  refine (congrArg (fun f => f.hom.1) e).trans (Eq.trans ?_ (FormalHom.comp_smul_id_comp
    (congrArg (fun f => f.hom.1) (Functor.Monoidal.η_ε G)) _))
  exact congrArg (fun z => FormalHom.comp (FormalHom.comp (Functor.LaxMonoidal.ε G).hom.1 z)
    (η G).hom.1) (hom_eq_scalar hS hv (Functor.LaxMonoidal.ε G ≫ G.map f ≫ η G))

end QuantumInvariant.RibbonModule
