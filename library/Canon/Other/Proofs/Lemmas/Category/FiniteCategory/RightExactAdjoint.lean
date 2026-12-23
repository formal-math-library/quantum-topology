import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.Separator
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Right exact functors out of finite categories have right adjoints

Let `F` be a right exact linear functor out of a finite category with a projective separator `Q`,
and `Y` an object such that the morphisms `F Q ⟶ Y` form a finite-dimensional space. The sum of
one copy of `Q` for each member of a basis of that space maps to `Y` after applying `F`, and its
largest quotient through which this map still factors represents `Hom(F -, Y)`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [IsFiniteCategory k C] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]

/-- For a right exact linear functor `F` out of a finite category and an object `Y` with
finite-dimensional spaces of morphisms into it, there is a universal morphism from `F` to `Y`. -/
theorem exists_universal_of_rightExact (F : C ⥤ E) [F.Additive] [F.Linear k]
    [PreservesFiniteColimits F] (Y : E) [∀ X : C, Module.Finite k (F.obj X ⟶ Y)] :
    ∃ (R : C) (ε : F.obj R ⟶ Y), ∀ (X : C) (f : F.obj X ⟶ Y),
      ∃! g : X ⟶ R, F.map g ≫ ε = f := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨Q, hP, hQ⟩ := exists_projective_separator k C
  let b := Module.finBasis k (F.obj Q ⟶ Y)
  let R₀ : C := ⨁ fun _ : Fin (Module.finrank k (F.obj Q ⟶ Y)) => Q
  let ι := biproduct.ι fun _ : Fin (Module.finrank k (F.obj Q ⟶ Y)) => Q
  let ev : F.obj R₀ ⟶ Y :=
    ∑ i, F.map (biproduct.π (fun _ : Fin (Module.finrank k (F.obj Q ⟶ Y)) => Q) i) ≫ b i
  have hι : ∀ i, F.map (ι i) ≫ ev = b i := fun i => by
    simp only [ev, ι, Preadditive.comp_sum, ← Category.assoc, ← F.map_comp]
    rw [Finset.sum_eq_single i
      (fun j _ hj => by rw [biproduct.ι_π_ne _ (Ne.symm hj), F.map_zero, zero_comp]) (by simp)]
    simp
  let T : (Q ⟶ R₀) →ₗ[k] (F.obj Q ⟶ Y) :=
    (Linear.rightComp k (F.obj Q) ev).comp (F.mapLinearMap k)
  let h := Module.finBasis k T.ker
  let d : (⨁ fun _ : Fin (Module.finrank k T.ker) => Q) ⟶ R₀ :=
    biproduct.desc fun j => (h j : Q ⟶ R₀)
  have hd : F.map d ≫ ev = 0 := by
    have e := congrArg F.map
      (biproduct.total (f := fun _ : Fin (Module.finrank k T.ker) => Q))
    rw [F.map_sum, F.map_id] at e
    rw [← Category.id_comp (F.map d ≫ ev), ← e, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [F.map_comp, Category.assoc]
    rw [← F.map_comp_assoc (biproduct.ι _ j), biproduct.ι_desc]
    exact (congrArg _ (h j).2).trans comp_zero
  let hc : IsColimit (CokernelCofork.ofπ (F.map (cokernel.π d))
      (by rw [← F.map_comp, cokernel.condition, F.map_zero])) :=
    isColimitCoforkMapOfIsColimit' F (cokernel.condition d) (cokernelIsCokernel d)
  obtain ⟨ε, hε⟩ := CokernelCofork.IsColimit.desc' hc ev hd
  simp only [CokernelCofork.π_ofπ] at hε
  refine ⟨cokernel d, ε, fun X f => ?_⟩
  -- morphisms out of the separator
  have hex : ∀ g : F.obj Q ⟶ Y, ∃ u : Q ⟶ cokernel d, F.map u ≫ ε = g := fun g =>
    ⟨(∑ i, b.repr g i • ι i) ≫ cokernel.π d, by
      rw [F.map_comp, Category.assoc, hε, F.map_sum, Preadditive.sum_comp]
      simp only [F.map_smul, Linear.smul_comp, hι, b.sum_repr]⟩
  have huniq : ∀ u : Q ⟶ cokernel d, F.map u ≫ ε = 0 → u = 0 := fun u hu => by
    let v := Projective.factorThru u (cokernel.π d)
    have hv : v ≫ cokernel.π d = u := Projective.factorThru_comp _ _
    have hmem : v ∈ T.ker := by
      change F.map v ≫ ev = 0
      rw [← hε, ← F.map_comp_assoc, hv, hu]
    have hvs : v = ∑ j, h.repr ⟨v, hmem⟩ j • (h j : Q ⟶ R₀) := by
      exact (congrArg T.ker.subtype (h.sum_repr ⟨v, hmem⟩)).symm.trans
        (by simp only [map_sum, map_smul, Submodule.subtype_apply])
    have hj : ∀ j, (h j : Q ⟶ R₀) ≫ cokernel.π d = 0 := fun j => by
      have e : (h j : Q ⟶ R₀) = biproduct.ι _ j ≫ d :=
        (biproduct.ι_desc (fun j => (h j : Q ⟶ R₀)) j).symm
      rw [e, Category.assoc, cokernel.condition, comp_zero]
    rw [← hv, hvs, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Linear.smul_comp, hj, smul_zero]
  -- every object is a quotient of copies of the separator
  choose u hu using hex
  let a := Module.finBasis k (Q ⟶ X)
  let e : (⨁ fun _ : Fin (Module.finrank k (Q ⟶ X)) => Q) ⟶ X := biproduct.desc fun j => a j
  have : Epi e := exists_epi_copies_of_separator hQ X
  let φ : (⨁ fun _ : Fin (Module.finrank k (Q ⟶ X)) => Q) ⟶ cokernel d :=
    biproduct.desc fun j => u (F.map (a j) ≫ f)
  have hφ : F.map φ ≫ ε = F.map e ≫ f := by
    have ht := congrArg F.map
      (biproduct.total (f := fun _ : Fin (Module.finrank k (Q ⟶ X)) => Q))
    rw [F.map_sum, F.map_id] at ht
    rw [← Category.id_comp (F.map φ ≫ ε), ← Category.id_comp (F.map e ≫ f), ← ht,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [φ, e, F.map_comp, Category.assoc]
    rw [← F.map_comp_assoc (biproduct.ι _ j), ← F.map_comp_assoc (biproduct.ι _ j),
      biproduct.ι_desc, biproduct.ι_desc, hu]
  have hk : kernel.ι e ≫ φ = 0 := hQ _ fun g => huniq _ (by
    simp only [F.map_comp, Category.assoc, hφ]
    rw [← F.map_comp_assoc (kernel.ι e), kernel.condition, F.map_zero, zero_comp, comp_zero])
  refine ⟨Abelian.epiDesc e φ hk, ?_, fun g hg => ?_⟩
  · change F.map _ ≫ ε = f
    have : Epi (F.map e) := inferInstance
    rw [← cancel_epi (F.map e), ← F.map_comp_assoc, Abelian.comp_epiDesc, hφ]
  · rw [← sub_eq_zero]
    refine hQ _ fun l => huniq _ ?_
    have hg' : F.map (Abelian.epiDesc e φ hk) ≫ ε = f := by
      have : Epi (F.map e) := inferInstance
      rw [← cancel_epi (F.map e), ← F.map_comp_assoc, Abelian.comp_epiDesc, hφ]
    rw [F.map_comp, Category.assoc, F.map_sub, Preadditive.sub_comp, hg, hg', sub_self, comp_zero]

variable (k) in
/-- A right exact linear functor from a finite category to a category with finite-dimensional
spaces of morphisms has a right adjoint. -/
theorem isLeftAdjoint_of_rightExact
    [∀ X Y : E, Module.Finite k (X ⟶ Y)] (F : C ⥤ E) [F.Additive] [F.Linear k]
    [PreservesFiniteColimits F] : F.IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun Y => ?_
  obtain ⟨R, ε, hR⟩ := exists_universal_of_rightExact (k := k) F Y
  choose g hg hu using hR
  have ht : IsTerminal (CostructuredArrow.mk ε : CostructuredArrow F Y) :=
    IsTerminal.ofUniqueHom (fun A => CostructuredArrow.homMk (g A.left A.hom) (hg _ _))
      fun A m => CostructuredArrow.ext _ _ (hu _ _ m.left (CostructuredArrow.w m))
  exact ht.hasTerminal

end Canon
