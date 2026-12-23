import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.Spine
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ElementLists
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Values of a product-preserving diagram at the sum of a finite family

A diagram of spaces on polynomial algebras which takes the initial algebra to a point and coproducts
to products takes the sum of a finite family of algebras to the product of the values.

## Main results

* `SatakeTheory.AnimatedEquivalence.exists_iso_familySum_succ`: the sum of a family is the coproduct
  of its first member and the sum of the others.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_toFamilyValues`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat DerivedGeometry CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k]

/-- Maps out of a coproduct of polynomial algebras are pairs of maps. -/
theorem existsUnique_sumDesc {a b c : PolynomialAlgebraCat k} (f : a ⟶ c) (g : b ⟶ c) :
    ∃! φ : a.sum b ⟶ c, a.inl b ≫ φ = f ∧ a.inr b ≫ φ = g := by
  obtain ⟨φ, hφ⟩ := (bijective_restrict c.Ring a b).2 (f, g)
  refine ⟨φ, ⟨congrArg Prod.fst hφ, congrArg Prod.snd hφ⟩, fun ψ hψ => ?_⟩
  exact (bijective_restrict c.Ring a b).1 ((Prod.ext hψ.1 hψ.2).trans hφ.symm)

/-- The sum of a family is the coproduct of its first member and the sum of the others. -/
theorem exists_iso_familySum_succ {N : ℕ} (b : Fin (N + 1) → PolynomialAlgebraCat k) :
    ∃ φ : (b 0).sum (familySum fun j : Fin N => b j.succ) ⟶ familySum b, IsIso φ ∧
      (b 0).inl _ ≫ φ = familyIncl b 0 ∧
      (b 0).inr _ ≫ φ = familyDesc fun j => familyIncl b j.succ := by
  let t := familySum fun j : Fin N => b j.succ
  obtain ⟨φ, ⟨h₁, h₂⟩, -⟩ := existsUnique_sumDesc (familyIncl b 0)
    (familyDesc (b := fun j : Fin N => b j.succ) fun j => familyIncl b j.succ)
  let ψ : familySum b ⟶ (b 0).sum t := familyDesc (Fin.cases ((b 0).inl t)
    fun j => familyIncl (fun j : Fin N => b j.succ) j ≫ (b 0).inr t)
  have hψ₀ : familyIncl b 0 ≫ ψ = (b 0).inl t := familyIncl_desc _ 0
  have hψ : ∀ j : Fin N, familyIncl b j.succ ≫ ψ =
      familyIncl (fun j : Fin N => b j.succ) j ≫ (b 0).inr t := fun j => familyIncl_desc _ j.succ
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, h₁, h₂⟩
  · refine (existsUnique_sumDesc ((b 0).inl t) ((b 0).inr t)).unique ⟨?_, ?_⟩
      ⟨Category.comp_id _, Category.comp_id _⟩
    · rw [← Category.assoc, h₁, hψ₀]
    · rw [← Category.assoc, h₂]
      refine familySum_hom_ext fun j => ?_
      rw [← Category.assoc, familyIncl_desc, hψ]
  · refine familySum_hom_ext fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [← Category.assoc, hψ₀, h₁, Category.comp_id]
    · rw [← Category.assoc, hψ, Category.assoc, h₂, familyIncl_desc, Category.comp_id]

variable {Y : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}

/-- A product-preserving diagram takes the sum of a finite family to the product of the values, up
to weak equivalence. -/
theorem isWeakEquivalence_piLift_familyIncl (hY : IsProductPreservingAlgebra k (spacesOfFunctor Y))
    (N : ℕ) (b : Fin N → PolynomialAlgebraCat k) :
    IsWeakEquivalence (Pi.lift fun j => (Y.map (familyIncl b j).op).hom) := by
  have := fun a => (Y.obj a).property
  induction N with
  | zero =>
    have e : familySum b = ⟨0⟩ := congrArg PolynomialAlgebraCat.mk (Fin.sum_univ_zero _)
    have h : IsWeakEquivalence (toUnit (Y.obj (op (familySum b))).obj) := by
      rw [e]
      exact hY.1.isWeakEquivalence
    rw [show Pi.lift (fun j : Fin 0 => (Y.map (familyIncl b j).op).hom) =
      toUnit (Y.obj (op (familySum b))).obj ≫ Pi.lift (fun j : Fin 0 => j.elim0) from
        Limits.Pi.hom_ext _ _ fun j => j.elim0]
    exact h.comp (isWeakEquivalence_pi_lift_of_isTerminal isTerminalTensorUnit
      (fun j : Fin 0 => j.elim0) _)
  | succ N ih =>
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_iso_familySum_succ b
    refine CobordismLurie.isWeakEquivalence_pi_lift_cons (Z := (Y.obj (op (familySum b))).obj)
      (Y.map (familyIncl b 0).op).hom
      (Y.map (familyDesc (b := fun j : Fin N => b j.succ) fun j => familyIncl b j.succ).op).hom
      (fun j => (Y.map (familyIncl (fun j : Fin N => b j.succ) j).op).hom) _ rfl (fun j => ?_) ?_
      (ih _)
    · refine (congrArg InducedCategory.Hom.hom (congrArg Y.map (congrArg Quiver.Hom.op
        (familyIncl_desc (b := fun j : Fin N => b j.succ)
          (fun j => familyIncl b j.succ) j)))).symm.trans ?_
      rw [op_comp, Y.map_comp]
      rfl
    · have h := hY.2 (b 0) (familySum fun j : Fin N => b j.succ)
      rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor] at h
      have hφ' : IsIso (Y.map φ.op).hom :=
        inferInstanceAs (IsIso ((ObjectProperty.ι _).map (Y.map φ.op)))
      have e : ∀ {c} (i : c ⟶ (b 0).sum (familySum fun j : Fin N => b j.succ)) {f},
          i ≫ φ = f → (Y.map φ.op).hom ≫ (Y.map i.op).hom = (Y.map f.op).hom := by
        rintro c i _ rfl
        rw [op_comp, Y.map_comp]
        rfl
      rw [← e _ h₁, ← e _ h₂, ← CartesianMonoidalCategory.comp_lift]
      exact (isWeakEquivalence_of_isIso _).comp h.isWeakEquivalence

/-- The products of the values in each degree are the products of the simplicial sets. -/
theorem exists_iso_familyValues (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) {N : ℕ}
    (b : (Fin N → PolynomialAlgebraCat k)ᵒᵖ) :
    ∃ e : (∏ᶜ fun j => X.obj (op (b.unop j))) ≅ (familyValues X N).obj b, ∀ {Z : SSet.{u}}
      (f : Z ⟶ (familyValues X N).obj b) (g : ∀ j, Z ⟶ X.obj (op (b.unop j))),
      (∀ m (z : Z.obj m) j, (f.app m z : ∀ j, (X.obj (op (b.unop j))).obj m) j = (g j).app m z) →
        f = Pi.lift g ≫ e.hom := by
  let p (j) : (familyValues X N).obj b ⟶ X.obj (op (b.unop j)) :=
    { app := fun m => ↾fun x : ∀ j, (X.obj (op (b.unop j))).obj m => x j
      naturality := fun _ _ _ => rfl }
  let q : (∏ᶜ fun j => X.obj (op (b.unop j))) ⟶ (familyValues X N).obj b :=
    { app := fun m => ↾fun z j => (Pi.π (fun j => X.obj (op (b.unop j))) j).app m z
      naturality := fun m l θ => by
        refine ConcreteCategory.hom_ext _ _ fun z => funext fun j => ?_
        exact NatTrans.naturality_apply (Pi.π (fun j => X.obj (op (b.unop j))) j) θ z }
  have hext : ∀ {Z : SSet.{u}} {f g : Z ⟶ (familyValues X N).obj b},
      (∀ j, f ≫ p j = g ≫ p j) → f = g := fun {Z f g} h => by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => funext fun j => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) z
  have hq : ∀ j, q ≫ p j = Pi.π _ j := fun j => rfl
  refine ⟨⟨q, Pi.lift p, Limits.Pi.hom_ext _ _ fun j => ?_, hext fun j => ?_⟩, fun f g h => ?_⟩
  · rw [Category.assoc, Pi.lift_π, Category.id_comp, hq]
  · rw [Category.assoc, hq, Pi.lift_π, Category.id_comp]
  · refine hext fun j => ?_
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (Pi.lift g ≫ ·) (hq j)).symm
    rw [Pi.lift_π]
    exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => h m z j

/-- **A product-preserving diagram takes the sum of a finite family to the product of the values**,
up to weak equivalence. -/
theorem isWeakEquivalence_toFamilyValues (hY : IsProductPreservingAlgebra k (spacesOfFunctor Y))
    (N : ℕ) (b : (Fin N → PolynomialAlgebraCat k)ᵒᵖ) :
    IsWeakEquivalence ((toFamilyValues (Y ⋙ ObjectProperty.ι _) N).app b) := by
  obtain ⟨e, he⟩ := exists_iso_familyValues (Y ⋙ ObjectProperty.ι _) b
  rw [he ((toFamilyValues (Y ⋙ ObjectProperty.ι _) N).app b)
    (fun j => (Y.map (familyIncl b.unop j).op).hom) fun _ _ _ => rfl]
  exact (isWeakEquivalence_piLift_familyIncl hY N b.unop).comp (isWeakEquivalence_of_isIso _)

end SatakeTheory.AnimatedEquivalence

end
