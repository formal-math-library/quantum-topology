import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Loops as simplices with constant collapsed restrictions

A simplex is a loop when all its restrictions collapsing an outer direction are the constant
simplices on the base object. So maps into loops are maps whose composites with these restrictions
are constant, with no outer direction the loops are the inner part, and the loops of a product
are the product of the loops.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

variable {k n : ℕ} {X : MultiSimplicialSpace.{u} (k + n)} {c : X.Object} {j : MultiSimplex n}

/-- A loop is a simplex all whose collapsed restrictions are constant at the base object. -/
theorem mem_loopsSubcomplex_iff_const {m : SimplexCategoryᵒᵖ}
    {σ : ((X.innerPart fun _ ↦ ⦋1⦌).obj (op j)).obj m} :
    σ ∈ (loopsSubcomplex X c j).obj m ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
        CollapsesOuter f → (X.map f.op).app m σ =
          (X.obj (op p)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate c p) := by
  refine mem_loopsSubcomplex.trans (forall₂_congr fun p f ↦ imp_congr_right fun _ ↦ ?_)
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha.symm.trans (congrArg (fun g : m.unop ⟶ ⦋0⦌ ↦
      (X.obj (op p)).map g.op (degenerate c p)) (Subsingleton.elim _ _)),
    fun h ↦ ⟨_, h.symm⟩⟩

/-- A map into cells lands in the loops when its composites with the collapsed restrictions are
constant at the base object. -/
theorem range_le_loopsSubcomplex {T : SSet.{u}}
    (u : T ⟶ (X.innerPart fun _ : Fin k ↦ ⦋1⦌).obj (op j))
    (h : ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
      CollapsesOuter f → u ≫ X.map f.op = SSet.const (degenerate c p)) :
    SSet.Subcomplex.range u ≤ loopsSubcomplex X c j := by
  rintro m _ ⟨t, rfl⟩
  exact mem_loopsSubcomplex_iff_const.2 fun p f hf ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h p f hf) m) t

/-- On loops the collapsed restrictions are constant at the base object. -/
theorem loopsSubcomplex_ι_comp {p : MultiSimplex (k + n)}
    {f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j} (hf : CollapsesOuter f) :
    (loopsSubcomplex X c j).ι ≫ X.map f.op = SSet.const (degenerate c p) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  exact mem_loopsSubcomplex_iff_const.1 σ.2 p f hf

/-- With no direction to loop the loops are the inner part. -/
def loopsZeroIso (X : MultiSimplicialSpace.{u} (0 + n)) (c : X.Object) :
    loops X c ≅ X.innerPart fun _ : Fin 0 ↦ ⦋1⦌ :=
  NatIso.ofComponents (fun j ↦
    { hom := (loopsSubcomplex X c j.unop).ι
      inv := SSet.Subcomplex.lift (𝟙 _)
        (range_le_loopsSubcomplex _ fun _ _ ⟨i, _⟩ ↦ i.elim0)
      hom_inv_id := (cancel_mono (loopsSubcomplex X c j.unop).ι).1 rfl
      inv_hom_id := rfl }) fun _ ↦ rfl

section Product

variable {ι : Type} (F : ι → MultiSimplicialSpace.{u} (k + n)) (d : (∏ᶜ F).Object)

/-- The comparison of the loops of a product with the product of the loops. -/
noncomputable def loopsPiComparison :
    loops (∏ᶜ F) d ⟶ ∏ᶜ fun β ↦ loops (F β) (Object.map (Pi.π F β) d) :=
  Pi.lift fun β ↦ loopsMapTo (Pi.π F β) rfl

/-- Maps into a level of a product are determined by their components. -/
theorem piObj_hom_ext {ι : Type} {J : Type} [Category J] (F : ι → J ⥤ SSet.{u}) {a : J}
    {T : SSet.{u}} {u v : T ⟶ (∏ᶜ F).obj a}
    (h : ∀ β, u ≫ (Pi.π F β).app a = v ≫ (Pi.π F β).app a) : u = v := by
  refine (cancel_mono (piObjIso F a).hom).1 (Pi.hom_ext _ _ fun β ↦ ?_)
  rw [Category.assoc, Category.assoc, piObjIso_hom_comp_π, h β]

/-- The loops of a product are the product of the loops. -/
theorem isIso_loopsPiComparison : IsIso (loopsPiComparison F d) := by
  suffices ∀ j, IsIso ((loopsPiComparison F d).app j) from NatIso.isIso_of_isIso_app _
  intro j
  let G := fun β ↦ loops (F β) (Object.map (Pi.π F β) d)
  let a := op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop)
  let P := ∏ᶜ F
  let u : (∏ᶜ G).obj j ⟶ P.obj a :=
    (piObjIso G j).hom ≫ Limits.Pi.map (fun β ↦ (loopsSubcomplex (F β) _ j.unop).ι) ≫
      (piObjIso F a).inv
  have hu : ∀ β, u ≫ (Pi.π F β).app a =
      (Pi.π G β).app j ≫ (loopsSubcomplex (F β) _ j.unop).ι := fun β ↦
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (piObjIso_inv_comp_π F a β)).trans (Limits.Pi.map_π _ β)))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (piObjIso_hom_comp_π G j β))))
  have hmem : ∀ (p : MultiSimplex (k + n))
      (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop),
      CollapsesOuter f → u ≫ P.map f.op = SSet.const (degenerate d p) := fun p f hf ↦ by
    refine piObj_hom_ext F fun β ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) ((Pi.π F β).naturality f.op)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hu β)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (loopsSubcomplex_ι_comp hf)).trans ?_)
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (map_degenerate (Pi.π F β) d p).symm
  let v : (∏ᶜ G).obj j ⟶ (loops P d).obj j :=
    SSet.Subcomplex.lift (B := loopsSubcomplex P d j.unop) u (range_le_loopsSubcomplex _ hmem)
  have hvu : v ≫ (loopsSubcomplex P d j.unop).ι = u := rfl
  have hι : ∀ β, (loopsMapTo (Pi.π F β) (rfl : Object.map (Pi.π F β) d = _)).app j ≫
      (loopsSubcomplex (F β) (Object.map (Pi.π F β) d) j.unop).ι =
        (loopsSubcomplex P d j.unop).ι ≫ (Pi.π F β).app a := fun _ ↦ rfl
  have hv : ∀ β, v ≫ (loopsMapTo (Pi.π F β) (rfl : Object.map (Pi.π F β) d = _)).app j =
      (Pi.π G β).app j := fun β ↦
    (cancel_mono (loopsSubcomplex (F β) (Object.map (Pi.π F β) d) j.unop).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (hι β)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hvu).trans (hu β)))))
  have hπ : ∀ β, (loopsPiComparison F d).app j ≫ (Pi.π G β).app j =
      (loopsMapTo (Pi.π F β) (rfl : Object.map (Pi.π F β) d = _)).app j := fun β ↦
    (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun φ ↦ NatTrans.app φ j) (Pi.lift_π _ β))
  refine ⟨v, ?_, piObj_hom_ext G fun β ↦ ?_⟩
  · refine (cancel_mono (loopsSubcomplex P d j.unop).ι).1 ?_
    refine Eq.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hvu))
      (Eq.trans ?_ (Category.id_comp _).symm)
    refine piObj_hom_ext F (u := (loopsPiComparison F d).app j ≫ u)
      (v := (loopsSubcomplex P d j.unop).ι) fun β ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hu β)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hπ β)).trans (hι β))
  · exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (hπ β)).trans
      ((hv β).trans (Category.id_comp _).symm))

end Product

end Canon.MultiSimplicialSpace
