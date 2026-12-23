import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.Pointed

/-!
# Iterated strict loops at an object

The strict `k`-fold loops of a `(k + n)`-uple simplicial space at an object `c` form an `n`-uple
simplicial space: the cells of size `1` in the first `k` directions all whose faces there are
degeneracies of `c`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {k n : ℕ}

namespace MultiSimplicialSpace

/-- A map of multi-simplices collapses an outer direction if its component in one of the first
`k` directions is constant. -/
def CollapsesOuter {p v : MultiSimplex (k + n)} (f : p ⟶ v) : Prop :=
  ∃ (i : Fin k) (e : Fin ((v (Fin.castAdd n i)).len + 1)),
    f (Fin.castAdd n i) = SimplexCategory.const _ _ e

/-- The simplices at index `j` all whose restrictions along maps collapsing an outer direction
are degeneracies of `c`. -/
def loopsSubcomplex (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) (j : MultiSimplex n) :
    ((X.innerPart fun _ ↦ ⦋1⦌).obj (op j)).Subcomplex :=
  ⨅ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)
    (_ : CollapsesOuter f),
      (SSet.Subcomplex.ofSimplex (degenerate c p)).preimage (X.map f.op)

theorem mem_loopsSubcomplex {X : MultiSimplicialSpace.{u} (k + n)} {c : X.Object}
    {j : MultiSimplex n} {m : SimplexCategoryᵒᵖ}
    {σ : ((X.innerPart fun _ ↦ ⦋1⦌).obj (op j)).obj m} :
    σ ∈ (loopsSubcomplex X c j).obj m ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
        CollapsesOuter f →
          (X.map f.op).app m σ ∈ (SSet.Subcomplex.ofSimplex (degenerate c p)).obj m := by
  simp only [loopsSubcomplex, Subfunctor.iInf_obj, Set.mem_iInter]
  exact Iff.rfl

theorem loopsSubcomplex_le {X : MultiSimplicialSpace.{u} (k + n)} (c : X.Object)
    {j j' : MultiSimplex n} (g : j' ⟶ j) :
    loopsSubcomplex X c j ≤
      (loopsSubcomplex X c j').preimage ((X.innerPart fun _ ↦ ⦋1⦌).map g.op) := by
  intro m σ hσ
  refine mem_loopsSubcomplex.2 fun p f ⟨i, e, he⟩ ↦ ?_
  have h := mem_loopsSubcomplex.1 hσ p
    (f ≫ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g)
    ⟨i, ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g (Fin.castAdd n i)).toOrderHom e,
      by rw [Pi.comp_apply, he]; rfl⟩
  rw [op_comp, X.map_comp] at h
  exact h

/-- The strict `k`-fold loops of a `(k + n)`-uple simplicial space at an object `c`: the strict
fibres of the boundary, one loop giving the strict morphisms from `c` to itself. For an injectively
fibrant space these are the homotopy fibres; the loops of a general space are those of a fibrant
replacement. -/
def loops (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) : MultiSimplicialSpace.{u} n where
  obj j := loopsSubcomplex X c j.unop
  map {j j'} g := SSet.Subcomplex.lift
    ((loopsSubcomplex X c j.unop).ι ≫ (X.innerPart fun _ ↦ ⦋1⦌).map g)
    (fun _ ↦ by rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact loopsSubcomplex_le c g.unop _ hσ)
  map_id j := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.innerPart fun _ ↦ ⦋1⦌).map_id j) m) σ.1
  map_comp f g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.innerPart fun _ ↦ ⦋1⦌).map_comp f g) m) σ.1

/-- A map carries strict loops at an object to strict loops at its image. -/
def loopsMap {X Y : MultiSimplicialSpace.{u} (k + n)} (F : X ⟶ Y) (c : X.Object) :
    loops X c ⟶ loops Y (Object.map F c) where
  app j := SSet.Subcomplex.lift ((loopsSubcomplex X c j.unop).ι ≫ F.app _) (by
    rintro m _ ⟨⟨σ, hσ⟩, rfl⟩
    refine mem_loopsSubcomplex.2 fun p f hf ↦ ?_
    obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (mem_loopsSubcomplex.1 hσ p f hf)
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨a, ?_⟩
    refine Eq.trans (congrArg ((Y.obj (op p)).map a.op) (map_degenerate F c p).symm) ?_
    rw [← NatTrans.naturality_apply (F.app (op p)) a.op, ha]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality f.op) m) σ)
  naturality {j j'} g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.whiskerLeft (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).op F).naturality g) m) σ.1

end MultiSimplicialSpace

end Canon
