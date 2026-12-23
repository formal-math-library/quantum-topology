import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# A semilattice as a symmetric monoidal quasicategory

The nerves of the powers of a join semilattice with a least element form a symmetric monoidal
quasicategory, with joins as tensor products.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

/-- A power of a partially ordered set, ordered coordinatewise. -/
def SupPower (P : Type) (k : ℕ) : Type := Fin k → P

instance (P : Type) [PartialOrder P] (k : ℕ) : PartialOrder (SupPower P k) :=
  inferInstanceAs (PartialOrder (Fin k → P))

variable (P : Type) [SemilatticeSup P] [OrderBot P]

/-- Joins over the preimages, as a map of powers of a semilattice. -/
def supPush {X Y : SegalGamma} (f : X ⟶ Y) : SupPower P X.card →o SupPower P Y.card where
  toFun v j := (Finset.univ.filter fun i ↦ f.toFun i = some j).sup v
  monotone' _ _ h _ := Finset.sup_mono_fun fun i _ ↦ h i

variable {P}

theorem supPush_id (X : SegalGamma) (v : SupPower P X.card) : supPush P (𝟙 X) v = v := by
  funext j
  show (Finset.univ.filter fun i ↦ some i = some j).sup v = v j
  simp [Finset.filter_eq']
  exact Finset.sup_singleton

theorem supPush_comp {X Y Z : SegalGamma} (f : X ⟶ Y) (g : Y ⟶ Z) (v : SupPower P X.card) :
    supPush P (f ≫ g) v = supPush P g (supPush P f v) := by
  funext c
  show (Finset.univ.filter fun i ↦ (f ≫ g).toFun i = some c).sup v =
    (Finset.univ.filter fun j ↦ g.toFun j = some c).sup
      fun j ↦ (Finset.univ.filter fun i ↦ f.toFun i = some j).sup v
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun j hj ↦
      Finset.sup_le fun i hi ↦ ?_)
  · replace hi : (f.toFun i).bind g.toFun = some c := (Finset.mem_filter.1 hi).2
    obtain ⟨j, hj, hc⟩ := Option.bind_eq_some_iff.1 hi
    exact le_trans (Finset.le_sup (f := v) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hj⟩))
      (Finset.le_sup (f := supPush P f v) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hc⟩))
  · refine Finset.le_sup (f := v) (Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩)
    show (f.toFun i).bind g.toFun = some c
    rw [(Finset.mem_filter.1 hi).2]
    exact (Finset.mem_filter.1 hj).2

variable (P)

/-- The diagram of nerves of powers of a semilattice. -/
def supDiagram : SegalGamma ⥤ SSet.{0} where
  obj X := nerve (SupPower P X.card)
  map f := nerveMap (supPush P f).monotone.functor
  map_id X := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.ext_of_isThin (funext fun i ↦ supPush_id X _))
  map_comp f g := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.ext_of_isThin (funext fun i ↦ supPush_comp f g _))

variable {P}

theorem supPush_proj (m : ℕ) (β : Fin m) (v : SupPower P m) :
    supPush P (SegalGamma.proj m β) v 0 = v β := by
  have : (Finset.univ.filter fun i : Fin m ↦
      (if i = β then some (0 : Fin 1) else none) = some 0) = {β} := by
    ext i; by_cases h : i = β <;> simp [h]
  exact (congrArg (fun s ↦ Finset.sup s v) this).trans Finset.sup_singleton

variable (P)

/-- The Segal maps of the powers of a semilattice are isomorphisms. -/
theorem isIso_supSegal (m : ℕ) :
    IsIso (Pi.lift fun β : Fin m ↦ (supDiagram P).map (SegalGamma.proj m β)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  let π := fun β : Fin m ↦ (Pi.π (fun _ : Fin m ↦ (supDiagram P).obj (SegalGamma.mk 1)) β).app l
  have hπ : ∀ (s : ((supDiagram P).obj (SegalGamma.mk m)).obj l) β,
      π β ((Pi.lift fun β : Fin m ↦ (supDiagram P).map (SegalGamma.proj m β)).app l s) =
        ((supDiagram P).map (SegalGamma.proj m β)).app l s := fun s β ↦
    ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u l)
      (Pi.lift_π (fun β : Fin m ↦ (supDiagram P).map (SegalGamma.proj m β)) β)) s
  have hval : ∀ (s : ((supDiagram P).obj (SegalGamma.mk m)).obj l) β i,
      (show ComposableArrows _ _ from
        ((supDiagram P).map (SegalGamma.proj m β)).app l s).obj i (0 : Fin 1) =
      (show ComposableArrows (SupPower P m) _ from s).obj i β := fun s β i ↦ supPush_proj m β _
  constructor
  · intro s t h
    refine nerve.ext_of_isThin (funext fun i ↦ funext fun β ↦ ?_)
    have := congrArg (fun p ↦ (show ComposableArrows (SupPower P 1) _ from π β p).obj i 0) h
    simp only [hπ] at this
    exact ((hval s β i).symm.trans this).trans (hval t β i)
  · intro t
    refine ⟨Monotone.functor (f := fun i β ↦
        (show ComposableArrows (SupPower P 1) _ from π β t).obj i 0)
      (fun i j h β ↦ (leOfHom ((show ComposableArrows (SupPower P 1) _ from π β t).map
          (homOfLE h))) 0),
      ?_⟩
    have hinj : ∀ p q, (∀ β, π β p = π β q) → p = q := fun p q h ↦ by
      refine ((isIso_iff_bijective _).1 (inferInstance :
        IsIso (piObjIso (fun _ : Fin m ↦ (supDiagram P).obj (SegalGamma.mk 1)) l).hom)).1 ?_
      refine Concrete.limit_ext (Discrete.functor fun _ : Fin m ↦
        ((supDiagram P).obj (SegalGamma.mk 1)).obj l) _ _ fun j ↦ ?_
      obtain ⟨β⟩ := j
      have e := piObjIso_hom_comp_π (fun _ : Fin m ↦ (supDiagram P).obj (SegalGamma.mk 1)) l β
      exact ((ConcreteCategory.congr_hom e p).trans (h β)).trans
          (ConcreteCategory.congr_hom e q).symm
    refine hinj _ _ fun β ↦ (hπ _ β).trans (nerve.ext_of_isThin (funext fun i ↦ funext fun a ↦ ?_))
    obtain rfl : a = 0 := Fin.eq_zero a
    exact hval _ β i

/-- A semilattice with joins as tensor product. -/
noncomputable def supMonoidal : SymmetricMonoidalQuasicategory.{0} where
  diagram := supDiagram P
  isQuasicategory X := inferInstanceAs (SSet.Quasicategory (nerve _))
  segal m :=
    have := isIso_supSegal P m
    SSet.isCategoricalEquivalence_of_isIso _

end Canon
