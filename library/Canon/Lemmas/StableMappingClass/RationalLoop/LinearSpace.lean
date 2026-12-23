import Canon.Lemmas.SSet.KanOfAddCommGroup
import Canon.Lemmas.StableMappingClass.RationalLoop.PairMonoid
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Simplicial vector spaces as homotopy monoids

The underlying simplicial set of a simplicial rational vector space is a Kan complex and a
commutative monoid; maps into it form a vector space.

## Main definitions

* `StableMappingClass.RationalLoop.underlying`: the underlying simplicial set.
* `StableMappingClass.RationalLoop.linearMonoid`: the addition as a homotopy monoid.

## Main results

* `StableMappingClass.RationalLoop.exists_cone_homotopy`: null homotopies by cones.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The underlying simplicial set of a simplicial vector space. -/
def underlying (V : SMod) : SSet.{0} := V ⋙ forget _

variable {V : SMod} {L L' : SSet.{0}}

instance (n : SimplexCategoryᵒᵖ) : AddCommGroup ((underlying V).obj n) :=
  inferInstanceAs (AddCommGroup (V.obj n))

instance (n : SimplexCategoryᵒᵖ) : Module ℚ ((underlying V).obj n) :=
  inferInstanceAs (Module ℚ (V.obj n))

/-- The structure maps of an underlying simplicial set are additive. -/
theorem underlying_map_add {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x y : (underlying V).obj n) :
    (underlying V).map φ (x + y) = (underlying V).map φ x + (underlying V).map φ y :=
  map_add (V.map φ).hom x y

instance : SSet.KanComplex (underlying V) :=
  SSet.kanComplex_of_addCommGroup _ fun φ x y => underlying_map_add φ x y

/-- Maps into a simplicial vector space are linear maps out of the free one. -/
def linearExtEquiv : (L ⟶ underlying V) ≃ (freeS.obj L ⟶ V) where
  toFun f :=
    { app := fun n => ModuleCat.freeDesc (↾fun x => (f.app n x : V.obj n))
      naturality := fun n m φ => freeS_ext fun x => by
        refine (congrArg (fun t => (ModuleCat.freeDesc (↾fun x => (f.app m x : V.obj m))).hom t)
          (map_simplexElt_face L φ x)).trans ?_
        refine (ModuleCat.freeDesc_apply _ _).trans ?_
        exact (NatTrans.naturality_apply f φ x).trans
          (congrArg (V.map φ).hom (ModuleCat.freeDesc_apply _ x).symm) }
  invFun u :=
    { app := fun n => ↾fun x => (u.app n).hom (simplexElt x)
      naturality := fun n m φ => by
        ext x
        exact (congrArg (u.app m).hom (map_simplexElt_face L φ x).symm).trans
          (ConcreteCategory.congr_hom (u.naturality φ) (simplexElt x)) }
  left_inv f := by
    ext n x
    exact ModuleCat.freeDesc_apply _ x
  right_inv u := NatTrans.ext (funext fun n => freeS_ext fun x => ModuleCat.freeDesc_apply _ x)

instance : AddCommGroup (L ⟶ underlying V) := linearExtEquiv.addCommGroup

instance : Module ℚ (L ⟶ underlying V) := linearExtEquiv.module ℚ

/-- Sums of maps are pointwise. -/
theorem add_app (f g : L ⟶ underlying V) (n : SimplexCategoryᵒᵖ) (x : L.obj n) :
    (f + g).app n x = f.app n x + g.app n x :=
  congrArg₂ (fun a b : V.obj n => a + b) (ModuleCat.freeDesc_apply _ x)
    (ModuleCat.freeDesc_apply _ x)

/-- Scalar multiples of maps are pointwise. -/
theorem smul_app (r : ℚ) (f : L ⟶ underlying V) (n : SimplexCategoryᵒᵖ) (x : L.obj n) :
    (r • f).app n x = r • f.app n x :=
  congrArg (fun a : V.obj n => r • a) (ModuleCat.freeDesc_apply _ x)

/-- Composing before is additive. -/
theorem comp_add (k : L' ⟶ L) (f g : L ⟶ underlying V) : k ≫ (f + g) = k ≫ f + k ≫ g := by
  ext n x
  exact (add_app f g n _).trans (add_app (k ≫ f) (k ≫ g) n x).symm

/-- Composing before sends zero to zero. -/
theorem comp_zero' (k : L' ⟶ L) : k ≫ (0 : L ⟶ underlying V) = 0 := rfl

/-- Composing before commutes with scalars. -/
theorem comp_smul (k : L' ⟶ L) (r : ℚ) (f : L ⟶ underlying V) : k ≫ (r • f) = r • (k ≫ f) := by
  ext n x
  exact (smul_app r f n _).trans (smul_app r (k ≫ f) n x).symm

/-- Constant maps at zero vanish. -/
theorem const_zero : (SSet.const (0 : (underlying V).obj (op ⦋0⦌)) : L ⟶ underlying V) = 0 := by
  ext n x
  exact map_zero (V.map _).hom

/-- The pointwise addition map. -/
def addMap (V : SMod) : underlying V ⊗ underlying V ⟶ underlying V :=
  fst _ _ + snd _ _

/-- Pairing and adding is the sum. -/
theorem lift_addMap (f g : L ⟶ underlying V) : lift f g ≫ addMap V = f + g := by
  rw [addMap, comp_add, lift_fst, lift_snd]

/-- Composing before commutes with differences. -/
theorem comp_sub (k : L' ⟶ L) (f g : L ⟶ underlying V) : k ≫ (f - g) = k ≫ f - k ≫ g := by
  rw [eq_sub_iff_add_eq, ← comp_add, sub_add_cancel]

variable (V) in
/-- The addition of a simplicial vector space, as a homotopy monoid. -/
def linearMonoid : HMonoid (underlying V) where
  mul := addMap V
  one := 0
  one_mul := Homotopic.of_eq (by rw [lift_addMap, const_zero, zero_add])
  mul_assoc := Homotopic.of_eq (by
    have e1 : underlying V ◁ addMap V ≫ addMap V =
        fst _ _ + (snd _ _ ≫ fst _ _ + snd _ _ ≫ snd _ _) := by
      rw [show underlying V ◁ addMap V = lift (fst _ _) (snd _ _ ≫ addMap V) from
        (by ext : 1 <;> simp), lift_addMap, addMap, comp_add]
    have e2 : addMap V ▷ underlying V ≫ addMap V =
        (fst _ _ ≫ fst _ _ + fst _ _ ≫ snd _ _) + snd _ _ := by
      rw [show addMap V ▷ underlying V = lift (fst _ _ ≫ addMap V) (snd _ _) from
        (by ext : 1 <;> simp), lift_addMap, addMap, comp_add]
    rw [e1, e2, comp_add, comp_add, associator_hom_fst, associator_hom_snd_fst,
      associator_hom_snd_snd, add_assoc])
  mul_comm := Homotopic.of_eq (by
    rw [addMap, comp_add, braiding_hom_fst, braiding_hom_snd, add_comm])

/-- The unit map is zero. -/
theorem linearMonoid_unit : (linearMonoid V).unit L = 0 :=
  const_zero

/-- The product is the sum. -/
theorem linearMonoid_prod (f g : L ⟶ underlying V) : (linearMonoid V).prod f g = f + g :=
  lift_addMap f g

/-- Multiples are scalar multiples. -/
theorem linearMonoid_multiple (f : L ⟶ underlying V) :
    ∀ k, (linearMonoid V).multiple f k = (k : ℚ) • f
  | 0 => linearMonoid_unit.trans (by rw [Nat.cast_zero, zero_smul])
  | k + 1 => by
    rw [HMonoid.multiple, linearMonoid_prod, linearMonoid_multiple f k, Nat.cast_succ, add_smul,
      one_smul, add_comm]

/-- Sums respect homotopy. -/
theorem Homotopic.add {f f' g g' : L ⟶ underlying V} (hf : Homotopic f f')
    (hg : Homotopic g g') : Homotopic (f + g) (f' + g') := by
  rw [← linearMonoid_prod, ← linearMonoid_prod]
  exact (linearMonoid V).prod_congr hf hg

/-- Scalar multiples respect homotopy. -/
theorem Homotopic.smul {f g : L ⟶ underlying V} (h : Homotopic f g) (r : ℚ) :
    Homotopic (r • f) (r • g) := by
  have e : ∀ u : L ⟶ underlying V, u ≫ (r • 𝟙 (underlying V)) = r • u := fun u => by
    rw [comp_smul, Category.comp_id]
  rw [← e f, ← e g]
  exact h.comp_right _

/-- The cone map from the cylinder on a simplex to the next simplex. -/
def coneMap (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[n + 1] where
  app m := ↾fun p => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun j => if (SSet.stdSimplex.objEquiv p.2).toOrderHom j = 0 then 0
        else ((SSet.stdSimplex.objEquiv p.1).toOrderHom j).succ
      monotone' := fun j j' h => by
        have hs := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h
        have ht := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h
        dsimp only
        split_ifs with a a'
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (ht.trans (le_of_eq ‹_›)) (Fin.zero_le _)) a
        · exact Fin.succ_le_succ_iff.2 hs })
  naturality _ _ _ := rfl

/-- The cone starts at the vertex zero. -/
theorem ι₀_coneMap (n : ℕ) :
    (SSet.ι₀ : (Δ[n] : SSet.{0}) ⟶ _) ≫ coneMap n =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine NatTrans.ext (funext fun m => ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

/-- The cone ends at the zeroth face. -/
theorem ι₁_coneMap (n : ℕ) :
    (SSet.ι₁ : (Δ[n] : SSet.{0}) ⟶ _) ≫ coneMap n = SSet.stdSimplex.δ 0 := by
  refine NatTrans.ext (funext fun m => ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

/-- A simplex with vanishing positive faces gives a homotopy of zero with its zeroth face, constant
on the boundary. -/
theorem exists_cone_homotopy {n : ℕ} (w : Δ[n + 1] ⟶ underlying V)
    (hw : ∀ i : Fin (n + 1), SSet.stdSimplex.δ i.succ ≫ w = 0) :
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ underlying V, SSet.ι₀ ≫ H = 0 ∧
      SSet.ι₁ ≫ H = SSet.stdSimplex.δ 0 ≫ w ∧ (∂Δ[n]).ι ▷ Δ[1] ≫ H = 0 := by
  have key : ∀ {m : SimplexCategoryᵒᵖ} (f : m.unop ⟶ ⦋n + 1⦌) (i : Fin (n + 1)),
      (∀ j, f.toOrderHom j ≠ i.succ) → w.app m (SSet.stdSimplex.objEquiv.symm f) = 0 := by
    intro m f i hf
    have h := congrArg (fun φ => φ.app m
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.factor_δ f i.succ))) (hw i)
    rw [← SimplexCategory.factor_δ_spec f i.succ hf]
    exact h
  refine ⟨coneMap n ≫ w, ?_, ?_, ?_⟩
  · ext m x
    exact key _ 0 fun j => (Fin.succ_ne_zero _).symm
  · rw [← Category.assoc, ι₁_coneMap]
  · ext m ⟨⟨s, hs⟩, t⟩
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, (SSet.stdSimplex.objEquiv s).toOrderHom j ≠ i := by
      simpa [SSet.boundary, Function.Surjective] using! hs
    refine key _ i fun j => ?_
    show (if (SSet.stdSimplex.objEquiv t).toOrderHom j = 0 then 0
      else ((SSet.stdSimplex.objEquiv s).toOrderHom j).succ) ≠ i.succ
    split_ifs
    · exact (Fin.succ_ne_zero _).symm
    · exact fun e => hi j (Fin.succ_injective _ e)

end StableMappingClass.RationalLoop
