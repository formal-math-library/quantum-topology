import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Sequences of simplicial sets and sequences of monomorphisms

Every map of simplicial sets is a monomorphism followed by a trivial fibration.  So every sequence
is the image of a sequence of monomorphisms by trivial fibrations, and the legs of the colimit of
the latter are monomorphisms.  A colimit of a sequence pulls back to one.

## Main results

* `SSet.exists_mono_comp_trivialFibration`: the factorisation.
* `SSet.exists_mono_replacement`: sequences of monomorphisms.
* `SSet.mono_ι_of_isColimit`, `SSet.isColimit_of_isPullback`: their colimits.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet

section Factorisation

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

open MorphismProperty

/-- Every map is a monomorphism followed by a trivial fibration. -/
theorem exists_mono_comp_trivialFibration {X Y : SSet.{u}} (f : X ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), Mono i ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp p ∧ i ≫ p = f := by
  let I := SSet.modelCategoryQuillen.I.{u}
  have : MorphismProperty.IsSmall.{u} I := isSmall_ofHoms ..
  have : IsCardinalForSmallObjectArgument I Cardinal.aleph0.{u} :=
    { preservesColimit := fun {A B X Y} i hi f hf => by
        have : IsFinitelyPresentable.{u} A := by
          obtain ⟨n⟩ := hi
          infer_instance
        infer_instance }
  have : HasSmallObjectArgument.{u} I := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩
  let d := factorizationData I.rlp.llp I.rlp f
  refine ⟨d.Z, d.i, d.p, ?_, by rw [SSet.rlp_monomorphisms]; exact d.hp, d.fac⟩
  refine (?_ : I.rlp.llp ≤ monomorphisms SSet.{u}) _ d.hi
  rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
  refine (retracts_monotone ?_).trans (retracts_le _)
  have h : (coproducts.{u} I).pushouts ≤ monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    exact SSet.modelCategoryQuillen.I_le_monomorphisms
  exact (transfiniteCompositionsOfShape_monotone ℕ h).trans
    (transfiniteCompositionsOfShape_le _ _)

end Factorisation

/-- The legs of a colimit of a sequence of monomorphisms are monomorphisms. -/
theorem mono_ι_of_isColimit {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) (n : ℕ) : Mono (c.ι.app n) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun k => (mono_iff_injective _).2 fun x y h => ?_
  have hk := isColimitOfPreserves ((evaluation _ _).obj k) hc
  obtain ⟨l, u, v, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hk).1 h
  have hinj : ∀ m, Mono (F.map (homOfLE (n.le_add_right m))) := fun m => by
    induction m with
    | zero =>
      rw [Subsingleton.elim (homOfLE _) (𝟙 n), F.map_id]
      infer_instance
    | succ m ih =>
      have := hmono (n + m)
      rw [Subsingleton.elim (homOfLE _) (homOfLE (n.le_add_right m) ≫ homOfLE (n + m).le_succ),
        F.map_comp]
      infer_instance
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom u)
  obtain rfl : u = homOfLE (n.le_add_right m) := Subsingleton.elim _ _
  obtain rfl : v = homOfLE (n.le_add_right m) := Subsingleton.elim _ _
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (hinj m) k) e

/-- A colimit of a sequence pulls back to one along any map to its point. -/
theorem isColimit_of_isPullback {F G : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    {d : Cocone G} (α : G ⟶ F) (f : d.pt ⟶ c.pt)
    (h : ∀ n, IsPullback (d.ι.app n) (α.app n) f (c.ι.app n)) : Nonempty (IsColimit d) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun k => ?_⟩
  have hc' := isColimitOfPreserves ((evaluation _ _).obj k) hc
  have hk : ∀ n, IsPullback ((d.ι.app n).app k) ((α.app n).app k) (f.app k) ((c.ι.app n).app k) :=
    fun n => (h n).map ((evaluation _ _).obj k)
  refine Types.FilteredColimit.isColimitOf _ _ (fun z => ?_) fun i j xi xj hij => ?_
  · obtain ⟨n, y, hy⟩ := Types.jointly_surjective_of_isColimit hc' (f.app k z)
    obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback (hk n) z y hy.symm
    exact ⟨n, x, hx.symm⟩
  · change (d.ι.app i).app k xi = (d.ι.app j).app k xj at hij
    have hnat : ∀ {m l : ℕ} (u : m ⟶ l) (x : (G.obj m).obj k),
        (α.app l).app k ((G.map u).app k x) = (F.map u).app k ((α.app m).app k x) := fun u x =>
      congrArg (fun φ => (ConcreteCategory.hom (φ.app k)) x) (α.naturality u)
    have hcond : ∀ m (x : (G.obj m).obj k),
        f.app k ((d.ι.app m).app k x) = (c.ι.app m).app k ((α.app m).app k x) := fun m x =>
      congrArg (fun φ => (ConcreteCategory.hom φ) x) (hk m).w
    obtain ⟨l, u, v, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc').1
      (((hcond i xi).symm.trans (congrArg (f.app k) hij)).trans (hcond j xj))
    refine ⟨l, u, v, Types.ext_of_isPullback (hk l) ?_ ?_⟩
    · exact (congrArg (fun φ => (ConcreteCategory.hom (φ.app k)) xi) (d.w u)).trans
        (hij.trans (congrArg (fun φ => (ConcreteCategory.hom (φ.app k)) xj) (d.w v)).symm)
    · exact (hnat u xi).trans (e.trans (hnat v xj).symm)

/-- A sequence is the image of a sequence of monomorphisms by trivial fibrations. -/
theorem exists_mono_replacement (F : ℕ ⥤ SSet.{u}) :
    ∃ (G : ℕ ⥤ SSet.{u}) (φ : G ⟶ F), (∀ n : ℕ, Mono (G.map (homOfLE n.le_succ))) ∧
      ∀ n, (MorphismProperty.monomorphisms SSet.{u}).rlp (φ.app n) := by
  let Stage (n : ℕ) := { Z : Over (F.obj n) //
    (MorphismProperty.monomorphisms SSet.{u}).rlp Z.hom }
  let first : Stage 0 := ⟨Over.mk (𝟙 _), fun _ _ i _ => ⟨fun {f g} sq =>
    ⟨⟨⟨g, sq.w.symm.trans (Category.comp_id f), Category.comp_id g⟩⟩⟩⟩⟩
  have hnext : ∀ n (Z : Stage n), ∃ (Z' : Stage (n + 1)) (i : Z.1.left ⟶ Z'.1.left),
      Mono i ∧ i ≫ Z'.1.hom = Z.1.hom ≫ F.map (homOfLE n.le_succ) := fun n Z => by
    obtain ⟨P, i, p, hi, hp, h⟩ :=
      exists_mono_comp_trivialFibration (Z.1.hom ≫ F.map (homOfLE n.le_succ))
    exact ⟨⟨Over.mk p, hp⟩, i, hi, h⟩
  choose next i hi hfac using hnext
  let st : ∀ n, Stage n := fun n => Nat.rec first next n
  let G : ℕ ⥤ SSet.{u} := Functor.ofSequence (X := fun n => (st n).1.left) fun n => i n (st n)
  refine ⟨G, NatTrans.ofSequence (fun n => (st n).1.hom) fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [Functor.ofSequence_map_homOfLE_succ]
    exact hfac n (st n)
  · rw [Functor.ofSequence_map_homOfLE_succ]
    exact hi n (st n)
  · exact (st n).2

end SSet
