import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.Tori.Mates.FieldCopies

/-!
# Maps to constant sheaves in one degree

Over a field, maps to an object in degree zero are determined by its linear forms.  So maps from a
connective sheaf on a prestack to the pullback of such an object from the point are determined at a
point that determines the functions.

## Main results

* `SatakeTheory.CoarseFunctor.eq_of_forall_comp_eq`: linear forms;
* `SatakeTheory.CoarseFunctor.eq_of_constant`: constant sheaves.
-/

universe w u

open CategoryTheory Category Limits Opposite Simplicial SSet InfinityCat InfinityCat.Operators
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsTheory SatakeTheory.Tori
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Arrows to an object in degree zero** over a field are determined by its linear forms. -/
theorem eq_of_forall_comp_eq {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [HasCoproducts.{w} C] [LocallySmall.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
    (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
    (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0) {A V : C}
    (hV : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ V)) {f g : A ⟶ V}
    (h : ∀ l : V ⟶ O, f ≫ l = g ≫ l) : f = g := by
  -- the case of the generator
  have key (x : O ⟶ V) (hx : ∀ l : V ⟶ O, x ≫ l = 0) : x = 0 := by
    obtain ⟨B, i, ⟨hi⟩⟩ := exists_isColimit_copies hρ hc hgen hO hV
    let F : B → C := fun _ => O
    let e : V ≅ ∐ F := hi.coconePointUniqueUpToIso (colimit.isColimit _)
    obtain ⟨s, hs⟩ := hc F (x ≫ e.hom)
    have h0 : x ≫ e.hom = 0 := by
      rw [← hs, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hx (e.hom ≫ sigmaProj F j)
      rw [← assoc] at this
      rw [← assoc, this, zero_comp]
    rw [← cancel_mono e.hom, h0, zero_comp]
  -- sums of shifts of the generator
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ A) := fun n => scalarModule ρ n A
  let b := fun n : ℤ => Module.Free.chooseBasis K (O⟦n⟧ ⟶ A)
  have : ∀ n, Small.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ A)) := fun n =>
    small_of_injective (b n).injective
  obtain ⟨hA⟩ := nonempty_isColimit_of_basis hρ hc hgen hO fun n => (b n).reindex (equivShrink _)
  refine Cofan.IsColimit.hom_ext hA _ _ fun j => ?_
  by_cases hj : j.1 = 0
  · let e : O⟦j.1⟧ ≅ O := (shiftFunctorZero' C _ hj).app O
    let x : O⟦j.1⟧ ⟶ A := (Cofan.mk A fun j : Σ n, Shrink.{w} (Module.Free.ChooseBasisIndex K
      (O⟦n⟧ ⟶ A)) => (b j.1).reindex (equivShrink _) j.2).inj j
    change x ≫ f = x ≫ g
    rw [← cancel_epi e.inv, ← sub_eq_zero]
    refine key _ fun l => ?_
    rw [Preadditive.sub_comp, assoc, assoc, assoc, assoc, h, sub_self]
  · have := hV _ hj
    exact Subsingleton.elim _ _

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh

variable {V : qcohHo.obj (op (point k))}
  (hV : ∀ n : ℤ, n ≠ 0 → ∀ K : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
    IsShift (QCoh (point k) : SSet.{u + 1}) n (structureSheaf (point k)) K →
      Subsingleton ((hoObj K : qcohHo.obj (op (point k))) ⟶ V))

include hV

/-- Maps to a module in degree zero over the point are determined by its linear forms. -/
theorem eq_of_forall_comp_unitSheaf_eq {A : qcohHo.obj (op (point k))} {f g : A ⟶ V}
    (h : ∀ l : V ⟶ unitSheaf (point k), f ≫ l = g ≫ l) : f = g := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hq
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  subst hO
  let A' : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k))) := A
  let V' : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k))) := V
  refine eq_of_forall_comp_eq (A := A') (V := V') hρ hc hgen hsh (fun n hn => ?_) h
  let K' := (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))) n).obj
    (hoObj (structureSheaf (point k)))
  exact hV n hn K'.as.as ((isShift_iff (suspensionHoQCoh hq (point k))
    (isStableCategory_qcoh (point k)) n _ _).2 ⟨Iso.refl _⟩)

/-- **Maps from connective to constant sheaves** in one degree are determined at a point. -/
theorem eq_of_constant {T : Prestack k} (hT : IsUniversallyLeftAdjointable (toPoint T))
    {z : point k ⟶ T} (hz : IsDeterminedAt T fun _ : Unit => z) {B : qcohHo.obj (op T)}
    (hB : connectiveHo T B) {f f' : B ⟶ (sheafPullback (toPoint T)).obj V}
    (h : (sheafPullback z).map f = (sheafPullback z).map f') : f = f' := by
  obtain ⟨A, η, hη, -⟩ := hT.exists_isKeptUniversal (isEquivalence_toAnimated k) B
  obtain ⟨α, rfl⟩ := (hη V).2 f
  obtain ⟨α', rfl⟩ := (hη V).2 f'
  refine congrArg (fun α => η ≫ (sheafPullback (toPoint T)).map α)
    (eq_of_forall_comp_unitSheaf_eq hV fun l => (hη _).1
      (hz.eq_of_iso (eqToIso (sheafPullback_unitSheaf _)) hB fun _ => ?_))
  simp only [Functor.map_comp] at h ⊢
  simp only [← Category.assoc]
  rw [h]

end SatakeTheory.CoarseFunctor

end
