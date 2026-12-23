import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanOrthogonal
import Canon.Lemmas.MainEquivalence.HorizontalSections.ConnectedLegs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleEndomorphisms
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DiscreteMaps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ShiftFillers

/-!
# Maps of sheaves on products with the Ran space

Maps of quasi-coherent sheaves on `S × Ran X` are glued from maps on the products `S × (X^I)_dR`.
When the spaces of maps there are discrete, a map is determined by these restrictions.  So maps from
a connective sheaf to the pullback of a sheaf in degree zero on an affine `S` are determined on one
slice `S × {x}`, if `X` is a connected smooth proper curve.

## Main definitions and results

* `MainEquivalence.ranSlice`: the slices.
* `MainEquivalence.eq_of_forall_prodTupleRange`: maps are determined on the powers of the curve.
* `MainEquivalence.eq_of_ranSlice`: maps are determined on a slice.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial SSet InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsStatement LanglandsSpectral
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {S : Prestack k}

variable {X} in
variable (S) in
/-- The slice of the product with the Ran space over a point of the curve. -/
abbrev ranSlice (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) : S ⟶ prod S (ranSpace X) :=
  prod.lift (𝟙 S) (toPoint S ≫ z ≫ tupleRange X PUnit.{u + 1})

/-- **Maps of sheaves on the product with the Ran space** are determined on the products with the
powers, if the spaces of maps there are discrete. -/
theorem eq_of_forall_prodTupleRange {M N : (QCoh (prod S (ranSpace X)) : SSet.{u + 1}) _⦋0⦌}
    (hfill : ∀ I : SurjectionIndex.{u}, SpheresBound
      ((QCoh (prod S (tuplesDeRham X (ULift.down I).carrier)) : SSet.{u + 1}).mapSpace
        ((underlyingPullback (prodTupleRange X S (ULift.down I).carrier)).app _ M)
        ((underlyingPullback (prodTupleRange X S (ULift.down I).carrier)).app _ N)))
    {φ ψ : (hoObj M : qcohHo.obj (op (prod S (ranSpace X)))) ⟶ hoObj N}
    (h : ∀ I : SurjectionIndex.{u},
      (sheafPullback (prodTupleRange X S (ULift.down I).carrier)).map φ =
        (sheafPullback (prodTupleRange X S (ULift.down I).carrier)).map ψ) : φ = ψ := by
  have := quasicategory_dgAlgebra k
  have := fun X : Prestack k => quasicategory_qcoh X
  let f (I : SurjectionIndex.{u}) := prodTupleRange X S (ULift.down I).carrier
  let p := (sheafArrows M N).hom
  have hp : leftFibrations p := leftFibrations_sheafArrows M N
  obtain ⟨Φ, hΦ⟩ := exists_isArrowsIso (M := M) (N := N)
    (p := 𝟙 (dgPoints (prod S (ranSpace X)) : SSet.{u + 1}))
    (Category.id_comp _).symm (Category.id_comp _).symm
  choose Ψ hΨ using fun I => exists_isArrowsIso (qcohValue_underlyingPullback (f I) M)
    (qcohValue_underlyingPullback (f I) N)
  have hsq (I) (v) : mapπ₀ (mapOver.restrict (dgPointsMap (f I)) p) (mapπ₀ Φ.hom (π₀.mk v)) =
      mapπ₀ (Ψ I).hom (π₀.mk ((mapSpaceMap (underlyingPullback (f I)) M N).app _ v)) := by
    refine (mapπ₀_comp_apply _ _ _).symm.trans ?_
    refine (congrArg (fun F => mapπ₀ F (π₀.mk v))
      (hΦ.mapSpaceMap_comp (f I) (Category.comp_id _) (hΨ I))).symm.trans ?_
    exact (mapπ₀_comp_apply _ _ _).trans rfl
  obtain ⟨v, rfl⟩ := exists_mapClass_eq φ
  obtain ⟨w, rfl⟩ := exists_mapClass_eq ψ
  have hK {A : SSet.{u + 1}} (a : A ⟶ dgPoints (prod S (ranSpace X))) : KanComplex (mapOver a p) :=
    hp.kanComplex_mapOver a
  have hloc := (isHomotopyEquivalence_restrict_tuplesToRan X S p hp).bijective_mapπ₀
  refine mapClass_eq_iff.2 (injective_mapπ₀_of_retract Φ.hom_inv_id (hloc.1 ?_))
  obtain ⟨e⟩ := nonempty_edge_restrict_of_legs
    (leg := fun I : SurjectionIndex.{u} => (tuplesToRan X S).app (op I))
    (h := totalDesc (tuplesToRan X S)) hp (fun _ _ _ => rfl)
    (fun f => ((tuplesToRan X S).naturality f.op).trans (Category.comp_id _))
    (fun I => (hfill I).of_retract (Ψ I).inv_hom_id) (s := Φ.hom.app _ v) (s' := Φ.hom.app _ w)
    fun I => by
      have e := mapClass_eq_iff.1 ((map_mapClass _ v).symm.trans ((h I).trans (map_mapClass _ w)))
      exact @exists_edge_of_π₀_eq _ (hK (dgPointsMap (f I))) _ _
        ((hsq I v).trans ((congrArg (mapπ₀ (Ψ I).hom) e).trans (hsq I w).symm))
  exact π₀.sound e

section Slice

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)

include hψ in
/-- The space of maps from a connective sheaf to a sheaf without higher homology is discrete. -/
theorem spheresBound_mapSpace {Y : Prestack k} {A B : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hA : connectiveHo Y (hoObj A)) (hB : ∀ D : qcohHo.obj (op Y), connectiveHo Y D →
      Subsingleton (D⟦(1 : ℤ)⟧ ⟶ (hoObj B : qcohHo.obj (op Y)))) :
    SpheresBound ((QCoh Y : SSet.{u + 1}).mapSpace A B) := fun n β => by
  have := (isStableCategory_qcoh Y).quasicategory
  let K : qcohHo.obj (op Y) := hoObj A
  let L : qcohHo.obj (op Y) := hoObj B
  have h (m : ℤ) (hm : m < 0) : Subsingleton (K ⟶ L⟦m⟧) := by
    have h₁ : Subsingleton (K⟦-m⟧ ⟶ L⟦m⟧⟦-m⟧) :=
      (((shiftFunctorAdd' _ (-m - 1) 1 (-m) (by omega)).app K).homCongr
        ((shiftFunctorCompIsoId _ m (-m) (by simp)).app L)).subsingleton_congr.2
          (hB _ fun y a n hn => homologyVanishes_shift ⟨(hψ _).choose⟩ hA (by omega) y a)
    exact (shiftFunctor _ (-m)).map_injective.subsingleton
  let _ : HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ := iH Y
  exact exists_filler_mapSpace_of_shift (isStableCategory_qcoh Y) (isEquivalence_of_isIso (𝟙 _))
    (hψ Y).choose (K := hoObj A) (L := hoObj B) h ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ n β

end Slice

/-- **Maps from a connective sheaf** on `S × Ran X` to the pullback of a sheaf in one degree on `S`
are determined on the slice over a point of the curve. -/
theorem eq_of_ranSlice [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left] {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    {N : qcohHo.obj (op S)}
    (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
    {Z : qcohHo.obj (op (prod S (ranSpace X)))} (hZ : connectiveHo _ Z)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
    {f f' : Z ⟶ (sheafPullback (prod.fst S (ranSpace X))).obj N}
    (h : (sheafPullback (ranSlice S z)).map f = (sheafPullback (ranSlice S z)).map f') :
    f = f' := by
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have e (K : Type u) [Finite K] [Nonempty K] : (sheafPullback (prodTupleRange X S K)).obj
      ((sheafPullback (prod.fst S (ranSpace X))).obj N) =
        (sheafPullback (prod.fst S (tuplesDeRham X K))).obj N :=
    CategoryTheory.Functor.congr_obj ((sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback (Prestack.prod.lift_fst _ _))) N
  refine eq_of_forall_prodTupleRange X (M := Z.as.as)
    (N := ((sheafPullback (prod.fst S (ranSpace X))).obj N).as.as) (fun I => ?_) fun I => ?_
  · refine spheresBound_mapSpace hψ (connectiveHo_pullback _ hZ) fun D hD => ?_
    exact ((Iso.refl _).homCongr (eqToIso (e _))).subsingleton_congr.2
      (subsingleton_hom_shift_pullback hψ hw hN hD)
  · let K := (ULift.down I).carrier
    refine (cancel_mono (eqToHom (e K))).1 (eq_of_slice hψ hw hN (connectiveHo_pullback _ hZ)
      (z ≫ tuplesDiagonal X fun _ : K => PUnit.unit) ?_)
    have hc : prod.lift (𝟙 S) (toPoint S ≫ z ≫ tuplesDiagonal X fun _ : K => PUnit.unit) ≫
        prodTupleRange X S K = ranSlice S z := by
      refine Prestack.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst, Prestack.prod.lift_fst]
      · rw [Category.assoc, Prestack.prod.lift_snd, ← Category.assoc, Prestack.prod.lift_snd,
          Prestack.prod.lift_snd, Category.assoc, Category.assoc,
          tuplesDiagonal_tupleRange X (fun _ => ⟨Classical.arbitrary K, rfl⟩)]
    exact ((sheafPullback _).map_comp _ _).trans ((congrArg (· ≫ _)
      (map_sheafPullback_eq_of_comp hc h)).trans ((sheafPullback _).map_comp _ _).symm)

end MainEquivalence

end
