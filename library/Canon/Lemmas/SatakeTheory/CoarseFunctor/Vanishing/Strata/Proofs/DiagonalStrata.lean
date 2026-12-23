import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms

/-!
# Push-forward from a diagonal, stratum by stratum

The tuples of points of a curve `X` indexed by a finite set `J` are stratified by which points
coincide.  The push-forward from the diagonal of a surjection `J → K` of a sheaf on `B_{X^K}` is
supported on the diagonal and restricts to the given sheaf there.  So its restriction to a stratum
is that of the given sheaf, or zero.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_stratum_of_acyclicOver`: sheaves supported on a diagonal.
* `SatakeTheory.CoarseFunctor.acyclicOver_of_isUniversalArrowTo`: push-forward from a diagonal.
* `SatakeTheory.CoarseFunctor.connectiveHo_stratum_of_isUniversalArrowTo`: if the sheaf is connective
  on the strata, so is its push-forward.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {J K K' : Type u}

/-- **Tuples of distinct points**, with the equalities prescribed by a map `g` of labels, avoid the
diagonals of the relations that `g` does not satisfy. -/
theorem tuplesDiagonal_mem_avoidingOn [Finite J] {g : J → K} {r : Setoid J}
    (hr : ¬ r ≤ Setoid.ker g) {v : (tuplesDeRham X K).points _⦋0⦌} (hv : v ∈ distinctPoints X K) :
    (Hom.points (tuplesToPower X J)).app _ ((Hom.points (tuplesDiagonal X g)).app _ v) ∈
      deRhamSet _ (avoidingOn X J r) := by
  let p := animatedAlgebras.reducedPiZero k
  obtain ⟨s, x, rfl⟩ : ∃ s x, v = elementsOverVertex p (tupleFunctor X K) s x :=
    ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X K) v rfl⟩
  let y := (tupleDiagonal X g).app _ x
  refine Set.mem_of_eq_of_mem (congrArg _ (elementsOverMap_mk p (tupleDiagonal X g) s x))
    ((congrArg (· ∈ avoidingOn X J r) (nerveEquiv_tuplesToPower s y)).mpr
      fun b φ hb hbr => hr fun {i j} hij => ?_)
  have : Nontrivial b.1 := hb
  obtain ⟨m, hm⟩ := Ideal.exists_maximal b.1
  let ψ : b.1 ⟶ CommAlgCat.of k (b.1 ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  refine elementsOverVertex_mem_distinctPoints.1 hv _ (φ.1 ≫ ψ)
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm) ?_
  let f : _ ⟶ _ := ((algSpec (CommRingCat.of k)).rightOp.map φ.1).unop
  have hc (l : J) : coord (I := J) b.2 l = f ≫ x.down (g l) :=
    (congrArg (fun z => coord (I := J) z l) φ.property.symm).trans
      ((coord_comp _ _ l).trans (congrArg (f ≫ ·) (coord_tuple y.down l)))
  have h : f ≫ x.down (g i) = f ≫ x.down (g j) := (hc i).symm.trans ((hbr hij).trans (hc j))
  rw [Functor.map_comp_apply]
  exact congrArg (((algSpec (CommRingCat.of k)).rightOp.map ψ).unop ≫ ·) h

/-- The points of `B_{X^J}` over such tuples avoid these diagonals. -/
theorem stratum_mem_avoidingOn [Finite J] {B : Prestack k} {r : Setoid J} {g : J → K}
    (hg : Function.Surjective g) (hr : ¬ r ≤ Setoid.ker g)
    (w : (distinctSpread X B K).points _⦋0⦌) :
    (Hom.points (spreadProj X B J ≫ tuplesToPower X J)).app _
        ((Hom.points (distinctSpreadInclusion X B K ≫ spreadDiagonal X B g)).app _ w) ∈
      deRhamSet _ (avoidingOn X J r) := by
  have hw := Set.mem_preimage.1 ((vertex_mem_fullSubcomplex_iff w.1).1 w.2)
  refine Set.mem_of_eq_of_mem ?_ (tuplesDiagonal_mem_avoidingOn hr hw)
  exact congrArg ((Hom.points (tuplesToPower X J)).app _) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (isPullback_spreadDiagonal X B hg).w (op ⦋0⦌)) w.1)

variable [CharZero k]

/-- The zero sheaf is connective. -/
theorem connectiveHo_of_isZero {Y : Prestack k} {M : qcohHo.obj (op Y)} (hM : IsZero M) :
    connectiveHo Y M :=
  fun y a n _ => (isZero_iff_forall_homologyVanishes M).1 hM y n a

variable [Fintype J] {B : Prestack k}

/-- **A sheaf supported on a diagonal** is zero on the strata outside it. -/
theorem isZero_stratum_of_acyclicOver {r : Setoid J} {g : J → K} (hg : Function.Surjective g)
    (hr : ¬ r ≤ Setoid.ker g) {Z : qcohHo.obj (op (spreadPrestack X B J))}
    (hZ : AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) Z) :
    IsZero ((sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B g)).obj Z) := by
  have h := hZ.sheafPullback_obj (distinctSpreadInclusion X B K ≫ spreadDiagonal X B g)
  refine (isZero_iff_forall_homologyVanishes _).2 fun y n => h y ?_ n
  exact stratum_mem_avoidingOn hg hr y.1.1

variable [IsProper X.hom] {f : J → K} (hf : Function.Surjective f)
  {W : qcohHo.obj (op (spreadPrestack X B K))} {Z : qcohHo.obj (op (spreadPrestack X B J))}
  {a : W ⟶ (sheafPullback (spreadDiagonal X B f)).obj Z}
  (ha : (sheafPullback (spreadDiagonal X B f)).IsUniversalArrowTo a)

include hf ha

/-- **Push-forward from a diagonal** is supported there and restricts to the given sheaf. -/
theorem acyclicOver_of_isUniversalArrowTo :
    AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J (Setoid.ker f)) Z ∧
      IsIso a := by
  obtain ⟨e, he⟩ := exists_iso_constantOn (X := X) hf
  have hc := cutOut_constantOn (X := X) (Setoid.ker f)
  have sq := isPullback_spreadDiagonal X B hf
  obtain ⟨E, hE, h⟩ := exists_sheafPullback_eq_of_isPullback hc e he sq
  obtain ⟨A, hA, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (spreadProj X B J ≫ tuplesToPower X J)
    hc (E.objPreimage W)
  let j : (sheafPullback (spreadDiagonal X B f)).obj A ≅ W :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj A) h) ≪≫ E.mapIso i ≪≫ E.objObjPreimageIso W
  have hj : (sheafPullback (spreadDiagonal X B f)).IsUniversalArrowTo j.inv := fun G =>
    j.symm.homFromEquiv.symm.bijective.comp (hA.bijective_map_sheafPullback hf sq G)
  obtain ⟨φ, hφ⟩ := (ha A).2 j.inv
  obtain ⟨ψ, hψ⟩ := (hj Z).2 a
  simp only at hφ hψ
  let i' : Z ≅ A := ⟨φ, ψ, (ha Z).1 (by simp [reassoc_of% hφ, hψ]),
    (hj A).1 (by simp [reassoc_of% hψ, hφ])⟩
  have hO := subprestack.preimage_closed hc.deRhamSet_open_closed
    (spreadProj X B J ≫ tuplesToPower X J)
  refine ⟨(isZero_sheafPullback_subprestackMap_iff hO Z).1 (IsZero.of_iso
    ((isZero_sheafPullback_subprestackMap_iff hO A).2 hA) ((sheafPullback _).mapIso i')), ?_⟩
  exact hψ ▸ Iso.isIso_hom (j.symm ≪≫ (sheafPullback _).mapIso i'.symm)

/-- **Push-forward from a diagonal keeps the sheaves that are connective on the strata.** -/
theorem connectiveHo_stratum_of_isUniversalArrowTo
    (hW : ∀ (L : Type u) [Finite L] (h : K → L), Function.Surjective h →
      connectiveHo _ ((sheafPullback
        (distinctSpreadInclusion X B L ≫ spreadDiagonal X B h)).obj W))
    (L : Type u) [Finite L] (g : J → L) (hg : Function.Surjective g) :
    connectiveHo _ ((sheafPullback
      (distinctSpreadInclusion X B L ≫ spreadDiagonal X B g)).obj Z) := by
  obtain ⟨hZ, hi⟩ := acyclicOver_of_isUniversalArrowTo hf ha
  by_cases hle : Setoid.ker f ≤ Setoid.ker g
  · let h : K → L := g ∘ Function.surjInv hf
    have hh : h ∘ f = g := funext fun i => hle (Function.surjInv_eq hf (f i))
    have hs : Function.Surjective h := .of_comp (g := f) (hh ▸ hg)
    let F := sheafPullback (distinctSpreadInclusion X B L ≫ spreadDiagonal X B h)
    have e : sheafPullback (distinctSpreadInclusion X B L ≫ spreadDiagonal X B g) =
        sheafPullback (spreadDiagonal X B f) ⋙ F := by
      rw [← sheafPullback_comp, Category.assoc, ← spreadDiagonal_comp, hh]
    have h₁ := (connectiveHo _).prop_of_iso (F.mapIso (asIso a)) (hW L h hs)
    exact (congrArg (fun G : _ ⥤ _ => connectiveHo _ (G.obj Z)) e).mpr h₁
  · exact connectiveHo_of_isZero (isZero_stratum_of_acyclicOver hg hle hZ)

end SatakeTheory.CoarseFunctor

end
