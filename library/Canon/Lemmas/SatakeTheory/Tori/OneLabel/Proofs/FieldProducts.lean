import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldKunnethLevel
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LineSummand

/-!
# Tensor products of sheaves under a rational point

Over a dg algebra whose homology is a field in degree zero and vanishes elsewhere, the tensor
product of two modules with homology has homology.  On the slice of a prestack in groupoids under
a rational point a sheaf is zero once its value at that point is, so a tensor product of non-zero
sheaves there is not zero.

See more: Lurie, *Higher algebra*, Section 7.2.1.

## Main results

* `SatakeTheory.Tori.isAcyclic_or_of_pairTensor`: the Künneth formula for acyclic modules;
* `SatakeTheory.Tori.not_isZero_of_sheafClass_eq_mul`: products on the slice of a rational point.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
open InfinityCat.Operators CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt elementsPrestack)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

section Modules

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}

omit [CharZero k] in
/-- A module that is not acyclic has a class that is not zero. -/
theorem exists_homology_ne_zero (h : ¬M.toDGModule.IsAcyclic) :
    ∃ (n : ℤ) (ξ : M.toDGModule.homology n), ξ ≠ 0 := by
  by_contra! h'
  exact h fun n x hx => (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M.toDGModule.cycles n)).1 (h' n _)

omit [CharZero k] in
/-- **Künneth**: over a field the tensor product of two modules with homology has homology. -/
theorem isAcyclic_or_of_pairTensor (hR : IsFieldAlgebra R)
    (h : (pairTensor M N).toDGModule.IsAcyclic) :
    M.toDGModule.IsAcyclic ∨ N.toDGModule.IsAcyclic := by
  by_contra! hn
  have hc : ∀ c : Fin 2, ∃ (n : ℤ) (ξ : ((pairTuple M N).obj c).toDGModule.homology n), ξ ≠ 0 :=
    Fin.cases (exists_homology_ne_zero hn.1)
      (Fin.cases (exists_homology_ne_zero hn.2) fun i => i.elim0)
  choose e ξ hξ using hc
  let α := FinPtd.fold.{u} 2
  let Q : Fin 1 → SemifreeModule R.1.obj := fun j =>
    semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)
  have hQ : (Q 0).toDGModule.IsAcyclic := by
    have : Q 0 = pairTensor M N :=
      congrArg (semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj) (fibre_fold.{u} 2 0)
    rwa [this]
  have hK := isHomologyTensor_of_tensor (R := R.1) (M := (pairTuple M N).obj)
    (Q := fun j => (Q j).toDGModule) α
    (fun j => semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)) (0 : Fin 1)
    hR.1 (fun m hm a ha hd => have := hR.2 m hm; exists_primitive_of_subsingleton ha hd)
    (fibre_fold.{u} 2 0 ▸ Finset.univ_nonempty) (𝟙 _)
    (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩)
    fun _ => rfl
  refine hK.classValue_ne_zero hR.1 (e := e) (ξ := ξ) (fun c _ => hξ c) ?_
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
    (classValue (tupleHom α _) (0 : Fin 1) ξ)
  exact hx ▸ (QuotientAddGroup.eq_zero_iff _).2 (hQ _ x.2)

end Modules

section Values

variable {X : Prestack k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : (dgPoints.algebra X).app _ z = algebraVertex R)
  {x y t : (QCoh X : SSet.{u + 1}) _⦋0⦌}

/-- The value of a tensor product is the tensor product of the values. -/
theorem exists_pairTensor_value (ht : sheafClass t = sheafClass x * sheafClass y) :
    ∃ M N : SemifreeModule R.1.obj, (pointValue hz).app _ x = moduleObject R M ∧
      (pointValue hz).app _ y = moduleObject R N ∧
        Nonempty (hoObj ((pointValue hz).app _ t) ≅ hoObj (moduleObject R (pairTensor M N))) := by
  have := quasicategory_dgAlgebra k
  let hY := isSymmetricMonoidal_qcoh X
  let K := underlyingToColours (modTensorCategory R)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 ht
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (F : (QCohTensor X : SSet.{u + 1}) ⟶ Mod v) (hF : IsSymMonFunctor (qcohProj X) (modProj v) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          Prestack.pointValue hz ≫ moduleCategoryIncl R → _ from
    key _ hz (evaluation X z)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X z)
      (underlyingMap_evaluation_incl hz)
  rintro v rfl F hF h
  let G : HomotopyQCoh X hY ⥤ HomotopyMod R :=
    colourMap (C := qcohTensorCategory X hY) (D := modTensorCategory R) hF
  have hP : InfinityCat.underlyingMap F hF.1 = Prestack.pointValue hz :=
    (cancel_mono (moduleCategoryIncl R)).1 h
  have hval : ∀ s : (QCoh X : SSet.{u + 1}) _⦋0⦌, Nonempty (G.obj (homotopyClass hY s) ≅
      K.obj (hoObj ((pointValue hz).app _ s))) := fun s => by
    rw [← hP]
    exact ⟨((underlyingColoursIso (C := qcohTensorCategory X hY)
      (D := modTensorCategory R) hF).app (hoObj s)).symm⟩
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hz).app _ x)
  obtain ⟨N, hN⟩ := exists_eq_moduleObject ((pointValue hz).app _ y)
  obtain ⟨ex⟩ := hval x
  obtain ⟨ey⟩ := hval y
  obtain ⟨et⟩ := hval t
  rw [hM] at ex
  rw [hN] at ey
  exact ⟨M, N, hM, hN, ⟨K.preimageIso (et.symm ≪≫ G.mapIso i ≪≫
    (Functor.Monoidal.μIso G _ _).symm ≪≫ tensorIso (ex ≪≫ eqToIso (colour_moduleObject M))
      (ey ≪≫ eqToIso (colour_moduleObject N)) ≪≫ (pairTensorIso M N).symm ≪≫
        eqToIso (colour_moduleObject _).symm)⟩⟩

/-- **Over a field the value of a tensor product is zero only if that of a factor is.** -/
theorem isZero_value_or_of_sheafClass_eq_mul (hR : IsFieldAlgebra R)
    (ht : sheafClass t = sheafClass x * sheafClass y) (h : IsZero (hoObj t)) :
    IsZero ((valueFunctor hz).obj (hoObj x)) ∨ IsZero ((valueFunctor hz).obj (hoObj y)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleCategory R
  obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := exists_pairTensor_value hz ht
  have hT : (pairTensor M N).toDGModule.IsAcyclic := fun n => by
    have h' := (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh X)
      (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
        exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
        exists_adjunction_baseChange X).2.2 t).1 h z n
    rw [valueTuple_eq_pointValue hz t] at h'
    have := homologyVanishes_moduleOf_of_iso e (h' 0)
    rwa [moduleOf_moduleObject] at this
  have hzero : ∀ {s : (QCoh X : SSet.{u + 1}) _⦋0⦌} {P : SemifreeModule R.1.obj},
      (pointValue hz).app _ s = moduleObject R P → P.toDGModule.IsAcyclic →
        IsZero ((valueFunctor hz).obj (hoObj s)) := fun {s P} hs hP =>
    have h' : IsZeroVertex (moduleCategory R) ((pointValue hz).app _ s) :=
      hs ▸ isZeroVertex_moduleObject_iff.2 hP
    InfinityCat.isZero_hoObj h'
  exact (isAcyclic_or_of_pairTensor hR hT).imp (hzero hM) (hzero hN)

end Values

/-- Under a rational point that maps to all points a sheaf is zero once its value there is. -/
theorem exists_dgPoint_isZero_of_value {X : ClassicalPrestack k} {w : X.obj}
    (hw : Nonempty (X.p.obj w ≅ CommAlgCat.of k k)) (h : ∀ b : X.obj, Nonempty (w ⟶ b)) :
    ∃ (z : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (hz : (dgPoints.algebra X.deRham).app _ z =
        algebraVertex (resolvedAlgebra (ofAlgebra k k))),
      ∀ P : qcohHo.obj (op X.deRham), IsZero ((valueFunctor hz).obj P) → IsZero P := by
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k k)
  obtain ⟨z, m, e, hz, hm⟩ := exists_dgPoint_of_classicalPoint (hw.some ≪≫ ε)
  have : IsIso (X.p.map m) := hm ▸ inferInstance
  refine ⟨z, hz, fun P hP => ?_⟩
  let : Preadditive (qcohHo.obj (op X.deRham)) := hoPreadditive (isStableCategory_qcoh X.deRham)
  have : IsIso (0 : P ⟶ P) := isIso_of_forall_value fun R b hb => by
    obtain ⟨n⟩ := h (classicalPointAt b)
    obtain ⟨χ, -, -⟩ := X.existsUnique_factor m n (inv (X.p.map m) ≫ X.p.map n) (by simp)
    obtain ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_edges_of_smooth (CommAlgCat.of k k) hz χ
    obtain ⟨S, hy₁⟩ : ∃ S, (dgPoints.algebra X.deRham).app _ y₁ = algebraVertex S :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    have hb' : IsZero ((valueFunctor hb).obj P) := isZero_of_scalarEnd_zero
      (scalarEnd_zero_of_edge hy₁ hb e₂ (scalarEnd_zero_of_edge hz hy₁ e₁ (hP.eq_of_src _ _)))
    exact ⟨hb'.to_ _, hb'.eq_of_src _ _, hb'.eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero P).2 ((cancel_epi (0 : P ⟶ P)).1 (by simp))

/-- **Tensor products of non-zero sheaves on the slice of a rational point are not zero.** -/
theorem not_isZero_of_sheafClass_eq_mul {W : ClassicalPrestack k} {a : W.obj}
    (ha : Nonempty (W.p.obj a ≅ CommAlgCat.of k k))
    {x y t : (QCoh (elementsPrestack W (coyoneda.obj (op a))).deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : ¬IsZero (hoObj x)) (hy : ¬IsZero (hoObj y))
    (ht : sheafClass t = sheafClass x * sheafClass y) : ¬IsZero (hoObj t) := by
  obtain ⟨z, hz, h⟩ := exists_dgPoint_isZero_of_value
    (X := elementsPrestack W (coyoneda.obj (op a)))
    (w := (⟨a, 𝟙 a⟩ : (coyoneda.obj (op a)).Elements)) ha fun b =>
      ⟨CategoryOfElements.homMk _ b b.2 (Category.id_comp _)⟩
  exact fun h₀ => (isZero_value_or_of_sheafClass_eq_mul hz (isFieldAlgebra_resolvedAlgebra k)
    ht h₀).elim (fun h' => hx (h _ h')) fun h' => hy (h _ h')

end SatakeTheory.Tori

end
