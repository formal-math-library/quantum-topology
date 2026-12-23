import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineClasses
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ConnectiveFibres
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FieldProducts

/-!
# Invertible crystals that are line bundles

Over a field the homology of an invertible complex lies in one degree, by the Künneth formula.  A
perfect complex is connective when it is so at the residue fields, and a crystal on a prestack in
groupoids of finite type over an algebraically closed field is connective when it is so at the
rational points.  So an invertible crystal there whose values at all rational points have homology
in degree zero is a line bundle.

See more: Lurie, *Higher algebra*, Section 7.2.4.

## Main results

* `SatakeTheory.Tori.isConnectiveSheaf_of_forall_rational`: connectivity is seen at rational points;
* `SatakeTheory.Tori.isLineBundle_of_forall_rational`: invertible crystals that are line bundles.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
open InfinityCat.Operators CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt classicalHom)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

section Modules

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}

omit [CharZero k] in
/-- **Künneth in one degree**: over a field the tensor product of modules with homology in
degrees `a` and `b` has homology in degree `a + b`. -/
theorem not_homologyVanishes_pairTensor (hR : IsFieldAlgebra R) {a b : ℤ}
    (hM : ¬M.toDGModule.HomologyVanishes a) (hN : ¬N.toDGModule.HomologyVanishes b) :
    ¬(pairTensor M N).toDGModule.HomologyVanishes (a + b) := by
  intro h
  let e : Fin 2 → ℤ := ![a, b]
  have hne : ∀ {P : SemifreeModule R.1.obj} {n : ℤ}, ¬P.toDGModule.HomologyVanishes n →
      ∃ ξ : P.toDGModule.homology n, ξ ≠ 0 := fun {P n} hP => by
    by_contra! h'
    exact hP fun x hx => (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : P.toDGModule.cycles n)).1 (h' _)
  have hc : ∀ c : Fin 2, ∃ ξ : ((pairTuple M N).obj c).toDGModule.homology (e c), ξ ≠ 0 :=
    Fin.cases (hne hM) (Fin.cases (hne hN) fun i => i.elim0)
  choose ξ hξ using hc
  let α := FinPtd.fold.{u} 2
  let Q : Fin 1 → SemifreeModule R.1.obj := fun j =>
    semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)
  have hQ : Q 0 = pairTensor M N :=
    congrArg (semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj) (fibre_fold.{u} 2 0)
  have hsum : ∑ c ∈ Koszul.fibre α (0 : Fin 1), e c = a + b :=
    (congrArg (fun s => ∑ c ∈ s, e c) (fibre_fold.{u} 2 0)).trans (Fin.sum_univ_two e)
  have hK := isHomologyTensor_of_tensor (R := R.1) (M := (pairTuple M N).obj)
    (Q := fun j => (Q j).toDGModule) α
    (fun j => semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)) (0 : Fin 1)
    hR.1 (fun m hm a ha hd => have := hR.2 m hm; exists_primitive_of_subsingleton ha hd)
    (fibre_fold.{u} 2 0 ▸ Finset.univ_nonempty) (𝟙 _)
    (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩)
    fun _ => rfl
  refine hK.classValue_ne_zero hR.1 (e := e) (ξ := ξ) (fun c _ => hξ c) ?_
  have hv : (Q 0).toDGModule.HomologyVanishes (∑ c ∈ Koszul.fibre α (0 : Fin 1), e c) := by
    rwa [hQ, hsum]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
    (classValue (tupleHom α _) (0 : Fin 1) ξ)
  exact hx ▸ (QuotientAddGroup.eq_zero_iff _).2 (hv x.2)

end Modules

section Values

variable {X : Prestack k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : (dgPoints.algebra X).app _ z = algebraVertex R)
  {x y q : (QCoh X : SSet.{u + 1}) _⦋0⦌}

/-- The value of an invertible sheaf at a point over a field has homology. -/
theorem exists_not_homologyVanishes_value (hR : IsFieldAlgebra R) (hq : IsUnit (sheafClass q))
    {M : SemifreeModule R.1.obj} (hM : (pointValue hz).app _ q = moduleObject R M) :
    ∃ n, ¬M.toDGModule.HomologyVanishes n := by
  by_contra! h
  have := quasicategory_moduleCategory R
  have h' : IsZeroVertex (moduleCategory R) ((pointValue hz).app _ q) :=
    hM ▸ isZeroVertex_moduleObject_iff.2 h
  have h₀ : IsZero ((valueFunctor hz).obj (hoObj q)) := InfinityCat.isZero_hoObj h'
  have : Nontrivial R.1.zeroHomology := hR.1.nontrivial
  exact zero_ne_one ((bijective_scalarEnd_of_isUnit hz hq).1 (h₀.eq_of_src _ _))

include hz in
/-- **Over a field an invertible sheaf lies in one degree**: if it has homology in degree zero,
neither it nor its inverse has homology in another one. -/
theorem homologyVanishes_value_of_mul_eq_one (hR : IsFieldAlgebra R)
    (h : sheafClass x * sheafClass y = 1)
    (h₀ : ¬∀ a, ((valueTuple X x z).obj a).toDGModule.HomologyVanishes 0) {n : ℤ} (hn : n ≠ 0) :
    (∀ a, ((valueTuple X x z).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ a, ((valueTuple X y z).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := exists_pairTensor_value hz (x := x) (y := y)
    (t := structureSheaf X) ((sheafClass_structureSheaf X).trans h.symm)
  have hv : ∀ {s : (QCoh X : SSet.{u + 1}) _⦋0⦌} {P : SemifreeModule R.1.obj},
      (pointValue hz).app _ s = moduleObject R P → valueTuple X s z = oneTuple R P :=
    fun {s P} hs => by rw [valueTuple_eq_pointValue hz s, hs, moduleOf_moduleObject]
  have hT : ∀ m ≠ 0, (pairTensor M N).toDGModule.HomologyVanishes m := fun m hm => by
    have h' := homologyVanishes_moduleOf_of_iso (n := m) e
    rw [pointValue_structureSheaf hz, moduleOf_moduleObject, moduleOf_moduleObject] at h'
    exact h' (SemifreeModule.unit_shift_zero (A := R.1.obj) ▸
      homologyVanishes_unit_shift_zero_of_subsingleton hR.2 hm)
  rw [hv hM] at h₀ ⊢
  rw [hv hN]
  have hM₀ : ¬M.toDGModule.HomologyVanishes 0 := fun h' => h₀ fun _ => h'
  obtain ⟨b, hb⟩ := exists_not_homologyVanishes_value hz hR
    (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h)) hN
  obtain rfl : b = 0 := by_contra fun hb' =>
    not_homologyVanishes_pairTensor hR hM₀ hb (hT _ (by rwa [zero_add]))
  refine ⟨fun _ => by_contra fun h' => ?_, fun _ => by_contra fun h' => ?_⟩
  · exact not_homologyVanishes_pairTensor hR h' hb (hT _ (by rwa [add_zero]))
  · exact not_homologyVanishes_pairTensor hR hM₀ h' (hT _ (by rwa [zero_add]))

/-- The value of a dualisable sheaf is perfect. -/
theorem isRetractOfFinite_value (hq : IsDualisable (qcohProj X) q) {M : SemifreeModule R.1.obj}
    (hM : (pointValue hz).app _ q = moduleObject R M) : M.IsRetractOfFinite := by
  have := quasicategory_dgAlgebra k
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (F : (QCohTensor X : SSet.{u + 1}) ⟶ Mod v) (hF : IsSymMonFunctor (qcohProj X) (modProj v) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          Prestack.pointValue hz ≫ moduleCategoryIncl R → M.IsRetractOfFinite from
    key _ hz (evaluation X z)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X z)
      (underlyingMap_evaluation_incl hz)
  rintro v rfl F hF h
  have hP : InfinityCat.underlyingMap F hF.1 = Prestack.pointValue hz :=
    (cancel_mono (moduleCategoryIncl R)).1 h
  refine isRetractOfFinite_of_isDualisable (R := R) M ?_
  rw [← hM, ← hP]
  exact isDualisable_map (C := qcohTensorCategory X (isSymmetricMonoidal_qcoh X))
    (D := modTensorCategory R) hF hq

include hz in
/-- A dualisable sheaf is connective at a dg point if it is at the residue fields. -/
theorem connective_value_of_forall_field (hq : IsDualisable (qcohProj X) q)
    (h : ∀ m : Ideal R.1.zeroHomology, m.IsMaximal → ∃ (L : Type u) (_ : CommRing L)
      (_ : Algebra k L) (χ : R.1.zeroHomology →ₐ[k] L), Function.Surjective χ ∧
        RingHom.ker χ = m ∧ ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌,
          (dgPoints.algebra X).app _ y = algebraVertex (resolvedAlgebra (ofAlgebra k L)) →
            ∀ a, ∀ n < 0, ((valueTuple X q y).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ∀ n < 0, ((valueTuple X q z).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hz).app _ q)
  have hv : valueTuple X q z = oneTuple R M := by
    rw [valueTuple_eq_pointValue hz q, hM, moduleOf_moduleObject]
  rw [hv]
  intro _
  refine connective_of_forall_residue (A := R.1) (IsSemifree.deg_eq_bot R.2)
    (isRetractOfFinite_value hz hq hM) fun m hm => ?_
  obtain ⟨L, _, _, χ, hχs, rfl, hL⟩ := h m hm
  obtain ⟨f, hf⟩ := exists_map_resolvedAlgebra R χ
  have hχ : ∀ a, zeroHomologyProj L (zeroHomologyMap f a) = χ a := fun a => AlgHom.congr_fun hf a
  have hinj := (bijective_zeroHomologyProj (k := k) L).1
  refine ⟨_, f, IsSemifree.deg_eq_bot (resolvedAlgebra _).2, fun b => ?_, ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := hχs (zeroHomologyProj L b)
    exact ⟨a, hinj ((hχ a).trans ha)⟩
  · exact Ideal.ext fun a => (map_eq_zero_iff _ hinj).symm.trans (Eq.congr_left (hχ a))
  · obtain ⟨ε, hε, he⟩ := exists_edge_of_algebraEdge f hz
    refine (forall_homologyVanishes_valueTuple_iff q f he (hε.symm ▸ hv) j).1 fun a =>
      hL _ ?_ a j hj
    rw [SSet.δ_naturality_apply, he]
    exact (algebraEdge f).tgt_eq

end Values

section Crystals

variable {W : ClassicalPrestack k}
  (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
    Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))
  {q : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}

include hW in
/-- **A dualisable crystal is connective when it is at all rational points.** -/
theorem isConnectiveSheaf_of_forall_rational [IsAlgClosed k]
    (hq : IsDualisable (qcohProj W.deRham) q)
    (hk : ∀ z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌, (dgPoints.algebra W.deRham).app _ z =
      algebraVertex (resolvedAlgebra (ofAlgebra k k)) →
        ∀ a, ∀ n < 0, ((valueTuple W.deRham q z).obj a).toDGModule.HomologyVanishes n) :
    IsConnectiveSheaf W.deRham q := by
  have hM : IsCoCartesianFibration (moduleFamilyProj k) :=
    isCoCartesianFibration_moduleFamilyProj k
  have hA : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A]
      (z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra W.deRham).app _ z =
        algebraVertex (resolvedAlgebra (ofAlgebra k A)) →
          ∀ a, ∀ n < 0, ((valueTuple W.deRham q z).obj a).toDGModule.HomologyVanishes n := by
    refine fun A _ z hz => connective_value_of_forall_field hz hq fun m hm => ?_
    let B := (resolvedAlgebra (ofAlgebra k A)).1.zeroHomology ⧸ m
    let := Ideal.Quotient.field m
    have : Algebra.FiniteType k B := ‹Algebra.FiniteType k A›.of_surjective
      ((Ideal.Quotient.mkₐ k m).comp
        (AlgEquiv.ofBijective (zeroHomologyProj (k := k) A) (bijective_zeroHomologyProj A)).symm)
      ((Ideal.Quotient.mkₐ_surjective k m).comp (AlgEquiv.surjective _))
    have : Module.Finite k B := finite_of_finite_type_of_isJacobsonRing k B
    let ε : k ≃ₐ[k] B := AlgEquiv.ofBijective (Algebra.ofId k B)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B))
    refine ⟨k, inferInstance, inferInstance, (ε.symm : B →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m),
      ε.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k m), Ideal.ext fun a => ?_, hk⟩
    exact (map_eq_zero_iff ε.symm ε.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem
  have hL : ∀ (L : Type u) [Field L] [Algebra k L] (z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra W.deRham).app _ z = algebraVertex (resolvedAlgebra (ofAlgebra k L)) →
        ∀ a, ∀ n < 0, ((valueTuple W.deRham q z).obj a).toDGModule.HomologyVanishes n := by
    intro L _ _ z hz
    obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k L)
    have hb : IsField (W.p.obj (classicalPointAt z)) := (CommAlgCat.algEquivOfIso
      (eqToIso (ClassicalPrestack.obj_classicalPointAt hz) ≪≫ ε.symm)).toMulEquiv.isField
        (Field.toIsField L)
    obtain ⟨w, ⟨m⟩, _, _⟩ := exists_smooth_hom hW hb
    obtain ⟨δ, -⟩ := exists_resolution_reducedComponents (W.p.obj w)
    obtain ⟨y, m', h, hy, hm'⟩ := exists_dgPoint_of_classicalPoint δ
    obtain ⟨χ, -, -⟩ := W.existsUnique_factor m' m (eqToHom h.symm ≫ δ.inv ≫ W.p.map m)
      (by rw [hm']; simp)
    obtain ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_edges_of_smooth (W.p.obj w) hy χ
    exact connective_valueTuple_of_edge q hM e₂
      (connective_valueTuple_of_edge q hM e₁ (hA (W.p.obj w) y hy))
  intro z
  obtain ⟨R, hz⟩ : ∃ R, (dgPoints.algebra W.deRham).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  refine connective_value_of_forall_field hz hq fun m hm => ?_
  let := Ideal.Quotient.field m
  exact ⟨R.1.zeroHomology ⧸ m, inferInstance, inferInstance, Ideal.Quotient.mkₐ k m,
    Ideal.Quotient.mkₐ_surjective k m, Ideal.Quotient.mkₐ_ker k m, hL _⟩

include hW in
/-- **An invertible crystal with homology in degree zero at all rational points is a line
bundle.** -/
theorem isLineBundle_of_forall_rational [IsAlgClosed k] (hq : IsUnit (sheafClass q))
    (h₀ : ∀ z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌, (dgPoints.algebra W.deRham).app _ z =
      algebraVertex (resolvedAlgebra (ofAlgebra k k)) →
        ¬∀ a, ((valueTuple W.deRham q z).obj a).toDGModule.HomologyVanishes 0) :
    IsLineBundle W.deRham q := by
  obtain ⟨c, hc⟩ := hq.exists_right_inv
  obtain ⟨q', rfl⟩ := exists_sheafClass_eq c
  have key := fun z hz n (hn : n < 0) => homologyVanishes_value_of_mul_eq_one hz
    (isFieldAlgebra_resolvedAlgebra k) hc (h₀ z hz) hn.ne
  exact isLineBundle_iff_sheafClass.2
    ⟨isConnectiveSheaf_of_forall_rational hW (isDualisable_of_isUnit_sheafClass hq)
      fun z hz a n hn => (key z hz n hn).1 a, q',
        isConnectiveSheaf_of_forall_rational hW (isDualisable_of_isUnit_sheafClass
          (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hc))) fun z hz a n hn =>
            (key z hz n hn).2 a, hc⟩

end Crystals

end SatakeTheory.Tori

end
