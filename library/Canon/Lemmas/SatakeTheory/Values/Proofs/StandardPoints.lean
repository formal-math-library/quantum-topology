import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts

/-!
# Charts of crystals at ordinary algebras

A dg point of a de Rham prestack over an algebra without higher homology has the same values as
the point over the resolution of its homology in degree zero.  So what is asked of a crystal at
all smooth quasi-finite charts is tested at the points `CrystalPoint X`: an ordinary smooth domain
with a point of the prestack over its reduction.

## Main results

* `SatakeTheory.exists_standardPoint`: the comparison of the values;
* `SatakeTheory.isSmoothQuasiFiniteChart_dgPoint`: such points are charts;
* `SatakeTheory.mem_perverseCoconnective_iff`: coconnective crystals are seen at such points;
* `SatakeTheory.isSupportedIn_iff`: so are supports;
* `SatakeTheory.homologyVanishes_of_fieldPoints`: vanishing above a degree is seen over fields.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The classical point under the dg point of a point. -/
theorem classicalPoints_dgPoint (z : CrystalPoint X) :
    (ClassicalPrestack.classicalPoints X).app _ (CrystalPoint.dgPoint z) =
      nerveEquiv.symm z.pt := by
  have e : CrystalPoint.toDgPoints X ≫ ClassicalPrestack.classicalPoints X =
      nerveMap (CrystalPoint.toPoint X) :=
    ((reassoc_of% (Prestack.isPullback_dgPoints X.deRham).lift_fst _ _
      (CrystalPoint.toDeRham_proj X)) _).trans
        ((isPullback_fibreProduct _ _).lift_fst _ _ (CrystalPoint.nerveMap_toPoint_proj X))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (nerveEquiv.symm z)).trans
    (ComposableArrows.ext₀ rfl)

/-- A dg point over the resolution of an ordinary algebra is the dg point of a point. -/
theorem exists_dgPoint_eq {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    {A : CommAlgCat.{u} k}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (resolvedObj k A)) :
    ∃ z : CrystalPoint X, z.alg = A ∧ CrystalPoint.dgPoint z = y ∧
      z.pt = ClassicalPrestack.classicalPointAt y := by
  have hA : X.p.obj (ClassicalPrestack.classicalPointAt y) = (resolvedReduction k).obj A := by
    have hv : (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A) =
        algebraVertex (resolvedObj k A) := (algebraVertex_algebraOf _).symm
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (resolvedPoints_reducedPiZero (k := k))
      (op ⦋0⦌)) (nerveEquiv.symm A)
    refine (ClassicalPrestack.obj_classicalPointAt hy).trans ((congrArg
      (fun v => nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v)) hv.symm).trans ?_)
    exact congrArg (fun v : (nerve (CommAlgCat.{u} k)) _⦋0⦌ => nerveEquiv v) h
  refine ⟨⟨A, _, hA⟩, rfl, ?_, rfl⟩
  refine Types.ext_of_isPullback ((ClassicalPrestack.isPullback_classicalPoints X).map
    ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
  · exact (classicalPoints_dgPoint _).trans (Equiv.symm_apply_apply _ _)
  · exact (CrystalPoint.algebra_dgPoint _).trans hy.symm

/-- The resolution of an ordinary algebra has no higher homology. -/
theorem subsingleton_homologyModule_resolvedObj (A : CommAlgCat.{u} k) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((resolvedObj k A).1.homologyModule n) := by
  have := subsingleton_homologyModule_ofAlgebra k A hn
  exact (isHomologyBijective_of_surjective (resolutionProj (ofAlgebra k A))
    (surjective_resolutionProj _ fun i hi x hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (resolutionProj_exists_primitive _) |>.bijective_homologyModuleMap n).1.subsingleton

/-- **Dg points over algebras without higher homology have the values of ordinary ones.** -/
theorem exists_standardPoint {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : ∀ n : ℤ, n ≠ 0 → Subsingleton (R.1.homologyModule n))
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R) :
    ∃ (z : CrystalPoint X) (m : ClassicalPrestack.classicalPointAt y ⟶ z.pt),
      z.alg = CommAlgCat.of k R.1.zeroHomology ∧ Epi (X.p.map m) ∧
      ∀ (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ),
        (∀ a, ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint z)).obj
            a).toDGModule.HomologyVanishes n) →
          ∀ a, ((Prestack.valueTuple X.deRham F y).obj a).toDGModule.HomologyVanishes n := by
  let A : CommAlgCat.{u} k := CommAlgCat.of k R.1.zeroHomology
  let S : {R : CommDGAlgCat.{u} k // IsSemifree R} := resolvedObj k A
  obtain ⟨f, hf⟩ : ∃ f : R.1 ⟶ S.1, (zeroHomologyProj R.1.zeroHomology).comp (zeroHomologyMap f) =
      AlgHom.id k _ := exists_map_resolvedAlgebra R (AlgHom.id k R.1.zeroHomology)
  have hbij : Function.Bijective (zeroHomologyMap f) :=
    (Function.Bijective.of_comp_iff' (bijective_zeroHomologyProj (k := k) R.1.zeroHomology) _).1
      ((funext fun x => AlgHom.congr_fun hf x : zeroHomologyProj _ ∘ zeroHomologyMap f = id) ▸
        Function.bijective_id)
  obtain ⟨r, hr, hrx⟩ := exists_reducedPiZero_algebraEdge (R := R) (S := S) f
  obtain ⟨y', e, h₁, h₂, hy', he, hmap⟩ := exists_edge_over_algebraEdge y hy f r hr
  obtain ⟨z, hz, rfl, hzp⟩ := exists_dgPoint_eq (A := A) hy'
  have hr' : Function.Surjective r.hom := fun t => by
    obtain ⟨x', rfl⟩ := surjective_toReducedComponents S t
    obtain ⟨x, hx⟩ := hbij.2 (S.1.toZeroHomology x')
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨eS, heS⟩ := exists_zeroHomology_reducedComponents S
    refine ⟨toReducedComponents R x, (hrx x).trans ?_⟩
    rw [← heS, ← heS]
    exact congrArg (fun t => eS (Ideal.Quotient.mk _ t)) hx
  have : Epi r := ⟨fun {C} u v huv => CommAlgCat.hom_ext
    ((AlgHom.cancel_right hr').1 (congrArg CommAlgCat.Hom.hom huv))⟩
  refine ⟨z, ClassicalPrestack.classicalHom e ≫ eqToHom hzp.symm, hz, ?_, fun F n h => ?_⟩
  · rw [X.p.map_comp, hmap, eqToHom_map]
    infer_instance
  have hflat : IsFlatMap f := by
    refine isFlatMap_of_subsingleton f (RingHom.Flat.of_bijective ?_) hR fun n hn => ?_
    · have h : homologyZeroMap f ∘ zeroClassEquiv R.1 = zeroClassEquiv S.1 ∘ zeroHomologyMap f :=
        funext fun x => (zeroClassEquiv_zeroHomologyMap f x).symm
      exact (Function.Bijective.of_comp_iff _ (zeroClassEquiv R.1).bijective).1
        (h ▸ (zeroClassEquiv S.1).bijective.comp hbij)
    · exact subsingleton_homologyModule_resolvedObj A hn
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hy
  rw [← e.tgt_eq] at h
  have hb := (Prestack.forall_homologyVanishes_valueTuple_iff F f he (e.src_eq.symm ▸ hM) n).1 h
  have hM' : M.toDGModule.HomologyVanishes n :=
    SemifreeModule.homologyVanishes_of_baseChange (fun _ : PUnit.{1} => f) (fun _ => hflat)
      (fun p => ⟨⟨⟩, (PrimeSpectrum.isHomeomorph_comap_of_bijective hbij).surjective p⟩) M
        fun _ => hb
  rw [hM]
  exact fun _ => hM'

/-- **Vanishing above a degree is seen at points over fields.** -/
theorem homologyVanishes_of_fieldPoints (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    {z : CrystalPoint X} [IsNoetherianRing z.alg] {m : ℤ}
    (h : ∀ w : CrystalPoint X, Nonempty (z.pt ⟶ w.pt) → IsField w.alg → ∀ n, m < n → ∀ a,
      ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint w)).obj
        a).toDGModule.HomologyVanishes n) {n : ℤ} (hn : m < n) :
    ∀ a, ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint z)).obj
      a).toDGModule.HomologyVanishes n := by
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} := resolvedObj k z.alg
  have : IsNoetherianRing R.1.zeroHomology := isNoetherianRing_of_ringEquiv z.alg
    (AlgEquiv.ofBijective (zeroHomologyProj (k := k) z.alg)
      (bijective_zeroHomologyProj _)).symm.toRingEquiv
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F (CrystalPoint.algebra_dgPoint z)
  rw [hM]
  refine fun _ => homologyVanishes_of_fieldAlgebras R (fun q hq x hx => ?_) M
    (fun S φ hS j hj => ?_) hn
  · have := subsingleton_homologyModule_resolvedObj z.alg hq
    exact (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  obtain ⟨e, he₁, he⟩ :=
    Prestack.exists_edge_of_algebraEdge φ (CrystalPoint.algebra_dgPoint z)
  obtain ⟨w, μ, hw, -, hv⟩ := exists_standardPoint hS.2 
    (y := (Prestack.dgPoints X.deRham : SSet.{u + 1}).δ 0 e) (by
    rw [SSet.δ_naturality_apply, he]
    exact (algebraEdge φ).tgt_eq)
  exact (Prestack.forall_homologyVanishes_valueTuple_iff F φ he (he₁.symm ▸ hM) j).1
    (hv F j (h w ⟨eqToHom (congrArg nerveEquiv (classicalPoints_dgPoint z)).symm ≫
      ClassicalPrestack.classicalHom (Edge.mk e he₁ rfl) ≫ μ⟩ (hw ▸ hS.1) j hj))

variable [IsAlgClosed k]

/-- Every chart has the values of an ordinary point with the same properties. -/
theorem exists_point_of_chart [IsAlgClosed k] {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y) :
    ∃ (z : CrystalPoint X) (_ : deRhamPointObject X y ⟶ z.pt), Algebra.Smooth k z.alg ∧
      IsDomain z.alg ∧ HasFiniteRationalFibres X z.pt ∧ ringKrullDim z.alg = d ∧
      ∀ (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ),
        (∀ a, ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint z)).obj
          a).toDGModule.HomologyVanishes n) → ValueVanishes X F y n := by
  obtain ⟨R, hR⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hS := hy.1
  rw [hR] at hS
  change IsSmoothIntegralOfDimension R.1 d at hS
  obtain ⟨z, m, hz, hm, hv⟩ := exists_standardPoint hS.discrete hR
  refine ⟨z, m, hz ▸ hS.smooth, hz ▸ hS.isDomain, hasFiniteRationalFibres_of_epi m hy.2,
    hz ▸ hS.dimension, fun F n h => ?_⟩
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  exact hv F n h

/-- **An ordinary smooth point with finite rational fibres is a chart.** -/
theorem isSmoothQuasiFiniteChart_dgPoint [IsAlgClosed k] {z : CrystalPoint X}
    [Algebra.Smooth k z.alg] [IsDomain z.alg] (hfin : HasFiniteRationalFibres X z.pt) {d : ℕ}
    (hd : ringKrullDim z.alg = d) : IsSmoothQuasiFiniteChart X d (CrystalPoint.dgPoint z) := by
  have hpt : deRhamPointObject X (CrystalPoint.dgPoint z) = z.pt :=
    congrArg nerveEquiv (classicalPoints_dgPoint z)
  refine ⟨?_, hpt.symm ▸ hfin⟩
  rw [CrystalPoint.algebraOf_dgPoint]
  obtain ⟨e, he⟩ := exists_isSmoothIntegralOfDimension_resolution (k := k) z.alg
  have h : (e : WithBot ℕ∞) = d := he.dimension.symm.trans ((ringKrullDim_eq_of_ringEquiv
    (AlgEquiv.ofBijective (zeroHomologyProj (k := k) z.alg)
      (bijective_zeroHomologyProj _)).toRingEquiv).trans hd)
  obtain rfl : e = d := by exact_mod_cast h
  exact he

/-- **Coconnective crystals are seen at ordinary points.** -/
theorem mem_perverseCoconnective_iff [IsAlgClosed k]
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ perverseCoconnective X ↔ ∀ z : CrystalPoint X, Algebra.Smooth k z.alg → IsDomain z.alg →
      HasFiniteRationalFibres X z.pt → ∀ d : ℕ, ringKrullDim z.alg = d → ∀ n : ℤ, -(d : ℤ) < n →
        ∀ a, ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint z)).obj
          a).toDGModule.HomologyVanishes n := by
  refine ⟨fun h z hs hd hfin d hdim n hn => ?_, fun h d y hy n hn => ?_⟩
  · have := h d _ (isSmoothQuasiFiniteChart_dgPoint hfin hdim) n hn
    unfold ValueVanishes at this
    rwa [tupleOf_sectionValue] at this
  · obtain ⟨z, -, hs, hd, hfin, hdim, hv⟩ := exists_point_of_chart hy
    exact hv F n (h z hs hd hfin d hdim n hn)

/-- **Supports of crystals are seen at ordinary points.** -/
theorem isSupportedIn_iff [IsAlgClosed k] (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (Z : Set X.obj) :
    IsSupportedIn X F Z ↔ ∀ z : CrystalPoint X, Algebra.Smooth k z.alg → IsDomain z.alg →
      HasFiniteRationalFibres X z.pt → AvoidsPoints X z.pt Z → ∀ n a,
        ((Prestack.valueTuple X.deRham F (CrystalPoint.dgPoint z)).obj
          a).toDGModule.HomologyVanishes n := by
  refine ⟨fun h z hs hd hfin hZ n => ?_, fun h d y hy hZ n => ?_⟩
  · obtain ⟨d, hdim⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := z.alg)
    have hpt : deRhamPointObject X (CrystalPoint.dgPoint z) = z.pt :=
      congrArg nerveEquiv (classicalPoints_dgPoint z)
    have := h d _ (isSmoothQuasiFiniteChart_dgPoint hfin hdim) (hpt.symm ▸ hZ) n
    unfold ValueVanishes at this
    rwa [tupleOf_sectionValue] at this
  · obtain ⟨z, m, hs, hd, hfin, -, hv⟩ := exists_point_of_chart hy
    exact hv F n (h z hs hd hfin (fun b hb hb' => ⟨fun ψ => (hZ b hb hb').false (m ≫ ψ)⟩) n)

end SatakeTheory

end
