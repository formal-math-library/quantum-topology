import Canon.Lemmas.DerivedGeometry.LineBundle.Proofs.PointwiseUnits
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.InvertibleValues

/-!
# Maps into invertible crystals that are split at every point

Let the points of a prestack in groupoids over reduced algebras come from points over algebras of
finite type over an algebraically closed field.  A map of crystals into an invertible one that is a
split monomorphism at every point is the inclusion of a part where a function is one.  If the
source is not zero at any rational point, that function has no zeros, so the map is an isomorphism.

## Main results

* `SatakeTheory.Tori.isIso_of_forall_isSplitMono`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt classicalHom deRhamMap elementsProj)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

section Values

variable {X : Prestack k} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {z y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hz : (dgPoints.algebra X).app _ z = algebraVertex R)
  (hy : (dgPoints.algebra X).app _ y = algebraVertex S)

/-- Along an edge of dg points the value at the end is the base change of that at the start. -/
theorem nonempty_valueFunctor_iso (f : R.1 ⟶ S.1) (e : Edge z y)
    (he : (dgPoints.algebra X).app _ e.edge = (algebraEdge f).edge) :
    Nonempty (valueFunctor hy ≅
      valueFunctor hz ⋙ (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor) := by
  have := quasicategory_moduleCategory S
  have := (isStableCategory_qcoh X).quasicategory
  obtain ⟨i⟩ := (areNaturallyEquivalent_pointValue f hz hy e he).nonempty_iso_hoFunctor
  exact ⟨i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp (pointValue hz) (moduleCategoryBaseChange f)))⟩

/-- Every edge of dg points gives a base change of values. -/
theorem exists_valueFunctor_iso (e : Edge z y) : ∃ f : R.1 ⟶ S.1, Nonempty (valueFunctor hy ≅
    valueFunctor hz ⋙ (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor) := by
  obtain ⟨R', S', f, hf⟩ := exists_eq_algebraEdge ((dgPoints.algebra X).app _ e.edge)
  obtain rfl : R' = R := by
    refine congrArg algebraOf (a₁ := algebraVertex R') (a₂ := algebraVertex R) ?_
    rw [← hz, ← (algebraEdge f).src_eq, ← hf, ← SSet.δ_naturality_apply]
    exact congrArg ((dgPoints.algebra X).app _) e.src_eq
  obtain rfl : S' = S := by
    refine congrArg algebraOf (a₁ := algebraVertex S') (a₂ := algebraVertex S) ?_
    rw [← hy, ← (algebraEdge f).tgt_eq, ← hf, ← SSet.δ_naturality_apply]
    exact congrArg ((dgPoints.algebra X).app _) e.tgt_eq
  exact ⟨f, nonempty_valueFunctor_iso hz hy f e hf⟩

/-- The function one acts as the identity. -/
theorem scalarEnd_one (M : hoFunctor.obj (moduleCategory R)) : scalarEnd 1 M = 𝟙 M := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  exact congrArg (fun c : CatCenter _ => c.app M) (map_one (scalarCenter R))

/-- A module on which zero acts as the identity is zero. -/
theorem isZero_of_scalarEnd_zero {M : hoFunctor.obj (moduleCategory R)}
    (h : scalarEnd 0 M = 𝟙 M) : IsZero M := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  exact (IsZero.iff_id_eq_zero M).2
    (h.symm.trans (congrArg (fun c : CatCenter _ => c.app M) (map_zero (scalarCenter R))))

variable {P : qcohHo.obj (op X)}

/-- A sheaf that is zero at a dg point is zero at the ends of edges out of it. -/
theorem scalarEnd_zero_of_edge (e : Edge z y)
    (h : scalarEnd (0 : R.1.zeroHomology) ((valueFunctor hz).obj P) = 𝟙 _) :
    scalarEnd (0 : S.1.zeroHomology) ((valueFunctor hy).obj P) = 𝟙 _ := by
  obtain ⟨f, ⟨i⟩⟩ := exists_valueFunctor_iso hz hy e
  have h' := map_baseChange_scalarEnd f 0 ((valueFunctor hz).obj P)
  rw [h, CategoryTheory.Functor.map_id, map_zero] at h'
  rw [scalarEnd_eq_conj 0 (i.app P)]
  exact (congrArg (fun g => (i.app P).hom ≫ g ≫ (i.app P).inv) h'.symm).trans (by simp)

variable {q : (QCoh X : SSet.{u + 1}) _⦋0⦌} {φ : P ⟶ hoObj q}

/-- A map that is an isomorphism at a dg point is one at the ends of edges out of it. -/
theorem isIso_value_of_edge (e : Edge z y) (h : IsIso ((valueFunctor hz).map φ)) :
    IsIso ((valueFunctor hy).map φ) := by
  obtain ⟨f, ⟨i⟩⟩ := exists_valueFunctor_iso hz hy e
  exact (NatIso.isIso_map_iff i φ).2
    (Functor.map_isIso (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor _)

/-- A map is an isomorphism when it is one at every dg point. -/
theorem isIso_of_forall_value {Q : qcohHo.obj (op X)} {ψ : P ⟶ Q}
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hz : (dgPoints.algebra X).app _ z = algebraVertex R), IsIso ((valueFunctor hz).map ψ)) :
    IsIso ψ := by
  refine isIso_of_forall_evaluation X ψ fun z => ?_
  obtain ⟨R, hz⟩ : ∃ R, (dgPoints.algebra X).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (E : (QCoh X : SSet.{u + 1}) ⟶ underlying (modProj v)),
      E ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = pointValue hz ≫ moduleCategoryIncl R →
        IsIso ((hoFunctor.map E).toFunctor.map ψ) := by
    rintro v rfl E hE
    obtain rfl : E = pointValue hz := (cancel_mono (moduleCategoryIncl R)).1 hE
    exact h R z hz
  exact key _ hz (underlyingEvaluation X z) (underlyingMap_evaluation_incl hz)

/-- The value of a pullback at a dg point is the value at its image. -/
theorem sheafPullback_comp_valueFunctor {Y : Prestack k} (m : Y ⟶ X)
    {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hb : (dgPoints.algebra Y).app _ b = algebraVertex R)
    (hbz : (dgPointsMap m).app _ b = z) : sheafPullback m ⋙ valueFunctor hb = valueFunctor hz :=
  (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp (underlyingPullback m) (pointValue hb))).symm.trans
      (congrArg (fun F => (hoFunctor.map F).toFunctor)
        (underlyingPullback_comp_pointValue m hb hbz hz))

/-- A map that splits after a pullback splits at the images of dg points. -/
theorem isSplitMono_value_of_sheafPullback {Y : Prestack k} (m : Y ⟶ X)
    {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hbz : (dgPointsMap m).app _ b = z)
    {Q : qcohHo.obj (op X)} {ψ : P ⟶ Q} (h : IsSplitMono ((sheafPullback m).map ψ)) :
    IsSplitMono ((valueFunctor hz).map ψ) := by
  have hb : (dgPoints.algebra Y).app _ b = algebraVertex R :=
    (algebra_dgPointsMap m b).symm.trans ((congrArg _ hbz).trans hz)
  rw [← sheafPullback_comp_valueFunctor hz m hb hbz]
  exact inferInstanceAs (IsSplitMono ((valueFunctor hb).map ((sheafPullback m).map ψ)))

/-- A pullback is zero when the values at the images of all dg points are. -/
theorem isZero_sheafPullback_of_forall_value {Y : Prestack k} (m : Y ⟶ X)
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (hb : (dgPoints.algebra X).app _ ((dgPointsMap m).app _ b) = algebraVertex R),
        IsZero ((valueFunctor hb).obj P)) : IsZero ((sheafPullback m).obj P) := by
  let : Preadditive (qcohHo.obj (op Y)) := hoPreadditive (isStableCategory_qcoh Y)
  let M := (sheafPullback m).obj P
  have : IsIso (0 : M ⟶ M) := isIso_of_forall_value fun R b hb => by
    have hP := h R b ((algebra_dgPointsMap m b).trans hb)
    rw [← sheafPullback_comp_valueFunctor _ m hb rfl] at hP
    exact ⟨hP.to_ _, hP.eq_of_src _ _, hP.eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero M).2 ((cancel_epi (0 : M ⟶ M)).1 (by simp))

/-- A split map into an invertible sheaf is cut out by a function at each dg point. -/
theorem exists_scalar_of_isSplitMono (hq : IsUnit (sheafClass q))
    (hs : IsSplitMono ((valueFunctor hz).map φ)) :
    ∃ (r : (valueFunctor hz).obj (hoObj q) ⟶ (valueFunctor hz).obj P) (t : R.1.zeroHomology),
      (valueFunctor hz).map φ ≫ r = 𝟙 _ ∧ r ≫ (valueFunctor hz).map φ = scalarEnd t _ ∧
        (IsUnit t → IsIso ((valueFunctor hz).map φ)) := by
  obtain ⟨⟨r, hr⟩⟩ := hs
  obtain ⟨t, ht⟩ := (bijective_scalarEnd_of_isUnit hz hq).2 (r ≫ (valueFunctor hz).map φ)
  refine ⟨r, t, hr, ht.symm, fun hu => ?_⟩
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have : IsIso (r ≫ (valueFunctor hz).map φ) := ht ▸ isIso_scalarEnd hu _
  have : IsSplitEpi ((valueFunctor hz).map φ) :=
    ⟨⟨⟨inv (r ≫ (valueFunctor hz).map φ) ≫ r, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  have : IsSplitMono ((valueFunctor hz).map φ) := ⟨⟨⟨r, hr⟩⟩⟩
  exact isIso_of_epi_of_isSplitMono _

end Values

section Units

variable {X : Prestack k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : (dgPoints.algebra X).app _ z = algebraVertex R)
  {P : qcohHo.obj (op X)} {q : (QCoh X : SSet.{u + 1}) _⦋0⦌} {φ : P ⟶ hoObj q}

/-- A split map into an invertible sheaf is an isomorphism at a dg point if every function without
inverse vanishes at a point over a field where the map is an isomorphism. -/
theorem isIso_value_of_forall_field (hq : IsUnit (sheafClass q))
    (hs : IsSplitMono ((valueFunctor hz).map φ))
    (h : ∀ t : R.1.zeroHomology, ¬IsUnit t → ∃ (L : Type u) (_ : Field L) (_ : Algebra k L)
      (χ : R.1.zeroHomology →ₐ[k] L), χ t = 0 ∧ ∀ (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
        (hy : (dgPoints.algebra X).app _ y = algebraVertex (resolvedAlgebra (ofAlgebra k L))),
          IsIso ((valueFunctor hy).map φ)) :
    IsIso ((valueFunctor hz).map φ) := by
  obtain ⟨r, t, hr, ht, hu⟩ := exists_scalar_of_isSplitMono hz hq hs
  refine hu (by_contra fun hn => ?_)
  obtain ⟨L, _, _, χ, hχ, hL⟩ := h t hn
  obtain ⟨f, hf⟩ := exists_map_resolvedAlgebra R χ
  obtain ⟨ε, hε, he⟩ := exists_edge_of_algebraEdge f hz
  have hy : (dgPoints.algebra X).app _ ((dgPoints X : SSet.{u + 1}).δ 0 ε) =
      algebraVertex (resolvedAlgebra (ofAlgebra k L)) := by
    rw [SSet.δ_naturality_apply, he]
    exact (algebraEdge f).tgt_eq
  obtain ⟨i⟩ := nonempty_valueFunctor_iso hz hy f (Edge.mk ε hε rfl) he
  have hft : zeroHomologyMap f t = 0 := (bijective_zeroHomologyProj (k := k) L).1
    ((AlgHom.congr_fun hf t).trans (hχ.trans (map_zero _).symm))
  let B := (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor
  have : IsIso (B.map ((valueFunctor hz).map φ)) := (NatIso.isIso_map_iff i φ).1 (hL _ hy)
  have h₁ : B.map r ≫ B.map ((valueFunctor hz).map φ) = 𝟙 _ := by
    rw [← cancel_epi (B.map ((valueFunctor hz).map φ)), ← Category.assoc, ← B.map_comp, hr,
      B.map_id, Category.id_comp, Category.comp_id]
  rw [← B.map_comp, ht, map_baseChange_scalarEnd, hft] at h₁
  have : Nontrivial (resolvedAlgebra (ofAlgebra k L)).1.zeroHomology :=
    (isFieldAlgebra_resolvedAlgebra L).1.nontrivial
  refine zero_ne_one ((bijective_scalarEnd_of_isUnit hy hq).1 ?_)
  change scalarEnd 0 _ = scalarEnd 1 _
  rw [scalarEnd_one, scalarEnd_eq_conj 0 (i.app (hoObj q))]
  exact (congrArg (fun g => (i.app (hoObj q)).hom ≫ g ≫ (i.app (hoObj q)).inv) h₁).trans
    ((congrArg ((i.app (hoObj q)).hom ≫ ·) (Category.id_comp _)).trans
      (i.app (hoObj q)).hom_inv_id)

/-- Over a field a split map into an invertible sheaf is an isomorphism or has source zero. -/
theorem isIso_value_or_scalarEnd_zero (hq : IsUnit (sheafClass q)) (hR : IsField R.1.zeroHomology)
    (hs : IsSplitMono ((valueFunctor hz).map φ)) :
    IsIso ((valueFunctor hz).map φ) ∨
      scalarEnd (0 : R.1.zeroHomology) ((valueFunctor hz).obj P) = 𝟙 _ := by
  obtain ⟨r, t, hr, ht, hu⟩ := exists_scalar_of_isSplitMono hz hq hs
  by_cases h : t = 0
  · subst h
    right
    calc scalarEnd 0 ((valueFunctor hz).obj P)
        = scalarEnd 0 ((valueFunctor hz).obj P) ≫ (valueFunctor hz).map φ ≫ r := by
          rw [hr, Category.comp_id]
      _ = (valueFunctor hz).map φ ≫ (r ≫ (valueFunctor hz).map φ) ≫ r := by
          rw [ht, ← Category.assoc, ← scalarEnd_naturality, Category.assoc]
      _ = 𝟙 _ := by rw [Category.assoc, hr, Category.comp_id, hr]
  · let := hR.toField
    exact .inl (hu (Ne.isUnit h))

end Units

section Crystals

variable {W : ClassicalPrestack k}

/-- **Edges out of smooth points**: a dg point over the resolution of a smooth algebra has edges
to every dg point whose classical point receives a morphism from its own. -/
theorem exists_edges_of_smooth (A : CommAlgCat.{u} k) [Algebra.Smooth k A] [IsReduced A]
    {z y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPoints.algebra W.deRham).app _ z = algebraVertex (resolvedAlgebra (ofAlgebra k A)))
    (m : classicalPointAt z ⟶ classicalPointAt y) :
    ∃ y₁ : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌, Nonempty (Edge z y₁) ∧
      Nonempty (Edge y₁ y) := by
  obtain ⟨R, hy⟩ : ∃ R, (dgPoints.algebra W.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨ε, hε⟩ := exists_resolution_reducedComponents A
  have hz' : W.p.obj (classicalPointAt z) = reducedComponents (resolvedAlgebra (ofAlgebra k A)) :=
    (ClassicalPrestack.obj_classicalPointAt hz).trans rfl
  have hy' : W.p.obj (classicalPointAt y) = reducedComponents R :=
    (ClassicalPrestack.obj_classicalPointAt hy).trans rfl
  obtain ⟨f, r, hr, hεr⟩ := exists_resolution_map A R ε hε
    (ε.hom ≫ eqToHom hz'.symm ≫ W.p.map m ≫ eqToHom hy')
  obtain ⟨y₁, e₁, h₁, h₂, hy₁, -, hmap⟩ := exists_edge_over_algebraEdge z hz f r hr
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := W.existsUnique_factor (classicalHom e₁) m
    (eqToHom (h₂.symm.trans hy'.symm)) (by rw [hmap, (cancel_epi ε.hom).1 hεr]; simp)
  obtain ⟨e₂, -⟩ := LanglandsSpectral.exists_invertible_edge_of_vertical (W := W) (x := y₁)
    (nerveEquiv.symm_apply_apply _).symm (hy₁.trans hy.symm) θ _ hθ
  exact ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩

variable (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
  Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))

include hW in
/-- A point over a field receives a morphism from a point over a smooth domain. -/
theorem exists_smooth_hom {b : W.obj} (hb : IsField (W.p.obj b)) :
    ∃ w : W.obj, Nonempty (w ⟶ b) ∧ Algebra.Smooth k (W.p.obj w) ∧ IsReduced (W.p.obj w) := by
  let : Field (W.p.obj b) := hb.toField
  obtain ⟨w, ⟨m⟩, _, -⟩ := hW b inferInstance
  let γ : W.p.obj w →ₐ[k] W.p.obj b := (W.p.map m).hom
  have : Algebra.FiniteType k γ.range :=
    ‹Algebra.FiniteType k (W.p.obj w)›.of_surjective γ.rangeRestrict γ.rangeRestrict_surjective
  obtain ⟨g, hg, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) γ.range
  let A := Localization.Away (g * 1)
  have hunit : ∀ t : Submonoid.powers (g * 1), IsUnit (γ.range.val t.1) := by
    rintro ⟨_, j, rfl⟩
    rw [map_pow, mul_one]
    exact (isUnit_iff_ne_zero.2 fun h => hg (Subtype.ext h)).pow j
  let δ : A →ₐ[k] W.p.obj b := IsLocalization.liftAlgHom hunit
  obtain ⟨w', m', e, hm'⟩ := exists_pushforward w
    (CommAlgCat.ofHom ((IsScalarTower.toAlgHom k γ.range A).comp γ.rangeRestrict))
  obtain ⟨χ, -, -⟩ := W.existsUnique_factor m' m (e.hom ≫ CommAlgCat.ofHom δ) (by
    rw [reassoc_of% hm']
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.lift_eq hunit _))
  have := hsmooth 1
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by rwa [mul_one]))
  let ε := CommAlgCat.algEquivOfIso e
  have : IsDomain (W.p.obj w') := ε.toMulEquiv.isDomain _
  exact ⟨w', ⟨χ⟩, Algebra.Smooth.of_equiv ε.symm, inferInstance⟩

variable {P Q : qcohHo.obj (op W.deRham)}

/-- A sheaf that is zero at a rational dg point is zero on the slice of its classical point. -/
theorem isZero_sheafPullback_of_scalarEnd_zero {z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPoints.algebra W.deRham).app _ z = algebraVertex (resolvedAlgebra (ofAlgebra k k)))
    (h : scalarEnd 0 ((valueFunctor hz).obj P) = 𝟙 _) :
    IsZero ((sheafPullback (deRhamMap (elementsProj W
      (coyoneda.obj (op (classicalPointAt z)))))).obj P) := by
  let Φ := elementsProj W (coyoneda.obj (op (classicalPointAt z)))
  refine isZero_sheafPullback_of_forall_value _ fun R u hu => ?_
  obtain ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_edges_of_smooth (CommAlgCat.of k k) hz
    ((classicalPointAt u).2 ≫ eqToHom (classicalPointAt_dgPointsMap Φ u).symm)
  obtain ⟨S, hy₁⟩ : ∃ S, (dgPoints.algebra W.deRham).app _ y₁ = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  exact isZero_of_scalarEnd_zero
    (scalarEnd_zero_of_edge hy₁ hu e₂ (scalarEnd_zero_of_edge hz hy₁ e₁ h))

/-- A map whose pullbacks to slices are split is split at every dg point. -/
theorem isSplitMono_value {φ : P ⟶ Q} (hs : ∀ a : W.obj,
      IsSplitMono ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).map φ))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPoints.algebra W.deRham).app _ z = algebraVertex R) :
    IsSplitMono ((valueFunctor hz).map φ) := by
  obtain ⟨u, hu, -⟩ := exists_dgPoint_lift (elementsProj W (coyoneda.obj (op (classicalPointAt z))))
    z (w := ⟨classicalPointAt z, 𝟙 _⟩) rfl
  exact isSplitMono_value_of_sheafPullback hz _ hu (hs (classicalPointAt z))

variable {q : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}

include hW in
/-- **A map into an invertible crystal that is a split monomorphism at every point is an
isomorphism** when its source is not zero at any rational point. -/
theorem isIso_of_forall_isSplitMono [IsAlgClosed k] (hq : IsUnit (sheafClass q)) (φ : P ⟶ hoObj q)
    (hs : ∀ a : W.obj,
      IsSplitMono ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).map φ))
    (h₀ : ∀ a : W.obj, Nonempty (W.p.obj a ≅ CommAlgCat.of k k) →
      ¬IsZero ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).obj P)) :
    IsIso φ := by
  have hk : ∀ {z} (hz : (dgPoints.algebra W.deRham).app _ z =
      algebraVertex (resolvedAlgebra (ofAlgebra k k))), IsIso ((valueFunctor hz).map φ) := by
    refine fun {z} hz => (isIso_value_or_scalarEnd_zero hz hq (isFieldAlgebra_resolvedAlgebra k).1
      (isSplitMono_value hs hz)).resolve_right fun h => ?_
    obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k k)
    exact h₀ _ ⟨eqToIso (ClassicalPrestack.obj_classicalPointAt hz) ≪≫ ε.symm⟩
      (isZero_sheafPullback_of_scalarEnd_zero hz h)
  have hA : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A] {z}
      (hz : (dgPoints.algebra W.deRham).app _ z =
        algebraVertex (resolvedAlgebra (ofAlgebra k A))), IsIso ((valueFunctor hz).map φ) := by
    refine fun A _ z hz =>
      isIso_value_of_forall_field hz hq (isSplitMono_value hs hz) fun t ht => ?_
    let ε := AlgEquiv.ofBijective (zeroHomologyProj (k := k) A) (bijective_zeroHomologyProj A)
    by_contra! h
    refine ht ((MulEquiv.isUnit_map ε).1 (isUnit_of_forall_algHom_ne_zero (k := k) fun χ hχ => ?_))
    obtain ⟨y, hy, hn⟩ := h k inferInstance inferInstance (χ.comp ε.toAlgHom) hχ
    exact hn (hk hy)
  have hL : ∀ (L : Type u) [Field L] [Algebra k L] {z}
      (hz : (dgPoints.algebra W.deRham).app _ z =
        algebraVertex (resolvedAlgebra (ofAlgebra k L))), IsIso ((valueFunctor hz).map φ) := by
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
    obtain ⟨S, hy₁⟩ : ∃ S, (dgPoints.algebra W.deRham).app _ y₁ = algebraVertex S :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    exact isIso_value_of_edge hy₁ hz e₂ (isIso_value_of_edge hy hy₁ e₁ (hA (W.p.obj w) hy))
  refine isIso_of_forall_value fun R z hz =>
    isIso_value_of_forall_field hz hq (isSplitMono_value hs hz) fun t ht => ?_
  obtain ⟨m, hm, htm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 ht)
  let := Ideal.Quotient.field m
  exact ⟨R.1.zeroHomology ⧸ m, inferInstance, inferInstance, Ideal.Quotient.mkₐ k m,
    Ideal.Quotient.eq_zero_iff_mem.2 htm, fun y hy => hL _ hy⟩

end Crystals

end SatakeTheory.Tori

end
