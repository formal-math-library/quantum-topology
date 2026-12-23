import Canon.Lemmas.MainEquivalence.TStructure.Proofs.IntegralCharts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ReachedPieces
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ZeroMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConnectedPullback

/-!
# Functions on de Rham prestacks

Let a prestack in groupoids over an algebraically closed field of characteristic zero have smooth
charts.  The functions on its de Rham prestack are constant on integral charts, and the points with
given values are disjoint pieces.  So the functions are the families of scalars on a set, that of
the connected components.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valuePoints`: the points at which the functions have given values.
* `SatakeTheory.MainEquivalence.exists_valuePoints`: functions are constant on integral charts.
* `SatakeTheory.MainEquivalence.exists_algEquiv_functions`: the functions.
* `SatakeTheory.MainEquivalence.exists_algEquiv_end_unit`: the endomorphisms of the unit of the
  monoidal category.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.MainEquivalence

/-- Isomorphic functors take an endomorphism to the same scalar. -/
theorem map_eq_smul_of_iso {k C D : Type*} [Semiring k] [Category* C] [Category* D] [Preadditive D]
    [Linear k D] {R T : C ⥤ D} (e : R ≅ T) {M : C} {f : M ⟶ M} {c : k} (h : R.map f = c • 𝟙 _) :
    T.map f = c • 𝟙 _ := by
  rw [← cancel_epi (e.hom.app M), ← e.hom.naturality, h, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Functions that come from the point are scalars. -/
theorem _root_.SatakeTheory.HasConstantFunctions.exists_eq_smul {Y : Prestack k}
    (h : HasConstantFunctions Y) {E : StableHomotopy (isStableCategory_qcoh Y)}
    (hE : E = unitObject Y) (f : End E) : ∃ c : k, f = c • 𝟙 E := by
  have hu : LanglandsSpectral.connectiveHo (point k) (Tori.unitSheaf (point k)) :=
    (isLineBundle_structureSheaf _).1
  have key (f : End ((hoPull (toPoint Y)).obj (unitObject (point k)))) : ∃ c : k, f = c • 𝟙 _ := by
    obtain ⟨g, rfl⟩ := (h _ hu).2 f
    obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject g
    exact ⟨c, (Functor.map_smul (hoPull (toPoint Y)) ..).trans
      (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _))⟩
  subst hE
  rw [hoPull_obj_unitObject] at key
  exact key f

instance additive_chartRestriction (b : X.obj) : (chartRestriction b).Additive :=
  inferInstanceAs (hoPull (deRhamMap (pointFunctor X (𝟙 (pointSpec b))))).Additive

instance linear_chartRestriction (b : X.obj) : (chartRestriction b).Linear k :=
  inferInstanceAs ((hoPull (deRhamMap (pointFunctor X (𝟙 (pointSpec b))))).Linear k)

/-- The points at which the functions on the de Rham prestack have given values. -/
def valuePoints (χ : End (unitObject X.deRham) → k) : ObjectProperty X.obj := fun b =>
  ∀ f, (chartRestriction b).map f = χ f • 𝟙 _

variable {χ χ' : End (unitObject X.deRham) → k} {b c : X.obj}

/-- Values of functions are kept by maps of points. -/
theorem valuePoints_of_hom (m : b ⟶ c) (h : valuePoints χ b) : valuePoints χ c := fun f => by
  have e := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec c)))
    (areNaturallyEquivalent_pointRestriction m)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at e
  obtain ⟨e⟩ : Nonempty (chartRestriction b ⋙ hoPull (pointMap m) ≅ chartRestriction c) := e
  refine map_eq_smul_of_iso e ?_
  rw [Functor.comp_map, h f, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

/-- **Functions are constant on integral smooth points.** -/
theorem exists_valuePoints [IsAlgClosed k] (b : X.obj) [Algebra.Smooth k (X.p.obj b)]
    [IsDomain (X.p.obj b)] : ∃ χ : End (unitObject X.deRham) → k, valuePoints χ b := by
  let B := pointSpec b
  have : Smooth B.hom := HasRingHomProperty.Spec_iff.2
    (RingHom.smooth_algebraMap.2 (inferInstance : Algebra.Smooth k (X.p.obj b)))
  have : IsAffineHom B.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsIntegral B.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (X.p.obj b))))
  obtain ⟨x⟩ := nonempty_point_affineDeRham (X.p.obj b)
  exact Classical.skolem.1 fun f => (HasConstantFunctions.of_isDeterminedAt
    (Tori.isDeterminedAt_schemeDeRham (X := B) x)).exists_eq_smul (hoPull_obj_unitObject _)
      ((chartRestriction b).map f)

/-- The de Rham prestack of a non-zero algebra has functions that are not zero. -/
theorem nontrivial_end_unitObject (R : CommAlgCat.{u} k) [Nontrivial R] :
    Nontrivial (End (unitObject (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op R))))) := by
  let P := ReductionPoint.schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op R))
  let z : LanglandsTheory.CrystalPoint P := ⟨R, ⟨(resolvedReduction k).obj R,
    (algSpec (CommRingCat.of k)).map ((CommAlgCat.toReduction k).app R ≫
      (resolvedReductionIso k).inv.app R).op⟩, rfl⟩
  exact (functionAt (A := R) ((LanglandsTheory.CrystalPoint.algebra_dgPoint z).trans
    (algebraVertex_algebraOf ((resolvedPoints k).app _ (nerveEquiv.symm R))))).domain_nontrivial

section Nontrivial

variable [Nontrivial (X.p.obj b)]

variable (b) in
/-- Constant functions at a non-zero point have one value. -/
theorem injective_smul_id :
    Function.Injective fun c : k => c • 𝟙 ((chartRestriction b).obj (unitObject X.deRham)) :=
  have e : (chartRestriction b).obj (unitObject X.deRham) =
    unitObject (schemeDeRham (pointSpec b)) := hoPull_obj_unitObject _
  have : Nontrivial (End ((chartRestriction b).obj (unitObject X.deRham))) :=
    e ▸ nontrivial_end_unitObject (X.p.obj b)
  smul_left_injective k (one_ne_zero (α := End _))

/-- The values of functions at a non-zero point are unique. -/
theorem eq_of_valuePoints (h : valuePoints χ b) (h' : valuePoints χ' b) : χ = χ' :=
  funext fun f => injective_smul_id b ((h f).symm.trans (h' f))

/-- The values of functions at a non-zero point, as a homomorphism. -/
def valueHom (h : valuePoints χ b) : End (unitObject X.deRham) →ₐ[k] k where
  toFun := χ
  map_one' := injective_smul_id b
    ((h (𝟙 _)).symm.trans (((chartRestriction b).map_id _).trans (one_smul k _).symm))
  map_mul' f g := injective_smul_id b ((h (g ≫ f)).symm.trans (by
    rw [Functor.map_comp, h, h, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
      mul_comm]))
  map_zero' := injective_smul_id b
    ((h 0).symm.trans (((chartRestriction b).map_zero _ _).trans (zero_smul k _).symm))
  map_add' f g := injective_smul_id b ((h (f + g)).symm.trans (by
    rw [Functor.map_add, h, h, ← add_smul]))
  commutes' c := (congrArg χ (Algebra.algebraMap_eq_smul_one c)).trans
    (injective_smul_id b ((h (c • 𝟙 _)).symm.trans (((chartRestriction b).map_smul _ _).trans
      (congrArg (c • ·) ((chartRestriction b).map_id _)))))

/-- The values of functions that are constant on the points with these values. -/
theorem eq_of_map_eq_smul {hP : ∀ {a b : X.obj}, (a ⟶ b) → valuePoints χ a → valuePoints χ b}
    {f : End (unitObject X.deRham)} {c : k}
    (hf : (hoPull (deRhamMap (restrictPointsι X (valuePoints χ) hP))).map f = c • 𝟙 _)
    (hb : valuePoints χ b) : χ f = c := by
  let F := restrictPointsι X (valuePoints χ) hP
  let b' : (restrictPoints X (valuePoints χ) hP).obj := ⟨b, hb⟩
  let i : (algSpec (CommRingCat.of k)).obj (op (X.p.obj (F.obj b'))) ⟶ pointSpec b' := 𝟙 _
  have : IsIso i := inferInstanceAs (IsIso (𝟙 (pointSpec b')))
  have e := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh _) (areNaturallyEquivalent_pointFunctor_comp F
      (𝟙 (pointSpec b')) i ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _)))
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at e
  obtain ⟨e⟩ : Nonempty (hoPull (deRhamMap F) ⋙ chartRestriction b' ≅ chartRestriction b) := e
  refine injective_smul_id b ((hb f).symm.trans (map_eq_smul_of_iso e ?_))
  rw [Functor.comp_map, hf, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

end Nontrivial

/-- **The functions on the de Rham prestack** of a prestack with smooth charts are the families of
scalars on a set. -/
theorem exists_algEquiv_functions [IsAlgClosed k] (hX : X.HasSmoothCharts) :
    ∃ B : Type (u + 1), Nonempty (End (unitObject X.deRham) ≃ₐ[k] (B → k)) := by
  obtain ⟨Λ, a, ha, hp, hc⟩ := hX.exists_isDomain
  have := fun i => (ha i).1
  have := fun i => (ha i).2
  choose χ hχ using fun i => exists_valuePoints (a i)
  let B := {χ : End (unitObject X.deRham) → k //
    ∃ b : X.obj, Nontrivial (X.p.obj b) ∧ valuePoints χ b}
  let φ : End (unitObject X.deRham) →ₐ[k] (B → k) := AlgHom.pi fun b =>
    have := b.2.choose_spec.1
    valueHom b.2.choose_spec.2
  refine ⟨B, ⟨AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun f hf => ?_, fun c => ?_⟩⟩⟩
  · have : ∀ (R : Type u) [CommRing R] [Algebra k R],
        HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
      fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
    refine eq_zero_of_chartModule_map a hp hc
      (fun i _ hd => isZero_chartModule_unitObject (a i) hd.ne')
      (fun i _ hd => isZero_chartModule_unitObject (a i) hd.ne) fun i => ?_
    have h : χ i f = 0 := congrFun hf ⟨χ i, a i, inferInstance, hχ i⟩
    change (DerivedCategory.homologyFunctor _ 0).map
      ((toComplex (a i)).map ((chartRestriction (a i)).map f)) = 0
    rw [hχ i f, h, zero_smul, Functor.map_zero, Functor.map_zero]
  · obtain ⟨f, hf⟩ := exists_map_eq_of_pieces
      (fun b : B => restrictPointsι X (valuePoints b.1) valuePoints_of_hom)
      (fun b z z' _ _ => ⟨fun g g' h => (valuePoints b.1).hom_ext h,
        fun g => ⟨(valuePoints b.1).homMk g, rfl⟩⟩)
      (fun b b' z z' _ h ⟨g⟩ => Subtype.ext
        (@eq_of_valuePoints _ _ _ _ _ _ _ h (valuePoints_of_hom g z.property) z'.property))
      (fun x hx p =>
        let ⟨i, b, m, ⟨n⟩, hm⟩ := hp x hx p
        ⟨b, m, ⟨⟨χ i, a i, inferInstance, hχ i⟩, ⟨a i, hχ i⟩, ⟨n⟩⟩, hm⟩)
      (M := unitObject X.deRham) (N := unitObject X.deRham) fun b => c b • 𝟙 _
    refine ⟨f, funext fun ⟨b, x, hx, h⟩ => eq_of_map_eq_smul (hf ⟨b, x, hx, h⟩) h⟩

open MonoidalCategory SSet InfinityCat LanglandsSpectral.RankOne

attribute [local instance] preadditiveColours linearColours

/-- **The endomorphisms of the unit** of the monoidal category of crystals. -/
theorem exists_algEquiv_end_unit [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (hX : X.HasSmoothCharts) :
    ∃ B : Type (u + 1), Nonempty (End (𝟙_ (ColoursQCoh hm X.deRham)) ≃ₐ[k] (B → k)) := by
  obtain ⟨B, ⟨φ⟩⟩ := exists_algEquiv_functions hX
  refine ⟨B, ⟨(AlgEquiv.ofRingEquiv (f := colourFunction hm X.deRham) fun c => ?_).symm.trans φ⟩⟩
  have h : (toColours hm X.deRham).map (c • 𝟙 (unitObject X.deRham)) = c • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  refine (congrArg (unitColour hm X.deRham).conj h).trans ?_
  rw [Iso.conj_apply, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  rfl

end SatakeTheory.MainEquivalence
