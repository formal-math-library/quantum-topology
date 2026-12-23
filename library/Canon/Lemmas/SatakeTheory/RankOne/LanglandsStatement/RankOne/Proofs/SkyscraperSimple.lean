import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.PointEndomorphisms
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperUnits

/-!
# Skyscrapers are simple

On a prestack with affine diagonal covered by affine opens a point lies in one of the opens, and
the value at its initial point has a fully faithful right adjoint.  So a skyscraper is pushed
forward from the restriction of scalars of the field to the algebra of the open: its non-zero
endomorphisms are invertible and it has only the zero map to its negative shifts.

## Main results

* `DerivedGeometry.Prestack.IsSkyscraper.exists_chartValue`: the module on an open.
* `DerivedGeometry.Prestack.IsSkyscraper.isIso_of_ne_zero`: endomorphisms.
* `DerivedGeometry.Prestack.IsSkyscraper.subsingleton_hom_isShift`: maps to the negative shifts.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne

/-- An object with the maps into it those of the values of a left adjoint with fully faithful right
adjoint is local, so its value has the same universal property. -/
theorem CategoryTheory.Adjunction.bijective_map_comp_of_representableBy {C D E : Type*}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Full]
    [G.Faithful] (Φ : D ⥤ E) {s : C} {o : E}
    (r : ((F ⋙ Φ).op ⋙ yoneda.obj o).RepresentableBy s) (W : D) :
    Function.Bijective fun a : W ⟶ F.obj s => Φ.map a ≫ r.homEquiv (𝟙 s) := by
  let η : s ⟶ G.obj (F.obj s) := adj.unit.app s
  let e : Φ.obj (F.obj s) ⟶ o := r.homEquiv (𝟙 s)
  have hr : ∀ {M : C} (f : M ⟶ s), r.homEquiv f = Φ.map (F.map f) ≫ e := fun f => by
    conv_lhs => rw [← Category.comp_id f, r.homEquiv_comp]
    rfl
  have hη : F.map η ≫ adj.counit.app (F.obj s) = 𝟙 (F.obj s) := adj.left_triangle_components s
  have : IsIso (F.map η) := by
    rw [show F.map η = inv (adj.counit.app (F.obj s)) from IsIso.eq_inv_of_inv_hom_id
      (by simpa using hη)]
    infer_instance
  obtain ⟨q, hq⟩ := r.homEquiv.surjective (inv (Φ.map (F.map η)) ≫ e)
  rw [hr] at hq
  have hηq : η ≫ q = 𝟙 s := r.homEquiv.injective (by
    rw [hr, hr, F.map_comp, Φ.map_comp, Category.assoc, hq, IsIso.hom_inv_id_assoc, F.map_id,
      Φ.map_id, Category.id_comp])
  have hqη : q ≫ η = 𝟙 (G.obj (F.obj s)) := (adj.homEquiv _ _).symm.injective (by
    have h : F.map (q ≫ η) = F.map (𝟙 _) := (cancel_epi (F.map η)).1 (by
      rw [← F.map_comp, ← Category.assoc, hηq, Category.id_comp, F.map_id, Category.comp_id])
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h])
  let i : s ≅ G.obj (F.obj s) := ⟨η, q, hηq, hqη⟩
  have hi : F.map i.inv = adj.counit.app (F.obj s) :=
    (cancel_epi (F.map η)).1 (by rw [← F.map_comp, hη, hηq, F.map_id])
  let c : F.obj (G.obj W) ≅ W := asIso (adj.counit.app W)
  convert ((Functor.FullyFaithful.ofFullyFaithful G).homEquiv.trans
    (((Iso.refl (G.obj W)).homCongr i.symm).trans (r.homEquiv.trans
      (Φ.mapIso c).homFromEquiv))).bijective using 1
  funext a
  show _ = Φ.map c.inv ≫ r.homEquiv ((𝟙 (G.obj W) ≫ G.map a ≫ i.inv))
  rw [hr (𝟙 (G.obj W) ≫ _), Category.id_comp, F.map_comp, hi, adj.counit_naturality,
    ← Category.assoc, ← Φ.map_comp]
  exact congrArg (fun v => Φ.map v ≫ e) (c.inv_hom_id_assoc a).symm

/-- An object that represents the maps from the values of `P` into `o` represents those from the
values of `P ⋙ V` into the value of `o`, for a fully faithful functor `V`. -/
theorem CategoryTheory.Functor.nonempty_representableBy_of_fullyFaithful {C D E : Type*}
    [Category* C] [Category* D] [Category* E] {P : C ⥤ D} (V : D ⥤ E) [V.Full] [V.Faithful]
    {W : C ⥤ E} (e : P ⋙ V ≅ W) {s : C} {o : D} {u : E} (i : V.obj o ≅ u)
    (r : (P.op ⋙ yoneda.obj o).RepresentableBy s) :
    Nonempty ((W.op ⋙ yoneda.obj u).RepresentableBy s) :=
  ⟨{ homEquiv := fun {M} => r.homEquiv.trans
        ((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.trans ((e.app M).homCongr i))
     homEquiv_comp := fun f g => by simp [r.homEquiv_comp] }⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}

namespace Prestack

open _root_.DerivedGeometry.Prestack
open _root_.DerivedGeometry.PerfectStacks

/-- The value at the initial point of an affine open of a prestack with affine diagonal has a fully
faithful right adjoint. -/
theorem exists_fullyFaithful_rightAdjoint_pointValue (hdiag : HasAffineDiagonal U.proj)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra U).app _ y = algebraVertex R) (hy : IsAffineOpenPoint U y.1.1) :
    ∃ G : hoFunctor.obj (moduleCategory R) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1}),
      Nonempty ((hoFunctor.map (Prestack.pointValue hR)).toFunctor ⊣ G) ∧ G.Full ∧ G.Faithful := by
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  obtain ⟨G₀, -, hadj, hfull, hfaith, -⟩ :=
    exists_chart_pushforward (isEquivalence_toAnimated k) hdiag hP hmem hinit
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh U : SSet.{u + 1}) ⟶ underlying (modProj v))
      (G : (underlying (modProj v) : SSet.{u + 1}) ⟶ QCoh U),
      e ≫ (underlying (modProj v)).ι ≫ (DerivedGeometry.Mod v).ι = Prestack.pointValue hR ≫
        moduleCategoryIncl R →
      Nonempty ((hoFunctor.map e).toFunctor ⊣ (hoFunctor.map G).toFunctor) →
      (hoFunctor.map G).toFunctor.Full → (hoFunctor.map G).toFunctor.Faithful →
      ∃ G : hoFunctor.obj (moduleCategory R) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1}),
        Nonempty ((hoFunctor.map (Prestack.pointValue hR)).toFunctor ⊣ G) ∧ G.Full ∧ G.Faithful :=
          by
    rintro v rfl e G he h₁ h₂ h₃
    exact ⟨_, (cancel_mono (moduleCategoryIncl R)).1 he ▸ h₁, h₂, h₃⟩
  refine key _ hR _ G₀ ?_ hadj hfull hfaith
  rw [pointValue_incl, underlyingEvaluation, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
  refine (congrArg ((QCoh U).ι ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  ext d z
  rfl

variable {κ : Type w} {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
  (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))

include hy hyU in
/-- A point over an algebra with homology in degree zero the ground field factors through an initial
point of one of the opens of a cover. -/
theorem exists_chart_edge {z : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hz : (dgPoints.algebra U).app _ z = algebraVertex S)
    (hk : Function.Bijective (algebraMap k S.1.zeroHomology)) :
    ∃ i, Nonempty (Edge (y i) z) := by
  obtain ⟨i, ⟨e⟩⟩ := hyU z.1.1 (by
    have hz₁ : z.1.2 = algebraVertex S := hz
    have hp : U.proj.app _ z.1.1 = (toAnimated k).app (op ⦋0⦌) (algebraVertex S) :=
      z.2.trans (congrArg ((toAnimated k).app (op ⦋0⦌)) hz₁)
    change IsField (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k))
      (U.proj.app _ z.1.1))
    rw [hp]
    exact MulEquiv.isField (Field.toIsField k) ((zeroHomologyPointRing S).symm.trans
      (AlgEquiv.ofBijective (Algebra.ofId k _) hk).symm).toMulEquiv)
  obtain ⟨P, hP, hmem, hinit⟩ := hy i
  obtain ⟨hy', hy''⟩ :=
    isStronglyInitial_dgPoints_of_open (isEquivalence_toAnimated k) hP hmem hinit
  have hzP : z ∈ {w : (dgPoints U : SSet.{u + 1}) _⦋0⦌ | w.1.1 ∈ P} :=
    hP.mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 hmem)
  obtain ⟨f⟩ := hy''.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hzP⟩
  exact ⟨i, ⟨f.map (InfinityCat.fullSubcomplex _ _).ι⟩⟩

/-- Maps into a skyscraper, as maps from the values at a point into the field. -/
theorem IsSkyscraper.exists_point_representableBy {σ : Prestack.point k ⟶ U}
    {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s) :
    ∃ (z : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
      (hz : (dgPoints.algebra U).app _ z = algebraVertex (groundSemifree k)),
      Nonempty (((hoFunctor.map (Prestack.pointValue hz)).toFunctor.op ⋙
        yoneda.obj (hoObj (unitObject (groundSemifree k)))).RepresentableBy (hoObj s)) := by
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh U).quasicategory
  have hpt := isStableCategory_qcoh (Prestack.point k)
  have := hpt.quasicategory
  obtain ⟨o, ho, hso⟩ := hs
  let a := algebraVertex (groundSemifree k)
  let x : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ a, a), rfl⟩
  have hx : (dgPoints.algebra (Prestack.point k)).app _ x = a := rfl
  have hxi : IsStronglyInitial x :=
    (isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point x).1
      (isStronglyInitial_groundSemifree k)
  have hz : (dgPoints.algebra U).app _ ((dgPointsMap σ).app _ x) = a := rfl
  refine ⟨_, hz, ?_⟩
  let V := (hoFunctor.map (Prestack.pointValue hx)).toFunctor
  let P := (hoFunctor.map (underlyingPullback σ)).toFunctor
  have : V.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hx hxi)
  have hY₀ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.point k)
  obtain ⟨io⟩ : Nonempty (PerfectStacks.homotopyClass hY₀ o ≅ 𝟙_ _) :=
    Operators.nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory (Prestack.point k) hY₀) ho
      (underlyingColour (C := qcohTensorCategory (Prestack.point k) hY₀) o).2
  obtain ⟨iU⟩ := PerfectStacks.nonempty_pointValue_iso_unit hY₀ hx
    (Functor.Monoidal.εIso (PerfectStacks.evaluationColours hY₀ x) ≪≫
      (PerfectStacks.evaluationColours hY₀ x).mapIso io.symm)
  obtain ⟨r⟩ := hso.nonempty_representableBy
  let e : P ⋙ V ≅ (hoFunctor.map (Prestack.pointValue hz)).toFunctor :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg (fun F => (hoFunctor.map F).toFunctor)
        (underlyingPullback_comp_pointValue σ hx rfl hz)))
  exact CategoryTheory.Functor.nonempty_representableBy_of_fullyFaithful V e iU r

include hy hyU in
/-- **The module of a skyscraper on an open**: a value into which the maps are the maps of base
changes to the field, and which tells the maps into the skyscraper apart. -/
theorem IsSkyscraper.exists_chartValue (hdiag : HasAffineDiagonal U.proj) {σ : Prestack.point k ⟶ U}
    {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ (groundSemifree k).1)
      (F : (QCoh U : SSet.{u + 1}) ⟶ moduleCategory R) (_ : SSet.PreservesSmallColimits.{u} F)
      (ε : (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
        ((hoFunctor.map F).toFunctor.obj (hoObj s)) ⟶ hoObj (unitObject (groundSemifree k))),
      (∀ M, Function.Bijective fun f : M ⟶ hoObj s =>
        (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
          ((hoFunctor.map F).toFunctor.map f) ≫ ε) ∧
      ∀ W, Function.Bijective fun a : W ⟶ hoObj (F.app _ s) =>
        (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map a ≫ ε := by
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh U).quasicategory
  obtain ⟨z, hz, ⟨r⟩⟩ := hs.exists_point_representableBy
  obtain ⟨i, ⟨e⟩⟩ := exists_chart_edge hy hyU hz bijective_algebraMap_zeroHomology_scalars
  let R := algebraOf ((dgPoints.algebra U).app _ (y i))
  have hR : (dgPoints.algebra U).app _ (y i) = algebraVertex R := CoherentNerve.eq_ofNerve_zero _
  let f : Edge (algebraVertex R) (algebraVertex (groundSemifree k)) :=
    Edge.mk ((dgPoints.algebra U).app _ e.edge) ((e.map (dgPoints.algebra U)).src_eq.trans hR)
      ((e.map (dgPoints.algebra U)).tgt_eq.trans hz)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  have := (isStableCategory_moduleCategory R).quasicategory
  have := (isStableCategory_moduleCategory (groundSemifree k)).quasicategory
  obtain ⟨E⟩ := (areNaturallyEquivalent_pointValue φ hR hz e hφ.symm).nonempty_iso_hoFunctor
  let Φ := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let F := (hoFunctor.map (Prestack.pointValue hR)).toFunctor
  let E' : (hoFunctor.map (Prestack.pointValue hz)).toFunctor ≅ F ⋙ Φ :=
    E ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  let r' : ((F ⋙ Φ).op ⋙ yoneda.obj (hoObj (unitObject (groundSemifree k)))).RepresentableBy
      (hoObj s) := r.ofIso (Functor.isoWhiskerRight (NatIso.op E').symm _)
  obtain ⟨G, ⟨adj⟩, hG, hG'⟩ :=
    exists_fullyFaithful_rightAdjoint_pointValue hdiag hR (hy i)
  refine ⟨R, φ, Prestack.pointValue hR, preservesSmallColimits_pointValue hR, r'.homEquiv (𝟙 _),
    fun M => ?_,
    adj.bijective_map_comp_of_representableBy Φ r'⟩
  convert r'.homEquiv.bijective using 1
  funext f
  conv_rhs => rw [← Category.comp_id f, r'.homEquiv_comp]
  rfl

include hy hyU in
/-- **Skyscrapers are simple**: their non-zero endomorphisms are invertible. -/
theorem IsSkyscraper.isIso_of_ne_zero [Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1}))]
    (hdiag : HasAffineDiagonal U.proj) {σ : Prestack.point k ⟶ U}
    {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s)
    (θ : hoObj s ⟶ hoObj (X := (QCoh U : SSet.{u + 1})) s) (hθ : θ ≠ 0) : IsIso θ := by
  obtain ⟨R, φ, F, -, ε, hε, hε'⟩ := hs.exists_chartValue hy hyU hdiag
  obtain ⟨c, hc⟩ := (exists_eq_scalarEnd_of_bijective φ bijective_algebraMap_zeroHomology_scalars
    (fun i hi => (SemifreeModule.homologyVanishes_unit_iff i).2 fun a ha _ =>
      ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_groundDeg k hi ha).symm⟩) ε hε').2
    ((hoFunctor.map F).toFunctor.map θ)
  let u := scalarEnd (algebraMap k (groundSemifree k).1.zeroHomology c)
    (hoObj (unitObject (groundSemifree k)) : hoFunctor.obj (moduleCategory (groundSemifree k)))
  let ρ := fun {M} (f : M ⟶ hoObj s) => (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
    ((hoFunctor.map F).toFunctor.map f) ≫ ε
  have hρ : ∀ {M} (f : M ⟶ hoObj s), ρ (f ≫ θ) = ρ f ≫ u := fun f =>
    (congrArg (fun v => (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map v ≫ ε)
      (((hoFunctor.map F).toFunctor.map_comp f θ).trans (congrArg (_ ≫ ·) hc))).trans
      (map_comp_scalarEnd_comp φ _ c ε)
  rcases eq_or_ne c 0 with rfl | hc'
  · let : Preadditive (hoFunctor.obj (moduleCategory (groundSemifree k))) :=
      hoPreadditive (isStableCategory_moduleCategory _)
    have := hasFiniteBiproducts_hoFunctor (isStableCategory_moduleCategory (groundSemifree k))
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory (groundSemifree k))) :=
      hasBinaryBiproducts_of_finite_biproducts _
    have hu : u = 0 := (congrArg (scalarEnd · _) (map_zero _)).trans
      (congrArg (fun t : CatCenter _ => t.app _) (map_zero (scalarCenter (groundSemifree k))))
    refine absurd ((hε _).1 ?_) hθ
    change ρ θ = ρ 0
    conv_lhs => rw [← Category.id_comp θ, hρ, hu, comp_zero]
    conv_rhs => rw [← zero_comp (f := θ), hρ, hu, comp_zero]
  · have : IsIso u := PerfectStacks.isIso_scalarEnd ((hc'.isUnit).map (algebraMap k _)) _
    refine (isIso_iff_yoneda_map_bijective θ).2 fun M => ?_
    have h : (ρ ∘ fun f : M ⟶ hoObj s => f ≫ θ) = (· ≫ u) ∘ ρ := funext hρ
    exact (Function.Bijective.of_comp_iff' (hε M) _).1
      (h ▸ ((asIso u).homToEquiv.bijective.comp (hε M)))

include hy hyU in
/-- **A skyscraper has only the zero map to its negative shifts.** -/
theorem IsSkyscraper.subsingleton_hom_isShift (hdiag : HasAffineDiagonal U.proj)
    {σ : Prestack.point k ⟶ U} {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s) {n : ℤ}
    (hn : n < 0) {t : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (ht : IsShift (QCoh U : SSet.{u + 1}) n s t) : Subsingleton (hoObj s ⟶ hoObj t) := by
  obtain ⟨R, φ, F, hF, ε, hε, hε'⟩ := hs.exists_chartValue hy hyU hdiag
  have hv := (exists_eq_scalarEnd_of_bijective φ bijective_algebraMap_zeroHomology_scalars
    (fun i hi => (SemifreeModule.homologyVanishes_unit_iff i).2 fun a ha _ =>
      ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_groundDeg k hi ha).symm⟩) ε hε').1
  have hC := isStableCategory_qcoh U
  have := hC.quasicategory
  have := (isStableCategory_moduleCategory R).quasicategory
  let := suspensionHasShift hC
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = Int.negSucc m := Int.eq_negSucc_of_lt_zero hn
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC _ s t).1 ht
  let T := shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) ((m + 1 : ℕ) : ℤ)
  let s' : (QCoh U : SSet.{u + 1}) _⦋0⦌ := (T.obj (hoObj s)).as.as
  let b : T.obj (hoObj t) ≅ hoObj s :=
    T.mapIso a.symm ≪≫
      (shiftFunctorCompIsoId _ (Int.negSucc m) ((m + 1 : ℕ) : ℤ) (by omega)).app _
  have hs' : IsShift (QCoh U : SSet.{u + 1}) ((m + 1 : ℕ) : ℤ) s s' :=
    (isShift_iff (suspensionShiftIso hC) hC _ s s').2 ⟨Iso.refl _⟩
  have hFs : IsShift (moduleCategory R) ((m + 1 : ℕ) : ℤ) (F.app _ s) (F.app _ s') :=
    IsShift.map (fun _ _ h => isSuspension_map
      (fun d v hd => (preservesSmallColimits_iff _).1 hF (Λ[2, 0] : SSet.{u + 1})
        (small_horn_two 0) d v hd)
      (fun v hv => isZeroVertex_app_of_preservesSmallColimits hF
        (isStableCategory_moduleCategory R).exists_zero hv) h) hs'
  have h := subsingleton_hom_of_isIteratedSuspension m.succ_ne_zero hFs hv
  have h' : Subsingleton (T.obj (hoObj s) ⟶ hoObj s) := ⟨fun f g => (hε _).1 (congrArg
    (fun v => (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map v ≫ ε)
    (h.elim ((hoFunctor.map F).toFunctor.map f) ((hoFunctor.map F).toFunctor.map g)))⟩
  exact ⟨fun f g => T.map_injective ((cancel_mono b.hom).1 (h'.elim _ _))⟩

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
