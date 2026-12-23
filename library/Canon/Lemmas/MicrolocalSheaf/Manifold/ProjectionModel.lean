import Canon.Lemmas.MicrolocalSheaf.Derived.ProperSupport
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace
import Canon.Lemmas.MicrolocalSheaf.IntervalFibres

/-!
# Inverse image along the projection from a product with the line

For a complex `I` of injectives on `X` there is one, `J`, on `X × ℝ` with a map `u : I ⟶ p_* J`
whose adjunct is a quasi-isomorphism. The comparison of sections is then bijective on open sets
with interval fibres, and `u` is a quasi-isomorphism. So inverse image along the projection is
fully faithful on objects bounded below.

## Main results

* `MicrolocalSheaf.exists_projection_model`.
* `MicrolocalSheaf.quasiIso_of_quasiIso_adjunct_projection`.
* `MicrolocalSheaf.derivedInverseImage_projMap_map_bijective`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite
open TopCat.SheafComplex TopCat.CohomologicalSystem

noncomputable section

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A] {B : Type*} [Category B]
  [Abelian B] [HasDerivedCategory.{w'} B] {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive]
  (adj : G ⊣ F) {K : CochainComplex A ℤ} {L : CochainComplex B ℤ}

/-- Maps into a K-injective complex that agree in the derived category are homotopic. -/
theorem homotopic_of_Q_map_eq {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {K L : CochainComplex C ℤ} [L.IsKInjective] {f g : K ⟶ L} (h : Q.map f = Q.map g) :
    Nonempty (Homotopy f g) := by
  refine ⟨HomotopyCategory.homotopyOfEq f g (sub_eq_zero.1 ?_)⟩
  rw [← Functor.map_sub, ← Q_map_eq_zero_iff_of_isKInjective, Functor.map_sub, h, sub_self]

include adj in
/-- Equal classes of adjuncts come from equal classes of maps. -/
theorem Q_map_eq_of_adjunct [L.IsKInjective]
    {f g : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L}
    (h : Q.map ((adj.mapComplexes.homEquiv K L).symm f) =
      Q.map ((adj.mapComplexes.homEquiv K L).symm g)) :
    Q.map f = Q.map g := by
  obtain ⟨e⟩ := homotopic_of_Q_map_eq h
  rw [← (adj.mapComplexes.homEquiv K L).apply_symm_apply f,
    ← (adj.mapComplexes.homEquiv K L).apply_symm_apply g, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit]
  exact Q_map_eq_of_homotopy _ ((F.mapHomotopy e).compLeft _)

include adj in
/-- Maps with equal classes have adjuncts with equal classes. -/
theorem Q_map_adjunct_eq
    [CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)]
    {f g : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L} (h : Q.map f = Q.map g) :
    Q.map ((adj.mapComplexes.homEquiv K L).symm f) =
      Q.map ((adj.mapComplexes.homEquiv K L).symm g) := by
  obtain ⟨e⟩ := homotopic_of_Q_map_eq h
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact Q_map_eq_of_homotopy _ ((G.mapHomotopy e).compRight _)

/-- An exact left adjoint is bijective on morphisms into a complex `I` with a map `u : I ⟶ F L`
that is invertible in the derived category together with its adjunct. -/
theorem bijective_mapDerivedCategory_map [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {I : CochainComplex A ℤ} [I.IsKInjective] [L.IsKInjective]
    [CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)]
    (u : I ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) [IsIso (Q.map u)]
    [IsIso (Q.map ((adj.mapComplexes.homEquiv I L).symm u))] :
    Function.Bijective (G.mapDerivedCategory.map : (Q.obj K ⟶ Q.obj I) → _) := by
  let α : G.mapDerivedCategory.obj (Q.obj I) ≅ Q.obj L :=
    G.mapDerivedCategoryFactors.app I ≪≫ asIso (Q.map ((adj.mapComplexes.homEquiv I L).symm u))
  let β := G.mapDerivedCategoryFactors.app K
  have hval : ∀ f : K ⟶ I, β.homCongr α (G.mapDerivedCategory.map (Q.map f)) =
      Q.map ((adj.mapComplexes.homEquiv K L).symm (f ≫ u)) := by
    intro f
    rw [adj.mapComplexes.homEquiv_naturality_left_symm, Functor.map_comp]
    have h := G.mapDerivedCategoryFactors.hom.naturality_assoc f
      (Q.map ((adj.mapComplexes.homEquiv I L).symm u))
    refine (congrArg (G.mapDerivedCategoryFactors.inv.app K ≫ ·) h).trans ?_
    simp
  refine (Function.Bijective.of_comp_iff' (β.homCongr α).bijective _).1 ⟨?_, ?_⟩
  · intro φ φ' h
    obtain ⟨f, rfl⟩ := Q_map_surjective_of_isKInjective K I φ
    obtain ⟨f', rfl⟩ := Q_map_surjective_of_isKInjective K I φ'
    simp only [Function.comp_apply, hval] at h
    show Q.map f = Q.map f'
    rw [← cancel_mono (Q.map u), ← Functor.map_comp, ← Functor.map_comp]
    exact Q_map_eq_of_adjunct adj h
  · intro ψ
    obtain ⟨g, rfl⟩ := Q_map_surjective_of_isKInjective _ L ψ
    obtain ⟨f, hf⟩ := Q_map_surjective_of_isKInjective K I
      (Q.map (adj.mapComplexes.homEquiv K L g) ≫ inv (Q.map u))
    dsimp only at hf
    have h : Q.map (f ≫ u) = Q.map (adj.mapComplexes.homEquiv K L g) := by
      rw [Functor.map_comp, hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨Q.map f, ?_⟩
    simp only [Function.comp_apply, hval]
    exact (Q_map_adjunct_eq adj h).trans (congrArg _ (Equiv.symm_apply_apply _ _))

end DerivedCategory

namespace MicrolocalSheaf

/-- The projection `X × ℝ ⟶ X`. -/
abbrev projMap (X : Type u) [TopologicalSpace X] : TopCat.of (X × ℝ) ⟶ TopCat.of X :=
  TopCat.ofHom ContinuousMap.fst

variable {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X]

/-- The adjunction of inverse and direct image along the projection, on complexes. -/
abbrev projComplexAdjunction :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (projMap X)).mapComplexes

variable [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ)))]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X)) ℤ}

/-- A bounded below complex on `X` has a complex of injectives on the product with a map into its
direct image whose adjunct is a quasi-isomorphism. -/
theorem exists_projection_model {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (I.X i)) :
    ∃ (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ))) ℤ) (m : ℤ)
      (u : I ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (projMap X)).mapHomologicalComplex
        _).obj J),
      (∀ i < m, IsZero (J.X i)) ∧ (∀ i, Injective (J.X i)) ∧ J.IsKInjective ∧
        QuasiIso ((projComplexAdjunction.homEquiv I J).symm u) := by
  let P : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ))) ℤ :=
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (projMap X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  have hP : P.IsStrictlyGE n₀ := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) (projMap X)).map_isZero (hb i hi)
  obtain ⟨J, m, hJb, hJi, hJK, ⟨e⟩⟩ :=
    exists_injective_complex ⟨DerivedCategory.Q.obj P, n₀, inferInstance⟩
  obtain ⟨v, hv⟩ := DerivedCategory.Q_map_surjective_of_isKInjective P J e.inv
  refine ⟨J, m, projComplexAdjunction.homEquiv I J v, hJb, hJi, hJK, ?_⟩
  rw [Equiv.symm_apply_apply]
  dsimp only at hv
  have : IsIso (DerivedCategory.Q.map v) := by rw [hv]; infer_instance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ v).1 this

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ))) ℤ}
  {u : I ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (projMap X)).mapHomologicalComplex _).obj J}
  (hflI : ∀ i, (I.X i).IsFlasque) {n₀ : ℤ} (hbI : ∀ i < n₀, IsZero (I.X i))
  (hflJ : ∀ i, (J.X i).IsFlasque) {m₀ : ℤ} (hbJ : ∀ i < m₀, IsZero (J.X i))

omit [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ)))] in
/-- When the adjunct is a quasi-isomorphism, the comparison is bijective on open sets with interval
fibres. -/
theorem isFibrewiseBijective_projection
    (hu : QuasiIso ((projComplexAdjunction.homEquiv I J).symm u)) :
    Comparison.IsFibrewiseBijective (sectionsComparison u hflI hbI hflJ hbJ) ⊤ ⊤ :=
  isFibrewiseBijective_sectionsComparison u hflI hbI hflJ hbJ ⊤ ⊤ fun j y _ _ =>
    (TopCat.Sheaf.Microlocal.quasiIso_adjunct_iff_germBijective (g := projMap X) hflI hbI hflJ
      hbJ).1 hu j y

include hflI hbI hflJ hbJ in
omit [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ)))] in
/-- The comparison is then bijective on every open set. -/
theorem bijective_cohomologyMap_projection
    (hu : QuasiIso ((projComplexAdjunction.homEquiv I J).symm u)) (i : ℤ) (V : Opens X) :
    Function.Bijective (cohomologyMap u i V) := by
  have h := isFibrewiseBijective_projection hflI hbI hflJ hbJ hu i V le_top
    (Opens.comap ContinuousMap.fst V) le_rfl le_top (fun x hx => ⟨0, hx⟩) fun x =>
      ⟨fun a ha b hb c hc => ha⟩
  simp only [(sectionsSystem J hflJ hbJ).res_self] at h
  exact h

include hflI hbI hflJ hbJ in
omit [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ)))] in
/-- The map into the direct image is then a quasi-isomorphism. -/
theorem quasiIso_of_quasiIso_adjunct_projection
    (hu : QuasiIso ((projComplexAdjunction.homEquiv I J).symm u)) : QuasiIso u := by
  let D := ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (projMap X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj J
  let v : I ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k)
      (𝟙 (TopCat.of X))).mapHomologicalComplex _).obj D :=
    { f := fun i ↦ u.f i, comm' := u.comm' }
  rw [quasiIso_iff]
  intro i
  rw [TopCat.Sheaf.Microlocal.quasiIsoAt_iff_stalk]
  intro y
  have e : ((TopCat.Sheaf.Microlocal.moduleStalk k y).mapHomologicalComplex
      (ComplexShape.up ℤ)).map u = TopCat.Sheaf.Microlocal.stalkComparison (𝟙 _) v y := by
    refine HomologicalComplex.hom_ext _ _ fun j ↦ TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
    exact (TopCat.Presheaf.stalkFunctor_map_germ U y hU (u.f j).hom).trans
      (TopCat.Sheaf.Microlocal.germ_stalkTranspose (g := 𝟙 (TopCat.of X)) (v.f j).hom y U hU).symm
  rw [e]
  refine (TopCat.Sheaf.Microlocal.quasiIsoAt_stalkComparison_iff (g := 𝟙 (TopCat.of X)) (u := v)
    hflI hbI (TopCat.Sheaf.Microlocal.isFlasque_pushforward_X hflJ)
    (TopCat.Sheaf.Microlocal.isZero_pushforward_X hbJ) y i).2
      ⟨fun V hV a W hW hyW ha ↦ ?_, fun W hyW b ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective I a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff D _).1 ha
    refine ⟨W, hW, fun z hz => hyW ⟨hz, hz⟩,
      (bijective_cohomologyMap_projection hflI hbI hflJ hbJ hu i W).1
        (Eq.trans ?_ (map_zero _).symm)⟩
    refine (cohomologyClass_eq_zero_iff J _).2 ⟨e, isRel_bot _, he.trans ?_⟩
    exact (sectionsMap_res u hW c.1).symm
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective D b
    let c' : cocycles J i (Opens.comap (projMap X).hom W) := ⟨c.1, c.2⟩
    obtain ⟨a, ha⟩ := (bijective_cohomologyMap_projection hflI hbI hflJ hbJ hu i W).2
      (cohomologyClass J c')
    obtain ⟨a₀, rfl⟩ := cohomologyClass_surjective I a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_iff J _ _).1 ha
    refine ⟨W, fun z hz => hyW ⟨Set.mem_singleton_iff.1 hz, hz⟩, cohomologyClass I a₀, W, le_rfl,
      le_rfl, hyW, ?_⟩
    exact congrArg _ ((cohomologyClass_eq_iff D _ _).2 ⟨e, isRel_bot _, he⟩)

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X))]

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- Inverse image along the projection is bijective on morphisms into an object bounded below. -/
theorem derivedInverseImage_projMap_map_bijective
    (E : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X)))
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X))} {a : ℤ} (hF : F.IsGE a) :
    Function.Bijective
      ((derivedInverseImage k (projMap X)).map : (E ⟶ F) → _) := by
  obtain ⟨I, n, hIb, hIi, hIK, ⟨eF⟩⟩ := exists_injective_complex ⟨F, a, hF⟩
  let eE := DerivedCategory.Q.objObjPreimageIso E
  let K := DerivedCategory.Q.objPreimage E
  obtain ⟨J, m, u, hJb, hJi, hJK, hu⟩ := exists_projection_model hIb
  have hflI : ∀ i, (I.X i).IsFlasque := fun i => isFlasque_of_injective (I.X i)
  have hflJ : ∀ i, (J.X i).IsFlasque := fun i => isFlasque_of_injective (J.X i)
  have : IsIso (DerivedCategory.Q.map u) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ u).2
    (quasiIso_of_quasiIso_adjunct_projection hflI hIb hflJ hJb hu)
  have : IsIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv I J).symm u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hu
  have hpJ : ∀ i, Injective ((((TopCat.Sheaf.pushforward (ModuleCat.{u} k)
      (projMap X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).X i) := fun i =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (projMap X)).map_injective _
      (hJi i)
  have : CochainComplex.IsStrictlyGE (((TopCat.Sheaf.pushforward (ModuleCat.{u} k)
      (projMap X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) m :=
    (CochainComplex.isStrictlyGE_iff _ _).2 (TopCat.Sheaf.Microlocal.isZero_pushforward_X hJb)
  have : CochainComplex.IsKInjective (((TopCat.Sheaf.pushforward (ModuleCat.{u} k)
      (projMap X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) :=
    CochainComplex.isKInjective_of_injective _ m
  have h2 := DerivedCategory.bijective_mapDerivedCategory_map (K := K)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (projMap X)) u
  let P := derivedInverseImage k (projMap X)
  have h3 : (P.map : (E ⟶ F) → _) =
      ((P.mapIso eE).homCongr (P.mapIso eF)) ∘ P.map ∘ (eE.homCongr eF).symm := by
    funext φ
    simp [Iso.homCongr]
  rw [h3]
  exact (Equiv.bijective _).comp (h2.comp (Equiv.bijective _))

end MicrolocalSheaf
