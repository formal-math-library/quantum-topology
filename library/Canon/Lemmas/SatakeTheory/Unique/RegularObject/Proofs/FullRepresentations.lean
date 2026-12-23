import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin
import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules
import Canon.Lemmas.SatakeTheory.Existence.Pairs.StableFiber
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedRegular
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.KeptScalars

/-!
# Representations form a full subcategory of the sheaves over one label

The identity of a finite-dimensional representation of a reductive group is a finite sum of maps
through the regular representation, and the maps to the object of the regular representation are
those of representations.  So the functor that takes representations to sheaves over one label on
the spaces of bundles is fully faithful.

## Main results

* `SatakeTheory.isFullyFaithful_representationFunctor`: full faithfulness.
* `SatakeTheory.exists_isFullyFaithful_representations`: representations as sheaves over one label.
* `SatakeTheory.bijective_map_of_isGivenByRepresentation`: maps out of the families of
  representations are fully faithful on all sheaves given by representations over one label if they
  are so on the values of this functor.
-/

universe w u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (QCohTensor qcohProj dgPoints)

noncomputable section

namespace SatakeTheory

section General

/-- An additive functor is fully faithful on the maps to an object if it is so on those to another
one through which the identity is a finite sum of maps. -/
theorem bijective_map_of_sum {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (Φ : C ⥤ D) [Φ.Additive] {V W R : C} {ι : Type*} [Fintype ι] {a : ι → (W ⟶ R)}
    {b : ι → (R ⟶ W)} (h : ∑ i, a i ≫ b i = 𝟙 W)
    (hR : Function.Bijective (Φ.map : (V ⟶ R) → _)) :
    Function.Bijective (Φ.map : (V ⟶ W) → _) := by
  refine ⟨fun f g hfg => ?_, fun g => ?_⟩
  · rw [← Category.comp_id f, ← Category.comp_id g, ← h, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, ← Category.assoc,
      hR.1 (a₁ := f ≫ a i) (a₂ := g ≫ a i) (by rw [Φ.map_comp, Φ.map_comp, hfg])]
  · choose f hf using fun i => hR.2 (g ≫ Φ.map (a i))
    refine ⟨∑ i, f i ≫ b i, ?_⟩
    rw [Φ.map_sum, ← Category.comp_id g, ← Φ.map_id, ← h, Φ.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Φ.map_comp, hf, Φ.map_comp, Category.assoc]

/-- **The identity of an injective finite-dimensional comodule** is a finite sum of maps through the
regular one. -/
theorem exists_sum_regular {k A : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    (V : FDComod.{u, u} k A) [Injective V.toComod] :
    ∃ (n : ℕ) (a : Fin n → (V.toComod ⟶ regularComodule k A))
      (b : Fin n → (regularComodule k A ⟶ V.toComod)), ∑ i, a i ≫ b i = 𝟙 V.toComod := by
  let β := Module.finBasis k V
  let c := Comod.coactHom k A V.toComod
  let M : ModuleCat.{u} k := (Comod.forget k A).obj V.toComod
  let p i : M ⟶ ModuleCat.of k k := ModuleCat.ofHom (β.coord i)
  let q i : ModuleCat.of k k ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton k V (β i))
  have h : ∑ i, p i ≫ q i = 𝟙 M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact β.sum_repr v
  let r := Injective.factorThru (𝟙 V.toComod) c
  refine ⟨_, fun i => c ≫ (Comod.cofree k A).map (p i), fun i => (Comod.cofree k A).map (q i) ≫ r,
    Eq.trans (b := c ≫ (Comod.cofree k A).map (∑ i, p i ≫ q i) ≫ r) ?_ ?_⟩
  · simp [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  · rw [h, CategoryTheory.Functor.map_id]
    exact (congrArg (c ≫ ·) (Category.id_comp r)).trans (Injective.comp_factorThru _ _)

/-- The only map from one step with one label to itself is the identity. -/
theorem eq_id_steps_one (f : steps.{w} 1 ⟶ steps 1) : f = 𝟙 (steps 1) := by
  refine FactorisationOperad.Hom.ext_of (funext fun a => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => ⟨fun h => ?_, False.elim⟩
  · obtain ⟨a', h, -⟩ := f.exists_eq_label (0 : Fin 1) rfl (0 : Fin 1)
    obtain rfl : a' = a := Subsingleton.elim (α := Fin 1) _ _
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · obtain rfl : a' = a := Subsingleton.elim (α := Fin 1) _ _
    exact f.before_irrefl b j _ h

variable {C 𝒳 𝒴 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {Q : 𝒴 ⥤ FactorisationOperad.{w}} {x y : 𝒳}

/-- All maps between objects over one step with one label are over the identity. -/
theorem isHomLift_id_steps_one (hx : P.obj x = steps 1) (hy : P.obj y = steps 1) (φ : x ⟶ y) :
    P.IsHomLift (𝟙 (steps 1)) φ :=
  IsHomLift.of_fac P _ φ hx hy (eq_id_steps_one _).symm

/-- **Functors that are fully faithful on values** are so on all maps between objects that are
isomorphic to values. -/
theorem OneLabelFunctor.IsFullyFaithful.bijective_map {R : OneLabelFunctor C P}
    (hR : R.IsFullyFaithful) {T : 𝒳 ⥤ 𝒴} {hT : T ⋙ Q = P} {hk hP hQ}
    (h : (R.map hT hk hP hQ).IsFullyFaithful) {V V' : C} (i : R.toFunctor.obj V ≅ x)
    (j : R.toFunctor.obj V' ≅ y) : Function.Bijective (T.map : (x ⟶ y) → _) := by
  have key (φ : x ⟶ y) : ∃ f : V ⟶ V', i.inv ≫ R.toFunctor.map f ≫ j.hom = φ := by
    obtain ⟨f, hf, -⟩ := hR (i.hom ≫ φ ≫ j.inv)
      (isHomLift_id_steps_one (R.obj_toFunctor V) (R.obj_toFunctor V') _)
    exact ⟨f, by simp [hf]⟩
  refine ⟨fun φ ψ e => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := key φ
    obtain ⟨f', rfl⟩ := key ψ
    have e' : T.map (R.toFunctor.map f) = T.map (R.toFunctor.map f') := by
      simpa only [Functor.map_comp, cancel_epi, cancel_mono] using e
    rw [h.map_injective (f := f) (g := f') e']
  · obtain ⟨f, hf, -⟩ := h (T.map i.hom ≫ g ≫ T.map j.inv) (isHomLift_id_steps_one
      ((R.map hT hk hP hQ).obj_toFunctor V) ((R.map hT hk hP hQ).obj_toFunctor V') _)
    have hf' : T.map (R.toFunctor.map f) = T.map i.hom ≫ g ≫ T.map j.inv := hf
    exact ⟨i.inv ≫ R.toFunctor.map f ≫ j.hom, by simp [hf']⟩

/-- **A functor of one label is fully faithful on representations** if it extends to an additive
functor of all representations that is so on the maps to the regular one. -/
theorem OneLabelFunctor.isFullyFaithful_of_regular {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] (F : OneLabelFunctor (FDComod.{u, u} k H) P) [Preadditive (P.Fiber (steps 1))]
    {Φ : Comod.{u, u, u} k H ⥤ P.Fiber (steps 1)} [Φ.Additive] (e : F.toFiber ≅ toComod k H ⋙ Φ)
    (hΦ : ∀ V : FDComod.{u, u} k H,
      Function.Bijective (Φ.map : (V.toComod ⟶ regularComodule k H) → _))
    (hI : ∀ V : FDComod.{u, u} k H, Injective V.toComod) : F.IsFullyFaithful := by
  have key (V V' : FDComod.{u, u} k H) :
      Function.Bijective (Φ.map : (V.toComod ⟶ V'.toComod) → _) := by
    have := hI V'
    obtain ⟨n, a, b, h⟩ := exists_sum_regular V'
    exact bijective_map_of_sum Φ h (hΦ V)
  have h₁ : (toComod k H ⋙ Φ).Full := ⟨fun {V V'} x =>
    have ⟨y, hy⟩ := (key V V').2 x
    ⟨⟨y.1, y.2⟩, hy⟩⟩
  have h₂ : (toComod k H ⋙ Φ).Faithful := ⟨fun {V V'} x y h =>
    FDComod.hom_ext (congrArg Comod.Hom.toLinearMap ((key V V').1 h))⟩
  have := Functor.Full.of_iso e.symm
  have := Functor.Faithful.of_iso e.symm
  intro V V' g hg
  obtain ⟨x, hx⟩ := F.toFiber.map_surjective ⟨g, hg⟩
  exact ⟨x, congrArg Subtype.val hx, fun y hy =>
    F.toFiber.map_injective (Subtype.ext (hy.trans (congrArg Subtype.val hx).symm))⟩

end General

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)

section Functor

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor W : SSet.{u + 1})}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj W) G)
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohProj W) (ComoduleTuple.toSections k H ≫ G))
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1))
  {π : Prestack.point k ⟶ W} (hπ : IsTrivialTorsorPoint k H η π)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
  (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
    (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)

include hη hH hG hGe hπ hGR hf

/-- **Sheaves over one label of representations** have the maps of representations. -/
theorem isFullyFaithful_representationFunctor : (representationFunctor X hg).IsFullyFaithful := by
  have hi (j : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) : j = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  obtain ⟨_⟩ : Nonempty (Preadditive
      ((indexFunctor (representationFamily.proj X W)).Fiber (steps 1))) :=
    nonempty_preadditive_fiber (isStableCategory_fibreQCat _ _ (steps 1))
  let Φ := oneLabelObjects hG (X := X) hi
  have := Abelian.hasFiniteBiproducts (C := Comod.{u, u, u} k H)
  have := preservesColimitsOfShape_oneLabelObjects hG hGe (X := X) hi
  have : Φ.Additive := additive_of_preservesFiniteCoproducts Φ
    ⟨fun n => preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) Φ⟩
  obtain ⟨e⟩ := nonempty_toFiber_iso_oneLabelObjects hG hg (X := X) hi
  exact (representationFunctor X hg).isFullyFaithful_of_regular e
    (fun V => (exists_isFinalFrom_regular hη hG hπ hs hGR hGe hf hi).2 V.toComod)
    fun V => injective_comod hH V.toComod

end Functor

include hη

/-- **Representations of a reductive group as sheaves over one label** on the spaces of bundles,
monoidally, commutatively and linearly, with all their maps. -/
theorem exists_isFullyFaithful_representations [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ R : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (representationFamily.proj X W)),
      R.IsFullyFaithful ∧ R.IsExchanged ∧ PreservesFiniteCoproducts R.toFiber ∧
        (∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c) ∧ ∀ V, ∃ v,
          R.toFunctor.obj V = SSet.Truncated.HomotopyCategory.mk v ∧
            IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v := by
  obtain ⟨s, hs, G, hG, hg, hGe, hGR, hGs, hE⟩ := exists_representationSections hη
  obtain ⟨π, hπ, -⟩ := exists_forgetsAction η
  obtain ⟨f, hf⟩ := exists_toRepresentations X W (isEquivalence_toAnimated k) hη.2.1.2.1
  exact ⟨representationFunctor X hg,
    isFullyFaithful_representationFunctor hη hH hG hg hGe hπ hs hGR hf,
    isExchanged_representationFunctor X hg,
    preservesFiniteCoproducts_representationFunctor X hG.1 hGe hg,
    representationFunctor_map_smul X hGs hg,
    fun V => exists_isGivenBy_representationFunctor X hg V (hE V)⟩

/-- **Maps out of the families of representations** are fully faithful on all sheaves given by
representations over one label if they are so on the values of a functor of one label. -/
theorem bijective_map_of_isGivenByRepresentation {X : Over (Spec (CommRingCat.of k))}
    {R : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (representationFamily.proj X W))}
    (hRf : R.IsFullyFaithful)
    (hR : ∀ V, ∃ v, R.toFunctor.obj V = SSet.Truncated.HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {D : SSet.{u + 1}} {Q : ((truncation 2).obj D).HomotopyCategory ⥤ FactorisationOperad.{u + 1}}
    {T : representationFamily X W ⟶ D} {hT : (SSet.hoFunctor.map T).toFunctor ⋙ Q =
      indexFunctor (representationFamily.proj X W)} {hk hP hQ}
    (h : (R.map hT hk hP hQ).IsFullyFaithful) {V V' : FDComod.{u, u} k H}
    {F F' : (representationFamily X W) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    (hF' : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V') F') :
    Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map (X := .mk F) (Y := .mk F')) := by
  obtain ⟨v, hv, hv₁⟩ := hR V
  obtain ⟨v', hv', hv₁'⟩ := hR V'
  obtain ⟨i, -⟩ := exists_iso_of_isGivenByRepresentation hη hv₁ hF
  obtain ⟨i', -⟩ := exists_iso_of_isGivenByRepresentation hη hv₁' hF'
  exact hRf.bijective_map h (eqToIso hv ≪≫ i) (eqToIso hv' ≪≫ i')

end SatakeTheory

end
