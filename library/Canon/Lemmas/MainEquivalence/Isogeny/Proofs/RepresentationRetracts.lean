import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SeparateRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FibreRetracts
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.RegularValues

/-!
# Representations as retracts of products of steps

Over a tuple with separate labels the sheaves on the spaces of representations are the sheaves at
the labels.  So they are direct summands of products of copies of one sheaf, with a sheaf on the
tuples, as soon as this sheaf splits products.

## Main results

* `MainEquivalence.isRetractOfSteps_representationFamily`
-/

universe v u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
  InfinityCat.mappingFibration
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace MainEquivalence

/-- The labels of a cover by steps are separate. -/
theorem isSeparate_of_isStepCover {U Z : FactorisationOperad.{u}} {f : U ⟶ Z} (h : IsStepCover f) :
    IsSeparate U := fun a => by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h.index_ne_none a)
  by_cases ha : (U.colour a).isHecke = true
  · have := (show IsSingleStep U a from ⟨ha, h.hasSingleSteps _ ha⟩).subsingleton
    exact Setoid.ext fun i j => ⟨fun _ => Subsingleton.elim i j, fun h => h ▸ Setoid.refl' _ _⟩
  · obtain ⟨a', -, -, ha', -, ha''⟩ := h.exists_copy c
    rwa [ha'' a hc (Bool.eq_false_iff.2 ha)]

section Lift

variable {D : Type u} [Category.{v} D] {L N : SSet.{max u v}} {p : L ⟶ nerve D} {q : N ⟶ nerve D}
  {F : L ⟶ N} (hF : F ≫ q = p) [InnerFibration p] [InnerFibration q] {a : D}

/-- Direct summands in a fibre lift along maps that are fully faithful on this fibre. -/
theorem exists_retract_of_fullyFaithful
    (h : (mapHo (fibreMap F hF (nerveEquiv.symm a))).FullyFaithful)
    {x y : ((truncation 2).obj L).HomotopyCategory} (hx : (indexFunctor p).obj x = a)
    (hy : (indexFunctor p).obj y = a) (s : Retract ((mapHo F).obj x) ((mapHo F).obj y))
    (hi : (indexFunctor q).IsHomLift (𝟙 a) s.i) (hr : (indexFunctor q).IsHomLift (𝟙 a) s.r) :
    ∃ s' : Retract x y, (indexFunctor p).IsHomLift (𝟙 a) s'.i ∧
      (indexFunctor p).IsHomLift (𝟙 a) s'.r := by
  obtain ⟨x, rfl⟩ := (isFibreModel_fibreHo (p := p) a).exists_obj_eq x hx
  obtain ⟨y, rfl⟩ := (isFibreModel_fibreHo (p := p) a).exists_obj_eq y hy
  obtain ⟨s₀, -⟩ := exists_retract_of_isFibreModel (isFibreModel_fibreHo (p := q) a)
    (x := (mapHo (fibreMap F hF (nerveEquiv.symm a))).obj x)
    (y := (mapHo (fibreMap F hF (nerveEquiv.symm a))).obj y) s hi hr
  let s₁ : Retract x y := ⟨h.preimage s₀.i, h.preimage s₀.r, h.map_injective
    ((Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) (h.map_preimage _) (h.map_preimage _)).trans
      (s₀.retract.trans (CategoryTheory.Functor.map_id _ _).symm)))⟩
  exact ⟨s₁.map (fibreHo p a), (isFibreModel_fibreHo (p := p) a).isHomLift _,
    (isFibreModel_fibreHo (p := p) a).isHomLift _⟩

/-- Objects of a fibre lift along maps that are essentially surjective on this fibre. -/
theorem exists_iso_of_essSurj
    (h : (mapHo (fibreMap F hF (nerveEquiv.symm a))).EssSurj)
    {x : ((truncation 2).obj N).HomotopyCategory} (hx : (indexFunctor q).obj x = a) :
    ∃ (z : ((truncation 2).obj L).HomotopyCategory) (e : (mapHo F).obj z ≅ x),
      (indexFunctor p).obj z = a ∧ (indexFunctor q).IsHomLift (𝟙 a) e.hom := by
  obtain ⟨x, rfl⟩ := (isFibreModel_fibreHo (p := q) a).exists_obj_eq x hx
  obtain ⟨z, ⟨e⟩⟩ := h.mem_essImage x
  have := (isFibreModel_fibreHo (p := p) a).isHomLift (𝟙 z)
  exact ⟨(fibreHo p a).obj z, (fibreHo q a).mapIso e,
    IsHomLift.domain_eq (indexFunctor p) (𝟙 a) ((fibreHo p a).map (𝟙 z)),
    (isFibreModel_fibreHo (p := q) a).isHomLift _⟩

end Lift

section Cover

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {R : SheafClasses W} {Z : FactorisationOperad.{u + 1}}

/-- Sheaves on the spectral space are direct summands of transports along covers by steps. -/
theorem exists_isStepCover_retract (hR : SplitsProducts W R) (hZ : IsSeparate Z)
    {y : ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory}
    (hy : (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).obj y = Z) :
    ∃ (U : FactorisationOperad.{u + 1}) (u : U ⟶ Z) (x x' : _) (φ : x ⟶ x') (s : Retract y x'),
      IsStepCover u ∧ HasStepsIn (indexFunctor (sheafFamily.proj
        (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))) (stepObjects X R) U x ∧
      (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W))).IsStronglyCocartesian u φ ∧
      (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W))).IsHomLift (𝟙 Z) s.i ∧
      (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W))).IsHomLift (𝟙 Z) s.r := by
  have hq := isCoCartesianFibration_spectralSheaves X W
  have := hq.1
  have hV := leftFibrations_lift_spectralSpace X W
  obtain ⟨U, u, hu⟩ := exists_isStepCover hZ
  obtain ⟨y, rfl⟩ := exists_fibre_vertex_mk y hy
  choose M hM using exists_outputMaps_spectralSpace (X := X) (W := W) u
  choose e he hr using fun c => exists_isRetractOfClass_prod hu (M c) hR (hZ c)
    ((colourPullback (M c).toOutput).obj (sheafAtColour hV y c))
  -- the sheaves at the inputs
  choose t ht using fun a => Option.ne_none_iff_exists'.1 (hu.index_ne_none a)
  obtain ⟨x, hx⟩ := exists_colourClass hV fun a => e (t a) a
  have hxe : ∀ c i, colourClass hV x ((M c).input i) = e c ((M c).input i) := fun c i =>
    (hx _).trans (congrArg (fun c' => e c' ((M c).input i))
      (Option.some_injective _ ((ht _).symm.trans (((M c).mem_range _).2 ⟨i, rfl⟩))))
  -- the sheaves at the outputs
  choose b hb using fun c => (bijective_pullbackClass (hM c)).2
    (∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)))
  obtain ⟨x', hx'⟩ := exists_colourClass hV b
  have hc : ∀ c, pullbackClass (M c).toOutput (colourClass hV x' c) =
      ∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)) := fun c =>
    (congrArg _ (hx' c)).trans (hb c)
  obtain ⟨φ, hφ⟩ := exists_isStronglyCocartesian_of_colourClass (Y := U) (Z := Z) (f := u) hV M hq
    hM (x := x) (y := x') hc
  obtain ⟨r⟩ := nonempty_retract_of_colourClass hV (x := x') (y := y) fun c =>
    .of_pullback (hM c) (((hc c).trans (Fintype.prod_congr _ _ fun i =>
      congrArg _ (hxe c i))).symm ▸ hr c)
  let F := fibreHo (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) Z
  have h := isFibreModel_fibreHo (p := sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) Z
  exact ⟨U, u, hoObj x.1, hoObj x'.1, φ, r.map F, hu, hasStepsIn_of_colourClass hq
    (fun v hv => ⟨v, hv, rfl⟩) fun a ha => (hx a).trans (he _ a ha), hφ, h.isHomLift _,
      h.isHomLift _⟩

end Cover

section Representations

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
  {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)

include hf in
/-- Representations over separate labels are direct summands of transports along covers by steps. -/
theorem exists_isStepCover_retract_representations (hW : PreservesFiniteProductsOfPoints W.obj)
    {R : SheafClasses W} (hR : SplitsProducts W R) {Z : FactorisationOperad.{u + 1}}
    (hZ : IsSeparate Z) {y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    (hy : (indexFunctor (representationFamily.proj X W)).obj y = Z) :
    ∃ (U : FactorisationOperad.{u + 1}) (u : U ⟶ Z) (z z' : _) (ψ : z ⟶ z') (s : Retract y z'),
      IsStepCover u ∧ HasStepsIn (indexFunctor (representationFamily.proj X W))
        ((stepObjects X R).inverseImage (mapHo (restrictToClasses f))) U z ∧
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian u ψ ∧
      (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 Z) s.i ∧
      (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 Z) s.r := by
  have hp := isCoCartesianFibration_representationFamily X W
  have hq := isCoCartesianFibration_spectralSheaves X W
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W))
  let P := indexFunctor (representationFamily.proj X W)
  let Q := indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W))
  let G := mapHo (restrictToClasses f)
  have hGQ : G ⋙ Q = P := by
    rw [SegalFibration.mapHo_comp_indexFunctor, restrictToClasses_proj]
  have hG {U V : FactorisationOperad.{u + 1}} (g : U ⟶ V) {a b} (φ : a ⟶ b)
      (hφ : P.IsStronglyCocartesian g φ) : Q.IsStronglyCocartesian g (G.map φ) := by
    obtain ⟨-, hc, -⟩ := preservesValuesAndColimits_restrictToClasses f
    refine InfinityCat.isStronglyCocartesian_map hp (restrictToClasses f) (restrictToClasses_proj f)
      (fun e he => ?_) g φ hφ
    rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq]
    rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp] at he
    exact hc e he
  obtain ⟨U, u, x, x', φ, t, hu, hx, hφ, hi, hr⟩ := exists_isStepCover_retract (X := X) hR hZ
    (y := G.obj y) ((congrArg (fun F : _ ⥤ _ => F.obj y) hGQ).trans hy)
  have hUE := isEquivalence_mapHo_restrictToClasses hf hW (isSeparate_of_isStepCover hu)
  have hZE := isEquivalence_mapHo_restrictToClasses hf hW hZ
  obtain ⟨z, e, hz, he⟩ := exists_iso_of_essSurj (restrictToClasses_proj f) hUE.essSurj
    (IsHomLift.domain_eq Q u φ)
  obtain ⟨z', ψ, hψ⟩ := hasLifts_indexFunctor hp u hz
  have := hG u ψ hψ
  have : Q.IsStronglyCocartesian u (e.hom ≫ φ) := Category.id_comp u ▸
    (inferInstance : Q.IsStronglyCocartesian (𝟙 U ≫ u) (e.hom ≫ φ))
  obtain ⟨e', he', -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := Q) (f := u) (G.map ψ)
    (e.hom ≫ φ)
  let s : Retract (G.obj y) (G.obj z') := ⟨t.i ≫ e'.inv, e'.hom ≫ t.r, by simp⟩
  obtain ⟨s', hi', hr'⟩ := exists_retract_of_fullyFaithful (restrictToClasses_proj f)
    (Functor.FullyFaithful.ofFullyFaithful _) hy (IsHomLift.codomain_eq P u ψ) s
      (Functor.isHomLift_id_comp t.i e'.inv) (Functor.isHomLift_id_comp e'.hom t.r)
  refine ⟨U, u, z, z', ψ, s', hu, fun a ha v θ hθ => ?_, hψ, hi', hr'⟩
  have := hG _ θ hθ
  exact hx a ha (e.inv ≫ G.map θ) (Category.id_comp (stepAt a ha) ▸
    (inferInstance : Q.IsStronglyCocartesian (𝟙 U ≫ stepAt a ha) (e.inv ≫ G.map θ)))

include hf in
/-- **Representations over separate labels** are retracts of products of steps. -/
theorem isRetractOfSteps_representationFamily (hW : PreservesFiniteProductsOfPoints W.obj)
    {R : SheafClasses W} (hR : SplitsProducts W R) {Z : FactorisationOperad.{u + 1}}
    (hZ : IsSeparate Z) {y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    (hy : (indexFunctor (representationFamily.proj X W)).obj y = Z) :
    IsRetractOfSteps (indexFunctor (representationFamily.proj X W))
      ((stepObjects X R).inverseImage (mapHo (restrictToClasses f))) Z y := by
  obtain ⟨U, u, z, z', ψ, s, hu, hz, hψ, hi, hr⟩ :=
    exists_isStepCover_retract_representations hf hW hR hZ hy
  exact ⟨U, u, z, z', ψ, s.i, s.r, hu.hasSingleSteps, hu.isOrderless,
    fun a _ => hu.index_ne_none a, hz, hψ, hi, hr, s.retract⟩

end Representations

end MainEquivalence

end
