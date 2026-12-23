import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardIdentity

/-!
# The class restricting the jets to their unit

The pushforward of the functions along the graphs of jets has a class into the pushforward from
the graph of the unit, in the degree of the dimension of the jets, whose composite with some class
out of the functions of the graphs does not vanish.

## Main results

* `LanglandsSatake.exists_stepKappa`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- A composite vanishes when one of a conjugate of it does. -/
theorem comp_eq_zero_of_conj {C : Type*} [Category* C] [Abelian C] [HasExt C] {A P Q R R' : C}
    {p d r : ℕ} (x : Ext A P p) (e : Q ≅ P) (y : Ext P R d) (i : R ≅ R') (h : p + d = r)
    (h₀ : (x.comp (Ext.mk₀ e.inv) (add_zero p)).comp
      (((Ext.mk₀ e.hom).comp y (zero_add d)).comp (Ext.mk₀ i.hom) (add_zero d)) h = 0) :
    x.comp y h = 0 := by
  have h' := congrArg (fun z => z.comp (Ext.mk₀ i.inv) (add_zero r)) h₀
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Iso.inv_hom_id,
    Ext.mk₀_id_comp, Ext.comp_mk₀_id, Ext.zero_comp] at h'
  exact h'

section Fundamental

universe w w' v v' u₁ u₂

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C] {D : Type u₂} [Category.{v'} D]
  [Abelian D] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {O Q : C} {P Δ R : D}

/-- A class that is not zero, moved by a functor with a family of classes injective on it, is not
killed by every class. -/
theorem exists_comp_ne_zero_of_family (Γ : ∀ n, Ext.{w'} P (F.obj O) n)
    (hΓ : Function.Injective fun z : ∀ l, Ext.{w} O Q l => gradedComp Γ
        (LanglandsSatake.gradedMap F z))
    (eΔ : Δ ≅ F.obj O) (i₀ : F.obj Q ≅ R) {d : ℕ} (x : Ext.{w} O Q d) (hx : x ≠ 0) :
    ∃ (i r : ℕ) (b : Ext.{w'} P Δ i) (h : i + d = r), b.comp
      (((Ext.mk₀ eΔ.hom).comp (x.mapExactFunctor F) (zero_add d)).comp (Ext.mk₀ i₀.hom)
        (add_zero d)) h ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let X : ∀ l, Ext.{w} O Q l := Pi.single d x
  have hX : X = 0 := hΓ (a₂ := 0) (by
    funext m
    dsimp only
    rw [gradedComp_eq, gradedComp_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hp2 : p.2 = d
    · obtain ⟨p₁, p₂⟩ := p
      obtain rfl : p₂ = d := hp2
      have hm : p₁ + p₂ = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h := hall p₁ m ((Γ p₁).comp (Ext.mk₀ eΔ.inv) (add_zero p₁)) hm
      simp only [compIn, LanglandsSatake.gradedMap, dif_pos hm, X, Pi.single_eq_same, Pi.zero_apply,
        Ext.mapExactFunctor_zero, Ext.comp_zero]
      exact comp_eq_zero_of_conj (Γ p₁) eΔ _ i₀ hm h
    · simp [compIn, LanglandsSatake.gradedMap, X, Pi.single_eq_of_ne hp2])
  exact hx ((Pi.single_eq_same (M := fun l => Ext.{w} O Q l) d x).symm.trans (congrFun hX d))

end Fundamental

section Point

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {J T₀ : Over (Spec (CommRingCat.of k))} [Smooth J.hom] [Smooth T₀.hom] [Nonempty T₀.left]
  (e : T₀ ⟶ J) [IsClosedImmersion e.left] (π : J ⟶ T₀) (hπ : e ≫ π = 𝟙 T₀) (d : ℕ)
  [SmoothOfRelativeDimension d π.left]

include hπ in
/-- A section of a smooth map has a class out of the functions in the relative dimension. -/
theorem exists_sectionClass_ne_zero :
    ∃ x : Ext (structureModule J) ((pushforwardDModule e).obj (structureModule T₀)) d, x ≠ 0 := by
  have : IsClosedImmersion (𝟙 T₀ : T₀ ⟶ T₀).left :=
    inferInstanceAs (IsClosedImmersion (𝟙 T₀.left))
  have : Smooth π.left := SmoothOfRelativeDimension.smooth d _
  have := preservesFiniteLimits_transferPullback π
  have := preservesFiniteColimits_transferPullback π
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion e
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion e
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (𝟙 T₀)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (𝟙 T₀)
  obtain ⟨τ, -, -, hτ⟩ := exists_retractionClass e π (𝟙 T₀) d hπ
  obtain ⟨i⟩ := nonempty_pushforwardDModule_id_iso T₀
  let O := structureModule T₀
  let v : structureModule J ≅ (modulePullback π).obj ((pushforwardDModule (𝟙 T₀)).obj O) :=
    (transferPullbackEvalIso π).symm ≪≫ (modulePullback π).mapIso (i.app O).symm
  refine ⟨(Ext.mk₀ v.hom).comp (τ O) (zero_add _), fun h => ?_⟩
  have hτ0 : τ O = 0 := by
    have h' := congrArg (fun z => (Ext.mk₀ v.inv).comp z (zero_add _)) h
    simpa [Ext.mk₀_comp_mk₀_assoc] using h'
  have h1 := (hτ ((pushforwardDModule (𝟙 T₀)).obj O) O 0 _ (zero_add _)).1 (a₁ := Ext.mk₀ (𝟙 _))
    (a₂ := 0) (by simp [hτ0])
  have h2 : 𝟙 O = 0 := by
    have h3 := (Ext.mk₀_bijective _ _).1 (h1.trans (Ext.mk₀_zero _ _).symm)
    have h4 := congrArg (fun f => i.inv.app O ≫ f ≫ i.hom.app O) h3
    simp at h4
    exact h4
  obtain ⟨n, hn⟩ : ∃ n, dimensionLocus T₀ n ≠ ⊥ := by
    obtain ⟨p⟩ := ‹Nonempty T₀.left›
    obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := T₀) p
    exact ⟨n, fun h => (h ▸ hn : p ∈ (⊥ : T₀.left.Opens))⟩
  refine not_isZero_structureModuleOfDim hn ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← sectionsSupportedInι_retraction_self n,
    ← Category.id_comp (structureModuleRetraction T₀ n), h2]
  simp

section Push

variable {Y Z J' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom] [Smooth J'.hom]
  [QuasiCompact Y.hom] [QuasiCompact J'.hom] (e₀ : Z ⟶ J') [IsClosedImmersion e₀.left]
  (j : J' ⟶ Y) [IsClosedImmersion j.left] {g : Z ⟶ Y} (hg : e₀ ≫ j = g)
  {Δ : SheafOfModules.{u} (differentialOperatorSheaf Y)} {d : ℕ}

include hg in
/-- A class that is not zero, pushed along a closed immersion, is not killed by every class. -/
theorem exists_pushedClass_ne_zero (eΔ : Δ ≅ (pushforwardDModule j).obj (structureModule J'))
    (x : Ext (structureModule J') ((pushforwardDModule e₀).obj (structureModule Z)) d)
    (hx : x ≠ 0) :
    ∃ κ : Ext Δ ((pushforwardDModule g).obj (structureModule Z)) d,
      ∃ (i r : ℕ) (b : Ext (structureModule Y) Δ i) (h : i + d = r), b.comp κ h ≠ 0 := by
  subst hg
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion j
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion j
  obtain ⟨Γ, hΓ, -⟩ := exists_fundamentalFamily j
  obtain ⟨cp⟩ := nonempty_pushforwardDModule_comp_iso e₀ j
  exact ⟨_, exists_comp_ne_zero_of_family (pushforwardDModule j) Γ (hΓ _).1 eΔ
    (cp.app (structureModule Z)) x hx⟩

end Push

end Point

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  smooth_graphAmbient LanglandsSatake.smooth_rationalPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (c : ℕ)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The unit of the jets is a closed point. -/
theorem isClosedImmersion_jetUnitPoint :
    IsClosedImmersion (jetUnitPoint (k := k) (H := H) c).left := by
  have : IsSeparated (affineJetScheme k H (2 * c)).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsClosedImmersion
      ((jetUnitPoint (k := k) (H := H) c).left ≫ (affineJetScheme k H (2 * c)).hom) := by
    rw [Over.w]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  exact IsClosedImmersion.of_comp (jetUnitPoint c).left (affineJetScheme k H (2 * c)).hom

include hG in
/-- The class of the unit of the jets in the functions of the jets. -/
theorem exists_jetUnitClass [Smooth (affineJetScheme k H (2 * c)).hom] :
    ∃ x : Ext (structureModule (affineJetScheme k H (2 * c)))
        ((pushforwardDModule (jetUnitPoint (k := k) (H := H) c)).obj
          (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))
        (jetsDimension k H (2 * c)), x ≠ 0 := by
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * c))
      (pointMap (affineJetScheme k H (2 * c))).left := smoothOfRelativeDimension_jets hG (2 * c)
  have := isClosedImmersion_jetUnitPoint (k := k) (H := H) c
  have : Smooth (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom :=
    LanglandsSatake.smooth_rationalPoint
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact exists_sectionClass_ne_zero (J := affineJetScheme k H (2 * c))
    (T₀ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) (jetUnitPoint c)
    (pointMap (affineJetScheme k H (2 * c))) (point_hom_ext _ _) (jetsDimension k H (2 * c))

include hG in
/-- **The class restricting the jets to their unit.** -/
theorem exists_stepKappa
    {Δ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1)))}
    [Smooth (affineJetScheme k H (2 * c)).hom]
    (eΔ : Δ ≅ (pushforwardDModule (jetEmbedding ρ c 1)).obj
      (structureModule (affineJetScheme k H (2 * c)))) :
    ∃ κ : Ext Δ ((pushforwardDModule (stepBasePoint ρ c)).obj
        (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))
        (jetsDimension k H (2 * c)),
      ∃ (i r : ℕ) (b : Ext (structureModule (graphAmbient ρ c (c + 1))) Δ i)
        (h : i + jetsDimension k H (2 * c) = r), b.comp κ h ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_jetUnitClass hG (k := k) (H := H) c
  have := isClosedImmersion_jetEmbedding ρ c 1
  have := isClosedImmersion_jetUnitPoint (k := k) (H := H) c
  have : QuasiCompact (affineJetScheme k H (2 * c)).hom :=
    inferInstanceAs (QuasiCompact (Spec.map _))
  have := quasiCompact_graphAmbient ρ c (c + 1)
  exact exists_pushedClass_ne_zero (Y := graphAmbient ρ c (c + 1))
    (Z := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))
    (J' := affineJetScheme k H (2 * c)) (jetUnitPoint c) (jetEmbedding ρ c 1)
    (g := stepBasePoint ρ c) rfl eΔ x hx

end SatakePackage.LanglandsSatake

end
