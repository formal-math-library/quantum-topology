import Canon.Lemmas.LanglandsSpectral.LS.BetaNaturality
import Canon.Lemmas.MainEquivalence.NilpotentCone.FieldReading

/-!
# Sections that read functions on singularities at all fields

Let horizontal coadjoint sections of local systems over fields pair perfectly and naturally with
deformations of points of a stack.  A map from the functions on the singularities of a smooth chart
to the algebra of a local system *reads* a horizontal section if it does so over all fields under
the algebra.  Over a reduced algebra every map reads a section, provided that every form on an
overlap is the class of a deformation.

## Main definitions and results

* `LanglandsSpectral.ReadsOverFields`: a section read at all fields.
* `LanglandsSpectral.exists_readsOverFields`: its existence over reduced algebras.
* `LanglandsSpectral.isSectionReading_readsOverFields`: it is a reading of functions by sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry MonoidalCategory
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Inverse images of sections are taken one after the other. -/
theorem pullbackSection_comp_apply {A B C : BundlePoint H X} (m : A ⟶ B) (n : B ⟶ C)
    (V : FDComod.{u, u} k H) (s : A.bundleSections V) :
    LocalSystemPoint.pullbackSection (m ≫ n) V s =
      LocalSystemPoint.pullbackSection n V (LocalSystemPoint.pullbackSection m V s) := by
  have hw : ∀ {P Q : BundlePoint H X} (f : P ⟶ Q), f.toBunHom.torsor.hom.left ≫
      P.toBunPoint.torsor.proj.left ≫ (X ⊗ (algSpec (CommRingCat.of k)).obj
        (op P.toBunPoint.algebra)).hom =
      Q.toBunPoint.torsor.proj.left ≫ (X ⊗ (algSpec (CommRingCat.of k)).obj
        (op Q.toBunPoint.algebra)).hom := fun f => by
    rw [Over.w, Over.w, Over.w]
  refine Subtype.ext ((congrArg (fun f => LinearMap.rTensor V f _) (LinearMap.ext fun a =>
    (overMap_comp _ (hw m) _ (hw n) _ _ a).symm)).trans (LinearMap.rTensor_comp_apply V _ _ _))

variable [CharZero k] [Algebra.FiniteType k H] {Y : Prestack k}
  (σ : BundlePoint H X → Y.points _⦋0⦌)
  (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
  (β : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
    ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (σ A) →
      A.horizontalSections (coadjointComodule k H) →ₗ[A.toBunPoint.algebra]
        (Fin n → A.toBunPoint.algebra))

/-- The map `φ` from the functions on the singularities of the chart `y` *reads* the horizontal
section `s` at all fields: over each field under the algebra of the local system its pairings with
deformations are the values of `φ`. -/
structure ReadsOverFields (A : BundlePoint H X) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (h : hoObj y.1.1.1 ⟶ hoObj (σ A)) (φ : chartSingularities y →+* A.toBunPoint.algebra)
    (s : A.horizontalSections (coadjointComodule k H)) : Prop where
  /-- On the functions on the chart the map is a value of the chart. -/
  exists_isEvaluationAlong : ∃ θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra,
    dgPoints.IsEvaluationAlong h θ ∧ φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom
  /-- Over each field under the algebra the map reads the inverse image of the section. -/
  readsSection_comp {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra) :
    ReadsSection (k := k) (β A' hA') (h ≫ μ m) (m.toBunHom.map.hom.toRingHom.comp φ)
      ⟨_, pullbackSection_mem_horizontalSections m _ s⟩

variable {σ μ β}
  (hμid : ∀ A : BundlePoint H X, μ (𝟙 A) = 𝟙 _)
  (hμcomp : ∀ {A B C : BundlePoint H X} (m : A ⟶ B) (n : B ⟶ C), μ (m ≫ n) = μ m ≫ μ n)
  (hμ : ∀ {A B : BundlePoint H X} (m : A ⟶ B) {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶ hoObj (σ A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] A.toBunPoint.algebra},
    dgPoints.IsEvaluationAlong h θ →
      dgPoints.IsEvaluationAlong (h ≫ μ m) (m.toBunHom.map.hom.comp θ))
  (hβ : ∀ A hA, IsDeformationPairing (k := k) (β A hA))
  (hnat : ∀ {A A' : BundlePoint H X} (m : A ⟶ A') (hA : IsField A.toBunPoint.algebra)
    (hA' : IsField A'.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
    (s' : A'.horizontalSections (coadjointComodule k H)),
    LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1 →
    ∀ (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A))
      (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A')),
      d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
        (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
          (coordinatewiseMap m.toBunHom.map.hom)
          (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
        β A' hA' 1 d' s' 0 = m.toBunHom.map.hom (β A hA 1 d s 0))
  {A : BundlePoint H X} {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
  {h : hoObj y.1.1.1 ⟶ hoObj (σ A)} {φ : chartSingularities y →+* A.toBunPoint.algebra}
  {s : A.horizontalSections (coadjointComodule k H)}

include hμcomp hμ in
/-- Sections read at all fields are compatible with changes of algebra. -/
theorem ReadsOverFields.pullback (hs : ReadsOverFields σ μ β A y h φ s) {B : BundlePoint H X}
    (m : A ⟶ B) : ReadsOverFields σ μ β B y (h ≫ μ m) (m.toBunHom.map.hom.toRingHom.comp φ)
      ⟨_, pullbackSection_mem_horizontalSections m _ s⟩ := by
  refine ⟨hs.1.elim fun θ hθ => ⟨m.toBunHom.map.hom.comp θ, hμ m hθ.1, RingHom.ext fun r =>
    congrArg m.toBunHom.map.hom (DFunLike.congr_fun hθ.2 r)⟩, fun {A'} n hA' => ?_⟩
  have h₁ := hs.2 (m ≫ n) hA'
  have e : h ≫ μ (m ≫ n) = (h ≫ μ m) ≫ μ n :=
    (congrArg (h ≫ ·) (hμcomp m n)).trans (Category.assoc _ _ _).symm
  rw [e] at h₁
  refine Eq.mp (congrArg (ReadsSection (k := k) (β A' hA') _ _) (Subtype.ext ?_)) h₁
  exact pullbackSection_comp_apply m n _ _

include hμid in
/-- Over a field a section read at all fields is read. -/
theorem ReadsOverFields.readsSection (hs : ReadsOverFields σ μ β A y h φ s)
    (hA : IsField A.toBunPoint.algebra) : ReadsSection (k := k) (β A hA) h φ s := by
  have h₁ := hs.2 (𝟙 A) hA
  have e : h ≫ μ (𝟙 A) = h := (congrArg (h ≫ ·) (hμid A)).trans (Category.comp_id _)
  rw [e] at h₁
  refine Eq.mp (congrArg (ReadsSection (k := k) (β A hA) _ _) (Subtype.ext ?_)) h₁
  exact pullbackSection_id_apply A _ _

include hμ hβ hnat in
/-- Over a field a section that is read is read at all fields. -/
theorem ReadsSection.readsOverFields {hA : IsField A.toBunPoint.algebra}
    (hs : ReadsSection (k := k) (β A hA) h φ s) : ReadsOverFields σ μ β A y h φ s :=
  ⟨hs.imp fun _ hθ => ⟨hθ.1, hθ.2.1⟩, fun {A'} m hA' => hs.map (hβ A' hA') m.toBunHom.map.hom (μ m)
    (hμ m) fun d d' hd => hnat m hA hA' s _ rfl d d' hd⟩

variable {C : ClassicalLanglands.Picard.TwoChartCover X.hom}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  (Ψ : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra →
    (A.horizontalSections (coadjointComodule k H) ≃ₗ[A.toBunPoint.algebra]
    Module.Dual (CommRingCat.of A.toBunPoint.algebra)
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)))
  (hlift : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
      (g : Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)),
    ∃ s : A.horizontalSections (coadjointComodule k H), ∀ {A' : BundlePoint H X} (m : A ⟶ A')
      (hA' : IsField A'.toBunPoint.algebra) (s' : A'.horizontalSections (coadjointComodule k H)),
      LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1 →
        ∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
          Ψ A' hA' s' (Submodule.Quotient.mk x') =
            m.toBunHom.map.hom (g (Submodule.Quotient.mk x)))
  (hdef : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
      (x : overlapForms C (adjointComodule k H) A),
    ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A),
      ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra),
        ∃ d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A'),
          d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
            (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
              (coordinatewiseMap m.toBunHom.map.hom)
              (coordinatewiseMap_smul m.toBunHom.map.hom) 1) ∧
          ∀ (s : A'.horizontalSections (coadjointComodule k H)) x',
            IsInverseImageForm C (adjointComodule k H) m x x' →
            β A' hA' 1 d' s 0 = Ψ A' hA' s (Submodule.Quotient.mk x'))

include hμ hβ hT hft hqs hlift hdef in
/-- **Over a reduced algebra every map over a value of a chart reads a section at all fields.** -/
theorem exists_readsOverFields [IsReduced A.toBunPoint.algebra]
    {θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra} (hh : dgPoints.IsEvaluationAlong h θ)
    (hφ : φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom) :
    ∃ s, ReadsOverFields σ μ β A y h φ s := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) := hft y
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)
  refine (FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ y.1)).2).elim fun G => ?_
  refine (exists_classMap_amplitude G (hqs y)).elim fun n h₂ => h₂.elim fun c hc => ?_
  choose d hd using hdef A
  choose g hgd using fun x => exists_testFunction G hc.1 hc.2.1 hc.2.2 hT
    (isSmoothPoint_of_mem_smoothPoints y) hh φ (d x)
  have hpt : ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra),
      ∃ s' : A'.horizontalSections (coadjointComodule k H),
        ReadsSection (k := k) (β A' hA') (h ≫ μ m) (m.toBunHom.map.hom.toRingHom.comp φ) s' ∧
        ∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
          Ψ A' hA' s' (Submodule.Quotient.mk x') = m.toBunHom.map.hom (g x) := by
    intro A' m hA'
    have : IsDomain A'.toBunPoint.algebra := IsField.isDomain hA'
    let := hA'.toField
    have := finite_horizontalSections A' hA' (coadjointComodule k H)
    refine (exists_readsSection (hβ A' hA') hT hft hqs (hμ m hh)
      (φ := m.toBunHom.map.hom.toRingHom.comp φ) (RingHom.ext fun r =>
        congrArg m.toBunHom.map.hom (DFunLike.congr_fun hφ r))).elim fun s' hs' => ?_
    refine ⟨s', hs', fun x x' hx => (hd x m hA').elim fun d' hd' => ?_⟩
    exact (hd'.2 s' x' hx).symm.trans (hgd x m.toBunHom.map.hom (μ m) (hμ m hh) (hβ A' hA') d'
      hd'.1 s' fun f d₁ hd₁ => (hs'.apply_eq (hμ m hh) G f d₁ hd₁).symm)
  refine (exists_universalSection Ψ (hlift A) (fun m _ μ' =>
    IsInverseImageForm.span_eq_top C (adjointComodule k H) m ▸ Submodule.mem_top) g
    (fun m hA' => (hpt m hA').elim fun s' hs' => ⟨s', hs'.2⟩)).elim fun s hs => ?_
  refine ⟨s, ⟨θ, hh, hφ⟩, fun {A'} m hA' => (hpt m hA').elim fun s' hs' => ?_⟩
  exact Eq.mp (congrArg (ReadsSection (k := k) (β A' hA') _ _)
    (Subtype.ext (hs m hA' s' hs'.2).symm)) hs'.1

include hμid hμcomp hμ hβ hnat hT hft hqs hlift hdef in
/-- **Sections read at all fields have the properties of a reading.** -/
theorem isSectionReading_readsOverFields [IsAlgClosed k] {N₀ : SupportCondition Y}
    (hpoints : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (T : CommAlgCat.{u} k)
      (π : chartFunctions y →ₐ[k] T),
      ∃ (A : BundlePoint H X) (e : A.toBunPoint.algebra ≃ₐ[k] T) (h : hoObj y.1.1.1 ⟶ hoObj (σ A)),
        dgPoints.IsEvaluationAlong h (e.symm.toAlgHom.comp π))
    (hiff : ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
      {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : Nonempty (SmoothChartAt Y w))
      {a : hoObj w.1.1 ⟶ hoObj (σ A)}
      {η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] A.toBunPoint.algebra}
      (_ : dgPoints.IsEvaluationAlong a η) (_ : Function.Bijective η)
      (s : A.horizontalSections (coadjointComodule k H))
      (T : chartFunctionals Y w (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+*
        A.toBunPoint.algebra)), FibreReads (k := k) (β A hA) a η T s →
      haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
      (LiesInOnCharts Y w (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+*
        A.toBunPoint.algebra) N₀ T ↔ A.IsNilpotentSection s)) :
    IsSectionReading N₀ σ μ fun A y h φ s => ReadsOverFields σ μ β A y h φ s where
  exists_bundle := hpoints
  isEvaluationAlong_comp m _ _ _ h := hμ m h
  exists_section A _ _ _ _ hh φ hφ :=
    exists_readsOverFields hμ hβ hT hft hqs Ψ hlift hdef hh hφ
  pullback m _ _ _ _ hs := hs.pullback hμcomp hμ m
  exists_map {A} hA {y h θ} hh s := by
    let := hA.toField
    have := finite_horizontalSections A hA (coadjointComodule k H)
    exact (exists_readsSection_map (hβ A hA) hT hft hqs hh s).imp fun φ hφ =>
      ⟨hφ.1, hφ.2.readsOverFields hμ hβ hnat⟩
  eq_smul {A} hA {y h φ φ' s s'} hs hs' _ c hc := by
    let := hA.toField
    have := finite_horizontalSections A hA (coadjointComodule k H)
    exact (hs.readsSection hμid hA).eq_smul (hβ A hA) hT hft hqs (hs'.readsSection hμid hA) c hc
  map_ι_eq_zero {A} hA {y h φ} hs ξ := by
    let := hA.toField
    have := finite_horizontalSections A hA (coadjointComodule k H)
    exact (hs.readsSection hμid hA).map_ι_eq_zero (hβ A hA) hT hft hqs ξ
  mem_iff_isNilpotentSection {A} hA {y h φ s} hs p hp := by
    have : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
    let := hA.toField
    have := finite_horizontalSections A hA (coadjointComodule k H)
    exact (hs.readsSection hμid hA).mem_iff (hβ A hA) hT hft hqs (hiff A hA) hp
  mem_iff_mem {N A} hA {y y' h h' φ φ' s} hs hs' p p' hp hp' := by
    have : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
    let := hA.toField
    have := finite_horizontalSections A hA (coadjointComodule k H)
    exact (hs.readsSection hμid hA).mem_iff_mem (hβ A hA) hT hft hqs
      (hs'.readsSection hμid hA) hp hp'

end LanglandsSpectral

end
