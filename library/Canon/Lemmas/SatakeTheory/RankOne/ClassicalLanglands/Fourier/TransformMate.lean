import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.CechComparisonAdjunct
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.CechComparisonQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedTopInclusion
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.PushComparisonAdjunct
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformSquare

/-!
# The de Rham transform of induced D-modules is the inverse image of the underlying transform

In a cartesian square `ρ ≫ f = q ≫ π` with `ρ^* P₀ ≅ P`, the mate
`π^* f_* Č(p^* K ⊗ P₀) ⟶ q_* Č DR(p^*(D ⊗ K) ⊗ P)` of the square of transforms at an induced
complex is a quasi-isomorphism: it is base change followed by the top forms.

## Main results

* `ClassicalLanglands.ConnectionAlong.quasiIso_mate_transformSquare`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp qcPushforward qcPullback cechFunctor)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

/-- The adjunct on quasi-coherent modules is the adjunct of modules. -/
theorem hom_qcAdjunct {S B : Scheme.{u}} {π : S ⟶ B} [QuasiCompact π] [QuasiSeparated π]
    {M : (qcProp B).FullSubcategory} {N : (qcProp S).FullSubcategory}
    (a : M ⟶ (qcPushforward π).obj N) :
    (((Scheme.Modules.qcPullbackPushforwardAdjunction π).homEquiv M N).symm a).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv M.obj N.obj).symm a.hom := by
  simp [Adjunction.homEquiv_counit, Scheme.Modules.qcPullbackPushforwardAdjunction,
    Adjunction.restrictFullyFaithful]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- A map of complexes whose terms are the adjuncts of maps `e i` to direct images along `π` is a
quasi-isomorphism if the `e i` are the terms of a map with invertible adjuncts followed by a
quasi-isomorphism on affine sections. -/
theorem quasiIso_qcAdjunct_of_factor {S B : Scheme.{u}} {π : S ⟶ B} [QuasiCompact π]
    [QuasiSeparated π] {K : CochainComplex (qcProp B).FullSubcategory ℤ}
    {T : CochainComplex (qcProp S).FullSubcategory ℤ}
    {m : ((qcPullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ T}
    {e : ∀ i, K.X i ⟶ (qcPushforward π).obj (T.X i)} {L : CochainComplex S.Modules ℤ}
    (A : ((qcProp B).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((Scheme.Modules.pushforward π).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (b : L ⟶ ((qcProp S).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
    (he : ∀ i, (e i).hom = A.f i ≫ (Scheme.Modules.pushforward π).map (b.f i))
    (hA : ∀ i, IsIso (((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv
      (K.X i).obj (L.X i)).symm (A.f i)))
    (hb : ∀ W : S.Opens, IsAffineOpen W →
      QuasiIso (((sectionsAt (R := S.ringCatSheaf) W).mapHomologicalComplex
        (ComplexShape.up ℤ)).map b))
    (hm : ∀ i, m.f i =
      ((Scheme.Modules.qcPullbackPushforwardAdjunction π).homEquiv _ _).symm (e i)) :
    QuasiIso m := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  let ι' := (qcProp S).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let α : ι'.obj (((qcPullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅ L :=
    HomologicalComplex.Hom.isoOfComponents (fun i => @asIso _ _ _ _ _ (hA i)) fun i j _ =>
      (adj.homEquiv_naturality_right_symm _ _).symm.trans
        ((congrArg (adj.homEquiv _ _).symm (A.comm i j)).trans
          (adj.homEquiv_naturality_left_symm _ _))
  have hm' : ι'.map m = α.hom ≫ b := HomologicalComplex.hom_ext _ _ fun i =>
    ((congrArg InducedCategory.Hom.hom (hm i)).trans (hom_qcAdjunct (e i))).trans
      ((congrArg (adj.homEquiv _ _).symm (he i)).trans
        (adj.homEquiv_naturality_right_symm (A.f i) (b.f i)))
  refine Scheme.Modules.quasiIso_of_affineSections (fun _ : Unit => (⊤ : S.Opens))
    ciSup_const m fun W hW _ => quasiIso_affineSections_of_underlying m W ?_
  have := hb W hW
  change QuasiIso (((sectionsAt (R := S.ringCatSheaf) W).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (ι'.map m))
  rw [hm', Functor.map_comp]
  infer_instance

section Square

variable {Z Z₀ B S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ B} {π : S ⟶ B}
  {ι : Type} [LinearOrder ι] [Fintype ι] {V : ι → Z₀.Opens} {V' : ι → Z.Opens}

/-- The direct image of the map of Čech complexes of a map of complexes is a quasi-isomorphism on
sections if the map is one on the sections over the intersections. -/
theorem quasiIso_sections_map_totalOn
    {L₁ L₂ : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ} (φ : L₁ ⟶ L₂) (W : S.Opens)
    (hφ : ∀ s : Finset ι, s.Nonempty →
      QuasiIso (((sectionsAt (R := pulledBackSheaf q) (s.inf V' ⊓ q ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ)) :
    QuasiIso (((sectionsAt (R := S.ringCatSheaf) W).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (((relativePushforward q).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((AlternatingCech.totalOn
          (extendSystem (R := pulledBackSheaf q) V')
          (AlternatingCech.isUpperFamily_nonemptyFamily ι)).map φ))) := by
  let hu := AlternatingCech.isUpperFamily_nonemptyFamily ι
  let G := sectionsAt (R := pulledBackSheaf q) (q ⁻¹ᵁ W)
  let σ := (AlternatingCech.system (extendSystem (R := pulledBackSheaf q) V')).map φ
  change QuasiIso ((G.mapHomologicalComplex _).map ((AlternatingCech.totalFunctor hu).map σ))
  rw [← quasiIso_iff_comp_right _ (AlternatingCech.mapTotalIso G hu _).hom,
    AlternatingCech.mapTotalIso_naturality]
  have : QuasiIso ((AlternatingCech.totalFunctor hu).map
      (Functor.whiskerRight σ (G.mapHomologicalComplex (ComplexShape.up ℤ)))) :=
    AlternatingCech.quasiIso_mapTotal hu _ fun s hs =>
      hφ s (AlternatingCech.mem_nonemptyFamily.1 hs)
  infer_instance

variable (H : IsPullback q ρ π f) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact π]
  [QuasiSeparated π] [∀ s : Finset ι, QuasiCompact (s.inf V).ι] {k : Type u} [Field k]
  {X : Over (Spec (CommRingCat.of k))} {I : (qcProp X.left).FullSubcategory ⥤ DModule X}
  {F : DModule X ⥤ (qcProp X.left).FullSubcategory} [I.Additive] [F.Additive] (adj : I ⊣ F)
  {T₀ : (qcProp X.left).FullSubcategory ⥤ (qcProp Z₀).FullSubcategory} [T₀.Additive]
  {T₁ : (qcProp X.left).FullSubcategory ⥤ (qcProp Z).FullSubcategory} [T₁.Additive]
  (α : T₀ ⋙ restrictQuasicoherent f ⟶
    T₁ ⋙ restrictQuasicoherent q ⋙ pulledBackPushforward H.w.symm)
  {Φ : CochainComplex (DModule X) ℤ ⥤ CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
  (β : (F ⋙ T₁ ⋙ restrictQuasicoherent q).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ Φ)
  (γ : (T₁ ⋙ restrictQuasicoherent q).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    I.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Φ)
  {L : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
  {hΦ : ∀ N m, (qcProp S)
    (((Φ ⋙ L ⋙ (relativePushforward q).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).X m)}
  {M : CochainComplex (qcProp X.left).FullSubcategory ℤ ⥤
    CochainComplex (qcProp B).FullSubcategory ℤ}
  {T : CochainComplex (DModule X) ℤ ⥤ CochainComplex (qcProp S).FullSubcategory ℤ}
  (θ : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
    T ⋙ (qcPushforward π).mapHomologicalComplex (ComplexShape.up ℤ))

/-- Let `θ` be the square of direct images of Čech complexes given by a map `α : T₀ ⟶ ρ_* T₁` with
invertible adjuncts and a map `β` out of the complexes of the `T₁ Mⁱ`. If `β` resolves the induced
complex of `K` on affine sections, the mate of `θ` at this complex is a quasi-isomorphism. -/
theorem quasiIso_mate_liftSquare (hV : ∀ i, V' i = ρ ⁻¹ᵁ V i)
    (hM : M = T₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ cechFunctor V ⋙
      (qcPushforward f).mapHomologicalComplex (ComplexShape.up ℤ))
    (hL : AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) = L)
    (hT : T = SatakeTheory.RankOne.liftTerms _ _ hΦ)
    (hθ : θ ≍ SatakeTheory.RankOne.liftSquare (F₁ := F) (F₂ := T₀) (H := qcPushforward f)
      (R := relativePushforward q) (G := Scheme.Modules.pushforward π) (h₁ := inferInstance)
      (h₂ := inferInstance) (hH := inferInstance) (hQ := inferInstance) (hT := hL ▸ hΦ)
      (hG := fun N => ((qcPushforward π).obj N).property)
      (cechComparison H.w.symm (fun i => (hV i).le) (V := V) (SatakeTheory.RankOne.columnSquare
        (R := F ⋙ T₁ ⋙ restrictQuasicoherent q) (Q := pulledBackPushforward H.w.symm)
        (hF := inferInstance) (hG := inferInstance) (hR := inferInstance) (hQ := inferInstance)
        (Functor.whiskerLeft F α) β)))
    (hγ : γ = SatakeTheory.RankOne.throughUnitComplex adj.unit β)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : B.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W))
    (g : ∀ N, (T₀.obj N).obj ⟶ (Scheme.Modules.pushforward ρ).obj (T₁.obj N).obj)
    (hα : ∀ N, α.app N = restrictPushforward H.w.symm (g N))
    (hg : ∀ N, IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ).homEquiv _ _).symm (g N)))
    (K : CochainComplex (qcProp X.left).FullSubcategory ℤ)
    (hβ : ∀ W : S.Opens, IsAffineOpen W → ∀ s : Finset ι, s.Nonempty →
      QuasiIso (((sectionsAt (R := pulledBackSheaf q) (s.inf V' ⊓ q ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (γ.app K)))
    (u : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hu : ∀ i, u.f i = adj.unit.app (K.X i))
    (m : ((qcPullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj (M.obj K) ⟶
      T.obj ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hm : ∀ i, m.f i = ((Scheme.Modules.qcPullbackPushforwardAdjunction π).homEquiv _ _).symm
      ((M.map u ≫ θ.app _).f i)) :
    QuasiIso m := by
  subst hM hL hT hγ
  obtain rfl := eq_of_heq hθ
  refine quasiIso_qcAdjunct_of_factor (m := m)
    (L := ((relativePushforward q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          (((T₁ ⋙ restrictQuasicoherent q).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    (cechComparisonApp H.w.symm (fun i => (hV i).le) (V := V)
      (SatakeTheory.RankOne.squareComplex (c := ComplexShape.up ℤ) α K))
    (((relativePushforward q).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).map
          ((SatakeTheory.RankOne.throughUnitComplex adj.unit β).app K))) ?_ ?_ ?_ hm
  · exact fun i => congr(($(cechComparisonApp_naturality H.w.symm (fun i => (hV i).le) _ _ _ _
      (SatakeTheory.RankOne.map_unit_comp_columnSquare adj.unit (R₁ := T₁)
        (R₂ := restrictQuasicoherent q) α (Functor.whiskerLeft F α) (fun _ => rfl) β K u hu))).f i)
  · exact isIso_adjunct_cechComparisonApp H (fun i => (hV i).le) (fun i => (hV i).ge) hVf
      (E := (T₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (SatakeTheory.RankOne.squareComplex (c := ComplexShape.up ℤ) α K) (fun j => g (K.X j))
      (fun _ => hα _) fun _ => hg _
  · exact fun W hW => quasiIso_sections_map_totalOn _ W (hβ W hW)

end Square

variable {k : Type u} [Field k] [CharZero k] {X Y Z S : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] (p : Y ⟶ X) (ρ : Z ⟶ Y) {q : Z ⟶ S} {P₀ : Y.left.Modules} {P : Z.left.Modules}
  [P₀.IsQuasicoherent] [P.IsQuasicoherent] (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  {B : Scheme.{u}} {f : Y.left ⟶ B} {π : S.left ⟶ B}
  (H : IsPullback q.left ρ.left π f)
  (C : ConnectionAlong (ρ ≫ p) q P) {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact q.left] [QuasiSeparated q.left]
  [QuasiCompact π] [QuasiSeparated π] {ι : Type} [LinearOrder ι] [Fintype ι]
  (V : ι → Y.left.Opens) (V' : ι → Z.left.Opens) [∀ s : Finset ι, QuasiCompact (s.inf V).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf V').ι]

/-- **The mate of the square of transforms at an induced complex is a quasi-isomorphism.** -/
theorem ConnectionAlong.quasiIso_mate_transformSquare (hV : ∀ i, V' i = ρ.left ⁻¹ᵁ V i)
    (hVX : ∀ i, ∃ U : X.left.Opens, IsAffineOpen U ∧ V' i ≤ (ρ ≫ p).left ⁻¹ᵁ U ∧
      ∃ Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n,
        (∀ r, Φ.coeff r = mulOn X U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
    (hVq : ∀ s : Finset ι, s.Nonempty → ∀ W : S.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V' ⊓ q.left ⁻¹ᵁ W))
    (hι₀ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm ι₀))
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : B.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W))
    (K : CochainComplex (qcProp X.left).FullSubcategory ℤ)
    (u : K ⟶ ((forgetQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hu : ∀ i, u.f i = (induceQuasicoherentAdjunction X).unit.app (K.X i))
    (m : ((qcPullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((mukaiTransform p P₀ f V).obj K) ⟶
      (C.cechTransformQc V' F hF).obj
        (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hm : ∀ i, m.f i = ((Scheme.Modules.qcPullbackPushforwardAdjunction π).homEquiv _ _).symm
      (((mukaiTransform p P₀ f V).map u ≫
        (C.transformSquare p ρ ι₀ H.w.symm F hF V V' fun i => (hV i).le).app _).f i)) :
    QuasiIso m :=
  quasiIso_mate_liftSquare H (induceQuasicoherentAdjunction X) (pushedTensorQc p ρ ι₀ H.w.symm)
    (C.deRhamTopInclusion F hF) (C.inducedTopInclusion F hF)
    (C.transformSquare p ρ ι₀ H.w.symm F hF V V' fun i => (hV i).le) hV rfl rfl rfl HEq.rfl rfl hVf
    (fun N => pushComparison p ρ ι₀ N.obj) (fun _ => rfl)
    (fun N => haveI : N.obj.IsQuasicoherent := N.property
      isIso_homEquiv_symm_pushComparison p ρ ι₀ N.obj hι₀) K (fun W hW s ⟨i, hi⟩ => by
        obtain ⟨U, hU, hle, Φ, hΦ, hv⟩ := hVX i
        exact C.quasiIso_sections_inducedTopInclusion F hF
          (inf_le_left.trans ((Finset.inf_le hi).trans hle)) hU (hVq s ⟨i, hi⟩ W hW) Φ hΦ hv K)
    u hu m hm

end SatakeTheory.RankOne.ClassicalLanglands

end
