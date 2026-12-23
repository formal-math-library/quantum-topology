import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.CechComparison
import Canon.Lemmas.SatakeTheory.RankOne.DiagramComparisonQuasiIso

/-!
# When the map of Čech complexes along a square is a quasi-isomorphism on sections

If the smaller opens are the inverse images of the larger ones, the map of direct images of Čech
complexes is a quasi-isomorphism on the sections over `W` as soon as the given map is one on the
sections over each intersection with `f⁻¹W`.

## Main results

* `ClassicalLanglands.quasiIso_sections_cechComparison`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ v₁ u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (qcProp qcPushforward qcCechSystem qcCechComplexSystem
  cechFunctor extendEquiv affineSections)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.HomologicalComplex

open _root_.HomologicalComplex

variable {A : Type*} [Category A] [Limits.HasZeroMorphisms A] {κ : Type*} {c : ComplexShape κ}
  {K₁ K₂ L₁ L₂ : HomologicalComplex A c} [∀ i, K₁.HasHomology i] [∀ i, K₂.HasHomology i]
  [∀ i, L₁.HasHomology i] [∀ i, L₂.HasHomology i] {φ : K₁ ⟶ L₁} (ψ : K₂ ⟶ L₂) [QuasiIso ψ]

/-- A map that is a quasi-isomorphism between degreewise isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_of_comp_components (a : ∀ n, K₁.X n ⟶ K₂.X n) (b : ∀ n, L₂.X n ⟶ L₁.X n)
    (ha : ∀ n, IsIso (a n)) (hb : ∀ n, IsIso (b n))
    (ha' : ∀ i j, a i ≫ K₂.d i j = K₁.d i j ≫ a j) (hb' : ∀ i j, b i ≫ L₁.d i j = L₂.d i j ≫ b j)
    (e : ∀ n, φ.f n = a n ≫ ψ.f n ≫ b n) : QuasiIso φ := by
  let α : K₁ ≅ K₂ :=
    Hom.isoOfComponents (fun n => @asIso _ _ _ _ (a n) (ha n)) fun i j _ => ha' i j
  let β : L₂ ≅ L₁ :=
    Hom.isoOfComponents (fun n => @asIso _ _ _ _ (b n) (hb n)) fun i j _ => hb' i j
  rw [show φ = α.hom ≫ ψ ≫ β.hom from hom_ext _ _ e]
  infer_instance

end SatakeTheory.RankOne.HomologicalComplex

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {Z Z₀ Y S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ Y} {π : S ⟶ Y}
  (w : ρ ≫ f = q ≫ π) {ι : Type} [LinearOrder ι] {V : ι → Z₀.Opens} {V' : ι → Z.Opens}
  (hV : ∀ i, V' i ≤ ρ ⁻¹ᵁ V i) [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f]
  [QuasiSeparated f]

omit [LinearOrder ι] [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f] [QuasiSeparated f]
    in
include w in
/-- Over `W` the inverse image of an intersection is the intersection of the inverse images. -/
theorem preimage_inf_eq_of_comm (hV' : ∀ i, V' i = ρ ⁻¹ᵁ V i) (s : Finset ι) (W : Y.Opens) :
    ρ ⁻¹ᵁ (s.inf V ⊓ f ⁻¹ᵁ W) = s.inf V' ⊓ q ⁻¹ᵁ (π ⁻¹ᵁ W) := by
  change ρ ⁻¹ᵁ s.inf V ⊓ (ρ ≫ f) ⁻¹ᵁ W = s.inf V' ⊓ (q ≫ π) ⁻¹ᵁ W
  rw [w, funext hV', Scheme.Modules.preimage_finsetInf]

omit [LinearOrder ι] in
/-- The map at one intersection is a quasi-isomorphism on sections if the given map is. -/
theorem quasiIso_sections_cechSystemComparison (hV' : ∀ i, V' i = ρ ⁻¹ᵁ V i)
    {K : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (s : Finset ι) (W : Y.Opens)
    (hη : QuasiIso (((sectionsAt (R := pulledBackSheaf f) (s.inf V ⊓ f ⁻¹ᵁ W)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map η)) :
    QuasiIso (((sectionsAt (R := Y.ringCatSheaf) W).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((cechSystemComparison w hV η).app s)) := by
  let D := s.inf V ⊓ f ⁻¹ᵁ W
  let D' := s.inf V' ⊓ q ⁻¹ᵁ (π ⁻¹ᵁ W)
  have hD : D' ≤ ρ ⁻¹ᵁ D := inf_preimage_le w (finsetInf_le_preimage hV s) W
  have hD' : ρ ⁻¹ᵁ D ≤ D' := (preimage_inf_eq_of_comm w hV' s W).le
  let G := sectionsAt (R := pulledBackSheaf f) D
  refine HomologicalComplex.quasiIso_of_comp_components ((G.mapHomologicalComplex _).map η)
    (fun n => AddCommGrpCat.ofHom (extendEquiv (s.inf V) (K.X n).obj (f ⁻¹ᵁ W)).toAddMonoidHom)
    (fun n => AddCommGrpCat.ofHom (resHom (L.X n) hD))
    (fun n => (ConcreteCategory.isIso_iff_bijective _).2
      (extendEquiv (s.inf V) (K.X n).obj (f ⁻¹ᵁ W)).bijective)
    (fun n => (ConcreteCategory.isIso_iff_bijective _).2 ⟨Function.LeftInverse.injective
      (g := resHom (L.X n) hD') fun x => (resHom_resHom _ hD' hD x).trans (resHom_self _ _ _),
      Function.RightInverse.surjective
      (g := resHom (L.X n) hD') fun x => (resHom_resHom _ hD hD' x).trans (resHom_self _ _ _)⟩)
    (fun i j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      (Scheme.Modules.extendEquiv_extendOpenMap (s.inf V) (K.d i j).hom x).symm))
    (fun i j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      (PresheafOfModules.naturality_apply (L.d i j).val (homOfLE hD).op x)))
    (fun n => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => rfl))

omit [LinearOrder ι] [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f] [QuasiSeparated f]
    in
/-- A map to a direct image along `ρ`, read as a map between sections over `D` and `ρ⁻¹D`. -/
theorem quasiIso_sections_of_pushed {K : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) (D : Z₀.Opens)
    (h : ∀ φ : ((affineSections D).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
        ((sectionsAt (R := pulledBackSheaf q) (ρ ⁻¹ᵁ D)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L,
      (∀ a, φ.f a = AddCommGrpCat.ofHom ((η.f a).val.app (op D)).hom.toAddMonoidHom) →
        QuasiIso φ) :
    QuasiIso (((sectionsAt (R := pulledBackSheaf f) D).mapHomologicalComplex
      (ComplexShape.up ℤ)).map η) :=
  h _ fun _ => rfl

omit [LinearOrder ι] [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f] [QuasiSeparated f]
    in
/-- A map of complexes of quasi-coherent modules is a quasi-isomorphism on sections over an open
if the underlying map of complexes of modules is. -/
theorem quasiIso_affineSections_of_underlying {K L : CochainComplex (qcProp Y).FullSubcategory ℤ}
    (φ : K ⟶ L) (W : Y.Opens)
    (h : QuasiIso (((sectionsAt (R := Y.ringCatSheaf) W).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (((qcProp Y).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map φ))) :
    QuasiIso (((affineSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
  h

variable [Fintype ι] {C : Type w₁} [Category.{v₁} C]
  {G : C ⥤ CochainComplex (qcProp Z₀).FullSubcategory ℤ}
  {H : C ⥤ CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
  (η : G ⋙ (restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    H ⋙ (pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ))

/-- **The map of Čech complexes on sections.** -/
theorem quasiIso_sections_cechComparison (hV' : ∀ i, V' i = ρ ⁻¹ᵁ V i) (X : C) (W : Y.Opens)
    (hη : ∀ s : Finset ι, s.Nonempty →
      QuasiIso (((sectionsAt (R := pulledBackSheaf f) (s.inf V ⊓ f ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (η.app X))) :
    QuasiIso (((sectionsAt (R := Y.ringCatSheaf) W).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((cechComparison w hV η).app X)) :=
  SatakeTheory.RankOne.quasiIso_map_app_of_eq_mapTotalComparison (D := Y.Modules) (G₁ := G) (G₂ := H)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι) (sectionsAt (R := Y.ringCatSheaf) W)
    (inferInstanceAs (sectionsAt (R := Y.ringCatSheaf) W).Additive) X
    (cechSystemComparison w hV (η.app X)) (fun s hs =>
      quasiIso_sections_cechSystemComparison w hV hV' (η.app X) s W
        (hη s (AlternatingCech.mem_nonemptyFamily.1 hs)))
    (cechComparison w hV η) rfl rfl rfl HEq.rfl

end SatakeTheory.RankOne.ClassicalLanglands

end
