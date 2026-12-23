import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.DimensionLower
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelKernel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincarePushforwardFst

/-!
# The Poincaré bundle as a kernel in a family of derived categories

Let `(B, P)` be dual to the `g`-dimensional abelian variety `A`, and let a family give each
quasi-compact separated scheme its derived category.  Then the bundle `P` in degree zero is
multiplicative in both variables up to invertible edges, and its pushforwards to `A` and to `B`
are the pushforwards along the origins of the structure sheaf in degree `g`.

## Main results

* `AlgebraicGeometry.exists_edge_pullback_whiskerRight_mul`,
  `AlgebraicGeometry.exists_edge_pullback_whiskerLeft_mul`
* `AlgebraicGeometry.exists_edge_pushforward_fst_poincare`,
  `AlgebraicGeometry.exists_edge_pushforward_snd_poincare`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj
  GrpObj SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme SatakeTheory.RankOne.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Product

variable {k : Type u} [Field k] [IsAlgClosed k] {A B Z : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] (P : RigidifiedLineBundle η[A] B)
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)
  {g : ℕ} (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
  {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → Z.left.Opens}
  [∀ s : Finset κ, QuasiCompact (s.inf U).ι]
  [HasDerivedCategory.{w} (qcProp Z.left).FullSubcategory]

include hP hT hg hB in
/-- The direct image of the Poincaré bundle to the dual, for a scheme equal to the product. -/
theorem nonempty_derivedPushforward_poincare_iso_of_eq (hZ : A ⊗ B = Z) (p : Z ⟶ B)
    (hp : HEq (snd A B) p) [B.left.IsSeparated] [QuasiCompact p.left] [QuasiSeparated p.left]
    [IsClosedImmersion (η[B]).left] [HasDerivedCategory.{w'} (qcProp B.left).FullSubcategory]
    (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : B.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ p.left ⁻¹ᵁ W)) (hU : ⨆ i, U i = ⊤)
    (P' : (qcProp Z.left).FullSubcategory) (hP' : HEq P'.obj P.bundle.1) :
    Nonempty ((derivedPushforward p.left U hUf).obj
        ((DerivedCategory.singleFunctor _ 0).obj P') ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward (η[B]).left).obj
        ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
          isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)) := by
  subst hZ
  obtain rfl := eq_of_heq hp
  exact nonempty_derivedPushforward_poincare_iso P hUf hg hB hU hP hT P' (eq_of_heq hP')

include hP hT hg hB in
/-- The direct image of the Poincaré bundle to the abelian variety, for a scheme equal to the
product. -/
theorem nonempty_derivedPushforward_fst_poincare_iso_of_eq [CharZero k] (hZ : A ⊗ B = Z) (p : Z ⟶ A)
    (hp : HEq (fst A B) p) [A.left.IsSeparated] [QuasiCompact p.left] [QuasiSeparated p.left]
    [IsClosedImmersion (η[A]).left] [HasDerivedCategory.{w'} (qcProp A.left).FullSubcategory]
    (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : A.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ p.left ⁻¹ᵁ W)) (hU : ⨆ i, U i = ⊤) (hUa : ∀ i, IsAffineOpen (U i))
    (P' : (qcProp Z.left).FullSubcategory) (hP' : HEq P'.obj P.bundle.1) :
    Nonempty ((derivedPushforward p.left U hUf).obj
        ((DerivedCategory.singleFunctor _ 0).obj P') ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward (η[A]).left).obj
        ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
          isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)) := by
  subst hZ
  obtain rfl := eq_of_heq hp
  exact nonempty_derivedPushforward_fst_poincare_iso P hUf hg hB hP hT hU hUa P' (eq_of_heq hP')

end Product

attribute [local instance] quasicompactSeparatedGrpObj

variable {k : Type u} [Field k]
  {A B : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]

omit [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj] in
/-- Quasi-compact separated schemes over a field are compact and separated, and morphisms
between them are quasi-compact and separated. -/
theorem quasicompactSeparated_left
    (X : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) :
    X.obj.left.IsSeparated ∧ CompactSpace X.obj.left := by
  have := X.property.1
  have := X.property.2
  exact ⟨⟨by rw [terminal.hom_ext (terminal.from X.obj.left)
    (X.obj.hom ≫ terminal.from (Spec (CommRingCat.of k)))]; infer_instance⟩,
    QuasiCompact.compactSpace_of_compactSpace X.obj.hom⟩

variable {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))}
  (h : IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q)
  {P : RigidifiedLineBundle η[A.obj] B.obj} (hT : P.IsTensorLaw)
  {c : (familyValue q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L P.bundle.1 0 c)

omit [IsAbelianVariety A.obj] [IsAbelianVariety B.obj] in
include h hT hc in
/-- The kernel is multiplicative in the dual variety. -/
theorem exists_edge_pullback_whiskerLeft_mul
    {F F₁ F₂ : (familyValue q (A ⊗ B) : SSet.{u + 1}) ⟶ familyValue q (A ⊗ (B ⊗ B))}
    (hF : IsFamilyPullback q (A ◁ μ[B]) F) (hF₁ : IsFamilyPullback q (A ◁ fst B B) F₁)
    (hF₂ : IsFamilyPullback q (A ◁ snd B B) F₂)
    {T : (familyValue q (A ⊗ (B ⊗ B)) : SSet.{u + 1}) ⊗
        (familyValue q (A ⊗ (B ⊗ B)) : SSet.{u + 1}) ⟶ familyValue q (A ⊗ (B ⊗ B))}
    (hT' : IsFamilyTensor q (A ⊗ (B ⊗ B)) T) :
    ∃ a : SSet.Edge (F.app _ c) (T.app _ (F₁.app _ c, F₂.app _ c)),
      InfinityCat.IsInvertibleEdge a := by
  obtain ⟨_, _⟩ := quasicompactSeparated_left (A ⊗ B)
  have h₀ : (A ◁ μ[B]).hom.left = (A.obj ◁ μ[B.obj]).left := rfl
  have h₁ : (A ◁ fst B B).hom.left = (A.obj ◁ fst B.obj B.obj).left := rfl
  have h₂ : (A ◁ snd B B).hom.left = (A.obj ◁ snd B.obj B.obj).left := rfl
  obtain ⟨φ⟩ := hT.nonempty_pullback_whiskerLeft_mul_iso
  have φ' : (Scheme.Modules.pullback (A ◁ μ[B]).hom.left).obj P.bundle.1 ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (A ◁ fst B B).hom.left).obj P.bundle.1)
      ((Scheme.Modules.pullback (A ◁ snd B B).hom.left).obj P.bundle.1) := by
    rw [h₀, h₁, h₂]; exact φ
  exact h.exists_edge_pullback_tensor (p := A ◁ μ[B]) (p₁ := A ◁ fst B B) (p₂ := A ◁ snd B B)
    (M := P.bundle.1) P.bundle.2 φ' hc hF hF₁ hF₂ hT'

variable (hP : IsDualAbelianVariety A.obj B.obj P)

include h hP hT hc in
/-- The kernel is multiplicative in the abelian variety. -/
theorem exists_edge_pullback_whiskerRight_mul
    {F F₁ F₂ : (familyValue q (A ⊗ B) : SSet.{u + 1}) ⟶ familyValue q ((A ⊗ A) ⊗ B)}
    (hF : IsFamilyPullback q (μ[A] ▷ B) F) (hF₁ : IsFamilyPullback q (fst A A ▷ B) F₁)
    (hF₂ : IsFamilyPullback q (snd A A ▷ B) F₂)
    {T : (familyValue q ((A ⊗ A) ⊗ B) : SSet.{u + 1}) ⊗
        (familyValue q ((A ⊗ A) ⊗ B) : SSet.{u + 1}) ⟶ familyValue q ((A ⊗ A) ⊗ B)}
    (hT' : IsFamilyTensor q ((A ⊗ A) ⊗ B) T) :
    ∃ a : SSet.Edge (F.app _ c) (T.app _ (F₁.app _ c, F₂.app _ c)),
      InfinityCat.IsInvertibleEdge a := by
  obtain ⟨_, _⟩ := quasicompactSeparated_left (A ⊗ B)
  have h₀ : (μ[A] ▷ B).hom.left = (μ[A.obj] ▷ B.obj).left := rfl
  have h₁ : (fst A A ▷ B).hom.left = (fst A.obj A.obj ▷ B.obj).left := rfl
  have h₂ : (snd A A ▷ B).hom.left = (snd A.obj A.obj ▷ B.obj).left := rfl
  obtain ⟨-, ⟨φ⟩⟩ := hP.isPicZero_bundle hT
  have φ' : (Scheme.Modules.pullback (μ[A] ▷ B).hom.left).obj P.bundle.1 ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (fst A A ▷ B).hom.left).obj P.bundle.1)
      ((Scheme.Modules.pullback (snd A A ▷ B).hom.left).obj P.bundle.1) := by
    rw [h₀, h₁, h₂]; exact φ
  exact h.exists_edge_pullback_tensor (p := μ[A] ▷ B) (p₁ := fst A A ▷ B) (p₂ := snd A A ▷ B)
    (M := P.bundle.1) P.bundle.2 φ' hc hF hF₁ hF₂ hT'

variable [IsAlgClosed k] [CharZero k] {g : ℕ} (hg : topologicalKrullDim A.obj.left = g)
  {e : (familyValue q (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) :
    SSet.{u + 1}) _⦋0⦌}
  (he : IsPlacedSheaf q L (SheafOfModules.unit
    (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory).obj.left.ringCatSheaf)
    (g : ℤ) e)

include h hP hT hc hg he in
/-- The pushforward of the kernel to the dual is that of the structure sheaf in degree `g` along
the origin. -/
theorem exists_edge_pushforward_snd_poincare
    {R : (familyValue q (A ⊗ B) : SSet.{u + 1}) ⟶ familyValue q B}
    (hR : IsFamilyPushforward q (snd A B) R)
    {R' : (familyValue q (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) :
      SSet.{u + 1}) ⟶ familyValue q B} (hR' : IsFamilyPushforward q η[B] R') :
    ∃ a : SSet.Edge (R.app _ c) (R'.app _ e), InfinityCat.IsInvertibleEdge a := by
  obtain ⟨_, _⟩ := quasicompactSeparated_left (A ⊗ B)
  obtain ⟨_, _⟩ := quasicompactSeparated_left B
  obtain ⟨_, _⟩ := quasicompactSeparated_left
    (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory)
  have : IsSeparated (snd A B).hom.left :=
    (quasiCompact_isSeparated_hom_left (snd A B)).2
  have : QuasiCompact (snd A B).hom.left := (quasiCompact_isSeparated_hom_left (snd A B)).1
  have : IsClosedImmersion (η[B]).hom.left := by
    have := B.property.2
    have : IsClosedImmersion ((η[B]).hom.left ≫ B.obj.hom) :=
      (Over.w (η[B]).hom).symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
    exact IsClosedImmersion.of_comp (η[B]).hom.left B.obj.hom
  let : HasDerivedCategory.{u + 1} (qcProp (A ⊗ B).obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp B.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨n, U, hU, hUc⟩ := exists_finite_affine_cover (A ⊗ B).obj.left
  have := quasiCompact_finsetInf_ι U hU
  have hUf := isAffineOpen_finsetInf_inf_preimage U (snd A B).hom.left hU
  obtain ⟨i⟩ := nonempty_derivedPushforward_poincare_iso_of_eq P hP hT hg
    (hP.topologicalKrullDim_eq hT hg) (Z := (A ⊗ B).obj) rfl (snd A B).hom HEq.rfl hUf hUc
    ⟨P.bundle.1, P.bundle.2.isQuasicoherent⟩ HEq.rfl
  exact h.exists_edge_of_isSheafInDegree (Iso.refl _)
    (hR.isSheafInDegree_app h hUf hUc i hc)
    (hR'.isSheafInDegree_of_isAffineHom h
      (M := ⟨SheafOfModules.unit (𝟙_ (quasicompactSeparated
          (Spec (CommRingCat.of k))).FullSubcategory).obj.left.ringCatSheaf,
        isQuasicoherent_unit _⟩) he)

include h hP hT hc hg he in
/-- The pushforward of the kernel to the abelian variety is that of the structure sheaf in degree
`g` along the origin. -/
theorem exists_edge_pushforward_fst_poincare
    {R : (familyValue q (A ⊗ B) : SSet.{u + 1}) ⟶ familyValue q A}
    (hR : IsFamilyPushforward q (fst A B) R)
    {R' : (familyValue q (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) :
      SSet.{u + 1}) ⟶ familyValue q A} (hR' : IsFamilyPushforward q η[A] R') :
    ∃ a : SSet.Edge (R.app _ c) (R'.app _ e), InfinityCat.IsInvertibleEdge a := by
  obtain ⟨_, _⟩ := quasicompactSeparated_left (A ⊗ B)
  obtain ⟨_, _⟩ := quasicompactSeparated_left A
  obtain ⟨_, _⟩ := quasicompactSeparated_left
    (𝟙_ (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory)
  have : IsSeparated (fst A B).hom.left :=
    (quasiCompact_isSeparated_hom_left (fst A B)).2
  have : QuasiCompact (fst A B).hom.left := (quasiCompact_isSeparated_hom_left (fst A B)).1
  have : IsClosedImmersion (η[A]).hom.left := by
    have := A.property.2
    have : IsClosedImmersion ((η[A]).hom.left ≫ A.obj.hom) :=
      (Over.w (η[A]).hom).symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
    exact IsClosedImmersion.of_comp (η[A]).hom.left A.obj.hom
  let : HasDerivedCategory.{u + 1} (qcProp (A ⊗ B).obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp A.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨n, U, hU, hUc⟩ := exists_finite_affine_cover (A ⊗ B).obj.left
  have := quasiCompact_finsetInf_ι U hU
  have hUf := isAffineOpen_finsetInf_inf_preimage U (fst A B).hom.left hU
  obtain ⟨i⟩ := nonempty_derivedPushforward_fst_poincare_iso_of_eq P hP hT hg
    (hP.topologicalKrullDim_eq hT hg) (Z := (A ⊗ B).obj) rfl (fst A B).hom HEq.rfl hUf hUc hU
    ⟨P.bundle.1, P.bundle.2.isQuasicoherent⟩ HEq.rfl
  exact h.exists_edge_of_isSheafInDegree (Iso.refl _)
    (hR.isSheafInDegree_app h hUf hUc i hc)
    (hR'.isSheafInDegree_of_isAffineHom h
      (M := ⟨SheafOfModules.unit (𝟙_ (quasicompactSeparated
          (Spec (CommRingCat.of k))).FullSubcategory).obj.left.ringCatSheaf,
        isQuasicoherent_unit _⟩) he)

end SatakeTheory.RankOne.AlgebraicGeometry
