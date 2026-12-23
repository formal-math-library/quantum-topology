import Canon.Lemmas.MainEquivalence.Nilpotency.CoadjointMaps
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PointVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionColumns

/-!
# Nilpotent sections have nilpotent columns

Let `u` be a section, over a prestack, of the sheaf of the coadjoint representation that a map to a
classifying stack gives.  It acts on the sheaf of a representation.  If this action is nilpotent at
a point, then the column of `u` at a point of the torsor there is a nilpotent vector.

## Main results

* `SatakeTheory.MainEquivalence.IsRealisation.exists_vector_of_section`: the vector of a section.
* `SatakeTheory.MainEquivalence.IsRealisation.isNilpotentCoadjoint_column`: nilpotent columns.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.PerfectStacks
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors HopfAlgebra LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open Functor.LaxMonoidal (ε μ)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Functors

variable {B C D : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] {W : B ⥤ C} [W.LaxMonoidal] {N V V' : B}

/-- The map of a multiple of a section. -/
theorem sectionMap_unit_comp (a : End (𝟙_ C)) (s : 𝟙_ C ⟶ W.obj N) (t : N ⊗ V ⟶ V') :
    sectionMap (a ≫ s) t = unitScalar a (W.obj V) ≫ sectionMap s t := by
  simp only [sectionMap, unitScalar, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- The image of a multiple of a section acts nilpotently if that of the section does. -/
theorem isNilpotent_sectionMap_map [Preadditive D] {F : C ⥤ D} [F.LaxMonoidal] {W' : B ⥤ D}
    [W'.LaxMonoidal] (e : W ⋙ F ≅ W') [NatTrans.IsMonoidal e.hom] (a : End (𝟙_ C))
    {s : 𝟙_ C ⟶ W.obj N} {t : N ⊗ V ⟶ V}
    (h : IsNilpotent (show End (F.obj (W.obj V)) from F.map (sectionMap s t))) :
    IsNilpotent (show End (W'.obj V) from
      sectionMap ((ε F ≫ F.map (a ≫ s)) ≫ e.hom.app N) t) := by
  let f : End (F.obj (W.obj V)) := F.map (sectionMap s t)
  let r : End (F.obj (W.obj V)) := F.map (unitScalar a (W.obj V))
  have h₁ : Commute f r := (F.map_comp _ _).symm.trans
    ((congrArg F.map (comp_unitScalar a (sectionMap s t)).symm).trans (F.map_comp _ _))
  obtain ⟨n, hn⟩ := h₁.isNilpotent_mul_right h
  have h₂ : f * r = F.map (sectionMap (a ≫ s) t) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (sectionMap_unit_comp a s t).symm)
  have h₃ : (f * r) ≫ e.hom.app V =
      e.hom.app V ≫ sectionMap ((ε F ≫ F.map (a ≫ s)) ≫ e.hom.app N) t :=
    (congrArg (· ≫ e.hom.app V) (h₂.trans (map_sectionMap _ t F))).trans
      (sectionMap_comp_app _ t e.hom)
  refine ⟨n, (cancel_epi (e.hom.app V)).1 ((IntegralRep.pow_comp_eq h₃ n).symm.trans ?_)⟩
  rw [hn, Limits.zero_comp, Limits.comp_zero]

end Functors

/-- Combinations of coadjoint vectors that are images of a nilpotent vector are nilpotent. -/
theorem isNilpotentCoadjoint_sum {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ} (b : Fin n → Module.Dual k (PointDerivation k H))
    {a : Fin n → k} {l : Module.Dual k (PointDerivation k H)}
    (hl : IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] l))
    (e : coadjointComodule k H ⟶ coadjointComodule k H)
    (he : ∑ j, a j • b j = (show Module.Dual k (PointDerivation k H) →ₗ[k]
      Module.Dual k (PointDerivation k H) from FDComod.Hom.toLinearMap e) l) :
    IsNilpotentCoadjoint (∑ j, a j ⊗ₜ[k] b j) := by
  have h := isNilpotentCoadjoint_lTensor e hl
  rw [LinearMap.lTensor_tmul, ← he, TensorProduct.tmul_sum] at h
  refine (congrArg IsNilpotentCoadjoint (Finset.sum_congr rfl fun j _ => ?_)).mp h
  rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y Z : Prestack k}
  {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {η : classifyingPoints k H ⟶ Z.obj}
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})} (hG : IsRealisation η G)
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
  (hψ : AreNaturallyEquivalentOver Z.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  (ht : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left t)
  {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
  {x : point k ⟶ Y} {g : Y ⟶ Z} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (d : Edge ((dgPointsMap x).app _ z) w) {T : LocallyTrivialTorsor k H} (o : T.torsor.A →ₐ[k] k)
  {w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hw : (dgPointsMap g).app _ w = w')
  (c : (HomotopyCategory.mk w' : ((truncation 2).obj
    (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶
      HomotopyCategory.mk (t.app (op ⦋0⦌) (nerveEquiv.symm T)))

include hψ ht hz d in
/-- **The vector of a section** of the sheaf of a representation at a point. -/
theorem IsRealisation.exists_vector_of_section {V : FDComod.{u, u} k H}
    (u : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm g).obj (hG.sheaves.obj V))
    (j : (toColours hm Y).obj (unitObject Y) ≅ 𝟙_ _) :
    ∃ l : V, (∀ {W : FDComod.{u, u} k H} {f : V ⊗ W ⟶ W},
      IsNilpotent (show End ((pullbackColourMap hm x).obj
        ((hG.sheaves ⋙ pullbackColourMap hm g).obj W)) from (pullbackColourMap hm x).map
          (sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm g) u f)) →
        IsNilpotent (FDComod.Hom.toLinearMap f ∘ₗ TensorProduct.mk k V W l : Module.End k W)) ∧
      ∀ {n : ℕ} (b : Module.Basis (Fin n) k V) {K : StableHomotopy (isStableCategory_qcoh Z)}
        (i : (toColours hm Z).obj K ≅ hG.sheaves.obj V)
        (τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b)), ∃ e : V ⟶ V,
          ∑ j', o ((sectionColumn g K hw ((sheafPointHomology K.as.as).map c ≫ τ.hom.app T)
            (vectorSection hm g j i u)).1 j') • b j' = FDComod.Hom.toLinearMap e l := by
  subst hw
  have := quasicategory_dgPoints Z
  obtain ⟨c', hc'⟩ : ∃ c' : Edge ((dgPointsMap (x ≫ g)).app _ z)
      (t.app (op ⦋0⦌) (nerveEquiv.symm T)), HomotopyCategory.homMk c'.toTruncated =
        HomotopyCategory.homMk (d.map (dgPointsMap g)).toTruncated ≫ c :=
    TwoCells.exists_homMk_eq _
  obtain ⟨j₀, hj₀⟩ := exists_vectorSection hm x g
  let u' := (j₀.inv ≫ j.hom) ≫ u
  obtain ⟨l, hl, hl'⟩ := hG.exists_vector hψ ht hz o c' (vectorAt (colourPullbacks hm) x u')
  refine ⟨l, fun {W f} h => hl ?_, fun {n} b {K} i τ => ?_⟩
  · let E := Functor.associator hG.sheaves (pullbackColourMap hm g) (pullbackColourMap hm x) ≪≫
      Functor.isoWhiskerLeft hG.sheaves (colourComp hm x g)
    have : NatTrans.IsMonoidal E.hom := inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (colourComp hm x g).hom))
    have h₁ := isNilpotent_sectionMap_map E (j₀.inv ≫ j.hom) h
    have h₂ : (ε (pullbackColourMap hm x) ≫ (pullbackColourMap hm x).map u') ≫ E.hom.app V =
        vectorAt (colourPullbacks hm) x u' :=
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _)
    rw [← h₂]
    exact h₁
  · obtain ⟨e, he⟩ := hl' b i τ
    refine ⟨e, Eq.trans (Finset.sum_congr rfl fun j' _ => ?_) he⟩
    have h₁ : vectorSection hm g j i u = vectorSection hm g j₀ i u' := by
      simp only [vectorSection, u', Category.assoc, Iso.hom_inv_id_assoc]
    have h₂ : sheafValueMap K c' = sheafValueMap K (d.map (dgPointsMap g)) ≫
        (sheafPointHomology K.as.as).map c :=
      (congrArg (sheafPointHomology K.as.as).map hc').trans (Functor.map_comp _ _ _)
    have h₃ : (sheafValueMap K c').map ((eqToHom (sheafValue_pullback (x ≫ g) K z)).map
        (sectionValue _ z (pointVector hm i (vectorAt (colourPullbacks hm) x u')))) =
        ((sheafPointHomology K.as.as).map c).map ((eqToHom (sheafValue_pullback g K w)).map
          (sectionValue _ w (vectorSection hm g j i u))) := by
      rw [h₁, hj₀, h₂]
      exact congrArg ((sheafPointHomology K.as.as).map c).map
        (sheafValueMap_pullSection d (vectorSection hm g j₀ i u'))
    exact congrArg (fun m => o ((elementColumn (τ.hom.app T) m).1 j') • b j') h₃.symm

include hψ ht hz d in
/-- **Sections that act nilpotently at a point have nilpotent columns** there. -/
theorem IsRealisation.isNilpotentCoadjoint_column [IsAlgClosed k] {W : FDComod.{u, u} k H}
    {f : coadjointComodule k H ⊗ W ⟶ W}
    (hf : ∀ l : Module.Dual k (PointDerivation k H),
      IsNilpotent (FDComod.Hom.toLinearMap f ∘ₗ TensorProduct.mk k _ W l : Module.End k W) →
        IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] l))
    {u : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm g).obj
      (hG.sheaves.obj (coadjointComodule k H))}
    (hu : IsNilpotent (show End ((pullbackColourMap hm x).obj
      ((hG.sheaves ⋙ pullbackColourMap hm g).obj W)) from (pullbackColourMap hm x).map
        (sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm g) u f)))
    (j : (toColours hm Y).obj (unitObject Y) ≅ 𝟙_ _) {n : ℕ}
    (b : Module.Basis (Fin n) k (coadjointComodule k H))
    {K : StableHomotopy (isStableCategory_qcoh Z)}
    (i : (toColours hm Z).obj K ≅ hG.sheaves.obj (coadjointComodule k H))
    (τ : nerveModules K.as.as t ≅ torsorColumns ((coadjointComodule k H).coeff b)) :
    IsNilpotentCoadjoint (∑ j', o ((sectionColumn g K hw ((sheafPointHomology K.as.as).map c ≫
      τ.hom.app T) (vectorSection hm g j i u)).1 j') ⊗ₜ[k] b j') := by
  obtain ⟨l, hl, hl'⟩ := hG.exists_vector_of_section hψ ht hz d o hw c u j
  obtain ⟨e, he⟩ := hl' b i τ
  exact isNilpotentCoadjoint_sum b (hf l (hl hu)) e he

end SatakeTheory.MainEquivalence

end
