import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.IdealOffPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasTranslation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DegreeEquivalence

/-!
# Multiplicative bundles on the Picard stack along a punctured curve

On the curve without the point `p` the family `y ↦ O(y)` is the tensor product of the family of
the Jacobian at `y ↦ O(y - p)`, trivial along `p`, and the constant family `O(p)`.  So a
multiplicative line bundle on `Q × Pic_dR` trivial at `O(p)` takes the same values on both.

See more: Milne, *Jacobian varieties*, §2.

## Main results

* `LanglandsSpectral.RK1.along_comp_curveMap`: the universal bundle along the curve.
* `LanglandsSpectral.RK1.pullbackClass_punctured_eq`: the two restrictions of the bundle.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands ClassicalLanglands.Picard LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul along_one)
open SatakeTheory.RankOne.AlgebraicGeometry.Autoduality (graphIdealClass along_graphIdealClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DivisionRing.toRatAlgebra DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Homotopy

variable {S : Prestack k} {Y W : ClassicalPrestack k}

/-- Isomorphic maps of prestacks in groupoids give equal classes on a product. -/
theorem pullbackClass_prodMap_eq_of_natTrans {F G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (α : F ⟶ G) (T : (Prestack.QCoh (Prestack.prod S Y.deRham) : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F)) (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G)) (sheafClass T) := by
  let P := Prestack.prod S W.deRham
  let h : P ⟶ S := Prestack.prod.fst S W.deRham
  let t : P ⟶ W.deRham := Prestack.prod.snd S W.deRham
  let H := Prestack.Hom.points t ▷ Δ[1] ≫ ClassicalPrestack.deRhamHomotopy α
  have hH : H ≫ Y.deRham.proj = fst _ _ ≫ P.proj := by
    rw [Category.assoc, ClassicalPrestack.deRhamHomotopy_proj, whiskerRight_fst_assoc,
      Prestack.Hom.points_proj]
  have hl : (fst P.points Δ[1] ≫ Prestack.Hom.points h) ≫ S.proj = H ≫ Y.deRham.proj :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj h))).trans hH.symm
  have e : ∀ (ι : P.points ⟶ P.points ⊗ Δ[1]) (ι' : W.deRham.points ⟶ W.deRham.points ⊗ Δ[1])
      (_ : ι ≫ fst _ _ = 𝟙 _)
      (_ : ι ≫ Prestack.Hom.points t ▷ Δ[1] = Prestack.Hom.points t ≫ ι')
      (K : W.toBasedCategory ⥤ᵇ Y.toBasedCategory)
      (_ : ι' ≫ ClassicalPrestack.deRhamHomotopy α =
        Prestack.Hom.points (ClassicalPrestack.deRhamMap K)),
      ι ≫ pullback.lift (fst _ _ ≫ Prestack.Hom.points h) H hl =
        Prestack.Hom.points (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap K)) := by
    intro ι ι' hι hnat K hK
    rw [show Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap K) =
      Prestack.prod.lift h (t ≫ ClassicalPrestack.deRhamMap K) from Prestack.prod.hom_ext
        (by rw [Prestack.prod.map_fst, Prestack.prod.lift_fst, Category.comp_id])
        (by rw [Prestack.prod.map_snd, Prestack.prod.lift_snd])]
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (ι ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      rw [reassoc_of% hι]
      exact (pullback.lift_fst _ _ _).symm
    · refine (((Category.assoc _ _ _).trans (congrArg (ι ≫ ·) (pullback.lift_snd _ _ _))).trans
        ?_).trans (pullback.lift_snd _ _ _).symm
      rw [reassoc_of% hnat, hK]
      rfl
  obtain ⟨i⟩ := Prestack.nonempty_iso_underlyingPullback_of_homotopy _
    ((pullback.lift_snd_assoc _ _ _ _).trans hH)
    (e ι₀ ι₀ (by simp) (ι₀_comp _).symm F (ClassicalPrestack.ι₀_deRhamHomotopy α))
    (e ι₁ ι₁ (by simp) (ι₁_comp _).symm G (ClassicalPrestack.ι₁_deRhamHomotopy α)) T
  rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass]
  exact Prestack.sheafClass_eq_iff.2 ⟨i⟩

omit [CharZero k] in
/-- A multiplicative bundle takes products to products. -/
theorem pullbackClass_comp_of_isMultiplicativeBundle [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {T : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hT : IsMultiplicativeBundle m T) {V : ClassicalPrestack k}
    (P : V.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory) :
    pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (P.comp m)))
        (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 S)
          (ClassicalPrestack.deRhamMap (P.comp (picardSquareFst X)))) (sheafClass T) *
        pullbackClass (Prestack.prod.map (𝟙 S)
          (ClassicalPrestack.deRhamMap (P.comp (picardSquareSnd X)))) (sheafClass T) := by
  have h : ∀ G : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (P.comp G)))
          (sheafClass T) =
        pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap P))
          (sheafClass (pullAlong G T)) := fun G => by
    rw [← Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_pullbackClass,
      Prestack.prod.map_map, Category.id_comp, ClassicalPrestack.deRhamMap_comp]
  rw [h, h, h, ← map_mul]
  exact congrArg _ (Prestack.sheafClass_eq_mul_iff.2
    ((isMultiplicativeBundle_iff (Prestack.isSymmetricMonoidal_qcoh _)).1 hT))

end Homotopy

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

omit [CharZero k] in
/-- The ideal of the graph of a point avoiding `p` is trivial along `p`. -/
theorem along_sectionAlong_graphIdealClass {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X)
    (hy : p.left.base (IsLocalRing.closedPoint k) ∉ Set.range y.left.base) :
    along (sectionAlong p S) (graphIdealClass y) = 1 := by
  let i := (lift y (𝟙 S)).left
  let σ := (sectionAlong p S).left
  have hi : IsClosedImmersion i := by
    have : IsSeparated (snd X S).left := inferInstanceAs (IsSeparated (pullback.snd X.hom S.hom))
    have : IsClosedImmersion (i ≫ (snd X S).left) := by
      rw [← Over.comp_left, lift_snd]
      exact inferInstanceAs (IsClosedImmersion (𝟙 S.left))
    exact IsClosedImmersion.of_comp i (snd X S).left
  let V : (X ⊗ S).left.Opens :=
    ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hσ : Set.range σ.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    have e₁ : i ≫ (fst X S).left = y.left := by rw [← Over.comp_left, lift_fst]
    have e₂ : σ ≫ (fst X S).left = (toUnit S).left ≫ p.left := by
      rw [← Over.comp_left, ← Over.comp_left, sectionAlong, lift_fst]
    exact hy ⟨s', ((congrArg (fun q => q.base s') e₁).symm.trans
      ((congrArg (fst X S).left.base h).trans (congrArg (fun q => q.base s) e₂))).trans
        (congrArg p.left.base (Subsingleton.elim (α := PrimeSpectrum k) _ _))⟩
  have := isIso_pullback_idealModuleι (i := i) (g := V.ι) fun s hs => by
    rw [Scheme.Opens.range_ι] at hs
    exact hs ⟨s, rfl⟩
  let e : (Scheme.Modules.pullback V.ι).obj (Scheme.Modules.idealModule i) ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf :=
    asIso ((Scheme.Modules.pullback V.ι).map (Scheme.Modules.idealModuleι i)) ≪≫
      Scheme.Modules.pullbackUnitIso _
  refine Scheme.LineClass.mk_eq_one_iff.2 ⟨(Scheme.Modules.pullbackCongr
    (IsOpenImmersion.lift_fac V.ι σ hσ).symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

omit [CharZero k] in
/-- The ideal of the graph of the constant point `p` is trivial along `p`. -/
theorem along_sectionAlong_graphIdealClass_const (S : Over (Spec (CommRingCat.of k))) :
    along (sectionAlong p S) (graphIdealClass (toUnit S ≫ p)) = 1 := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have h : sectionAlong p S ≫ X ◁ toUnit S = toUnit S ≫ sectionAlong p (𝟙_ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [sectionAlong]
  rw [← along_graphIdealClass, along_along, h, ← along_along,
    Scheme.LineClass.eq_one_of_subsingleton (along (sectionAlong p (𝟙_ _)) (graphIdealClass p)),
    along_one]

omit [CharZero k] in
/-- **The universal bundle at the image of a point avoiding `p`** is `O(y - p)`. -/
theorem along_comp_curveMap {A : Over (Spec (CommRingCat.of k))}
    {r : (picardDegreeFunctor p 0).RepresentableBy A} {L₀ : (X ⊗ A).left.LineBundle}
    (hL₀ : IsUniversal r L₀) {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X)
    (hy : p.left.base (IsLocalRing.closedPoint k) ∉ Set.range y.left.base) :
    along (X ◁ (y ≫ Autoduality.curveMap r)) (Scheme.LineClass.mk L₀.1 L₀.2) =
      (graphIdealClass y)⁻¹ * graphIdealClass (toUnit S ≫ p) := by
  have hd₁ : Autoduality.IsDegreeClass (graphIdealClass y)⁻¹ 1 := by
    simpa only [neg_neg] using (Autoduality.isDegreeClass_graphIdealClass y).inv
  have he : Autoduality.degreeShift p 1 (graphIdealClass y)⁻¹ =
      (graphIdealClass y)⁻¹ * graphIdealClass (toUnit S ≫ p) := by
    rw [Autoduality.degreeShift, zpow_one]
  obtain ⟨M, hM, e⟩ := Scheme.LineClass.mk_surjective
    ((graphIdealClass y)⁻¹ * graphIdealClass (toUnit S ≫ p))
  have hx : along (sectionAlong p S) (Scheme.LineClass.mk M hM) = 1 := by
    rw [e, along_mul, along_sectionAlong_graphIdealClass_const,
      show along (sectionAlong p S) (graphIdealClass y)⁻¹ =
        (along (sectionAlong p S) (graphIdealClass y))⁻¹ from
          map_inv (Scheme.LineClass.pullback _) _,
      along_sectionAlong_graphIdealClass p y hy, inv_one, mul_one]
  obtain ⟨ρ⟩ := Scheme.LineClass.mk_eq_one_iff.1 hx
  obtain ⟨τ⟩ := hL₀.trivial_along
  let U : RigidifiedLineBundle p A := ⟨L₀, τ⟩
  have hU : (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U :=
    hL₀.classOf_eq.symm.trans (classOf_bundle p (surjective_app_snd_left p) U)
  let R : RigidifiedLineBundle p S := ⟨⟨M, hM⟩, ρ⟩
  have hy' : (r.homEquiv (y ≫ Autoduality.curveMap r)).1 = Quotient.mk'' R := by
    rw [← Autoduality.degreePoint_eq_comp_curveMap r y hd₁ (inv_mul_cancel _)]
    refine (Autoduality.homEquiv_classPoint r _ _).trans ?_
    rw [he, ← e, Autoduality.rigidClass_mk]
    exact classOf_bundle p (surjective_app_snd_left p) R
  rw [UniversalClass.homEquiv_val r hU] at hy'
  obtain ⟨i, -⟩ := Quotient.exact (s := RigidifiedLineBundle.setoid p S) hy'
  exact (Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩).trans e

omit [CharZero k] in
/-- The punctured curve is affine. -/
theorem isAffine_of_range_eq_compl {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)
    [IsOpenImmersion j.left]
    (hj : Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ) :
    IsAffine U.left := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsClosedImmersion p.left := by
    have : IsClosedImmersion (p.left ≫ X.hom) := by
      rw [Over.w p]
      exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    exact IsClosedImmersion.of_comp p.left X.hom
  have hx : p.left.base (IsLocalRing.closedPoint k) ∈ closedPoints X.left := by
    rw [mem_closedPoints_iff, ← Set.image_singleton]
    exact p.left.isClosedEmbedding.isClosedMap _ (isClosed_singleton (X := PrimeSpectrum k))
  obtain ⟨V, hV, -, hVe⟩ := RankOne.exists_isAffineOpen_compl_singleton X.hom ⟨_, hx⟩
  have he : j.left.opensRange = V := TopologicalSpace.Opens.ext (hj.trans hVe.symm)
  have : IsAffine j.left.opensRange.toScheme := by rw [he]; exact hV
  exact IsAffine.of_isIso j.left.isoOpensRange.hom

omit [CharZero k] [IsAlgClosed k] in
/-- The ring of functions of an affine scheme is the first of its points. -/
theorem exists_isInitial_schemePrestack (U : Over (Spec (CommRingCat.of k))) [IsAffine U.left] :
    ∃ z : (schemePrestack U).obj, Nonempty (Limits.IsInitial z) := by
  let hT : IsAffineOpen (⊤ : U.left.Opens) := isAffineOpen_top _
  have : IsIso (SmoothCrystalsLight.openPoint hT).left := by
    change IsIso hT.fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  have : IsIso ((Over.forget _).map (SmoothCrystalsLight.openPoint hT)) := this
  have : IsIso (SmoothCrystalsLight.openPoint hT) :=
    isIso_of_reflects_iso (SmoothCrystalsLight.openPoint hT) (Over.forget _)
  refine ⟨⟨CommAlgCat.of k Γ(U.left, ⊤), SmoothCrystalsLight.openPoint hT⟩,
    ⟨Limits.IsInitial.ofUniqueHom
    (fun q => CategoryOfElements.homMk _ q
      (algSpec.fullyFaithful.preimage (q.2 ≫ inv (SmoothCrystalsLight.openPoint hT))).unop ?_) fun q
      m => ?_⟩⟩
  · change (algSpec (CommRingCat.of k)).map _ ≫ SmoothCrystalsLight.openPoint hT = q.2
    rw [Quiver.Hom.op_unop, algSpec.fullyFaithful.map_preimage, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  · refine CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj
      (algSpec.fullyFaithful.map_injective ((cancel_mono (SmoothCrystalsLight.openPoint hT)).1 ?_)))
    refine (m.2 : _ = q.2).trans ?_
    symm
    exact ((congrArg (· ≫ SmoothCrystalsLight.openPoint hT)
      (algSpec.fullyFaithful.map_preimage _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (q.2 ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _))))

omit [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Points with one class over one algebra are related by a morphism over the identity. -/
theorem exists_isHomLift_of_pointClass_eq {R : CommAlgCat.{u} k}
    {a b : (picardPrestack X).obj} (ha : (picardPrestack X).p.obj a = R)
    (hb : (picardPrestack X).p.obj b = R)
    (e : along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom ha).op) (pointClass a) =
      along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom hb).op) (pointClass b)) :
    ∃ α : a ⟶ b, (picardPrestack X).p.IsHomLift (𝟙 R) α := by
  obtain ⟨Ra, ca⟩ := a
  obtain ⟨Rb, cb⟩ := b
  obtain rfl : Ra = R := ha
  obtain rfl : Rb = Ra := hb
  have hid : (X ◁ (algSpec (CommRingCat.of k)).map (𝟙 Rb).op).left = 𝟙 _ :=
    (congrArg (fun g => (X ◁ g).left) ((algSpec (CommRingCat.of k)).map_id _)).trans
      (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id X _))
  have hsimp : ∀ c, along (X ◁ (algSpec (CommRingCat.of k)).map (𝟙 Rb).op) c = c := fun c =>
    (congrArg (fun g => Scheme.LineClass.pullback g c) hid).trans (Scheme.LineClass.pullback_id c)
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 ((hsimp _).symm.trans (e.trans (hsimp _)))
  let θ : ((picardPoints X).map (𝟙 Rb).toLoc).toFunctor.obj ca ⟶ cb :=
    ((picardPoints X).mapId ⟨Rb⟩).hom.toNatTrans.app ca ≫ { iso := InducedCategory.isoMk i }
  let α : (⟨Rb, ca⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨Rb, cb⟩ := ⟨𝟙 _, θ⟩
  exact ⟨α, IsHomLift.map (Pseudofunctor.Grothendieck.forget (picardPoints X)) α⟩

omit [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Families from an affine scheme with one class at its first point are isomorphic. -/
theorem nonempty_natTrans_of_classAt_eq {W : ClassicalPrestack k} {z : W.obj}
    (hz : Limits.IsInitial z) {F G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (h : RankOne.classAt F z = RankOne.classAt G z) : Nonempty (F ⟶ G) := by
  obtain ⟨α, hα⟩ := exists_isHomLift_of_pointClass_eq (F.w_obj z) (G.w_obj z) h
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial hz F G α

omit [CharZero k] in
/-- **On the punctured curve `O(y)` is `O(y - p) ⊗ O(p)`.** -/
theorem classAt_punctured_eq
    {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {L₀ : (X ⊗ A).left.LineBundle} (hL₀ : IsUniversal r L₀)
    {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)
    (hj : p.left.base (IsLocalRing.closedPoint k) ∉ Set.range j.left.base)
    (z : (schemePrestack U).obj) :
    RankOne.classAt ((ClassicalPrestack.prodLift
        ((schemePrestackMap (j ≫ Autoduality.curveMap r)).comp
          ((degreeAtlas L₀ hL₀.hasFibreDegree).comp (degreePieceι X 0)))
        ((schemePrestackMap (toUnit U)).comp ((schemePrestackMap p).comp f))).comp m) z =
      RankOne.classAt ((schemePrestackMap j).comp f) z := by
  let G : (schemePrestack U).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
    (schemePrestackMap (j ≫ Autoduality.curveMap r)).comp
      ((degreeAtlas L₀ hL₀.hasFibreDegree).comp (degreePieceι X 0))
  let F := (schemePrestackMap j).comp f
  let c := (schemePrestackMap (toUnit U)).comp ((schemePrestackMap p).comp f)
  let P := ClassicalPrestack.prodLift G c
  let y : (algSpec (CommRingCat.of k)).obj (op z.1) ⟶ X := z.2 ≫ j
  have hy : p.left.base (IsLocalRing.closedPoint k) ∉ Set.range y.left.base := by
    rintro ⟨s, hs⟩
    exact hj ⟨z.2.left.base s, hs⟩
  have hidR : ∀ {R : CommAlgCat.{u} k}
      (e : R = R) (c : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.LineClass),
      along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom e).op) c = c := fun e c => by
    refine (congrArg (fun g => Scheme.LineClass.pullback g c) ?_).trans
      (Scheme.LineClass.pullback_id c)
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
    rfl
  have hF : RankOne.classAt F z = (graphIdealClass y)⁻¹ :=
    (classAt_comp f (schemePrestackMap j) z).trans ((hidR rfl _).trans
      (classAt_abelJacobi hf ((schemePrestackMap j).obj z)))
  have hc : RankOne.classAt c z = (graphIdealClass (toUnit _ ≫ p))⁻¹ := by
    refine (classAt_comp _ (schemePrestackMap (toUnit U)) z).trans ((hidR rfl _).trans
      ((classAt_comp f (schemePrestackMap p) _).trans ((hidR rfl _).trans
        ((classAt_abelJacobi hf _).trans (congrArg (fun t => (graphIdealClass t)⁻¹) ?_)))))
    exact congrArg (· ≫ p) (toUnit_unique (z.2 ≫ toUnit U) (toUnit _))
  have hG : RankOne.classAt G z = (graphIdealClass y)⁻¹ * graphIdealClass (toUnit _ ≫ p) := by
    refine Eq.trans ?_ (along_comp_curveMap p hL₀ y hy)
    refine (classAt_comp _ (schemePrestackMap (j ≫ Autoduality.curveMap r)) z).trans
      ((hidR rfl _).trans ?_)
    rw [show y ≫ Autoduality.curveMap r = z.2 ≫ j ≫ Autoduality.curveMap r from
      Category.assoc _ _ _]
    exact hidR rfl _
  show RankOne.classAt (P.comp m) z = RankOne.classAt F z
  rw [classAt_comp, classAt_tensor hm, along_mul, ← classAt_comp, ← classAt_comp,
    show P.comp (picardSquareFst X) = G from ClassicalPrestack.prodLift_comp_fiberProductFst _ _,
    show P.comp (picardSquareSnd X) = c from ClassicalPrestack.prodLift_comp_fiberProductSnd _ _,
    hG, hc, hF]
  exact mul_inv_cancel_right _ _

omit [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A factor of class one does not change the values of a multiplicative bundle. -/
theorem pullbackClass_eq_of_prodLift [CharZero k] {S : Prestack k}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {T : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hT : IsMultiplicativeBundle m T) {V : ClassicalPrestack k}
    {G c F : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (α : (ClassicalPrestack.prodLift G c).comp m ⟶ F)
    (hc : pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap c))
      (sheafClass T) = 1) :
    pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G)) (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F)) (sheafClass T) := by
  have h := (pullbackClass_comp_of_isMultiplicativeBundle hT
    (ClassicalPrestack.prodLift G c)).symm.trans (pullbackClass_prodMap_eq_of_natTrans α T)
  rw [show (ClassicalPrestack.prodLift G c).comp (picardSquareFst X) = G from
      ClassicalPrestack.prodLift_comp_fiberProductFst _ _,
    show (ClassicalPrestack.prodLift G c).comp (picardSquareSnd X) = c from
      ClassicalPrestack.prodLift_comp_fiberProductSnd _ _, hc, mul_one] at h
  exact h

omit [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The de Rham map of a map of schemes followed by a morphism. -/
theorem deRhamMap_schemePrestackMap_comp {V W : Over (Spec (CommRingCat.of k))} (g : V ⟶ W)
    {Y : ClassicalPrestack k} (F : (schemePrestack W).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ClassicalPrestack.deRhamMap ((schemePrestackMap g).comp F) =
      pointsDeRhamMap g ≫ (ClassicalPrestack.deRhamMap F : pointsDeRham W ⟶ _) :=
  ClassicalPrestack.deRhamMap_comp _ _

omit [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A family through the point of the base is constant. -/
theorem prodMap_deRhamMap_toUnit {U : Over (Spec (CommRingCat.of k))} (Q : Prestack k)
    {Y : ClassicalPrestack k}
    (g : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      Y.toBasedCategory) :
    Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap ((schemePrestackMap
        (show U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) from toUnit U)).comp g)) =
      Prestack.prod.fst Q (schemePrestack U : ClassicalPrestack k).deRham ≫
        Prestack.prod.lift (𝟙 Q) (Prestack.toPoint Q ≫ BasePoint.baseSection k ≫
          ClassicalPrestack.deRhamMap g) := by
  refine Prestack.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Prestack.prod.map_fst, Prestack.prod.lift_fst]
  · rw [Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd,
      ClassicalPrestack.deRhamMap_comp]
    simp only [← Category.assoc]
    exact congrArg (· ≫ ClassicalPrestack.deRhamMap g) (schemeDeRham_point_hom_ext _ _)

/-- **A multiplicative bundle trivial at `O(p)` restricts alike along both families of the
punctured curve.** -/
theorem pullbackClass_punctured_eq
    {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {L₀ : (X ⊗ A).left.LineBundle} (hL₀ : IsUniversal r L₀)
    {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ X) [IsOpenImmersion j.left]
    (hj : Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ)
    (Q : Prestack k)
    (T : (Prestack.QCoh (Prestack.prod Q (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌)
    (hTm : IsMultiplicativeBundle m T)
    (hT1 : pullbackClass (Prestack.prod.lift (𝟙 Q) (Prestack.toPoint Q ≫
          (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap p)) ≫
            ClassicalPrestack.deRhamMap f)) (sheafClass T) = 1) :
    pullbackClass (Prestack.prod.map (𝟙 Q)
        (pointsDeRhamMap (j ≫ Autoduality.curveMap r) ≫
          (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
            pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))
        (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 Q)
        (pointsDeRhamMap j ≫ (ClassicalPrestack.deRhamMap f : pointsDeRham X ⟶ _)))
        (sheafClass T) := by
  have := isAffine_of_range_eq_compl p j hj
  obtain ⟨z, ⟨hz⟩⟩ := exists_isInitial_schemePrestack U
  obtain ⟨α⟩ := nonempty_natTrans_of_classAt_eq hz
    (classAt_punctured_eq p r hf hm hL₀ j (by rw [hj]; exact fun h => h rfl) z)
  have hc : pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
      ((schemePrestackMap (show U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) from toUnit U)).comp
        ((schemePrestackMap p).comp f)))) (sheafClass T) = 1 := by
    rw [prodMap_deRhamMap_toUnit, ← Prestack.pullbackClass_pullbackClass,
      ClassicalPrestack.deRhamMap_comp]
    refine (congrArg _ (Eq.trans ?_ hT1)).trans (map_one _)
    simp only [Category.assoc]
  have h := pullbackClass_eq_of_prodLift hTm α hc
  have e₁ : ClassicalPrestack.deRhamMap
      ((schemePrestackMap (j ≫ Autoduality.curveMap r)).comp
        ((degreeAtlas L₀ hL₀.hasFibreDegree).comp (degreePieceι X 0))) =
      pointsDeRhamMap (j ≫ Autoduality.curveMap r) ≫
        (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0) :=
    (deRhamMap_schemePrestackMap_comp _ _).trans
      (congrArg (pointsDeRhamMap (j ≫ Autoduality.curveMap r) ≫ ·)
        (ClassicalPrestack.deRhamMap_comp _ _))
  have e₂ : ClassicalPrestack.deRhamMap ((schemePrestackMap j).comp f) =
      pointsDeRhamMap j ≫ (ClassicalPrestack.deRhamMap f : pointsDeRham X ⟶ _) :=
    deRhamMap_schemePrestackMap_comp _ _
  rw [← e₁, ← e₂]
  exact h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
