import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.FaithfulCovers

/-!
# Crystals that do not see the sign of the root

Let an involution act on the points of a prestack in groupoids, with a double cover. Maps between
crystals that the involution fixes are maps between their pullbacks to the double cover. So maps
between crystals on the affine Grassmannian at a point, on which the sign of the root acts
trivially, are maps on the points with their canonical roots, with any parameters.

## Main definitions and results

* `SatakeTheory.IsDoubleCover.bijective_map_hoPullback`: maps between fixed crystals.
* `SatakeTheory.MainEquivalence.timesCentre`: automorphisms of the first factor of a product.
* `SatakeTheory.MainEquivalence.bijective_map_canonicalFibreι`: points with canonical roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory InfinityCat
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj FiberProductPoint
  restrictPointsι)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow

namespace SatakeTheory

section Fixed

variable {A B : Type*} [Category* A] [Category* B]

/-- A functor that is bijective on the maps between two objects is so on the maps between isomorphic
ones. -/
theorem bijective_map_of_isos {F : A ⥤ B} {M N M' N' : A} (i : M ≅ M') (j : N ≅ N')
    (h : Function.Bijective (F.map : (M' ⟶ N') → _)) :
    Function.Bijective (F.map : (M ⟶ N) → _) := by
  have e : (F.map : (M ⟶ N) → _) =
      (Iso.homCongr (F.mapIso i) (F.mapIso j)).symm ∘ F.map ∘ Iso.homCongr i j :=
    funext fun f => by simp
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- An element of the centre that fixes an object fixes the isomorphic ones. -/
theorem catCenter_app_eq_id_of_iso {c : CatCenter A} {M N : A} (i : M ≅ N) (h : c.app N = 𝟙 N) :
    c.app M = 𝟙 M := by
  have e : i.hom ≫ c.app N = c.app M ≫ i.hom := c.naturality i.hom
  rw [h, Category.comp_id] at e
  rw [← cancel_mono i.hom, ← e, Category.id_comp]

end Fixed

variable {k : Type u} [Field k] [CharZero k]

/-- Pullbacks of crystals that an element of the centre fixes are fixed by the elements over it. -/
theorem hoCentre_app_hoPullback_eq_id {A B : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter} {γ : B.baseCenter}
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P)) {M : HoCrystals B}
    (hM : (B.hoCentre γ).app M = 𝟙 M) : (A.hoCentre β).app ((hoPullback F).obj M) = 𝟙 _ :=
  have := Prestack.quasicategory_qcoh A.deRham
  have := Prestack.quasicategory_qcoh B.deRham
  (sheafPullback_map_hoCentre_app F β γ h M).symm.trans
    ((congrArg (hoPullback F).map hM).trans ((hoPullback F).map_id M))

/-- Maps between crystals on the points with signs, on which signs act trivially, are maps between
their pullbacks to the points. -/
theorem bijective_map_hoPullback_withoutSigns {C : ClassicalPrestack k}
    {M N : HoCrystals (signedPoints C)}
    (hM : ((signedPoints C).hoCentre (signedCentre C)).app M = 𝟙 M)
    (hN : ((signedPoints C).hoCentre (signedCentre C)).app N = 𝟙 N) :
    Function.Bijective ((hoPullback (withoutSigns C)).map : (M ⟶ N) → _) := by
  have := Prestack.quasicategory_qcoh (signedPoints C).deRham
  have := Prestack.quasicategory_qcoh (squareRootGerbe (StackLine.trivial C)).deRham
  let e := StackLine.Iso.refl (StackLine.trivial C)
  let S := hoPullback (signedToGerbe e)
  have : S.IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_pullback_signedToGerbe e)
  have hS : S ⋙ hoPullback (withoutSigns C) = hoPullback (sqrtSection e) :=
    (hoPullback_comp _ _).trans (hoPullback_eq_of_toFunctor_eq (CategoryTheory.Functor.hext
      (fun _ => rfl) fun _ _ ψ => heq_of_eq (Category.comp_id ((sqrtSection e).map ψ))))
  have h {M : HoCrystals (signedPoints C)}
      (hM : ((signedPoints C).hoCentre (signedCentre C)).app M = 𝟙 M) :
      ((squareRootGerbe (StackLine.trivial C)).hoCentre (gerbeCentre _)).app (S.objPreimage M) =
        𝟙 _ := S.map_injective <|
    (sheafPullback_map_hoCentre_app (signedToGerbe e) (signedCentre C) (gerbeCentre _)
      (signedToGerbe_map_signedNeg e) _).trans
        ((catCenter_app_eq_id_of_iso (S.objObjPreimageIso M) hM).trans (S.map_id _).symm)
  refine bijective_map_of_isos (S.objObjPreimageIso M).symm (S.objObjPreimageIso N).symm ?_
  refine (Function.Bijective.of_comp_iff _
    ((Functor.FullyFaithful.ofFullyFaithful S).map_bijective (S.objPreimage M)
      (S.objPreimage N))).1 ?_
  have key : Function.Bijective ((hoPullback (sqrtSection e)).map :
      (S.objPreimage M ⟶ S.objPreimage N) → _) :=
    bijective_map_of_isEquivalence_ι_comp (isEquivalence_plus_sqrtSection e) (h hM) (h hN)
  rw [← hS] at key
  exact key

variable {Q : ClassicalPrestack k}

/-- **Maps between crystals that an involution fixes** are maps between their pullbacks to a double
cover. -/
theorem IsDoubleCover.bijective_map_hoPullback {β : Q.baseCenter} (hβ : β * β = 1)
    {F : Q.obj ⥤ Type u} (hF : IsDoubleCover β F) {M N : HoCrystals Q}
    (hM : (Q.hoCentre β).app M = 𝟙 M) (hN : (Q.hoCentre β).app N = 𝟙 N) :
    Function.Bijective ((hoPullback (elementsProj Q F)).map : (M ⟶ N) → _) := by
  let C := elementsPrestack Q F
  let E := hoPullback (signedElements hβ F)
  have : E.IsEquivalence :=
    isEquivalence_hoFunctor_map (hF.isEquivalence_dmodPullback_signedElements hβ)
  have hE : E ⋙ hoPullback (withoutSigns C) = hoPullback (elementsProj Q F) :=
    (hoPullback_comp _ _).trans (hoPullback_eq_of_toFunctor_eq (CategoryTheory.Functor.hext
      (fun _ => rfl) fun _ _ ψ => heq_of_eq (signed_one hβ ψ.1)))
  have h {M : HoCrystals Q} (hM : (Q.hoCentre β).app M = 𝟙 M) :=
    hoCentre_app_hoPullback_eq_id (signedElements hβ F) (β := signedCentre C)
      (fun a => Category.id_comp (β.1.app a.1.1)) hM
  rw [← hE]
  exact (bijective_map_hoPullback_withoutSigns (h hM) (h hN)).comp
    ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective M N)

/-- Maps between crystals that an involution fixes are seen on points with an element of a double
cover. -/
theorem IsSignCover.bijective_map_hoPullback {C : ClassicalPrestack k} {β : Q.baseCenter}
    {F : Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory} {s : ∀ c, F.obj (κ.obj c)}
    (hF : IsSignCover (fun _ : Unit => β) (fun _ => F) κ fun _ => s) {M N : HoCrystals Q}
    (hM : (Q.hoCentre β).app M = 𝟙 M) (hN : (Q.hoCentre β).app N = 𝟙 N) :
    Function.Bijective ((hoPullback κ).map : (M ⟶ N) → _) := by
  have : IsEmpty {j : Unit // j ≠ ()} := ⟨fun j => j.2 rfl⟩
  have := (hF.elements ()).isEquivalence_of_isEmpty
  have e : hoPullback (elementsProj Q F) ⋙ hoPullback (toElements hF ()) = hoPullback κ :=
    hoPullback_comp _ _
  rw [← e]
  exact ((Functor.FullyFaithful.ofFullyFaithful (hoPullback (toElements hF ()))).map_bijective
    _ _).comp ((hF.isDoubleCover ()).bijective_map_hoPullback (hF.mul_self ()) hM hN)

namespace MainEquivalence

section Products

variable {A : ClassicalPrestack k}

/-- Automorphisms of all points of a prestack act on its products with another. -/
def timesCentre (β : A.baseCenter) (Z : ClassicalPrestack k) : (A.prod Z).baseCenter :=
  ⟨{ app P := ⟨β.1.app P.fst, 𝟙 P.snd, (congrArg (· ≫ P.iso.hom) (β.2 P.fst)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (P.iso.hom ≫ ·) (Z.p.map_id P.snd).symm)))⟩
     naturality _ _ m := FiberProductPoint.Hom.ext (β.1.naturality m.fst)
       ((Category.comp_id m.snd).trans (Category.id_comp m.snd).symm) }, fun P => β.2 P.fst⟩

omit [CharZero k] in
theorem timesCentre_mul_self {β : A.baseCenter} (hβ : β * β = 1) (Z : ClassicalPrestack k) :
    timesCentre β Z * timesCentre β Z = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => FiberProductPoint.Hom.ext
    (congrArg (fun γ : A.baseCenter => γ.1.app P.fst) hβ) (Category.comp_id (𝟙 P.snd))))

omit [CharZero k] in
/-- The elements of a double cover, with parameters, are a double cover. -/
theorem isSignCover_timesMap {β : A.baseCenter} (hβ : β * β = 1) {F : A.obj ⥤ Type u}
    (Z : ClassicalPrestack k)
    (hF : IsDoubleCover (timesCentre β Z) ((prodFst A Z).toFunctor ⋙ F)) :
    IsSignCover (fun _ : Unit => timesCentre β Z) (fun _ => (prodFst A Z).toFunctor ⋙ F)
      (timesMap (elementsProj A F) Z) fun _ P => P.fst.2 where
  mul_self _ := timesCentre_mul_self hβ Z
  isDoubleCover _ := hF
  map_eq h := (h rfl).elim
  map_section ψ _ := ψ.fst.2
  existsUnique_map {c d} φ h := by
    let χ : c.fst ⟶ d.fst := CategoryOfElements.homMk _ _ φ.fst (h ())
    obtain ⟨m, h₁, h₂⟩ := exists_prod_hom_of_isHomLift (A.p.map φ.fst) χ φ.snd
      (IsHomLift.map (elementsPrestack A F).p χ) (FiberProductPoint.isHomLift_snd φ)
    exact ⟨m, FiberProductPoint.Hom.ext (congrArg Subtype.val h₁) h₂, fun ψ hψ =>
      FiberProductPoint.Hom.ext (CategoryOfElements.ext _ _ _ ((congrArg
        FiberProductPoint.Hom.fst hψ).trans (congrArg Subtype.val h₁).symm))
          ((congrArg FiberProductPoint.Hom.snd hψ).trans h₂.symm)⟩
  exists_map y t := by
    let c : ((elementsPrestack A F).prod Z).obj := ⟨⟨y.fst, t ()⟩, y.snd, y.iso, y.isHomLift⟩
    obtain ⟨m, h₁, -⟩ := exists_prod_hom_of_isHomLift (P := (timesMap (elementsProj A F) Z).obj c)
      (Q := y) (𝟙 (A.p.obj y.fst)) (𝟙 y.fst) (𝟙 y.snd) (IsHomLift.id rfl) (IsHomLift.id y.base_eq)
    exact ⟨c, m, fun _ => (congrArg (fun f => F.map f (t ())) h₁).trans
      (Functor.map_id_apply F y.fst (t ()))⟩

end Products

section Canonical

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X} {Z V V' : ClassicalPrestack k}

/-- **Crystals without sign are seen on the points with canonical roots.** -/
theorem bijective_map_canonicalFibreι
    (G : ((grassmannianGerbeAt (H := H) x).prod Z).toBasedCategory ⥤ᵇ V.toBasedCategory)
    (G' : ((grassmannianGerbeAt (H := H) x).prod Z).toBasedCategory ⥤ᵇ V'.toBasedCategory)
    (hG : ∀ (a : ((grassmannianGerbeAt (H := H) x).prod Z).obj) (φ : a ⟶ a),
      φ.fst = (pointSign x).1.app a.fst → φ.snd = 𝟙 a.snd → G.map φ = 𝟙 _)
    (hG' : ∀ (a : ((grassmannianGerbeAt (H := H) x).prod Z).obj) (φ : a ⟶ a),
      φ.fst = (pointSign x).1.app a.fst → φ.snd = 𝟙 a.snd → G'.map φ = 𝟙 _)
    (M : HoCrystals V) (N : HoCrystals V') :
    Function.Bijective ((hoPullback (timesMap (canonicalFibreι hH 𝒜 F x) Z)).map :
      ((hoPullback G).obj M ⟶ (hoPullback G').obj N) → _) := by
  let β := restrictCentre (isChartedAt.map (𝒜 := 𝒜) (F := F) hH) (pointSign x)
  have hβ : β * β = 1 := (map_mul _ _ _).symm.trans
    ((congrArg _ (pointSign_mul_self x)).trans (map_one _))
  let R := timesMap (restrictPointsι (grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x)
    (isChartedAt.map hH)) Z
  have : (hoPullback R).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_timesMap_of_reached _
      (fun z z' _ _ => (isChartedAt 𝒜 F x).fullyFaithfulι.map_bijective z z')
      (fun a _ p => by
        obtain ⟨b, m, hb, hm, hp⟩ := holdsSmoothLocally_isChartedAt (𝒜 := 𝒜) (F := F) hH a p
        exact ⟨b, m, ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩, hm, hp⟩) Z)
  have hcover := isSignCover_timesMap hβ (F := canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (chartedRoots hH 𝒜 F x) fun a => a.property) Z (isDoubleCover_canonicalRoots hH
      (spinorRootChain hH 𝒜 F) ((prodFst _ Z).toFunctor ⋙ chartedRoots hH 𝒜 F x)
        (fun a => a.fst.property) (Iso.refl _) (β := timesCentre β Z)
          fun a => isNegation_grassmannianSign a.fst.obj.obj)
  have hfix {V : ClassicalPrestack k}
      {G : ((grassmannianGerbeAt (H := H) x).prod Z).toBasedCategory ⥤ᵇ V.toBasedCategory}
      (hG : ∀ (a : ((grassmannianGerbeAt (H := H) x).prod Z).obj) (φ : a ⟶ a),
        φ.fst = (pointSign x).1.app a.fst → φ.snd = 𝟙 a.snd → G.map φ = 𝟙 _) (M : HoCrystals V) :=
    hoCentre_app_hoPullback_eq_id R (β := timesCentre β Z) (γ := timesCentre (pointSign x) Z)
      (fun _ => rfl) (hoCentre_app_hoPullback_eq_id G (γ := 1) (fun a => hG _ _ rfl rfl)
        (congrArg (fun c : CatCenter _ => c.app M) (map_one V.hoCentre)))
  have e : hoPullback R ⋙ hoPullback (timesMap (elementsProj _ _) Z) =
      hoPullback (timesMap (canonicalFibreι hH 𝒜 F x) Z) :=
    (hoPullback_comp _ _).trans (hoPullback_eq_of_toFunctor_eq rfl)
  rw [← e]
  exact (hcover.bijective_map_hoPullback (hfix hG M) (hfix hG' N)).comp
    ((Functor.FullyFaithful.ofFullyFaithful (hoPullback R)).map_bijective _ _)

end Canonical

end MainEquivalence

end SatakeTheory

end
