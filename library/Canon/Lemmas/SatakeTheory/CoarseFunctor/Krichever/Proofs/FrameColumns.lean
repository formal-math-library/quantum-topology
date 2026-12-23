import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OriginColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorSections

/-!
# Columns of the vectors of a representation at a frame

The vectors of a representation are sections of its sheaf on the slice of a classifying stack under
the trivial torsor.  At a point of the slice, that is at a frame, the modules of the sheaf at the
torsors are the sections of bundles for which the vectors of a basis are the standard columns of the
trivial torsor.  The path from the frame to the trivial torsor is the same for all representations.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_torsorPoints_iso`: the dg points of the trivial torsors.
* `SatakeTheory.CoarseFunctor.exists_frameColumns`: the columns.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.HomotopyAction DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  InfinityCat.SymmetricMonoidalInfinityCategory HopfAlgebra SatakeTheory.RepValue
  LanglandsSpectral.RankOne
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P Z : Prestack k}
  {E : (qcohMonoidal hm P).total ⟶ (groundModules k).total}
  (hE : IsSymmetricMonoidalFunctor (qcohMonoidal hm P) (groundModules k) E)
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  {hR : s ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} = resolutionsMap k H ▷ NFin.{u + 1}}
  {Θ : (sections k H : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sections k H : SSet.{u + 1})}
  {F : (sections k H : SSet.{u + 1}) ⟶ (sections k H : SSet.{u + 1})}
  (hF : F = G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hR)
  (h₀ : ι₀ ≫ Θ = F) (h₁ : ι₁ ≫ Θ = 𝟙 _)
  (hinv : ∀ x : (TrivialTorsors.sections k H : SSet.{u + 1}) _⦋0⦌,
    ∃ e : (fibre (sectionsProj k H) ((F ≫ sectionsProj k H).app _ x) : SSet.{u + 1}) _⦋1⦌,
      e.1 = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ Θ) ∧ IsInvertibleEdge (Edge.mk' e))
  (p : P ⟶ Z) {ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
    originOperators k H ⋙ complexModules k}

omit [Quasicategory (DGAlgebra k)] in
/-- Dg points with initial algebras have edges to initial dg points. -/
theorem nonempty_edge_of_algebra {w v : (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    (hw' : IsStronglyInitial ((dgPoints.algebra P).app _ w))
    (hv : IsStronglyInitial ((dgPoints.algebra P).app _ v)) : Nonempty (Edge v w) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e⟩ := hw.nonempty_edge v
  obtain ⟨I⟩ := (leftFibrations_dgPointsAlgebra P).isInvertibleEdge_of_map (e := e.edge)
    ((hw'.isInvertibleEdge hv (e.map (dgPoints.algebra P))).nonempty_invStruct.map
      fun I => I.ofEq rfl)
  exact ⟨(I.ofEq rfl : e.InvStruct).inv⟩

omit [Quasicategory (DGAlgebra k)] in
/-- Dg points lifting the trivial torsors are isomorphic. -/
theorem nonempty_torsorPoints_iso {η : classifyingPoints k H ⟶ Z.obj}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (ht : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left t)
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    Nonempty (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s) ≅
      torsorClassifyingFunctor k H ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t)) := by
  have := quasicategory_dgPoints Z
  have h := ((ht.comp_left (nerveMap (torsorClassifyingFunctor k H))).areNaturallyEquivalentOver_iff
    hs).1 hψ
  obtain ⟨γ⟩ := h.areNaturallyEquivalent.nonempty_iso_hoFunctor
  exact ⟨Functor.isoWhiskerLeft nerveToHo γ.symm ≪≫
    eqToIso (comp_nerveToHo_map (torsorClassifyingFunctor k H) t).symm⟩

include hF hinv in
/-- **The columns of the vectors at a frame**: for one path from the frame to the trivial torsor the
values of the sheaf of every representation are sections of bundles for which the vectors of a basis
are the standard columns. -/
theorem exists_frameColumns {w : (dgPoints P : SSet.{u + 1}) _⦋0⦌}
    (hw : (dgPointsMap p).app _ w = s.app _ (originVertex k H)) (hwi : IsStronglyInitial w)
    (hA : (dgPoints.algebra P).app _ w = algebraVertex (resolvedGround k))
    (hι : E ≫ (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) w)
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h)
    (hν' : ∀ X, Arrow.mk (ν.hom.app X) = Arrow.mk (HomotopyCategory.homMk ((MapEdge.component Θ h₀
      h₁ ((toSections k H).app _ (nerveEquiv.symm X))).map (sectionsValue k H)).toTruncated))
    {v : ∀ V : FDComod.{u, u} k H, (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ pullbackColourMap hm p).obj (repColour V)}
    (hv : ∀ V, ((valueColours hE).map (v V)).1 ≫ ν.hom.app (repColour V).1 =
      ν.hom.app ((trivialTuples k H).obj (repColour V).1) ≫
        (complexModules k).map (trivialValue (repColour V).1).hom)
    {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (ht : t ≫ dgPoints.algebra Z = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    (γ : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s) ≅
      torsorClassifyingFunctor k H ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t))
    (a : point k ⟶ P) {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z) :
    ∃ c₀ : Edge ((dgPointsMap (a ≫ p)).app _ z)
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H)))),
      ∀ (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V) {c : Fin n → Fin n → H}
        (_ : V.coeff b = c) {K : StableHomotopy (isStableCategory_qcoh Z)}
        (i : (toColours hm Z).obj K ≅ (complexColours hl).obj (repColour V)),
        ∃ τ : nerveModules K.as.as t ≅ torsorColumns c, ∀ j {x : forgetRep V} (_ : b j = x)
          {u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj ((complexColours hl).obj (repColour V))},
          u = (unitVector (groundSheaves hl p) ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
            (fromGround x)) ≫ v V →
          (show columnSections c (AffineTorsor.trivial k H (origin k H).base) from
            (τ.hom.app _).map ((sheafValueMap K c₀).map ((eqToHom (sheafValue_pullback (a ≫ p)
              K z)).map (sectionValue _ z (pointVector hm i
                (vectorAt (colourPullbacks hm) a u)))))).1 = fun l =>
            (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom (antipode k (c l j)) := by
  have := quasicategory_dgPoints Z
  obtain ⟨j₀, hj₀⟩ := exists_vectorSection hm a p
  let y := j₀.hom ≫ unitVector (groundSheaves hl p)
  have : IsIso (unitVector (groundSheaves hl p)) := IsIso.comp_isIso
  have : IsIso y := IsIso.comp_isIso
  obtain ⟨d⟩ : Nonempty (Edge ((dgPointsMap a).app _ z) w) := by
    have h : (dgPoints.algebra P).app _ ((dgPointsMap a).app _ z) =
        (dgPoints.algebra (point k)).app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra a) (op ⦋0⦌)) z
    refine nonempty_edge_of_algebra hwi (hA ▸ isStronglyInitial_resolvedGround) ?_
    rw [h]
    exact (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point z).2 hz
  obtain ⟨q, hq⟩ : ∃ q : (HomotopyCategory.mk ((dgPointsMap p).app _ w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H)))),
      q = eqToHom (congrArg HomotopyCategory.mk hw) ≫ γ.hom.app (origin k H) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Edge ((dgPointsMap (a ≫ p)).app _ z)
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H)))),
      HomotopyCategory.homMk c₀.toTruncated =
        HomotopyCategory.homMk (d.map (dgPointsMap p)).toTruncated ≫ q :=
    TwoCells.exists_homMk_eq _
  refine ⟨c₀, fun V n b c hc K i => ?_⟩
  subst hc
  obtain ⟨τ, hτ⟩ := exists_vectorColumns hE hl hF h₀ h₁ hinv p hw hι hν hν' hv y ht γ hq V b
  let φ : K ≅ hoObj (sheafVertex hl V) := (toColours hm Z).preimageIso i
  have hφ : (toColours hm Z).map φ.hom = i.hom ≫ 𝟙 _ :=
    (Functor.map_preimage _ _).trans (Category.comp_id _).symm
  refine ⟨Functor.isoWhiskerLeft (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t))
    ((sheafValues Z).mapIso φ) ≪≫ τ, fun j x hx u hu => ?_⟩
  subst hx
  have hx : (toColours hm P).map (vectorSection hm p j₀ i u ≫ (hoPull p).map φ.hom) = y ≫
      (degreeZeroPoint k k ⋙ groundSheaves hl p).map (fromGround (V := forgetRep V) (b j)) ≫
        v V := by
    refine (map_vectorSection_comp j₀ u hφ).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (j₀.hom ≫ ·) (Eq.trans ?_ (hu.trans (Category.assoc _ _ _)))
    have h : (pullbackColourMap hm p).map (𝟙 ((complexColours hl).obj (repColour V))) ≫
        (toColoursPull hm p).inv.app (hoObj (sheafVertex hl V)) = 𝟙 _ :=
      (Category.comp_id _).trans ((pullbackColourMap hm p).map_id _)
    exact (congrArg (u ≫ ·) h).trans (Category.comp_id u)
  have h := sheafValues_map_pullSection (f := a) (g := p) hc₀ (vectorSection hm p j₀ i u) φ.hom
  rw [← hj₀ i u] at h
  refine Eq.trans ?_ (hτ j _ hx)
  exact congrArg (fun m => (show columnSections (V.coeff b) (AffineTorsor.trivial k H
    (origin k H).base) from (τ.hom.app ((torsorClassifyingFunctor k H).obj
      (origin k H))).map m).1) h

end SatakeTheory.CoarseFunctor

end
