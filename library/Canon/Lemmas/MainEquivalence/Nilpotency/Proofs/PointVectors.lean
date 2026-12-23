import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitSections
import Canon.Lemmas.MainEquivalence.Nilpotency.ColumnValues
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FibreVectors
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FramePaths
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FrameVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues

/-!
# Sections of the sheaf of a representation at a point of a classifying stack

A section of the sheaf of a representation at a point of the classifying stack is a vector of the
representation, up to its endomorphisms the value of the column of the section.  It acts nilpotently
on a representation if the section does.

## Main results

* `SatakeTheory.MainEquivalence.IsRealisation.exists_frame`: frames with given path to the trivial
  torsor, and the columns of their vectors.
* `SatakeTheory.MainEquivalence.IsRealisation.exists_vector`: the vector of a section.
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

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  {y : point k ⟶ Z} {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}

/-- The algebra at the trivial torsor is initial. -/
theorem isStronglyInitial_algebra_trivial
    (ht : t ≫ dgPoints.algebra Z = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k) :
    IsStronglyInitial ((dgPoints.algebra Z).app _ (t.app (op ⦋0⦌) (nerveEquiv.symm
      ((torsorClassifyingFunctor k H).obj (origin k H))))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) (nerveEquiv.symm
    ((torsorClassifyingFunctor k H).obj (origin k H)))
  have h' : (dgPoints.algebra Z).app _ (t.app (op ⦋0⦌) (nerveEquiv.symm
      ((torsorClassifyingFunctor k H).obj (origin k H)))) = algebraVertex (resolvedGround k) :=
    h.trans (resolutionsMap_origin k H)
  rw [h']
  exact isStronglyInitial_resolvedGround

/-- The column of a section at a point, along a path from the point to a torsor. -/
abbrev pathColumn {T : LocallyTrivialTorsor k H}
    (c : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T)))
    {K : StableHomotopy (isStableCategory_qcoh Z)} {n : ℕ} {m : Fin n → Fin n → H}
    (τ : nerveModules K.as.as t ≅ torsorColumns m) (s : unitObject (point k) ⟶ (hoPull y).obj K) :
    columnSections m T.torsor :=
  (τ.hom.app T).map ((sheafValueMap K c).map
    ((eqToHom (sheafValue_pullback y K z)).map (sectionValue _ z s)))

/-- Realisations keep scalars. -/
theorem IsRealisation.keepsScalars [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ Z.obj}
    {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})} (hG : IsRealisation η G) :
    KeepsScalars (a := resolutionsMap k H) (a' := dgPoints.algebra Z) hG.isSymMon.1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨s, hs, hGR⟩ := hG.exists_lift
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (isSymmetricMonoidal_qcoh Z).isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  have he := (hG.isEquivalence.isEquivalenceOver hS hQ hG.isSymMon.1).isEquivalence_underlyingMap
  exact keepsScalars_inverse (a' := resolutionsMap k H) hs.1 hs.restrict_eq hG.isSymMon.1 he hGR

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {η : classifyingPoints k H ⟶ Z.obj}
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
  (hl : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  (hG : IsRealisation η G) {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
  (hψ : AreNaturallyEquivalentOver Z.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  (ht : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left t)
  (hz : IsStronglyInitial z)

include hG hψ ht hz in
/-- **Frames at a point** with given path to the trivial torsor, and the columns of their
vectors. -/
theorem IsRealisation.exists_frame [Algebra.FiniteType k H] (c : Edge ((dgPointsMap y).app _ z)
      (t.app (op ⦋0⦌) (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))) :
    ∃ (P : Prestack k) (p : P ⟶ Z) (a : point k ⟶ P)
      (e : forgetColours k H ⋙ groundSheaves hl p ≅ complexColours hl ⋙ pullbackColourMap hm p)
      (c' : Edge ((dgPointsMap (a ≫ p)).app _ z) (t.app (op ⦋0⦌)
        (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))),
      a ≫ p = y ∧ c'.edge = c.edge ∧ NatTrans.IsMonoidal e.hom ∧
      ∀ (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V)
        {K : StableHomotopy (isStableCategory_qcoh Z)}
        (i : (toColours hm Z).obj K ≅ (complexColours hl).obj (repColour V)),
        ∃ τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b), ∀ j,
          (pathColumn c' τ (pointVector hm i (vectorAt (colourPullbacks hm) a
            ((unitVector (groundSheaves hl p) ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
              (fromGround (V := forgetRep V) (b j))) ≫ e.hom.app (repColour V))))).1 =
            fun l => (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
              (antipode k (V.coeff b l j)) := by
  obtain ⟨s₀, hs, hGR⟩ := hG.exists_lift
  let p := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  obtain ⟨-, Θ, h₀, h₁, hΘ, hinv⟩ := hGR
  have hE := exists_sliceValue hm hs
  obtain ⟨w, hw, hi, hA, E, hE, hEe, hι, hEp⟩ := hE
  have hν := exists_originIso hl p hE
    (F := G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s₀ hs.restrict_eq)
    ((congrArg (G ≫ ·) hEp).trans (Category.assoc _ _ _).symm) h₀ h₁ hΘ fun c => by
      obtain ⟨e, he, he'⟩ := hinv c
      exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre _ _).ι) he (he'.map _)
  obtain ⟨ν, hν, hν'⟩ := hν
  have he' := exists_forgetColours_iso hl p hE hEe ν hν
  obtain ⟨e, hem, he'⟩ := he'
  have γ := (nonempty_torsorPoints_iso hψ ht hs).some
  obtain ⟨q, hq⟩ : ∃ q : (HomotopyCategory.mk ((dgPointsMap p).app _ w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H)))),
      q = eqToHom (congrArg HomotopyCategory.mk hw) ≫ γ.hom.app (origin k H) := ⟨_, rfl⟩
  have hqi : IsIso q := hq ▸ IsIso.comp_isIso' inferInstance (NatIso.hom_app_isIso γ _)
  obtain ⟨a, d, c', h, hc', hc⟩ := exists_frame_path (hA ▸ isStronglyInitial_resolvedGround) y hz
    (isStronglyInitial_algebra_trivial ht.1) c hqi
  refine ⟨_, p, a, e, c', h, hc', hem, fun V n b K i => ?_⟩
  let v (V : FDComod.{u, u} k H) : (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
    (complexColours hl ⋙ pullbackColourMap hm p).obj (repColour V) := e.hom.app (repColour V)
  exact exists_frameColumns_of_path hE hl rfl h₀ h₁ hinv p hw hι hν hν' (v := v)
    (fun V => he' (repColour V)) ht.1 γ a d hq hc V b i

/-- The column of the vector zero. -/
theorem pathColumn_zero {T : LocallyTrivialTorsor k H}
    (c : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T)))
    {K : StableHomotopy (isStableCategory_qcoh Z)} {n : ℕ} {m : Fin n → Fin n → H}
    (τ : nerveModules K.as.as t ≅ torsorColumns m) {C : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj K ≅ C) :
    pathColumn c τ (pointVector hm i (0 : 𝟙_ _ ⟶ (pullbackColourMap hm y).obj C)) = 0 := by
  have h : pointVector hm i (0 : 𝟙_ _ ⟶ (pullbackColourMap hm y).obj C) = 0 := by
    refine (toColours hm (point k)).map_injective ((Functor.map_preimage _ _).trans ?_)
    rw [Limits.zero_comp, Limits.comp_zero, Functor.map_zero]
  have h₁ : (eqToHom (sheafValue_pullback y K z)).map (sectionValue _ z (pointVector hm i
      (0 : 𝟙_ _ ⟶ (pullbackColourMap hm y).obj C))) = 0 := by
    rw [h, map_zero, map_zero]
  exact (congrArg (fun N => (τ.hom.app T).map ((sheafValueMap K c).map N)) h₁).trans
    ((congrArg (τ.hom.app T).map (map_zero (sheafValueMap K c).map)).trans
      (map_zero (τ.hom.app T).map))

omit [Quasicategory (DGAlgebra k)] in
/-- The column after a map of torsors. -/
theorem map_pathColumn {T T' : LocallyTrivialTorsor k H} (o : T ⟶ T')
    {c : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T))}
    {c' : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T'))}
    (h : HomotopyCategory.homMk c'.toTruncated = HomotopyCategory.homMk c.toTruncated ≫
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t)).map o)
    {K : StableHomotopy (isStableCategory_qcoh Z)} {n : ℕ} {m : Fin n → Fin n → H}
    (τ : nerveModules K.as.as t ≅ torsorColumns m) (s : unitObject (point k) ⟶ (hoPull y).obj K)
    (j : Fin n) : (pathColumn c' τ s).1 j = o.map.toAlgHom ((pathColumn c τ s).1 j) := by
  have h₁ : sheafValueMap K c' ≫ τ.hom.app T' =
      sheafValueMap K c ≫ τ.hom.app T ≫ (torsorColumns m).map o :=
    (congrArg (· ≫ τ.hom.app T') ((congrArg (sheafPointHomology K.as.as).map h).trans
      ((sheafPointHomology K.as.as).map_comp _ _))).trans ((Category.assoc _ _ _).trans
        (congrArg (sheafValueMap K c ≫ ·) (τ.hom.naturality o)))
  exact congrArg (fun m' => (show columnSections m T'.torsor from RingModule.Hom.map m'
    ((eqToHom (sheafValue_pullback y K z)).map (sectionValue _ z s))).1 j) h₁

/-- The values at the unit of the columns of vectors, if these are standard for some coordinates. -/
theorem exists_hom_eq_value
    (ht : t ≫ dgPoints.algebra Z = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    {c : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌)
      (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))} {V : FDComod.{u, u} k H}
    {C : ColoursQCoh hm Z} {K : StableHomotopy (isStableCategory_qcoh Z)}
    (i : (toColours hm Z).obj K ≅ C) (S : V → (𝟙_ _ ⟶ (pullbackColourMap hm y).obj C))
    (h₀ : S 0 = 0) (hS : ∀ {n : ℕ} (b : Module.Basis (Fin n) k V),
      ∃ τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b), ∀ j,
        (pathColumn c τ (pointVector hm i (S (b j)))).1 =
          fun l => (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
            (antipode k (V.coeff b l j)))
    {x : (AffineTorsor.trivial k H (origin k H).base).A →ₐ[k] k}
    (hx : x.comp (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom =
      Bialgebra.counitAlgHom k H) {n : ℕ} (b : Module.Basis (Fin n) k V)
    (τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b)) (v : V) :
    ∃ g : V ⟶ V, ∑ j, x ((pathColumn c τ (pointVector hm i (S v))).1 j) • b j =
      FDComod.Hom.toLinearMap g v := by
  by_cases hv : v = 0
  · refine ⟨0, (Finset.sum_eq_zero fun j _ => ?_).trans (LinearMap.zero_apply v).symm⟩
    have h : pathColumn c τ (pointVector hm i (S v)) = 0 := by
      rw [hv, h₀]
      exact pathColumn_zero c τ i
    exact (congrArg (fun m : columnSections (V.coeff b) (AffineTorsor.trivial k H
      (origin k H).base) => x (m.1 j) • b j) h).trans
        ((congrArg (· • b j) (map_zero x)).trans (zero_smul k (b j)))
  · obtain ⟨m, b', j, rfl⟩ := exists_basis_apply_eq (k := k) (V := V) hv
    obtain ⟨τ', hτ'⟩ := hS b'
    let F : torsorColumns (V.coeff b') ⟶ torsorColumns (V.coeff b) := τ'.inv ≫ τ.hom
    have hF (T : LocallyTrivialTorsor k H) (r : T.base) : (F.app T).ring.hom r = r := by
      refine (ring_torsorColumns_iso ht τ T _).trans
        ((ring_torsorColumns_iso ht τ' T ((τ'.inv.app T).ring.hom r)).symm.trans ?_)
      exact congrArg (fun m => (RingModule.Hom.ring m).hom r) (τ'.inv_hom_id_app T)
    refine exists_hom_sum_smul_eq b b' F hF hx (hτ' j) ?_
    exact congrArg (fun m => (τ.hom.app _).map (RingModule.Hom.map m ((sheafValueMap K c).map
      ((eqToHom (sheafValue_pullback y K z)).map
        (sectionValue _ z (pointVector hm i (S (b' j))))))))
          (τ'.hom_inv_id_app ((torsorClassifyingFunctor k H).obj (origin k H)))

include hψ ht hz in
/-- **Sections of the sheaf of a representation at a point are vectors.** -/
theorem IsRealisation.exists_vector [Algebra.FiniteType k H] {T : LocallyTrivialTorsor k H}
    (o : T.torsor.A →ₐ[k] k)
    (c : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T)))
    {V : FDComod.{u, u} k H} (s : 𝟙_ (ColoursQCoh hm (point k)) ⟶
      (pullbackColourMap hm y).obj (hG.sheaves.obj V)) :
    ∃ l : V, (∀ {W : FDComod.{u, u} k H} {f : V ⊗ W ⟶ W},
      IsNilpotent (show End ((hG.sheaves ⋙ pullbackColourMap hm y).obj W) from
        sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm y) s f) →
        IsNilpotent (FDComod.Hom.toLinearMap f ∘ₗ TensorProduct.mk k V W l : Module.End k W)) ∧
      ∀ {n : ℕ} (b : Module.Basis (Fin n) k V) {K : StableHomotopy (isStableCategory_qcoh Z)}
        (i : (toColours hm Z).obj K ≅ hG.sheaves.obj V)
        (τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b)), ∃ g : V ⟶ V,
          ∑ j, o ((pathColumn c τ (pointVector hm i s)).1 j) • b j =
            FDComod.Hom.toLinearMap g l := by
  have := quasicategory_dgPoints Z
  let T₀ := (torsorClassifyingFunctor k H).obj (origin k H)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Edge ((dgPointsMap y).app _ z) (t.app (op ⦋0⦌) (nerveEquiv.symm T₀)),
      HomotopyCategory.homMk c₀.toTruncated = HomotopyCategory.homMk c.toTruncated ≫
        (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t)).map (T.toTrivial (origin k H) o) :=
    TwoCells.exists_homMk_eq _
  have hl := isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG.isSymMon
  obtain ⟨P, p, a, e, c', rfl, hc', hem, he⟩ := hG.exists_frame hl hψ ht hz c₀
  obtain rfl : c' = c₀ := Edge.ext hc'
  let Γ := groundFunctor hl p a
  have := additive_groundFunctor hG.isSymMon hl p a hG.isEquivalence
  let ι := frameIso hl a e (colourComp hm a p)
  have : NatTrans.IsMonoidal ι.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (frameIso hl a e (colourComp hm a p)).hom)
  obtain ⟨l, hl'⟩ : ∃ l : V.carrier,
      s ≫ ι.inv.app V = ε Γ ≫ Γ.map (fromGround (V := forgetRep V) l) :=
    exists_eq_map_fromGround (Γ := Γ) (exists_smul_groundFunctor hG.isSymMon hl p a hG.keepsScalars)
      (V := forgetRep V) (s ≫ ι.inv.app V)
  have hs' : s = (ε Γ ≫ Γ.map (fromGround (V := forgetRep V) l)) ≫ ι.hom.app V :=
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (ι.inv_hom_id_app V)).trans
      (Category.comp_id s))).symm.trans (congrArg (· ≫ ι.hom.app V) hl')
  refine ⟨l, fun {W f} h => ?_, fun {n} b {K} i τ => ?_⟩
  · refine isNilpotent_of_sectionMap (Γ := Γ) MainEquivalence.id_tensorUnit_ne_zero ι (t := f) ?_
    rw [← hs']
    exact h
  · obtain ⟨r, hr⟩ := exists_frameIso_eq_vectorAt hl p a e
    obtain ⟨x, hx⟩ := exists_unitPoint (k := k) (H := H)
    let S (v : V) : 𝟙_ _ ⟶ (pullbackColourMap hm (a ≫ p)).obj (hG.sheaves.obj V) :=
      vectorAt (colourPullbacks hm) a ((unitVector (groundSheaves hl p) ≫
        (degreeZeroPoint k k ⋙ groundSheaves hl p).map (fromGround (V := forgetRep V) v)) ≫
          e.hom.app (repColour V))
    have := additive_groundSheaves hG.isSymMon hl p hG.isEquivalence
    have h₀ : fromGround (V := forgetRep V) (0 : V) = 0 :=
      FDComod.hom_ext (LinearMap.ext_ring (one_smul k (0 : V)))
    have h₁ : (degreeZeroPoint k k ⋙ groundSheaves hl p).map
        (fromGround (V := forgetRep V) (0 : V)) = 0 := by
      rw [h₀, Functor.map_zero]
    obtain ⟨g, hg⟩ := exists_hom_eq_value ht.1 i S (comp_map_eq_zero (pullbackColourMap hm a) _ _ h₁
      _ _) (fun b => he V b i) hx b τ (r • l)
    refine ⟨r • g, Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (· • b j) ?_)
      (hg.trans ((FDComod.Hom.toLinearMap g).map_smul r l))⟩
    have hS : S (r • l) = s := (hs'.trans (hr l)).symm
    refine Eq.trans ?_ (congrArg (fun s => x ((pathColumn c' τ (pointVector hm i s)).1 j)) hS).symm
    exact (DFunLike.congr_fun (comp_toTrivial_eq hx T o) _).symm.trans
      (congrArg x (map_pathColumn _ hc₀ τ _ j)).symm

end SatakeTheory.MainEquivalence

end
