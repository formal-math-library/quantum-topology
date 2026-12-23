import Canon.Lemmas.MainEquivalence.LinearFunctions.SectionSteps
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoveredFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.OpenValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SplitPart
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TelescopeImages

/-!
# Local systems with values in the part where a section splits

Let `κ` be a section of a line on a prestack `Z`, and `B` the part of `Z` where it splits.  The
functions on `B` are the telescope of the products with `κ`.  A local system with values in `Z` has
values in `B` if its value at a point `x` lies in `B`.  So the functions on the local systems with
values in `B` are the telescope of the products with the value of `κ` at `x`.

## Main results

* `MainEquivalence.exists_telescope_labels`: functions on `B`.
* `MainEquivalence.exists_telescope_openSystems`: functions on the local systems with values in `B`.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

/-- Powers of an invertible function are invertible. -/
theorem isIso_functionPower {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {N : C} (α : F.obj N ⟶ 𝟙_ D) [IsIso α] (m : ℕ) :
    IsIso (functionPower F α m) :=
  have := isIso_tensorPowMap α m
  inferInstanceAs (IsIso ((tensorPowIso F N m).inv ≫ tensorPowMap α m ≫ (tensorPowUnitIso m).hom))

variable {k : Type u} [Field k] [CharZero k]

/-- Restriction of functions is natural. -/
theorem map_comp_restrict {R' R Y T : Prestack k} {m : R' ⟶ R} {r : R ⟶ Y} {g : R' ⟶ T} {s : T ⟶ Y}
    (w : m ≫ r = g ≫ s) {M M' : sheafColours Y} (u : M' ⟶ M) (α : (colourPullback r).obj M ⟶ 𝟙_ _) :
    (colourPullback g).map ((colourPullback s).map u) ≫ restrictFunctions w α =
      restrictFunctions w ((colourPullback r).map u ≫ α) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h : (colourPullback g).map ((colourPullback s).map u) ≫ e.inv.app M =
      e.inv.app M' ≫ (colourPullback m).map ((colourPullback r).map u) := e.inv.naturality u
  have h' (N : sheafColours Y) : e.inv.app N = eqToHom (colourPullback_obj_eq w N).symm := by
    rw [← cancel_epi (e.hom.app N), e.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  rw [h', h'] at h
  rw [restrictFunctions, restrictFunctions, Functor.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Functions on the part where a section of a line splits**, as the telescope of products of
labels with this line. -/
theorem exists_telescope_labels {Z B : Prestack k} {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    {P : 𝒟 ⥤ ColoursQCoh hm Z} [P.Monoidal] {l : 𝒟} (hl : toSkeleton (P.obj l) ∈ bundleClasses Z)
    {κ : 𝟙_ _ ⟶ P.obj l} {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {t : B ⟶ subprestack Z hS} (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B ⟶ Z}
    (hg : t ≫ subprestackMap Z hS = g) {φ : (P ⋙ pullbackColourMap hm g).obj l ⟶ 𝟙_ _}
    (hφ : (pullbackColourMap hm g).map κ ≫ φ = η (pullbackColourMap hm g)) {K : ℕ → 𝒟}
    {r : ∀ m, K m ⊗ l ⟶ K (m + 1)} {ψ : ∀ m, (P ⋙ pullbackColourMap hm g).obj (K m) ⟶ 𝟙_ _}
    [∀ m, IsIso (ψ m)] (hψ : ∀ m, (P ⋙ pullbackColourMap hm g).map (r m) ≫ ψ (m + 1) =
      functionMul (P ⋙ pullbackColourMap hm g) (ψ m) φ) :
    ∃ (T : ColoursQCoh hm Z) (a : _ ⟶ T) (b : T ⟶ _) (β : (pullbackColourMap hm g).obj T ⟶ 𝟙_ _),
      IsIso β ∧ Triangle.mk (telescopeMap.{u} (fun m => P.obj (K m)) fun m => sectionMul P κ (r m))
        a b ∈ distTriang (ColoursQCoh hm Z) ∧
      (∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm g).map φ ≫ β) ∧
      ∀ m, (pullbackColourMap hm g).map (Sigma.ι (fun m : ULift.{u} ℕ => P.obj (K m.down)) ⟨m⟩ ≫
        a) ≫ β = ψ m := by
  have hs (m : ℕ) : (λ_ (P.obj (K m))).inv ≫ κ ▷ P.obj (K m) ≫ (β_ _ _).hom ≫ μ P _ _ ≫
      P.map (r m) = sectionMul P κ (r m) := by
    rw [sectionMul, BraidedCategory.braiding_naturality_left_assoc]
    simp
  have h := exists_telescope_splitPart hl hS hκ ht hg (W := fun m => P.obj (K m))
    (p := fun m => (β_ _ _).hom ≫ μ P _ _ ≫ P.map (r m)) (ψ := ψ) fun m => by
      rw [hs]
      exact map_sectionMul_comp hφ (hψ m)
  simp only [hs] at h
  exact h

/-- **Functions on the local systems with values in the part where a section of a line splits**. -/
theorem exists_telescope_openSystems [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {Z B : Prestack k}
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : B ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B ⟶ Z} (hg : t ≫ subprestackMap Z hS = g)
    (ha : IsAffineMorphism (Hom.points g)) {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    {P : 𝒟 ⥤ ColoursQCoh hm Z} [P.Monoidal] {l : 𝒟} (hl : toSkeleton (P.obj l) ∈ bundleClasses Z)
    {κ : 𝟙_ _ ⟶ P.obj l}
    (hκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {φ : (P ⋙ pullbackColourMap hm g).obj l ⟶ 𝟙_ _}
    (hφ : (pullbackColourMap hm g).map κ ≫ φ = η (pullbackColourMap hm g)) {K : ℕ → 𝒟}
    {r : ∀ m, K m ⊗ l ⟶ K (m + 1)} {ψ : ∀ m, (P ⋙ pullbackColourMap hm g).obj (K m) ⟶ 𝟙_ _}
    [∀ m, IsIso (ψ m)] (hψ : ∀ m, (P ⋙ pullbackColourMap hm g).map (r m) ≫ ψ (m + 1) =
      functionMul (P ⋙ pullbackColourMap hm g) (ψ m) φ)
    {P' : 𝒟 ⥤ ColoursQCoh hm (localSystems X Z)} [P'.Monoidal]
    (θ : P ⋙ pullbackColourMap hm (evaluationAt x Z) ≅ P') [NatTrans.IsMonoidal θ.hom] :
    ∃ (T : ColoursQCoh hm (localSystems X Z)) (a : _ ⟶ T) (b : T ⟶ _)
      (β : (pullbackColourMap hm (localSystemsMap X g)).obj T ⟶ 𝟙_ _),
      Triangle.mk (telescopeMap.{u} (fun m => P'.obj (K m)) fun m => sectionMul P'
        (ε (pullbackColourMap hm (evaluationAt x Z)) ≫
          (pullbackColourMap hm (evaluationAt x Z)).map κ ≫ θ.hom.app l) (r m)) a b ∈
            distTriang (ColoursQCoh hm (localSystems X Z)) ∧
      (∀ N, Function.Bijective fun φ : N ⟶ T =>
        (pullbackColourMap hm (localSystemsMap X g)).map φ ≫ β) ∧
      ∀ m, (pullbackColourMap hm (localSystemsMap X g)).map (θ.hom.app (K m) ≫
        Sigma.ι (fun m : ULift.{u} ℕ => P'.obj (K m.down)) ⟨m⟩ ≫ a) ≫ β = restrictFunctions
          (localSystemsMap_comp_evaluationAt x g).symm (M := P.obj (K m)) (ψ m) := by
  let E := pullbackColourMap hm (evaluationAt x Z)
  have := Tori.preservesCoproducts_pullbackColourMap (evaluationAt x Z) (hq := hm) (ULift.{u} ℕ)
  obtain ⟨T, a, b, β, _, hT, hβ, hv⟩ := exists_telescope_labels hl hS hκ ht hg hφ hψ
  obtain ⟨b', h⟩ := exists_telescope_functor hT E (Iso.refl _)
  obtain ⟨b'', h'⟩ := exists_telescope_of_iso h (fun m => (θ.app (K m)).symm) 
    (t := fun m => sectionMul P' (ε E ≫ E.map κ ≫ θ.hom.app l) (r m)) (fun m => by
      have h := map_sectionMul_comp_app (κ := κ) (r := r m) θ.hom
      refine ((Iso.comp_inv_eq (θ.app (K (m + 1)))).2 ?_)
      rw [Category.assoc]
      exact (Iso.eq_inv_comp (θ.app (K m))).2 h.symm) (Iso.refl _)
  refine ⟨_, _, b'', restrictFunctions (localSystemsMap_comp_evaluationAt x g).symm β, h',
    bijective_restrict_evaluation x hJ hS hSJ ht hg ha hβ, fun m => ?_⟩
  rw [← hv m]
  refine Eq.trans ?_ (map_comp_restrict (localSystemsMap_comp_evaluationAt x g).symm
    (Sigma.ι (fun m : ULift.{u} ℕ => P.obj (K m.down)) ⟨m⟩ ≫ a) β)
  congr 2
  simp [E]

end MainEquivalence

end
