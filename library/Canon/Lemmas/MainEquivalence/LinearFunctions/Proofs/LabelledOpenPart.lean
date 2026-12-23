import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.ColourTelescopes
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SymmetricFunctionsOfIntegrals

/-!
# Functions on an open part of a linear family, as a telescope of labels

Let `Z ⟶ BG` be an affine family, for a connected reductive group `G`, whose pullback to the trivial
torsor has coordinates that are linear in a representation `J`.  Let `B'` be the open part of `Z`
where a semi-invariant function, of weight `l` and degree `n`, is invertible.  The functions on the
local systems on a smooth proper connected curve with values in `B'` are a telescope of products of
powers of `l` at a point of the curve with powers of the integral of `J` over the curve.

## Main results

* `MainEquivalence.exists_labelTelescope_integral`,
  `MainEquivalence.exists_labelTelescope_of_openPart`
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor FrobeniusSchur SatakeTheory.MainEquivalence SatakeTheory.DerivedFoundations
  SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Restriction

variable {k : Type u} [Field k] [CharZero k]

/-- Functions linear in a sheaf, restricted to a prestack over the same base. -/
theorem map_comp_restrictFunctionsOver {W V Y : Prestack k} {c : W ⟶ V} {v : V ⟶ Y} {l : W ⟶ Y}
    (hc : c ≫ v = l) {M M' : sheafColours Y} (u : M ⟶ M') (γ : (colourPullback v).obj M' ⟶ 𝟙_ _) :
    (colourPullback l).map u ≫ restrictFunctionsOver hc γ =
      restrictFunctionsOver hc ((colourPullback v).map u ≫ γ) := by
  subst hc
  obtain ⟨e, -, he⟩ := exists_colourPullback_comp c v
  have h {M} (γ : (colourPullback v).obj M ⟶ 𝟙_ _) : restrictFunctionsOver rfl γ =
      e.inv.app M ≫ (colourPullback c).map γ ≫ η (colourPullback c) := by
    have h : e.inv.app M = eqToHom (colourPullback_obj_of_comp rfl M) := by
      obtain ⟨p, hp⟩ := he M
      rw [← cancel_epi (e.hom.app M), Iso.hom_inv_id_app, hp]
      simp
    rw [h]
    rfl
  rw [h, h, Functor.map_comp, Category.assoc]
  exact e.inv.naturality_assoc u _

/-- **Restriction along a square, and to prestacks over the bases**. -/
theorem restrictFunctionsOver_restrictFunctions {Y V T Z B B' : Prestack k} {c : Y ⟶ V} {r : V ⟶ T}
    {l : Y ⟶ T} (hc : c ≫ r = l) {u : V ⟶ Z} {f : Z ⟶ B} {v : T ⟶ B} (h : u ≫ f = r ≫ v)
    {g : B' ⟶ Z} {d : B' ⟶ B} (hd : g ≫ f = d) {a : Y ⟶ B'} (ha : c ≫ u = a ≫ g)
    (w : a ≫ d = l ≫ v) {N : sheafColours B} (α : (colourPullback f).obj N ⟶ 𝟙_ _) :
    restrictFunctionsOver hc (restrictFunctions h α) =
      restrictFunctions w (restrictFunctionsOver hd α) := by
  have h' : (a ≫ g) ≫ f = l ≫ v := by rw [Category.assoc, hd, w]
  exact (map_restrictFunctions h ha h' α _).trans
    (restrictFunctions_restrictFunctionsOver hd w rfl h' α).symm

variable {X : Over (Spec (CommRingCat.of k))} {Z B B' : Prestack k} {f : Z ⟶ B} {g : B' ⟶ Z}
  {d : B' ⟶ B} (hd : g ≫ f = d) {N : sheafColours B} {α : (colourPullback f).obj N ⟶ 𝟙_ _}
  {C : sheafColours (localSystems X B)} {γ : (colourPullback (localSystemsMap X f)).obj C ⟶ 𝟙_ _}

/-- **Integrals of linear functions**, restricted to an open part. -/
theorem map_comp_restrictFunctions_localSystems
    {η₁ : (colourPullback (universalMap X B)).obj N ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hγ : (colourPullback (prod.map (localSystemsMap X f) (𝟙 _))).map η₁ ≫
      restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X f).symm α) :
    (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map η₁ ≫
      restrictFunctions (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X))).symm
        (restrictFunctionsOver ((localSystemsMap_comp X g f).symm.trans (congrArg _ hd)) γ) =
      restrictFunctions (prodMap_localSystemsMap_universal X d).symm
        (restrictFunctionsOver hd α) := by
  have h : prod.map (localSystemsMap X g) (𝟙 (schemeDeRham X)) ≫ prod.map (localSystemsMap X f)
      (𝟙 _) = prod.map (localSystemsMap X d) (𝟙 _) := by
    rw [prodMap_comp_prodMap, Category.comp_id, ← localSystemsMap_comp, hd]
  exact (congrArg ((colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map η₁ ≫ ·)
    (restrictFunctionsOver_restrictFunctions h _ _ (prod.map_fst _ _) _ _).symm).trans
      ((map_comp_restrictFunctionsOver h _ _).trans ((congrArg _ hγ).trans
        (restrictFunctionsOver_restrictFunctions h _ hd
          (prodMap_localSystemsMap_universal X g) _ _)))

end Restriction

section Line

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Functions along an affine left fibration. -/
theorem exists_functions_localSystemsMap [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] {Z B : Prestack k}
    {f : Z ⟶ B} (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) :
    ∃ (e : ColoursQCoh hm (localSystems X B))
      (ε₁ : (pullbackColourMap hm (localSystemsMap X f)).obj e ⟶ 𝟙_ _),
      ∀ N, Function.Bijective fun φ : N ⟶ e =>
        (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ ε₁ := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine hm (localSystemsMap X f)
    (mappingFibration.leftFibrations_postcomp hf) (isAffineMorphism_localSystemsMap hf ha)
  exact ⟨_, _, isDirectImage_counit adj (𝟙_ _)⟩

/-- Values at a point of families of local systems. -/
theorem exists_iso_evaluation {X : Over (Spec (CommRingCat.of k))} (x : point k ⟶ schemeDeRham X)
    {Z B : Prestack k} (f : Z ⟶ B) {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    (Ψ : 𝒟 ⥤ ColoursQCoh hm B) [Ψ.Monoidal] :
    ∃ θ : (Ψ ⋙ pullbackColourMap hm f) ⋙ pullbackColourMap hm (evaluationAt x Z) ≅
      (Ψ ⋙ pullbackColourMap hm (evaluationAt x B)) ⋙ pullbackColourMap hm (localSystemsMap X f),
      NatTrans.IsMonoidal θ.hom ∧ ∀ K, ∃ h, θ.hom.app K = eqToHom h := by
  obtain ⟨ζ, _, hζ⟩ := exists_pullbackColourMap_square (hm := hm)
    (localSystemsMap_comp_evaluationAt x f).symm
  let θ : (Ψ ⋙ pullbackColourMap hm f) ⋙ pullbackColourMap hm (evaluationAt x Z) ≅
      (Ψ ⋙ pullbackColourMap hm (evaluationAt x B)) ⋙ pullbackColourMap hm (localSystemsMap X f) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ ζ ≪≫ (Functor.associator _ _ _).symm
  refine ⟨θ, ?_, fun K => ?_⟩
  · dsimp only [θ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · obtain ⟨h, h'⟩ := hζ (Ψ.obj K)
    exact ⟨h, (Category.id_comp _).trans ((Category.comp_id _).trans h')⟩


/-- Inverse images of vector bundles. -/
theorem toSkeleton_obj_mem_bundleClasses {Z B : Prestack k} (f : Z ⟶ B) {M : ColoursQCoh hm B}
    (h : toSkeleton M ∈ bundleClasses B) :
    toSkeleton ((pullbackColourMap hm f).obj M) ∈ bundleClasses Z := by
  have h' := pullbackClass_mem_bundleClasses f h
  rwa [← toSkeleton_colourPullback] at h'

/-- **Functions on an open part as a telescope of labels**, for given linear functions. -/
theorem exists_labelTelescope_openLine [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {Z B B' : Prestack k}
    {f : Z ⟶ B} (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
    {K : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hK : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (K z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = K z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSK : ∀ z, z ∈ S ↔ K z = ⊤) {t : B' ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B' ⟶ Z} (hg : t ≫ subprestackMap Z hS = g)
    (hga : IsAffineMorphism (Hom.points g)) {d : B' ⟶ B} (hd : g ≫ f = d)
    -- the line
    {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ ColoursQCoh hm B} [Ψ.Monoidal]
    {J l : 𝒟} (hl : toSkeleton (Ψ.obj l) ∈ bundleClasses B)
    (hκ : ∀ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (Ψ.obj l),
      IsIso ((pullbackColourMap hm g).map κ) → ∀ z, z ∈ S ↔
        IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {φ : (Ψ ⋙ pullbackColourMap hm d).obj l ⟶ 𝟙_ _} [IsIso φ]
    {α : (Ψ ⋙ pullbackColourMap hm f).obj J ⟶ 𝟙_ _} {n : ℕ} (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n)
    (hv : ε (Ψ ⋙ pullbackColourMap hm d) ≫ (Ψ ⋙ pullbackColourMap hm d).map v ≫
      δ (Ψ ⋙ pullbackColourMap hm d) _ _ ≫ (φ ⊗ₘ functionPower (Ψ ⋙ pullbackColourMap hm d)
        (restrictFunctionsOver hd (M := Ψ.obj J) α) n) ≫ (λ_ _).hom = 𝟙 _)
    -- the functions
    {C : ColoursQCoh hm (localSystems X B)}
    {ι : (Ψ ⋙ pullbackColourMap hm (evaluationAt x B)).obj J ⟶ C}
    {γ : (pullbackColourMap hm (localSystemsMap X f)).obj C ⟶ 𝟙_ _}
    (hγ : (pullbackColourMap hm (localSystemsMap X f)).map ι ≫ γ =
      restrictFunctions (localSystemsMap_comp_evaluationAt x f).symm (M := Ψ.obj J) α)
    (hs : ∀ {e : ColoursQCoh hm (localSystems X B)}
      {ε₁ : (pullbackColourMap hm (localSystemsMap X f)).obj e ⟶ 𝟙_ _},
      (∀ M, Function.Bijective fun y : M ⟶ e =>
        (pullbackColourMap hm (localSystemsMap X f)).map y ≫ ε₁) →
        IsSymmetricAlgebra (pullbackColourMap hm (localSystemsMap X f)) γ ε₁)
    {A : ColoursQCoh hm (localSystems X B)}
    {β : (pullbackColourMap hm (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ A =>
      (pullbackColourMap hm (localSystemsMap X d)).map φ ≫ β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))] :
    ∃ T : LabelTelescope.{u} ι (ofSheafColours (localSystems X B))
        ((ofSheafColours (localSystems X B)).obj A),
      T.HasValues (pullbackColourMap hm (localSystemsMap X d)) β
        (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm (M := Ψ.obj l) φ)
        (restrictFunctionsOver ((localSystemsMap_comp X g f).symm.trans (congrArg _ hd)) γ) := by
  obtain ⟨ξ, _, hξ⟩ := exists_pullbackColourMap_of_comp (hm := hm) hd
  have hφ := map_vectorSection_comp_eqToHom_comp v ξ hξ (α := α) (φ := φ) rfl hv
    (colourPullback_obj_of_comp hd (Ψ.obj l)).symm
  have hκ' := hκ (vectorSection (Ψ ⋙ pullbackColourMap hm f) v
    (functionPower (Ψ ⋙ pullbackColourMap hm f) α n)) (by
      have : IsIso ((pullbackColourMap hm g).map (vectorSection (Ψ ⋙ pullbackColourMap hm f) v
        (functionPower (Ψ ⋙ pullbackColourMap hm f) α n)) ≫
          eqToHom (colourPullback_obj_of_comp hd (Ψ.obj l)).symm ≫ φ) := hφ ▸ inferInstance
      exact IsIso.of_isIso_comp_right _
        (eqToHom (colourPullback_obj_of_comp hd (Ψ.obj l)).symm ≫ φ))
  obtain ⟨θ, _, hθ⟩ := exists_iso_evaluation x f Ψ
  obtain ⟨e, ε₁, hε⟩ := exists_functions_localSystemsMap (hm := hm) X hf ha
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨σ, a, b, hσ, hT, h⟩ := exists_telescope_openPart x
    (isAffineMorphism_localSystemsMap hf ha) hK hS hSK ht hg hga hd (Ψ := Ψ) (l := l)
    (κ := vectorSection (Ψ ⋙ pullbackColourMap hm f) v
      (functionPower (Ψ ⋙ pullbackColourMap hm f) α n)) (φ := φ)
    (toSkeleton_obj_mem_bundleClasses f hl) hκ' hφ (e := e) (ε₁ := ε₁) hε (A := A) (β := β) hβ θ hθ
    (r := fun m => (tensorPowShift l m).hom) fun m => rfl
  obtain ⟨h₁, h₂⟩ := hθ J
  have h₃ : (pullbackColourMap hm (localSystemsMap X f)).obj
      ((pullbackColourMap hm (evaluationAt x B)).obj (Ψ.obj J)) =
        (pullbackColourMap hm (evaluationAt x Z)).obj ((pullbackColourMap hm f).obj (Ψ.obj J)) :=
    h₁.symm
  have h₄ : θ.inv.app J = eqToHom h₃ := LanglandsSpectral.inv_app_eq_eqToHom h₂
  have hα := (congrArg (· ≫ (pullbackColourMap hm (evaluationAt x Z)).map α ≫
    η (pullbackColourMap hm (evaluationAt x Z))) h₄).trans
      ((restrictFunctions_eq_map _ _ h₃).symm.trans hγ.symm)
  exact exists_hasValues_colours (isAffineMorphism_localSystemsMap hf ha)
    ((localSystemsMap_comp X g f).symm.trans (congrArg _ hd))
    (Ψ := Ψ ⋙ pullbackColourMap hm (evaluationAt x B)) (l := l) (ι := ι) (hs hε) hε v
    (map_vectorSection_functionPower v θ hα).symm (σ := σ) hσ (a := a) (b := b) hT (β := β)
    (φ := restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm (M := Ψ.obj l) φ) h

end Line

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {B Z B' : Prestack k}
  {η₀ : classifyingPoints k H ⟶ B.obj} {f : Z ⟶ B}

/-- **The integral of the linear functions** over the curve, as functions on local systems. -/
theorem exists_isSymmetricAlgebra_integral (hH : HopfAlgebra.IsReductive k H)
    (hη₀ : IsClassifyingStack k H η₀) (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) (hZ : IsDerivedStack Z.obj) {N : sheafColours B}
    {α : (colourPullback f).obj N ⟶ 𝟙_ _} {I : Type u} [Finite I]
    (hα : let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
      let q := strictPullback.fst p f hf
      ∃ e : I → (𝟙_ _ ⟶ (colourPullback p).obj N), Nonempty (IsColimit (Cofan.mk _ e)) ∧
        HasCoordinates (colourPullback q) fun j => ε (colourPullback q) ≫
          (colourPullback q).map (e j) ≫ restrictFunctions (strictPullback.condition p f hf).symm α)
    {C : sheafColours (localSystems X B)} {η₁ : (colourPullback (universalMap X B)).obj N ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁) :
    ∃ γ : (colourPullback (localSystemsMap X f)).obj C ⟶ 𝟙_ _,
      (colourPullback (prod.map (localSystemsMap X f) (𝟙 _))).map η₁ ≫
          restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X f).symm α ∧
      ∀ {e : sheafColours (localSystems X B)}
        {ε₁ : (colourPullback (localSystemsMap X f)).obj e ⟶ 𝟙_ _},
        (∀ M, Function.Bijective fun y : M ⟶ e =>
          (colourPullback (localSystemsMap X f)).map y ≫ ε₁) →
        IsSymmetricAlgebra (colourPullback (localSystemsMap X f)) γ ε₁ := by
  obtain ⟨γ, hγ⟩ := exists_map_comp_restrictFunctions
    (prod.map_fst (localSystemsMap X f) (𝟙 (schemeDeRham X))).symm
    (isUniversallyLeftAdjointable_prodFst_schemeDeRham X _) (leftFibrations_prodFst _ _)
    (isPullback_prodMap_fst (localSystemsMap X f) (schemeDeRham X)) hη₁
    (restrictFunctions (prodMap_localSystemsMap_universal X f).symm α)
  obtain ⟨e, he, hc⟩ := hα
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := geometricallyConnected_of_isAlgClosed X.hom
  exact ⟨γ, hγ, fun hε => isSymmetricAlgebra_localSystems X hH hη₀ hf ha hZ he hc hη₁ hγ hε⟩

variable (x : point k ⟶ schemeDeRham X) (hH : HopfAlgebra.IsReductive k H)
  (hη₀ : IsClassifyingStack k H η₀) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f)) (hZ : IsDerivedStack Z.obj)
  -- the labels
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ sheafColours B} [Ψ.Monoidal] {J l : 𝒟}
  -- the linear functions
  {α : (colourPullback f).obj (Ψ.obj J) ⟶ 𝟙_ _} {I : Type u} [Finite I]
  (hα : let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let q := strictPullback.fst p f hf
    ∃ e : I → (𝟙_ _ ⟶ (colourPullback p).obj (Ψ.obj J)), Nonempty (IsColimit (Cofan.mk _ e)) ∧
      HasCoordinates (colourPullback q) fun j => ε (colourPullback q) ≫
        (colourPullback q).map (e j) ≫ restrictFunctions (strictPullback.condition p f hf).symm α)
  -- the open part
  {K : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hK : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
    (K z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = K z')
  {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
  (hSK : ∀ z, z ∈ S ↔ K z = ⊤) {t : B' ⟶ subprestack Z hS}
  (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B' ⟶ Z} (hg : t ≫ subprestackMap Z hS = g)
  (hga : IsAffineMorphism (Hom.points g)) {d : B' ⟶ B} (hd : g ≫ f = d)
  -- the line
  (hl : toSkeleton (Ψ.obj l) ∈ bundleClasses B)
  (hκ : ∀ κ : 𝟙_ _ ⟶ (colourPullback f).obj (Ψ.obj l), IsIso ((colourPullback g).map κ) →
    ∀ z, z ∈ S ↔ IsSplitMono ((colourPullback (pointSlice.toBase Z z)).map κ))
  {φ : (colourPullback d).obj (Ψ.obj l) ⟶ 𝟙_ _} [IsIso φ]
  -- the semi-invariant function
  {α' : (colourPullback d).obj (Ψ.obj J) ⟶ 𝟙_ _}
  (hα' : eqToHom (colourPullback_obj_of_comp hd (Ψ.obj J)) ≫ (colourPullback g).map α ≫
    η (colourPullback g) = α') {n : ℕ} (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n)
  (hv : ε (Ψ ⋙ colourPullback d) ≫ (Ψ ⋙ colourPullback d).map v ≫ δ (Ψ ⋙ colourPullback d) _ _ ≫
    (φ ⊗ₘ functionPower (Ψ ⋙ colourPullback d) α' n) ≫ (λ_ _).hom = 𝟙 _)
  -- the integral of the linear functions
  {C : sheafColours (localSystems X B)} {η₁ : (colourPullback (universalMap X B)).obj (Ψ.obj J) ⟶
    (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
  (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
  -- the functions on the local systems
  {A : sheafColours (localSystems X B)} {β : (colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
  (hβ : IsDirectImage (localSystemsMap X d) β)
  [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))]

include hH hη₀ hf ha hZ hα hK hS hSK ht hg hga hd hl hκ hα' hv hη₁ hβ

/-- **Functions on an open orbit of a linear quotient** are a telescope of products with integrals
of linear functions, whose values are the integrals of the values. -/
theorem exists_labelTelescope_integral :
    ∃ (T : LabelTelescope.{u} (Ψ := Ψ ⋙ colourPullback (evaluationAt x B)) (J := J)
        (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (γ : (colourPullback (localSystemsMap X d)).obj C ⟶ 𝟙_ _),
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map η₁ ≫
          restrictFunctions (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X d).symm α' ∧
      T.HasValues (colourPullback (localSystemsMap X d)) β (l := l)
        (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm φ) γ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨γ, hγ, hs⟩ := exists_isSymmetricAlgebra_integral hH hη₀ hf ha hZ hα hη₁
  subst hα'
  obtain ⟨T, hT⟩ := exists_labelTelescope_openLine (hm := isCoCartesianFamily_moduleFamilyProj k) x
    hf ha hK hS hSK ht hg hga hd (Ψ := Ψ) (J := J) (l := l) hl hκ (φ := φ) (α := α) v hv
    (ι := insertSheaf x η₁) (γ := γ) (map_insertSheaf_comp x hγ) hs (A := A) (β := β) hβ
  exact ⟨T, _, map_comp_restrictFunctions_localSystems hd hγ, hT⟩

/-- **Functions on an open orbit of a linear quotient** are a telescope of products with integrals
of linear functions, with the given values at a point. -/
theorem exists_labelTelescope_of_openPart :
    ∃ (T : LabelTelescope.{u} (Ψ := Ψ ⋙ colourPullback (evaluationAt x B)) (J := J)
        (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (γ : (colourPullback (localSystemsMap X d)).obj C ⟶ 𝟙_ _),
      (colourPullback (localSystemsMap X d)).map (insertSheaf x η₁) ≫ γ =
        restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm α' ∧
      T.HasValues (colourPullback (localSystemsMap X d)) β (l := l)
        (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm φ) γ := by
  obtain ⟨T, γ, hγ, hT⟩ := exists_labelTelescope_integral x hH hη₀ hf ha hZ hα hK hS hSK ht hg hga
    hd hl hκ hα' v hv hη₁ hβ
  exact ⟨T, γ, map_insertSheaf_comp x hγ, hT⟩

end MainEquivalence

end
