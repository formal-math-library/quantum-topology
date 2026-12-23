import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.FunctionMultiples
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.OpenSystems
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.SectionPowers

/-!
# Functions on an open part, over local systems of the base

Let `Z ⟶ B` be affine and `B' ⟶ Z` the open part where a section of a line splits.  The functions on
the local systems with values in `B'` are, over the local systems with values in `B`, a telescope of
products of powers of the line at a point of the curve with the functions on the local systems with
values in `Z`.

## Main results

* `MainEquivalence.exists_pullbackColourMap_of_comp`,
  `MainEquivalence.exists_pullbackColourMap_square`: inverse images along composites and squares.
* `MainEquivalence.exists_telescope_openPart`: the telescope, with its values.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor FrobeniusSchur SatakeTheory.MainEquivalence SatakeTheory.DerivedFoundations
  SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Pullback along a composite, as a monoidal isomorphism. -/
theorem exists_pullbackColourMap_of_comp {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) :
    ∃ e : pullbackColourMap hm g ⋙ pullbackColourMap hm f ≅ pullbackColourMap hm h,
      NatTrans.IsMonoidal e.hom ∧ ∀ M, ∃ h, e.hom.app M = eqToHom h := by
  subst w
  obtain ⟨e, he, he'⟩ := exists_colourPullback_comp f g
  exact ⟨e, he, he'⟩

/-- Pullback along a square, as a monoidal isomorphism. -/
theorem exists_pullbackColourMap_square {X Y Y' Z : Prestack k} {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    {φ' : X ⟶ Y'} {ψ' : Y' ⟶ Z} (w : φ ≫ ψ = φ' ≫ ψ') :
    ∃ e : pullbackColourMap hm ψ ⋙ pullbackColourMap hm φ ≅
        pullbackColourMap hm ψ' ⋙ pullbackColourMap hm φ',
      NatTrans.IsMonoidal e.hom ∧ ∀ M, ∃ h, e.hom.app M = eqToHom h := by
  obtain ⟨e, he, he'⟩ := exists_colourPullback_square w
  exact ⟨e, he, fun M => ⟨_, he' M⟩⟩

/-- Restriction of functions, for a given identification of the sheaves. -/
theorem restrictFunctions_eq_map {R R' Y T : Prestack k} {r : R ⟶ Y} {m : R' ⟶ R} {g : R' ⟶ T}
    {s : T ⟶ Y} (w : m ≫ r = g ≫ s) {M : ColoursQCoh hm Y}
    (α : (pullbackColourMap hm r).obj M ⟶ 𝟙_ _)
    (h : (pullbackColourMap hm g).obj ((pullbackColourMap hm s).obj M) =
      (pullbackColourMap hm m).obj ((pullbackColourMap hm r).obj M)) :
    restrictFunctions w α =
      eqToHom h ≫ (pullbackColourMap hm m).map α ≫ η (pullbackColourMap hm m) :=
  rfl

/-- **The values of powers** of a function, in two steps. -/
theorem comp_map_comp_eq_functionPower {S S' S'' B Z B' : Prestack k} {u : S ⟶ B'} {p : S ⟶ S'}
    {g : B' ⟶ Z} {v : S' ⟶ Z} (w : u ≫ g = p ≫ v) {d : B' ⟶ B} {q : S ⟶ S''} {y : S'' ⟶ B}
    (w' : u ≫ d = q ≫ y) {f : Z ⟶ B} (hd : g ≫ f = d) {r : S' ⟶ S''} (hq : p ≫ r = q) {𝒟 : Type*}
    [Category* 𝒟] [MonoidalCategory 𝒟] (Ψ : 𝒟 ⥤ ColoursQCoh hm B) [Ψ.Monoidal] {l : 𝒟}
    (φ : (Ψ ⋙ pullbackColourMap hm d).obj l ⟶ 𝟙_ _) (m : ℕ) {T : ColoursQCoh hm S'}
    {x : ((Ψ ⋙ pullbackColourMap hm f) ⋙ pullbackColourMap hm v).obj (tensorPow l m) ⟶
      ((Ψ ⋙ pullbackColourMap hm y) ⋙ pullbackColourMap hm r).obj (tensorPow l m)}
    (hx : ∃ h, x = eqToHom h)
    {a : ((Ψ ⋙ pullbackColourMap hm y) ⋙ pullbackColourMap hm r).obj (tensorPow l m) ⟶ T}
    {β : (pullbackColourMap hm p).obj T ⟶ 𝟙_ _}
    (hv : (pullbackColourMap hm p).map (x ≫ a) ≫ β =
      restrictFunctions w (M := (Ψ ⋙ pullbackColourMap hm f).obj (tensorPow l m))
        (functionPower ((Ψ ⋙ pullbackColourMap hm f) ⋙ pullbackColourMap hm g)
          (eqToHom (colourPullback_obj_of_comp hd (Ψ.obj l)).symm ≫ φ) m)) :
    eqToHom (colourPullback_obj_of_comp hq ((Ψ ⋙ pullbackColourMap hm y).obj (tensorPow l m))) ≫
      (pullbackColourMap hm p).map a ≫ β =
        functionPower ((Ψ ⋙ pullbackColourMap hm y) ⋙ pullbackColourMap hm q)
          (restrictFunctions w' (M := Ψ.obj l) φ) m := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨ξ, _, hξ⟩ := exists_pullbackColourMap_of_comp (hm := hm) hd
  obtain ⟨ζ, _, hζ⟩ := exists_pullbackColourMap_square (hm := hm) w'.symm
  have h₂ : (pullbackColourMap hm p).obj ((pullbackColourMap hm v).obj
      ((Ψ ⋙ pullbackColourMap hm f).obj (tensorPow l m))) =
        (pullbackColourMap hm u).obj ((pullbackColourMap hm g).obj
          ((Ψ ⋙ pullbackColourMap hm f).obj (tensorPow l m))) := (colourPullback_obj_eq w _).symm
  have h₄ : (pullbackColourMap hm q).obj ((pullbackColourMap hm y).obj (Ψ.obj l)) =
      (pullbackColourMap hm u).obj ((pullbackColourMap hm d).obj (Ψ.obj l)) :=
    (colourPullback_obj_eq w' _).symm
  have h₅ := hv.trans (restrictFunctions_eq_map w _ h₂)
  have h₆ := eqToHom_comp_map_comp_eq_functionPower ξ hξ ζ hζ (Ψ := Ψ) (v := pullbackColourMap hm v)
    (r := pullbackColourMap hm r) (p := pullbackColourMap hm p) (l := l) (φ := φ) (m := m) (a := a)
    (β := β) (h := h) (h₁ := (colourPullback_obj_of_comp hd (Ψ.obj l)).symm) (h₂ := h₂)
    h₅ (colourPullback_obj_of_comp hq ((Ψ ⋙ pullbackColourMap hm y).obj (tensorPow l m))) h₄
  exact h₆.trans (congrArg (fun x => functionPower
    ((Ψ ⋙ pullbackColourMap hm y) ⋙ pullbackColourMap hm q) x m)
      (restrictFunctions_eq_map w' _ h₄).symm)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **Functions on the local systems with values in an open part**, as a telescope of multiples of
the functions on the local systems with values in `Z`. -/
theorem exists_telescope_openPart [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {Z B B' : Prestack k}
    {f : Z ⟶ B} (ha : IsAffineMorphism (Hom.points (localSystemsMap X f)))
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : B' ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B' ⟶ Z} (hg : t ≫ subprestackMap Z hS = g)
    (hga : IsAffineMorphism (Hom.points g)) {d : B' ⟶ B} (hd : g ≫ f = d)
    -- the line
    {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ ColoursQCoh hm B} [Ψ.Monoidal] {l : 𝒟}
    (hl : toSkeleton ((Ψ ⋙ pullbackColourMap hm f).obj l) ∈ bundleClasses Z)
    {κ : 𝟙_ _ ⟶ (Ψ ⋙ pullbackColourMap hm f).obj l}
    (hκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {φ : (Ψ ⋙ pullbackColourMap hm d).obj l ⟶ 𝟙_ _} [IsIso φ]
    (hφ : (pullbackColourMap hm g).map κ ≫ eqToHom (colourPullback_obj_of_comp hd (Ψ.obj l)).symm ≫
      φ = η (pullbackColourMap hm g))
    -- the functions
    {e : ColoursQCoh hm (localSystems X B)}
    {ε₁ : (pullbackColourMap hm (localSystemsMap X f)).obj e ⟶ 𝟙_ _}
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ e =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ ε₁)
    {A : ColoursQCoh hm (localSystems X B)}
    {β : (pullbackColourMap hm (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ A =>
      (pullbackColourMap hm (localSystemsMap X d)).map φ ≫ β)
    (θ : (Ψ ⋙ pullbackColourMap hm f) ⋙ pullbackColourMap hm (evaluationAt x Z) ≅
      (Ψ ⋙ pullbackColourMap hm (evaluationAt x B)) ⋙ pullbackColourMap hm (localSystemsMap X f))
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ K, ∃ h, θ.hom.app K = eqToHom h)
    {r : ∀ m, tensorPow l m ⊗ l ⟶ tensorPow l (m + 1)} (hr : ∀ m, r m = (tensorPowShift l m).hom) :
    let F := pullbackColourMap hm (localSystemsMap X f)
    let Ψ' := Ψ ⋙ pullbackColourMap hm (evaluationAt x B)
    ∃ (σ : ∀ m, Ψ'.obj (tensorPow l m) ⊗ e ⟶ Ψ'.obj (tensorPow l (m + 1)) ⊗ e) (a : _ ⟶ A)
      (b : A ⟶ _), (∀ m, F.map (σ m) ≫ vectorMul F (𝟙 _) ε₁ = vectorMul F (𝟙 _) ε₁ ≫
        sectionMul (Ψ' ⋙ F) (ε (pullbackColourMap hm (evaluationAt x Z)) ≫
          (pullbackColourMap hm (evaluationAt x Z)).map κ ≫ θ.hom.app l) (r m)) ∧
      Triangle.mk (telescopeMap.{u} (fun m => Ψ'.obj (tensorPow l m) ⊗ e) σ) a b ∈
        distTriang (ColoursQCoh hm (localSystems X B)) ∧
      ∀ m, ∃ c : _ ⟶ 𝟙_ _, (pullbackColourMap hm (localSystemsMap X d)).map
        (Sigma.ι (fun m : ULift.{u} ℕ => Ψ'.obj (tensorPow l m.down) ⊗ e) ⟨m⟩ ≫ a) ≫ β =
          eqToHom (colourPullback_obj_of_comp ((localSystemsMap_comp X g f).symm.trans
            (congrArg _ hd)) _) ≫ (pullbackColourMap hm (localSystemsMap X g)).map
              (vectorMul F (𝟙 _) ε₁) ≫ c ∧
          eqToHom (colourPullback_obj_of_comp ((localSystemsMap_comp X g f).symm.trans
            (congrArg _ hd)) _) ≫ c = functionPower
              (Ψ' ⋙ pullbackColourMap hm (localSystemsMap X d))
                (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm (M := Ψ.obj l) φ)
                  m := by
  intro F Ψ'
  let P := Ψ ⋙ pullbackColourMap hm f
  let φ₀ : (P ⋙ pullbackColourMap hm g).obj l ⟶ 𝟙_ _ :=
    eqToHom (colourPullback_obj_of_comp hd (Ψ.obj l)).symm ≫ φ
  have (m : ℕ) := isIso_functionPower (P ⋙ pullbackColourMap hm g) φ₀ m
  obtain ⟨T, a₁, b₁, β₁, hT, hβ₁, hv₁⟩ := exists_telescope_openSystems x hJ hS hSJ ht hg hga
    (P := P) hl hκ (φ := φ₀) hφ (K := tensorPow l) (r := r)
    (ψ := functionPower (P ⋙ pullbackColourMap hm g) φ₀)
    (fun m => by rw [hr]; exact map_tensorPowShift_comp_functionPower m) θ
  obtain ⟨σ, a, b, hσ, hT', hv₂⟩ := exists_telescope_multiples ha
    ((localSystemsMap_comp X g f).symm.trans (congrArg _ hd)) (Ψ := Ψ') hT hβ₁ hε hβ
  refine ⟨σ, a, b, hσ, hT', fun m => ⟨_, (hv₂ m).trans (congrArg (eqToHom _ ≫ ·)
    ((congrArg (· ≫ β₁) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))), ?_⟩⟩
  exact comp_map_comp_eq_functionPower (localSystemsMap_comp_evaluationAt x g).symm
    (localSystemsMap_comp_evaluationAt x d).symm (f := f) hd (r := localSystemsMap X f)
    ((localSystemsMap_comp X g f).symm.trans (congrArg _ hd)) Ψ φ m (T := T)
    (x := θ.hom.app (tensorPow l m)) (hθ (tensorPow l m)) (β := β₁) (hv₁ m)

end MainEquivalence

end
