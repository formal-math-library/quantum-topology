import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.LocalSystems
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PowersOfIntegrals
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RestrictedFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SumOfValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SymmetricFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.UniversalSymmetricAlgebras

/-!
# Functions on local systems with values in a linear family

Let `Z ⟶ BG` be an affine family, for a connected reductive group `G`, whose pullback to the trivial
torsor has coordinates that are linear in a representation.  On the local systems on a smooth proper
connected curve with values in `Z` there are the integrals over the curve of the linear functions.
The functions on these local systems are the symmetric algebra of the integrals: near finite subsets
of the curve the functions are the symmetric algebra of the sums of the values at the points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main result

* `MainEquivalence.isSymmetricAlgebra_localSystems`
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal InfinityCat BraidRep

noncomputable section

namespace MainEquivalence

section Categories

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

/-- Inverse images of three arrows with a given composite. -/
theorem map_comp_map_comp_map_comp {A₀ A₁ A₂ A₃ : C} {x : A₀ ⟶ A₁} {y : A₁ ⟶ A₂} {z : A₂ ⟶ A₃}
    {e : A₀ ⟶ A₃} (h : x ≫ y ≫ z = e) {Y : D} (w : F.obj A₃ ⟶ Y) :
    F.map x ≫ F.map y ≫ F.map z ≫ w = F.map e ≫ w := by
  simp [← h]

/-- Arrows from the target of a universal arrow, up to an identification. -/
theorem exists_comp_map_eqToHom {A : D} {M : C} {m : A ⟶ F.obj M} (hm : F.IsUniversalArrowTo m)
    {M' : C} {Y : D} (h : F.obj M' = Y) (x : A ⟶ Y) :
    ∃ v : M ⟶ M', m ≫ F.map v ≫ eqToHom h = x := by
  subst h
  obtain ⟨v, hv⟩ := (hm _).2 x
  exact ⟨v, by simpa using hv⟩

end Categories

section Squares

variable {k : Type u} [Field k] [CharZero k] {S S' R R' P P' D D' B Z V : Prestack k} {g : S' ⟶ S}
  {π : R ⟶ S} {π' : R' ⟶ S'} {l₀ : R' ⟶ R} (w₀ : π' ≫ g = l₀ ≫ π) {M : sheafColours R}
  {C : sheafColours S} {γ : (colourPullback g).obj C ⟶ 𝟙_ _} {u : M ⟶ (colourPullback π).obj C}

/-- **Symmetric algebras along universal arrows** of sheaves. -/
theorem isSymmetricAlgebra_of_restrictFunctions {F : sheafColours S}
    {φ : (colourPullback g).obj F ⟶ 𝟙_ _} {b : sheafColours R}
    {α' : (colourPullback l₀).obj M ⟶ 𝟙_ _} {β : (colourPullback l₀).obj b ⟶ 𝟙_ _}
    (hφ : ∀ E, Function.Bijective fun x : E ⟶ F => (colourPullback g).map x ≫ φ)
    (hφ' : ∀ E, Function.Injective fun x : E ⟶ (colourPullback π).obj F =>
      (colourPullback l₀).map x ≫ restrictFunctions w₀ φ)
    (h : IsSymmetricAlgebra (colourPullback l₀) α' β)
    (hu : (colourPullback l₀).map u ≫ restrictFunctions w₀ γ = α')
    (hu' : ∀ n, (colourPullback π).IsUniversalArrowTo
      (tensorPowMap u n ≫ (tensorPowIso (colourPullback π) C n).hom))
    {ζ : b ⟶ (colourPullback π).obj F} (hζ : (colourPullback π).IsUniversalArrowTo ζ)
    (hζ' : (colourPullback l₀).map ζ ≫ restrictFunctions w₀ φ = β) :
    IsSymmetricAlgebra (colourPullback g) γ φ := by
  obtain ⟨e, he, he'⟩ := exists_colourPullback_square w₀
  refine isSymmetricAlgebra_of_isUniversalArrowTo e hφ (fun E => ?_) h ?_ hu' hζ ?_
  · rw [inv_app_comp_eq_restrictFunctions w₀ he']
    exact hφ' E
  · rw [inv_app_comp_eq_restrictFunctions w₀ he']
    exact hu
  · rw [inv_app_comp_eq_restrictFunctions w₀ he']
    exact hζ'

variable {q : P ⟶ R} {q' : P' ⟶ R'} {l₁ : P' ⟶ P} (w₁ : q' ≫ l₀ = l₁ ≫ q) {ρ : D ⟶ S}
  {ρ' : D' ⟶ S'} {l₂ : D' ⟶ D} (w₂ : ρ' ≫ g = l₂ ≫ ρ) {σ : D ⟶ B} {σ' : D' ⟶ Z} {f : Z ⟶ B}
  (wσ : σ' ≫ f = l₂ ≫ σ) {t : P ⟶ D} {t' : P' ⟶ D'} (ht : t' ≫ l₂ = l₁ ≫ t) {s : P ⟶ S}
  (hs : q ≫ π = s) (hs' : t ≫ ρ = s) (hρ : t' ≫ ρ' = q' ≫ π') {v : V ⟶ R} {c : R' ⟶ V}
  (hc : c ≫ v = l₀) {N : sheafColours B} {α : (colourPullback f).obj N ⟶ 𝟙_ _}
  {α' : (colourPullback v).obj M ⟶ 𝟙_ _}
  {m : (colourPullback (t ≫ σ)).obj N ⟶ (colourPullback q).obj M}
  {η : (colourPullback σ).obj N ⟶ (colourPullback ρ).obj C}
  (hγ : (colourPullback l₂).map η ≫ restrictFunctions w₂ γ = restrictFunctions wσ α)
  (hu : m ≫ (colourPullback q).map u ≫ eqToHom (colourPullback_obj_of_comp hs C).symm =
    MainEquivalence.restrictArrow t rfl hs' η)

include w₁ ht hρ hγ hu

/-- The integral `γ` of the functions `α`, at the marks. -/
theorem map_comp_restrictFunctions_integral (w₃ : (t' ≫ σ') ≫ f = l₁ ≫ t ≫ σ) :
    (colourPullback l₁).map m ≫
        restrictFunctions w₁ ((colourPullback l₀).map u ≫ restrictFunctions w₀ γ) =
      restrictFunctions w₃ α := by
  have w₄ : (q' ≫ π') ≫ g = l₁ ≫ s := by
    rw [← hρ, Category.assoc, w₂, ← Category.assoc, ht, Category.assoc, hs']
  refine Eq.trans ?_ (map_comp_restrictFunctions_of_comp
    (e := MainEquivalence.restrictArrow t rfl hs' η) w₂ wσ hγ ht ⟨_, _, rfl⟩ hρ rfl w₄ w₃)
  exact (congrArg ((colourPullback l₁).map m ≫ ·) ((restrictFunctions_map_comp w₁ u _).trans
    (congrArg ((colourPullback l₁).map ((colourPullback q).map u) ≫ ·)
      (restrictFunctions_restrictFunctions w₁ w₀ w₄ γ _)))).trans (map_comp_map_comp_map_comp hu _)

/-- **The integral of linear functions** is the sum of their values at the points. -/
theorem map_comp_restrictFunctions_eq_restrictFunctionsOver (hq : IsUniversallyLeftAdjointable q)
    (hq' : SSet.leftFibrations (Hom.points q))
    (sq : IsPullback (Hom.points l₁) (Hom.points q') (Hom.points q) (Hom.points l₀))
    (hm : (colourPullback q).IsUniversalArrowTo m) (w₃ : (t' ≫ σ') ≫ f = l₁ ≫ t ≫ σ)
    (w₄ : (q' ≫ c) ≫ v = l₁ ≫ q)
    (hm' : (colourPullback l₁).map m ≫ restrictFunctions w₄ α' = restrictFunctions w₃ α) :
    (colourPullback l₀).map u ≫ restrictFunctions w₀ γ = restrictFunctionsOver hc α' :=
  eq_of_map_comp_restrictFunctions w₁ hq hq' sq hm
    ((map_comp_restrictFunctions_integral w₀ w₁ w₂ wσ ht hs hs' hρ hγ hu w₃).trans
      (hm'.symm.trans (congrArg ((colourPullback l₁).map m ≫ ·)
        (restrictFunctions_restrictFunctionsOver hc w₁ rfl w₄ α').symm)))

end Squares

variable {k : Type u} [Field k]

/-- A product of maps is a fibre product. -/
theorem isPullback_prodMap_interchange {S' S P R : Prestack k} (g : S' ⟶ S) (q : P ⟶ R) :
    IsPullback (Hom.points (prod.map g (𝟙 P))) (Hom.points (prod.map (𝟙 S') q))
      (Hom.points (prod.map (𝟙 S) q)) (Hom.points (prod.map g (𝟙 R))) := by
  refine (IsPullback.of_right (h₁₂ := Hom.points (prod.fst S' R)) (h₂₂ := Hom.points (prod.fst S R))
    (v₁₃ := Hom.points g) ?_ ?_ (isPullback_prodMap g R)).flip
  · have e₁ : Hom.points (prod.map (𝟙 S') q) ≫ Hom.points (prod.fst S' R) =
        Hom.points (prod.fst S' P) := congrArg Hom.points (prodMap_fst S' q)
    have e₂ : Hom.points (prod.map (𝟙 S) q) ≫ Hom.points (prod.fst S R) =
        Hom.points (prod.fst S P) := congrArg Hom.points (prodMap_fst S q)
    rw [e₁, e₂]
    exact isPullback_prodMap g P
  · have h : prod.map (𝟙 S') q ≫ prod.map g (𝟙 R) = prod.map g (𝟙 P) ≫ prod.map (𝟙 S) q := by
      simp only [prodMap_comp_prodMap, Category.comp_id, Category.id_comp]
    exact congrArg Hom.points h

variable [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {B Z : Prestack k}
  {η₀ : classifyingPoints k H ⟶ B.obj} {f : Z ⟶ B}

/-- **Functions on local systems with values in a linear family** are the symmetric algebra of the
integral of the linear functions over the curve. -/
theorem isSymmetricAlgebra_localSystems (X : Over (Spec (CommRingCat.of k)))
    [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [Nonempty X.left] (hH : HopfAlgebra.IsReductive k H) (hη₀ : IsClassifyingStack k H η₀)
    (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
    (hZ : IsDerivedStack Z.obj) {J : Type u} [Finite J] {N : sheafColours B}
    {α : (colourPullback f).obj N ⟶ 𝟙_ _} :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let g := strictPullback.fst p f hf
    ∀ {u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)}, Nonempty (IsColimit (Cofan.mk _ u)) →
      (HasCoordinates (colourPullback g) fun j => ε (colourPullback g) ≫
        (colourPullback g).map (u j) ≫ restrictFunctions (strictPullback.condition p f hf).symm α) →
      -- the integral of the linear functions
      ∀ {C : sheafColours (localSystems X B)} {η : (colourPullback (universalMap X B)).obj N ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C},
      (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η →
      ∀ {γ : (colourPullback (localSystemsMap X f)).obj C ⟶ 𝟙_ _},
      (colourPullback (prod.map (localSystemsMap X f) (𝟙 _))).map η ≫
          restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X f).symm α →
      -- the functions on the local systems
      ∀ {F : sheafColours (localSystems X B)}
        {φ : (colourPullback (localSystemsMap X f)).obj F ⟶ 𝟙_ _},
      (∀ M, Function.Bijective fun x : M ⟶ F => (colourPullback (localSystemsMap X f)).map x ≫ φ) →
      IsSymmetricAlgebra (colourPullback (localSystemsMap X f)) γ φ := by
  intro p g u hu hc C η hη γ hγ F φ hφ
  have := quasicategory_dgAlgebra k
  have hw {P R : Prestack k} (q : P ⟶ R) :
      prod.map (𝟙 _) q ≫ prod.map (localSystemsMap X f) (𝟙 R) =
        prod.map (localSystemsMap X f) (𝟙 P) ≫ prod.map (𝟙 _) q := by
    simp only [prodMap_comp_prodMap, Category.comp_id, Category.id_comp]
  -- functions near finite subsets
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k)
    (ranSpreadMap X f) (leftFibrations_ranSpreadMap X hf) (isAffineMorphism_ranSpreadMap X hf ha)
  have hβ (E) : Function.Bijective fun x : E ⟶ R.obj (𝟙_ _) =>
      (colourPullback (ranSpreadMap X f)).map x ≫ adj.counit.app (𝟙_ _) := by
    have h : (fun x : E ⟶ R.obj (𝟙_ _) => (colourPullback (ranSpreadMap X f)).map x ≫
        adj.counit.app (𝟙_ _)) = (adj.homEquiv E (𝟙_ _)).symm :=
      funext fun x => (adj.homEquiv_counit _ _ _).symm
    exact h ▸ (adj.homEquiv E (𝟙_ _)).symm.bijective
  obtain ⟨M, m, α', hm, hM, hα'⟩ := exists_isSumOfValues_mark X hf α
  obtain ⟨ζ, hζ, hζ'⟩ := exists_isUniversalArrowTo_functions X hf ha hβ hφ
  -- local systems near finite subsets
  obtain ⟨c, hc₁, hc₂⟩ := SatakeTheory.exists_hom_of_isPullback
    (strictPullback.isPullback_points (ranEvaluation X B) (ranSpreadMap X f)
      (leftFibrations_ranSpreadMap X hf)) (prod.map (localSystemsMap X f) (𝟙 (ranSpace X)))
      (ranEvaluation X Z) (ranEvaluation_ranSpreadMap X f).symm
  have h := IsSymmetricAlgebra.restrictFunctionsOver hc₁
    (isSymmetricAlgebra_of_isSumOfValues X hH hη₀ hf ha hZ hu hc hβ hM)
  have hb : restrictFunctionsOver hc₁ (restrictFunctions (strictPullback.condition
      (ranEvaluation X B) (ranSpreadMap X f) (leftFibrations_ranSpreadMap X hf)).symm
        (adj.counit.app (𝟙_ _))) =
      restrictFunctions (ranEvaluation_ranSpreadMap X f) (adj.counit.app (𝟙_ _)) :=
    map_restrictFunctions _ hc₂ (ranEvaluation_ranSpreadMap X f) _ _
  rw [hb] at h
  -- the sum over the points and the integral
  obtain ⟨v, hv⟩ := exists_comp_map_eqToHom hm
    (colourPullback_obj_of_comp (prodMap_fst _ _) C).symm (MainEquivalence.restrictArrow
      (prod.map (𝟙 _) (markedRan.tuple X PUnit ≫ entryPoint X PUnit.unit)) rfl (prodMap_fst _ _) η)
  have w₃ : valueAtMark X (universalMap X Z) ≫ f =
      prod.map (localSystemsMap X f) (𝟙 _) ≫ valueAtMark X (universalMap X B) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (prodMap_localSystemsMap_universal X f).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ universalMap X B) (hw _)).trans (Category.assoc _ _ _))))
  have w₄ : (prod.map (𝟙 _) (markedRan.subset X PUnit) ≫ c) ≫ nearSections.toBase X hf =
      prod.map (localSystemsMap X f) (𝟙 _) ≫ prod.map (𝟙 _) (markedRan.subset X PUnit) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc₁).trans (hw _))
  have hv' : (colourPullback (prod.map (localSystemsMap X f) (𝟙 (ranSpace X)))).map v ≫
      restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (ranSpace X))).symm γ =
        restrictFunctionsOver hc₁ α' :=
    map_comp_restrictFunctions_eq_restrictFunctionsOver _ (hw _) _ _ (hw _) (prodMap_fst _ _)
      (prodMap_fst _ _) ((prodMap_fst _ _).trans (prodMap_fst _ _).symm) hc₁ hγ hv
      (isUniversallyLeftAdjointable_prodMap_subset X PUnit _) (leftFibrations_prodMap_subset X _ _)
      (isPullback_prodMap_interchange _ _) hm w₃ w₄ (hα' w₄ w₃
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc₂)))
  exact isSymmetricAlgebra_of_restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 _)).symm hφ
    (fun E => (bijective_map_restrictFunctions (mappingFibration.leftFibrations_postcomp hf)
      (isAffineMorphism_localSystemsMap hf ha) (isPullback_prodMap _ _) _ hφ E).1) h hv'
    (isUniversalArrowTo_tensorPow hm hη hv) hζ hζ'

end MainEquivalence

end
