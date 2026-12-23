import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedImages
import Canon.Lemmas.MainEquivalence.Reducible.VectorSteps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# Functions on reduced local systems

Let `f : Z ⟶ W` be a map of prestacks such that the local systems with values in `Z` are affine
over those with values in `W`, and let `𝓜` be the functions on them.  A vector `κ` over `Z` with
values in a sheaf on `W` acts on the functions by its value at a point `x` of the curve.

Let `i` be a map to an open part of `Z` such that the functions along `i` are the telescope of
products with `κ`.  The functions on the local systems with values in this part that are reduced
along `i` at `x` are the telescope of products of `𝓜` with values at `x`.

## Main definitions and results

* `MainEquivalence.valueVector`: the value of a vector at `x`.
* `MainEquivalence.exists_triangle_functions`: functions as telescopes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Simplicial MonoidalCategory Pretriangulated Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z W : Prestack k} [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X)

/-- Values at `x` and maps of prestacks. -/
def evaluationIso (f : Z ⟶ W) :
    pullbackColourMap hm f ⋙ pullbackColourMap hm (evaluationAt x Z) ≅
      pullbackColourMap hm (evaluationAt x W) ⋙ pullbackColourMap hm (localSystemsMap X f) :=
  pullbackColourMapComp hm (evaluationAt x Z) f ≪≫
    pullbackColourMapOfEq hm (localSystemsMap_comp_evaluationAt x f)

instance (f : Z ⟶ W) : NatTrans.IsMonoidal (evaluationIso (hm := hm) x f).hom := by
  unfold evaluationIso
  dsimp only [Iso.trans_hom]
  infer_instance

/-- The value at `x` of a vector over `Z`, as a vector over the local systems. -/
def valueVector {f : Z ⟶ W} {E : ColoursQCoh hm W} (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E) :
    𝟙_ _ ⟶ (pullbackColourMap hm (localSystemsMap X f)).obj
      ((pullbackColourMap hm (evaluationAt x W)).obj E) :=
  ε (pullbackColourMap hm (evaluationAt x Z)) ≫ (pullbackColourMap hm (evaluationAt x Z)).map κ ≫
    (evaluationIso x f).hom.app E

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- **The reduced local systems are affine** over the local systems with values in `W`. -/
theorem isAffineMorphism_reducedSystems_comp {BP BM : Prestack k}
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}
    (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS))) {f : Z ⟶ W}
    (ha : IsAffineMorphism (Hom.points (localSystemsMap X f))) :
    IsAffineMorphism (Hom.points (fibreProduct.fst _ _ ≫
      localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) : reducedSystems x i ⟶ _)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X W)
  have := pointSlice.quasicategory_base (localSystems X Z)
  have := pointSlice.quasicategory_base (reducedSystems x i)
  have e : fibreProduct.fst (evaluationAt x BP) i ≫
      localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) = (fibreProduct.fst _ _ ≫
        localSystemsMap X (t ≫ subprestackMap Z hS)) ≫ localSystemsMap X f := by
    rw [Category.assoc, ← localSystemsMap_comp, Category.assoc]
  exact e ▸ (isAffineMorphism_reducedSystems x hJ hS hSJ ht hb).comp ha

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **The functions on the reduced local systems** are a telescope of products of the functions `𝓜`
with values at `x`, if the functions along `i` are the telescope of products with `κ`. -/
theorem exists_triangle_functions {BP BM : Prestack k}
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}
    (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS))) {T : ColoursQCoh hm Z}
    {β : (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T =>
      (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).map φ ≫ β)
    -- the telescope
    {f : Z ⟶ W} {O₁ : ColoursQCoh hm W} {O : ℕ → ColoursQCoh hm W}
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O₁} {p : ∀ n, O₁ ⊗ O n ⟶ O (n + 1)} {a : _ ⟶ T}
    {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (O n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) _ _ ≫ (pullbackColourMap hm f).map (p n))
        a b ∈ distTriang (ColoursQCoh hm Z))
    -- functions on the local systems
    (ha : IsAffineMorphism (Hom.points (localSystemsMap X f)))
    {𝓜 : ColoursQCoh hm (localSystems X W)}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x W)).obj O₁}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x κ)
    -- functions on the reduced local systems
    {q : reducedSystems x i ⟶ localSystems X W}
    (hq : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) = q)
    {𝓡 : ColoursQCoh hm (localSystems X W)} {γ : (pullbackColourMap hm q).obj 𝓡 ⟶ 𝟙_ _}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm q).map φ ≫ γ) :
    let E := pullbackColourMap hm (evaluationAt x W)
    ∃ (a : _ ⟶ 𝓡) (b : _ ⟶ _), Triangle.mk (telescopeMap.{u} (fun n => 𝓜 ⊗ E.obj (O n)) fun n =>
      u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ E _ _ ≫ E.map (p n))) a b ∈
        distTriang (ColoursQCoh hm (localSystems X W)) := by
  intro E
  let G := pullbackColourMap hm (localSystemsMap X f)
  let A := pullbackColourMap hm (evaluationAt x Z)
  let F := pullbackColourMap hm f
  let e := evaluationIso (hm := hm) x f
  have hf := hasPerfectFibres_of_isAffineMorphism ha
  obtain ⟨R, aR, -⟩ := exists_colourPullback_adjunction (localSystemsMap X f) hf
  have hq' : IsAffineMorphism (Hom.points q) :=
    hq ▸ isAffineMorphism_reducedSystems_comp x hJ hS hSJ ht hb ha
  have h₂ : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) ≫
      localSystemsMap X f = q := by
    rw [← hq, ← localSystemsMap_comp, Category.assoc]
  obtain ⟨Q, aQ, -⟩ := exists_colourPullback_adjunction q (hasPerfectFibres_of_isAffineMorphism hq')
  obtain ⟨a', b', h⟩ := exists_triangle_reducedSystems x hJ hS hSJ ht hb hβ (𝟙_ _) hT aR
    (preservesCoproducts_directImage hf aR) h₂ aQ
  -- the terms
  let c (n : ℕ) : G.obj (E.obj (O n)) ≅ A.obj (F.obj (O n)) ⊗ 𝟙_ _ :=
    (e.app (O n)).symm ≪≫ (ρ_ _).symm
  have hc (n : ℕ) := isIso_directImageArrow (Functor.leftUnitor G) .id aR
    (bijective_map_comp_iso (bijective_functionsMap hf hα (E.obj (O n))) (c n).hom)
  have hγ' := isIso_directImageArrow (Functor.leftUnitor (pullbackColourMap hm q)) .id aQ hγ
  refine ⟨_, exists_telescope_of_iso h (fun n => @asIso _ _ _ _ _ (hc n))
    (fun n => map_comp_directImageArrow (Functor.leftUnitor G) .id aR ?_)
      (Q.mapIso (Functor.Monoidal.εIso _).symm ≪≫ (@asIso _ _ _ _ _ hγ').symm)⟩
  have h₃ := map_comp_whiskerRight_counit G hu (μ E _ _ ≫ E.map (p n))
  have h₄ := vector_comp_evaluation e κ (p n)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (c (n + 1)).hom) h₃).trans
    ((Category.assoc _ _ _).trans ((congrArg (functionsMap α _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρ_ _).inv) h₄).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv.app (O n) ≫ ·)
          (rightUnitor_inv_naturality _)).trans (Category.assoc _ _ _).symm))))).trans
            (Category.assoc _ _ _).symm)))

end MainEquivalence

end
