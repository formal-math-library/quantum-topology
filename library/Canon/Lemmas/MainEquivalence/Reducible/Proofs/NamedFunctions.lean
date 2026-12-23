import Canon.Lemmas.MainEquivalence.Reducible.CouniversalTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.NamedCounits
import Canon.Lemmas.MainEquivalence.Reducible.RestrictedForms

/-!
# Functions on reduced local systems as telescopes, with their restriction to the smaller group

Let functions along a map `BM ⟶ Z` to an open part of `Z` be a telescope of sheaves on `W`.  The
functions on the local systems with values in this part that are reduced to `BM` at a point `x` are
a telescope of products of functions `𝓜` with values at `x`.  On the local systems with values in
`BM` the maps from its terms are products of a form on `𝓜` with values at `x` of functions along
`BM ⟶ Z`.

## Main results

* `MainEquivalence.exists_namedTriangle_functions`: the functions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Simplicial MonoidalCategory Pretriangulated Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z W : Prestack k} [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X) {BP BM : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap SatakeTheory.Tori.preservesCoproducts_pullbackColourMap

/-- **The functions on the reduced local systems** are a telescope of products of the functions `𝓜`
with values at `x`, with named restrictions to the local systems of the smaller group. -/
theorem exists_namedTriangle_functions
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
    {j : BP ⟶ W} (hj : t ≫ subprestackMap Z hS ≫ f = j)
    {q : reducedSystems x i ⟶ localSystems X W}
    (hq : fibreProduct.fst _ _ ≫ localSystemsMap X j = q) :
    let E := pullbackColourMap hm (evaluationAt x W)
    let F := pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)
    let I := pullbackColourMap hm (localSystemsMap X (i ≫ j))
    let hi : (i ≫ t ≫ subprestackMap Z hS) ≫ f = i ≫ j := by simp [← hj]
    ∃ (𝓡 : ColoursQCoh hm (localSystems X W)) (γ : (pullbackColourMap hm q).obj 𝓡 ⟶ 𝟙_ _)
      (a' : _ ⟶ 𝓡) (b' : _ ⟶ _),
      (∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm q).map φ ≫ γ) ∧
      Triangle.mk (telescopeMap.{u} (fun n => 𝓜 ⊗ E.obj (O n)) fun n =>
        u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ E _ _ ≫ E.map (p n))) a' b' ∈
          distTriang (ColoursQCoh hm (localSystems X W)) ∧
      ∀ n : ℕ, I.map (Sigma.ι (fun n : ULift.{u} ℕ => 𝓜 ⊗ E.obj (O n.down)) ⟨n⟩ ≫ a') ≫
          imageForm (pullbackColourMapOfEq hm (toReducedSystems_comp x i j hq)) γ =
        δ I _ _ ≫ (imageForm (pullbackColourMapOfEq hm ((localSystemsMap_comp X _ _).symm.trans
            (congrArg (localSystemsMap X) hi))) α ⊗ₘ (evaluationIso x (i ≫ j)).inv.app (O n) ≫
          imageForm (.refl _) ((pullbackColourMapOfEq hm hi).hom.app (O n) ≫ F.map (Sigma.ι
            (fun n : ULift.{u} ℕ => (pullbackColourMap hm f).obj (O n.down)) ⟨n⟩ ≫ a) ≫ β)) ≫
              (λ_ _).hom := by
  intro E F I hi
  have hf := hasPerfectFibres_of_isAffineMorphism ha
  obtain ⟨K, ⟨aK⟩⟩ : ∃ K : ColoursQCoh hm (localSystems X Z) ⥤ ColoursQCoh hm (localSystems X W),
      Nonempty (pullbackColourMap hm (localSystemsMap X f) ⊣ K) :=
    (exists_colourPullback_adjunction (localSystemsMap X f) hf).imp fun _ ⟨a, _⟩ => ⟨a⟩
  let := aK.rightAdjointCommShift ℤ
  have := aK.commShift_of_leftAdjoint ℤ
  have : K.IsTriangulated := aK.isTriangulated_rightAdjoint
  have := preservesCoproducts_directImage hf aK
  obtain ⟨p', hp'⟩ : ∃ p', fibreProduct.fst _ _ ≫
      localSystemsMap X (t ≫ subprestackMap Z hS) = p' := ⟨_, rfl⟩
  have hpq : p' ≫ localSystemsMap X f = q := by
    rw [← hp', ← hq, ← hj, Category.assoc, ← localSystemsMap_comp, Category.assoc]
  have hq' : HasPerfectFibres q := hasPerfectFibres_of_isAffineMorphism (by
    rw [← hpq, ← hp', Category.assoc, ← localSystemsMap_comp, Category.assoc]
    exact isAffineMorphism_reducedSystems_comp x hJ hS hSJ ht hb ha)
  obtain ⟨Q, ⟨aQ⟩⟩ : ∃ Q : ColoursQCoh hm (reducedSystems x i) ⥤ ColoursQCoh hm (localSystems X W),
      Nonempty (pullbackColourMap hm q ⊣ Q) :=
    (exists_colourPullback_adjunction q hq').imp fun _ ⟨a, _⟩ => ⟨a⟩
  have hγ (N) : Function.Bijective fun φ : N ⟶ Q.obj (𝟙_ _) =>
      (pullbackColourMap hm q).map φ ≫ aQ.counit.app _ := (aQ.homEquiv N (𝟙_ _)).symm.bijective
  obtain ⟨ψ, hψ, h₁⟩ := exists_couniversal_toReducedSystems x hJ hS hSJ ht hb hβ hp'
  obtain ⟨z, z', h, hz⟩ := exists_telescope_functions (evaluationIso x f)
    (pullbackColourMapOfEq hm hpq) (pullbackColourMapOfEq hm (toReducedSystems_comp x i j hq))
    (pullbackColourMapOfEq hm (toReducedSystems_comp x i _ hp'))
    (pullbackColourMapOfEq hm ((localSystemsMap_comp X _ _).symm.trans
      (congrArg (localSystemsMap X) hi))) (evaluationIso x _) (pullbackColourMapOfEq hm hi)
    (evaluationIso x (i ≫ j)) aK
    (comp_map_eq_comp_of_eqToHom (exists_pullbackColourMapOfEq_app hm hpq)
      (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _)
        (exists_pullbackColourMapOfEq_app hm _)) (comp_map_inv_eq_of_eqToHom
          (exists_evaluationIso_app x f) (exists_pullbackColourMapOfEq_app hm _)
            (exists_evaluationIso_app x _) (exists_pullbackColourMapOfEq_app hm hi)
              (exists_evaluationIso_app x _)) hψ h₁ hT (bijective_functionsMap hf hα) hu hγ
  exact ⟨_, _, z, z', hγ, h, hz⟩

end MainEquivalence
