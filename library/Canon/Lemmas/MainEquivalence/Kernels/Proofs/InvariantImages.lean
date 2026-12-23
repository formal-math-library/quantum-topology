import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels

/-!
# Direct images of universal invariant arrows

A finite group acts on a sheaf `N` on `W'` over `D'`, and `N` has a universal invariant arrow to the
inverse image of a sheaf `F` on `D'`.  Let `D' ⟶ D` be a base change of a prestack with compact
units and a perfect cover, such as an affine space, and `W'` its base change along `W ⟶ D`.  Then
the direct image of `N` on `W` has a universal invariant arrow to the inverse image of the direct
image of `F`.

## Main result

* `SatakeTheory.MainEquivalence.IsUniversalInvariant.exists_directImage`: the universal arrow.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor
open Limits (PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)] {A Y : Prestack k}
  {c : Y ⟶ A} (hc : IsPerfectCover c)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))
  {D W D' W' : Prestack k} {q : W ⟶ D} (hq : IsUniversallyLeftAdjointable q) {b : D' ⟶ D}
  {e : W' ⟶ W} {r : W' ⟶ D'} {a : D' ⟶ A}
  (h : IsPullback (Hom.points a) (Hom.points b) A.proj D.proj)

include hA h in
/-- Pullback along base changes of a prestack with compact units has a right adjoint that is
pointwise and preserves coproducts. -/
theorem exists_rightAdjoint_preservesCoproducts :
    HasPointwisePushforward b ∧ ∃ S, Nonempty (colourPullback b ⊣ S) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) S := by
  have hb := leftFibrations_dgPointsMap _
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) h A.property)
  have hA := hA.of_isPullback (isPullback_dgPointsMap_of_proj h) (leftFibrations_dgPointsAlgebra D)
  rw [Category.comp_id] at hA
  obtain ⟨S, adj, hS⟩ := exists_projection_of_hasCompactUnits hb hA
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ := RankOne.preadditiveColours hm D'
  have := hasCoproductsColours hm D
  have := hasCoproductsColours hm D'
  have := Tori.preservesCoproducts_tensorLeft (hq := hm) (Y := D)
  have := Tori.preservesCoproducts_tensorLeft (hq := hm) (Y := D')
  exact ⟨(exists_pushforward_of_hasCompactUnits _ hb hA).1, S, ⟨adj⟩, fun J =>
    preservesColimitsOfShape_of_projectionMapRight (C := RankOne.ColoursQCoh hm D)
      (D := RankOne.ColoursQCoh hm D') adj J⟩

variable (h' : IsPullback (Hom.points r) (Hom.points e) (Hom.points b) (Hom.points q))
  {H : Type*} [Group H] [Finite H] {s : H → (W ⟶ W)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {t : H → (W' ⟶ W')} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)} (hsq : ∀ σ, s σ ≫ q = q)
  (htr : ∀ σ, t σ ≫ r = r) (hte : ∀ σ, t σ ≫ e = e ≫ s σ)

include hc hA hq h h'

/-- **Direct images along base changes** of a prestack with a perfect cover keep universal
invariant arrows. -/
theorem IsUniversalInvariant.exists_directImage (w : r ≫ b = e ≫ q) (M : ActedSheaf hs)
    (N : ActedSheaf ht) {α : (colourPullback e).obj M.obj ⟶ N.obj} (hα : IsDirectImage e α)
    (hα' : ∀ σ, ((M.pullback ht e hte).move σ).hom ≫ (colourPullback (t σ)).map α =
      α ≫ (N.move σ).hom) {F : sheafColours D'} {ν : N.obj ⟶ (colourPullback r).obj F}
    (hν : IsUniversalInvariant (fun _ : Unit => N.toBase htr) fun _ => ν) {K : sheafColours D}
    {β : (colourPullback b).obj K ⟶ F} (hβ : IsDirectImage b β) :
    ∃ μ : M.obj ⟶ (colourPullback q).obj K,
      IsUniversalInvariant (fun _ : Unit => M.toBase hsq) (fun _ => μ) ∧
        (colourPullback e).map μ ≫ pullImage w β = α ≫ ν := by
  obtain ⟨hP, S, ⟨adj⟩, hS⟩ := exists_rightAdjoint_preservesCoproducts hA h
  have hb : SSet.leftFibrations (Hom.points b) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) h A.property
  have hε (X) : IsDirectImage e (pullImage w (adj.counit.app X)) :=
    (isDirectImage_counit adj X).pullImage_of_leftFibration hb hP
      (isPullback_dgPointsMap_of_points h' w) w
  choose ρ hρ using fun X (x : N.obj ⟶ (colourPullback r).obj X) => (hε X M.obj).2 (α ≫ x)
  let w' : colourPullback q ⋙ colourPullback e = colourPullback b ⋙ colourPullback r :=
    (colourPullback_of_comp w.symm).trans (colourPullback_comp rfl)
  have hw' {X : sheafColours D'} {Z : sheafColours D} (y : M.obj ⟶ (colourPullback q).obj Z)
      (ε : (colourPullback b).obj Z ⟶ X) : (colourPullback e).map y ≫ pullImage w ε =
        MainEquivalence.squareArrow w' y ≫ (colourPullback r).map ε := (Category.assoc _ _ _).symm
  have hρ' (X x) : MainEquivalence.squareArrow w' (ρ X x) ≫
      (colourPullback r).map (adj.counit.app X) = α ≫ x := (hw' _ _).symm.trans (hρ X x)
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_of_isPullback hb h'.flip hq)
  have hu := (Adjunction.ofIsRightAdjoint (colourPullback r)).isUniversalArrowTo_unit N.obj
  have hκ : IsUniversalInvariant (fun _ : Unit => M.toBase hsq) fun _ => ρ F ν := by
    refine hν.map_sheaf hu S (fun {X} x => ρ X x) (fun {X X'} x φ => ?_) (fun {X} σ x => ?_) ?_
    · refine (hε X' M.obj).1 ((hρ _ _).trans (Eq.trans ?_ (hw' _ _).symm))
      rw [squareArrow_comp, Category.assoc, ← Functor.map_comp]
      have := adj.counit.naturality φ
      dsimp at this
      rw [this, Functor.map_comp, reassoc_of% hρ' X x]
    · refine (hε X M.obj).1 ((hw' _ _).trans (Eq.trans ?_ (hρ _ _).symm))
      have h₁ := M.act_squareArrow w' (fun σ => (colourPullback_of_comp (hte σ).symm).trans
        (colourPullback_comp rfl)) (fun σ => colourPullback_of_comp (hsq σ))
          (hQ := fun σ τ => colourPullback_of_comp (ht σ τ))
          (fun σ => colourPullback_of_comp (htr σ)) σ (ρ X x)
      let M' := M.pullback ht e hte
      exact (congrArg (· ≫ _) h₁.symm).trans (((M'.toBase htr).act_comp σ _ _).symm.trans
        ((congrArg ((M'.toBase htr).act σ) (hρ' X x)).trans
          (ActedObject.act_comp_of_equivariant M' N _ (hα' σ) x)))
    · exact IsDirectImage.isUniversalArrowTo_of_isPullback hc hA hq h h' w hu hα
        (isDirectImage_counit adj _) (hρ _ _)
  obtain ⟨i, hi⟩ := (isDirectImage_counit adj F).exists_iso hβ
  refine ⟨ρ F ν ≫ (colourPullback q).map i.hom, ⟨fun _ => (hκ.1 ()).comp i.hom, fun R x hx => ?_⟩,
    ?_⟩
  · obtain ⟨φ, hφ, hφ'⟩ := hκ.2 x hx
    exact ⟨i.inv ≫ φ, fun _ => by simpa using hφ (), fun ψ hψ =>
      (i.eq_inv_comp).2 (hφ' _ fun _ => by simpa using hψ ())⟩
  · rw [hw', squareArrow_comp, Category.assoc, ← Functor.map_comp, hi, hρ']

end SatakeTheory.MainEquivalence

end
