import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineCounits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedSystems

/-!
# Functions on an open part and values at a point of the curve

Let `B` be the open part of a prestack `Z` where a family of ideals is the whole ring, affine over
`Z`.  A local system with values in `Z` has values in `B` if its value at a point `x` lies in `B`.
So the functions on the local systems with values in `B` are the values at `x` of the functions on
`B`.

## Main result

* `MainEquivalence.bijective_restrict_evaluation`
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

/-- An isomorphism from the value of an object to the unit is couniversal if some map is. -/
theorem bijective_map_comp_of_isIso_unit {C D : Type*} [Category C] [Category D]
    [MonoidalCategory D] {F : C ⥤ D} {T : C} {β r : F.obj T ⟶ 𝟙_ D} [IsIso r]
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => F.map φ ≫ β) (N : C) :
    Function.Bijective fun φ : N ⟶ T => F.map φ ≫ r := by
  obtain ⟨φ, hφ⟩ := (hβ T).2 r
  have h₁ : (inv r ≫ F.map φ ≫ r) ≫ inv r ≫ β = 𝟙 _ := by
    simpa using congrArg (inv r ≫ ·) hφ
  have h₂ := RK1.comp_comm_of_iso_unit (Iso.refl _) (inv r ≫ F.map φ ≫ r) (inv r ≫ β)
  have : IsIso (inv r ≫ F.map φ ≫ r) := ⟨_, h₁, h₂ ▸ h₁⟩
  have h₃ : β ≫ inv r ≫ F.map φ ≫ r = r := by
    simpa using congrArg (r ≫ ·) (h₂.symm.trans h₁)
  exact h₃ ▸ bijective_map_comp_iso hβ (inv r ≫ F.map φ ≫ r) N

variable {k : Type u} [Field k] [CharZero k]

/-- **Functions on an open part, and values at a point of the curve.** -/
theorem bijective_restrict_evaluation [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {Z B : Prestack k}
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : B ⟶ subprestack Z hS}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B ⟶ Z} (hg : t ≫ subprestackMap Z hS = g)
    (ha : IsAffineMorphism (Hom.points g)) {T : sheafColours Z}
    {β : (colourPullback g).obj T ⟶ 𝟙_ _} [IsIso β]
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => (colourPullback g).map φ ≫ β)
    (N : sheafColours (localSystems X Z)) :
    Function.Bijective fun φ : N ⟶ (colourPullback (evaluationAt x Z)).obj T =>
      (colourPullback (localSystemsMap X g)).map φ ≫
        restrictFunctions (localSystemsMap_comp_evaluationAt x g).symm β := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have hi : IsIso (restrictFunctions (localSystemsMap_comp_evaluationAt x g).symm β) := by
    unfold restrictFunctions
    infer_instance
  obtain ⟨θ, hθ, hθ₁, -⟩ : ∃ θ : reducedSystems x (𝟙 B) ⟶ reducedSystems x g,
      IsPointwiseEquivalence θ ∧ θ ≫ fibreProduct.fst _ _ =
        fibreProduct.fst _ _ ≫ localSystemsMap X g ∧ θ ≫ fibreProduct.snd _ _ =
          fibreProduct.snd _ _ := by
    have h := exists_isPointwiseEquivalence_reducedSystems x hJ hS hSJ ht (i := 𝟙 B)
    rwa [Category.id_comp, hg] at h
  let d : localSystems X B ⟶ reducedSystems x (𝟙 B) :=
    fibreProduct.lift (𝟙 _) (evaluationAt x B) (by rw [Category.id_comp, Category.comp_id])
  have hd : IsPointwiseEquivalence d := isPointwiseEquivalence_lift_right (g := 𝟙 B)
    (SSet.leftHornInclusions.rlp.id_mem B.points) (IsPullback.id_horiz _) _
  have hd₁ : d ≫ fibreProduct.fst _ _ = 𝟙 _ := fibreProduct.lift_fst ..
  obtain ⟨β₀, h₀⟩ := exists_couniversal_fibreProduct
    (hm := isCoCartesianFamily_moduleFamilyProj k) ha hβ (evaluationAt x Z) (𝟙_ _)
  have h₁ : (d ≫ θ) ≫ fibreProduct.fst (evaluationAt x Z) g = localSystemsMap X g :=
    (Category.assoc d θ _).trans ((congrArg (d ≫ ·) hθ₁).trans
      ((Category.assoc d _ _).symm.trans ((congrArg (· ≫ _) hd₁).trans (Category.id_comp _))))
  obtain ⟨β', h'⟩ := exists_couniversal_comp (hd.comp hθ) h₁ h₀
  let F := colourPullback (localSystemsMap X g)
  refine bijective_map_comp_of_isIso_unit
    (β := F.map (ρ_ _).inv ≫ β' ≫ (Functor.Monoidal.εIso F).inv) (fun N => ?_) N
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((bijective_map_comp_iso h' (Functor.Monoidal.εIso F).inv N).comp
      (ρ_ _).symm.homToEquiv.bijective)
  exact (congrArg (· ≫ _) (F.map_comp φ _)).trans (Category.assoc _ _ _)

end MainEquivalence

end
