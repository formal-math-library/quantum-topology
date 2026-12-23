import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages

/-!
# Direct images of telescopes, with their values

Let `T` be the telescope of sheaves `W n` on a prestack `L`, and let `β` be a couniversal function
on the inverse image of `T` to `V`.  For an affine map `g` from `L` to `Y`, let `A` with `ψ` be the
functions on `V` over `Y`.  Then `A` is the telescope of the direct images of the `W n`, and the
maps from these to `A` have the values that `β` gives.

## Main results

* `MainEquivalence.exists_telescope_values`: the same for adjoint functors.
* `MainEquivalence.exists_triangle_directImage_values`: direct images along affine maps.
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

section General

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [Preadditive B] [Preadditive C]
  [HasZeroObject B] [HasZeroObject C] [HasShift B ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated B] [Pretriangulated C] [HasCoproducts.{u} B] [HasCoproducts.{u} C]
  {G : B ⥤ C} {P : C ⥤ D} {Q : B ⥤ D} (κ : Q ≅ G ⋙ P) {R : C ⥤ B} (aR : G ⊣ R) [R.CommShift ℤ]
  [R.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) R]

include κ aR

/-- **Right adjoints take telescopes to telescopes**, with their values. -/
theorem exists_telescope_values {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)} {T : C} {a : _ ⟶ T}
    {b : T ⟶ _} (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang C) {o : D}
    {β : P.obj T ⟶ o} (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => P.map φ ≫ β)
    {E : ℕ → B} {ω : ∀ n, G.obj (E n) ⟶ W n}
    (hω : ∀ n N, Function.Bijective fun φ : N ⟶ E n => G.map φ ≫ ω n) {σ : ∀ n, E n ⟶ E (n + 1)}
    (hσ : ∀ n, G.map (σ n) ≫ ω (n + 1) = ω n ≫ s n) {A : B} {ψ : Q.obj A ⟶ o}
    (hψ : ∀ N, Function.Bijective fun φ : N ⟶ A => Q.map φ ≫ ψ) :
    ∃ (a' : _ ⟶ A) (b' : A ⟶ _), Triangle.mk (telescopeMap.{u} E σ) a' b' ∈ distTriang B ∧
      ∀ n, Q.map (Sigma.ι (fun n : ULift.{u} ℕ => E n.down) ⟨n⟩ ≫ a') ≫ ψ =
        κ.hom.app (E n) ≫ P.map (ω n ≫ Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ β := by
  obtain ⟨i, hi⟩ := (hψ (R.obj T)).2 (κ.hom.app _ ≫ P.map (aR.counit.app T) ≫ β)
  dsimp only at hi
  have key {N : B} (φ : N ⟶ R.obj T) : Q.map (φ ≫ i) ≫ ψ =
      κ.hom.app N ≫ P.map ((aR.homEquiv N T).symm φ) ≫ β := by
    have h := κ.hom.naturality φ
    rw [Q.map_comp, Category.assoc, hi, reassoc_of% h, aR.homEquiv_counit, P.map_comp]
    simp
  have : IsIso i := isIso_of_yoneda_map_bijective _ fun N => by
    refine (Function.Bijective.of_comp_iff' (hψ N) _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => key φ)).mpr ?_
    exact (κ.app N).symm.homFromEquiv.bijective.comp ((hβ _).comp (aR.homEquiv N T).symm.bijective)
  have hω' (n : ℕ) := aR.isIso_homEquiv_of_bijective (hω n)
  obtain ⟨b₁, h₁⟩ := exists_telescope_functor hT R (asIso i)
  obtain ⟨b₂, h₂⟩ := exists_telescope_of_iso h₁ (fun n => @asIso _ _ _ _ _ (hω' n)) (t := σ)
    (fun n => by
      refine (aR.homEquiv_naturality_left _ _).symm.trans ?_
      rw [hσ n]
      exact aR.homEquiv_naturality_right _ _) (Iso.refl A)
  refine ⟨_, b₂, h₂, fun n => ?_⟩
  rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Iso.refl_hom, Category.comp_id, ← Category.assoc]
  refine (congrArg (fun φ => Q.map (φ ≫ i) ≫ ψ) (aR.homEquiv_naturality_right (ω n)
    (Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a)).symm).trans ((key _).trans ?_)
  rw [Equiv.symm_apply_apply]

end General

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Direct images of telescopes** along affine maps, with their values. -/
theorem exists_triangle_directImage_values {V L Y : Prestack k} {g : L ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) {p : V ⟶ L} {q : V ⟶ Y} (hq : p ≫ g = q)
    {W : ℕ → ColoursQCoh hm L} {s : ∀ n, W n ⟶ W (n + 1)} {T : ColoursQCoh hm L} {a : _ ⟶ T}
    {b : T ⟶ _} (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang (ColoursQCoh hm L))
    {β : (pullbackColourMap hm p).obj T ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm p).map φ ≫ β)
    {E : ℕ → ColoursQCoh hm Y} {ω : ∀ n, (pullbackColourMap hm g).obj (E n) ⟶ W n}
    (hω : ∀ n N, Function.Bijective fun φ : N ⟶ E n => (pullbackColourMap hm g).map φ ≫ ω n)
    {σ : ∀ n, E n ⟶ E (n + 1)}
    (hσ : ∀ n, (pullbackColourMap hm g).map (σ n) ≫ ω (n + 1) = ω n ≫ s n)
    {A : ColoursQCoh hm Y} {ψ : (pullbackColourMap hm q).obj A ⟶ 𝟙_ _}
    (hψ : ∀ N, Function.Bijective fun φ : N ⟶ A => (pullbackColourMap hm q).map φ ≫ ψ) :
    ∃ (a' : _ ⟶ A) (b' : A ⟶ _),
      Triangle.mk (telescopeMap.{u} E σ) a' b' ∈ distTriang (ColoursQCoh hm Y) ∧
      ∀ n, (pullbackColourMap hm q).map (Sigma.ι (fun n : ULift.{u} ℕ => E n.down) ⟨n⟩ ≫ a') ≫ ψ =
        eqToHom (colourPullback_obj_of_comp hq (E n)) ≫ (pullbackColourMap hm p).map
          (ω n ≫ Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ β := by
  have hf := hasPerfectFibres_of_isAffineMorphism hg
  obtain ⟨R, aR, -⟩ : ∃ (R : ColoursQCoh hm L ⥤ ColoursQCoh hm Y) (_ : pullbackColourMap hm g ⊣ R),
      True := (exists_colourPullback_adjunction g hf).imp fun _ h => ⟨h.choose, trivial⟩
  have := preservesCoproducts_directImage hf aR (ULift.{u} ℕ)
  let := aR.rightAdjointCommShift ℤ
  have := aR.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := aR.isTriangulated_rightAdjoint
  obtain ⟨a', b', h, h'⟩ := exists_telescope_values (pullbackColourMapOfEq hm hq) aR hT hβ hω hσ hψ
  refine ⟨a', b', h, fun n => (h' n).trans ?_⟩
  obtain ⟨e, he⟩ := exists_pullbackColourMapOfEq_app hm hq (E n)
  rw [he]

end MainEquivalence

end
