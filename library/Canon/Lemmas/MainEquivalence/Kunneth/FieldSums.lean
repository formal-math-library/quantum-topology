import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.MainEquivalence.Kunneth.DegreeZero
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Maps to the values of a functor out of a category of vector spaces

Let every object of `P` be a sum of shifts of a compact object `O` with a field as endomorphisms and
without other maps to its shifts.  For a functor `Θ` out of `P` that preserves sums, the maps to the
values of `Θ` from a compact object that maps to `Θ O` in degree zero only are sums, in one way, of
maps of a family followed by images of maps out of `O`.

## Main definitions and results

* `MainEquivalence.imageSum`: the sums.
* `MainEquivalence.exists_bijective_imageSum`: all maps are such sums in one way.
-/

universe w v u

noncomputable section

open CategoryTheory Category Limits Function
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace MainEquivalence

variable {P : Type*} {C : Type u} [Category* P] [Category.{v} C] [Preadditive P] [Preadditive C]
  {O : P} {U : C} {Θ : P ⥤ C} [Θ.Additive] {I : Type*}

variable (Θ) in
/-- Sums of the maps `f i` followed by images of maps out of `O`. -/
def imageSum (f : I → (U ⟶ Θ.obj O)) (V : P) : (I →₀ (O ⟶ V)) →+ (U ⟶ Θ.obj V) :=
  Finsupp.liftAddHom fun i => (Preadditive.leftComp _ (f i)).comp Θ.mapAddHom

theorem imageSum_single (f : I → (U ⟶ Θ.obj O)) {V : P} (i : I) (x : O ⟶ V) :
    imageSum Θ f V (.single i x) = f i ≫ Θ.map x :=
  Finsupp.liftAddHom_apply_single _ i x

/-- Sums of images are natural. -/
theorem imageSum_comp (f : I → (U ⟶ Θ.obj O)) {V V' : P} (h : V ⟶ V') (g : I →₀ (O ⟶ V)) :
    imageSum Θ f V g ≫ Θ.map h =
      imageSum Θ f V' (Finsupp.mapRange.addMonoidHom (Preadditive.rightComp O h) g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, Preadditive.add_comp, ha, hb]
  | single i x =>
    rw [imageSum_single, assoc, ← Θ.map_comp]
    refine (imageSum_single f i (x ≫ h)).symm.trans (congrArg _ ?_)
    simp [Preadditive.rightComp]

/-- Isomorphic objects have the same sums of images. -/
theorem bijective_imageSum_of_iso (f : I → (U ⟶ Θ.obj O)) {V V' : P} (e : V ≅ V')
    (h : Bijective (imageSum Θ f V)) : Bijective (imageSum Θ f V') := by
  let a : (I →₀ (O ⟶ V')) ≃ (I →₀ (O ⟶ V)) :=
    (Finsupp.mapRange.addEquiv
      { e.symm.homToEquiv with map_add' := fun _ _ => Preadditive.add_comp .. }).toEquiv
  refine (congrArg Bijective (funext fun g => ?_)).mp
    ((Θ.mapIso e).homToEquiv.bijective.comp (h.comp a.bijective))
  refine (imageSum_comp f e.hom (a g)).trans (congrArg _ (Finsupp.ext fun i => ?_))
  exact (assoc _ _ _).trans ((congrArg (g i ≫ ·) e.inv_hom_id).trans (comp_id _))

/-- **Sums of images in a coproduct** are determined by its terms if sources are compact. -/
theorem bijective_imageSum_sigma (f : I → (U ⟶ Θ.obj O)) (hO : factorsFiniteSums.{w} P O)
    (hU : factorsFiniteSums.{w} C U) {J : Type w} (Y : J → P) [HasCoproduct Y]
    [HasCoproduct fun j => Θ.obj (Y j)] [PreservesColimit (Discrete.functor Y) Θ]
    (h : ∀ j, Bijective (imageSum Θ f (Y j))) : Bijective (imageSum Θ f (∐ Y)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun g hg => Finsupp.ext fun i => ?_, fun x => ?_⟩
  · obtain ⟨s, hs⟩ := hO Y (g i)
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := imageSum_comp f (sigmaProj Y j) g
    rw [hg, zero_comp] at h0
    have h1 := DFunLike.congr_fun ((injective_iff_map_eq_zero _).1 (h j).1 _ h0.symm) i
    rw [← assoc]
    exact (congrArg (· ≫ _) h1).trans zero_comp
  · obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict Θ Y hU x
    choose g hg using fun j => (h j).2 (x ≫ Θ.map (sigmaProj Y j))
    refine ⟨∑ j ∈ s, Finsupp.mapRange.addMonoidHom (Preadditive.rightComp O (Sigma.ι Y j)) (g j),
      ?_⟩
    rw [map_sum, ← hs, sigmaRestrict, Θ.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← imageSum_comp, hg, assoc, ← Θ.map_comp]

variable {K : Type*} [Field K]

/-- Maps to the image of `O` as a vector space over a field of endomorphisms of `O`. -/
abbrev imageModule (ρ : K →+* End O) (U : C) (Θ : P ⥤ C) [Θ.Additive] :
    Module K (U ⟶ Θ.obj O) where
  smul a x := x ≫ Θ.map (ρ a)
  one_smul x := by
    change x ≫ Θ.map (ρ 1) = x
    rw [map_one]
    exact (congrArg (x ≫ ·) (Θ.map_id _)).trans (comp_id x)
  mul_smul a b x := by
    change x ≫ Θ.map (ρ (a * b)) = (x ≫ Θ.map (ρ b)) ≫ Θ.map (ρ a)
    rw [map_mul, assoc, ← Θ.map_comp]
    rfl
  smul_zero _ := zero_comp
  smul_add _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  add_smul a b x := by
    change x ≫ Θ.map (ρ (a + b)) = x ≫ Θ.map (ρ a) + x ≫ Θ.map (ρ b)
    rw [map_add, ← Preadditive.comp_add, ← Θ.map_add]
  zero_smul x := by
    change x ≫ Θ.map (ρ 0) = 0
    rw [map_zero]
    exact (congrArg (x ≫ ·) (Θ.map_zero _ _)).trans comp_zero

/-- Maps to the image of an object with a field as endomorphisms are sums of those of a basis. -/
theorem exists_bijective_imageSum_self {ρ : K →+* End O} (hρ : Bijective ρ) :
    ∃ (I : Type v) (f : I → (U ⟶ Θ.obj O)), Bijective (imageSum Θ f O) := by
  let := imageModule ρ U Θ
  let b := Module.Basis.ofVectorSpace K (U ⟶ Θ.obj O)
  let a : (Module.Basis.ofVectorSpaceIndex K (U ⟶ Θ.obj O) →₀ K) ≃+
      (Module.Basis.ofVectorSpaceIndex K (U ⟶ Θ.obj O) →₀ (O ⟶ O)) :=
    Finsupp.mapRange.addEquiv (RingEquiv.ofBijective ρ hρ).toAddEquiv
  refine ⟨_, fun i => b i, (Bijective.of_comp_iff _ a.bijective).1
    ((congrArg Bijective (funext fun g => ?_)).mp b.repr.symm.bijective)⟩
  induction g using Finsupp.induction_linear with
  | zero =>
    exact (map_zero b.repr.symm).trans
      (map_zero ((imageSum Θ (fun i => b i) O).comp a.toAddMonoidHom)).symm
  | add x y hx hy =>
    exact (map_add b.repr.symm x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add ((imageSum Θ (fun i => b i) O).comp a.toAddMonoidHom) x y).symm)
  | single i x =>
    have h : a (.single i x) = .single i (ρ x : O ⟶ O) :=
      Finsupp.mapRange_single (hf := map_zero (RingEquiv.ofBijective ρ hρ).toAddEquiv)
    refine (b.repr_symm_single i x).trans ?_
    rw [comp_apply, h, imageSum_single]
    rfl

variable [HasShift P ℤ] [HasShift C ℤ] [Θ.CommShift ℤ] [HasCoproducts.{w} C]

/-- **Maps to the values of `Θ`** are sums of images in one way, for one family of maps to the image
of `O`. -/
theorem exists_bijective_imageSum {ρ : K →+* End O} (hρ : Bijective ρ)
    (hO : factorsFiniteSums.{w} P O) (hU : factorsFiniteSums.{w} C U)
    (hsh : MapsInDegreeZero O O) (hΘ : MapsInDegreeZero U (Θ.obj O))
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Θ]
    (hV : ∀ V : P, ∃ (J : Type w) (n : J → ℤ) (i : ∀ j, O⟦n j⟧ ⟶ V),
      Nonempty (IsColimit (Cofan.mk V i))) :
    ∃ (I : Type v) (f : I → (U ⟶ Θ.obj O)), ∀ V, Bijective (imageSum Θ f V) := by
  obtain ⟨I, f, hf⟩ := exists_bijective_imageSum_self (U := U) (Θ := Θ) hρ
  refine ⟨I, f, fun V => ?_⟩
  obtain ⟨J, n, i, ⟨hi⟩⟩ := hV V
  have : HasCoproduct fun j => O⟦n j⟧ := ⟨⟨_, hi⟩⟩
  refine bijective_imageSum_of_iso f ((coproductIsCoproduct _).coconePointUniqueUpToIso hi)
    (bijective_imageSum_sigma f hO hU _ fun j => ?_)
  rcases eq_or_ne (n j) 0 with h | h
  · exact bijective_imageSum_of_iso f ((shiftFunctorZero' P (n j) h).symm.app O) hf
  · refine ⟨fun x y _ => Finsupp.ext fun i => (hsh _ h _).trans (hsh _ h _).symm, fun x => ⟨0, ?_⟩⟩
    rw [map_zero, ← cancel_mono ((Θ.commShiftIso (n j)).hom.app O), zero_comp]
    exact (hΘ _ h _).symm

end MainEquivalence
