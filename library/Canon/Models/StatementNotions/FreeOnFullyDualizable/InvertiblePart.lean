/-
The invertible objects of a symmetric monoidal ∞-groupoid.
-/
import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.ExtensionFoldSegal

/-!
# The invertible objects of a symmetric monoidal `∞`-groupoid

The invertible objects of a symmetric monoidal `∞`-groupoid form one with duals.

## Main results

* `HigherCat.exists_invertiblePart`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

universe u

open SegalGamma TensorCat CobordismLow CobordismLow.DualLink NUpleSimplicialSpace

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0} (hC : IsSymmetricMonoidal C)
  (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))

include hC kC

/-- A symmetric monoidal `∞`-groupoid stays symmetric monoidal if identities are added. -/
theorem isSymmetricMonoidal_extension : IsSymmetricMonoidal (C ⋙ extensionFunctor 0) :=
  ⟨fun m => isNFoldSegal_extension (fun k => kC m (op k)) (hC.1 m), fun m _ => hC.2 m _⟩

/-- An invertible object has a dual. -/
theorem isDualizable_of_isInvertibleObj {x : (C.obj (1 : ℕ)).Obj} (h : IsInvertibleObj C x) :
    IsDualizable (isSymmetricMonoidal_extension hC kC) x := by
  have hC' := isSymmetricMonoidal_extension hC kC
  let _ := (hoSymmMonoidal hC').1
  let _ := (hoSymmMonoidal hC').2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons hC'
  obtain ⟨_, p, e, h₁, -, h₂⟩ := h
  rw [show foldMorphism = ofFun ![1, 1] from SegalGamma.hom_ext (by decide),
    show unitMorphism = unitHom (1 : ℕ) from SegalGamma.hom_zero_ext _ _] at h₂
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq (X := (C ⋙ extensionFunctor 0).obj (1 : ℕ)) h₂
  let t := I.tensorIso.app (hoCat.mk p) ≪≫ i ≪≫ (I.unitIso.app (hoCat.mk e)).symm
  obtain ⟨q, -, -⟩ := ExactPairing.exists_of_tensorIso t.symm ((β_ _ _) ≪≫ t)
  exact (nonempty_hasRightDual_hoSymmMonoidal_iff hC' h₁).1 ⟨@HasRightDual.mk _ _ _ _ _ q⟩

/-- The invertible objects form a symmetric monoidal `∞`-groupoid with duals. -/
theorem exists_invertiblePart : ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) (ι : D ⟶ C),
    IsSymmetricMonoidal D ∧ HasDuals D ∧ (∀ m K, IsComponentInclusion ((ι.app m).app K)) ∧
      ∀ (m : ℕ) (t : (C.obj m).Obj),
        (∀ β, IsInvertibleObj C (objMap (C.map (segalMorphism m β)) t)) →
          t ∈ Set.range (((ι.app m).app (op (zeroIndex 0))).app (op ⦋0⦌)) := by
  have hC' := isSymmetricMonoidal_extension hC kC
  let P (x : (C.obj (1 : ℕ)).Obj) : Prop := IsDualizable hC' x
  have hP {x y : (C.obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) : P x ↔ P y :=
    nonempty_hasRightDual_hoSymmMonoidal_iff hC' h
  have hQ {m : ℕ} {t : (C.obj m).Obj} (ht : ∀ β, P (objMap (C.map (segalMorphism m β)) t)) :
      ∀ g : @Quiver.Hom SegalGamma _ m (1 : ℕ), P (objMap (C.map g) t) :=
    isDualizable_objMap_of_segalMorphism hC' ht
  obtain ⟨D, ι, hι, hD⟩ := exists_symmetricMonoidalPart hC kC
    (fun m => {t | ∀ g : m ⟶ (1 : ℕ), P (objMap (C.map g) t)})
    (fun m x y h hx g => (hP ((SSet.mapπ₀_mk _ x).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans
      (SSet.mapπ₀_mk ((C.map g).app (op (zeroIndex 0))) y)))).1 (hx g))
    (fun {m m'} g t ht g' => by
      have h := ht (g ≫ g')
      rwa [C.map_comp] at h)
    (fun m t ht g => hQ (fun β => by
      have h := ht β (𝟙 _)
      rwa [C.map_id] at h) g)
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := kC m K
    (hι m K).1.kanComplex
  have hD' := isSymmetricMonoidal_extension hD kD
  let ι' : D ⋙ extensionFunctor 0 ⟶ C ⋙ extensionFunctor 0 := Functor.whiskerRight ι _
  have mem (m : ℕ) (t : (C.obj m).Obj) (ht : ∀ β, P (objMap (C.map (segalMorphism m β)) t)) :
      t ∈ Set.range (((ι.app m).app (op (zeroIndex 0))).app (op ⦋0⦌)) := by
    refine ((hι m _).2 t).2 fun v => ?_
    obtain rfl : v = 𝟙 _ := funext fun i => i.elim0
    rw [op_id, (C.obj m).map_id]
    exact hQ ht
  have hmem (d : (D.obj (1 : ℕ)).Obj) : P (objMap (ι.app (1 : ℕ)) d) := by
    have h := ((hι (1 : ℕ) (op (zeroIndex 0))).2 _).1 ⟨d, rfl⟩ (𝟙 _) (𝟙 _)
    rwa [op_id, (C.obj (1 : ℕ)).map_id, C.map_id] at h
  have hseg {E : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hE : IsSymmetricMonoidal E) :
      IsSegalSpace (E.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hE.1 _).1 0 _
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_hoCatMap (ι'.app (1 : ℕ)) (hseg hD') (hseg hC')
    (isWeakEquivalence_homSpaceMap_of_componentInclusion _ (fun K => (hι _ _).1)
      fun K z hz => ((hι (1 : ℕ) _).2 z).2 fun v => by
        have h := ((hι (1 : ℕ) (op (zeroIndex 0))).2 _).1
          (hz fun _ => SimplexCategory.const _ _ 0) (𝟙 _)
        rw [op_id, (C.obj (1 : ℕ)).map_id] at h
        exact (funext fun i => i.elim0 : v = (initFunctor 0).map (X := zeroIndex 1)
          fun _ => SimplexCategory.const _ _ 0) ▸ h)
  refine ⟨D, ι, hD, (hasDuals_comp_extensionFunctor_zero_iff D).1
    ((hasDuals_iff_forall_isDualizable hD').2 fun d => isDualizable_of_objMap hD' hC' ι' hfull
      hfaith (fun y hy => mem 1 y fun β => ?_) (hmem d)), fun m K => (hι m K).1,
      fun m t ht => mem m t fun β => isDualizable_of_isInvertibleObj hC kC (ht β)⟩
  rw [show segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert), C.map_id]
  exact hy

end HigherCat
