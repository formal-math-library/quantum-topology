import Canon.Lemmas.MainEquivalence.DegreeParts.Stabilisers
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreConvolution
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FibrePoints

/-!
# Sheaves with actions at geometric points of finite covers

A finite group acts on a finite cover `T` of an affine scheme `S`, and transitively on the geometric
points over each point of `S`.  Let `V` be a prestack over `S`.  The group acts on the 2-fibre
product of `T` and `V`.  At a geometric point of it, the universal invariant arrow from a sheaf with
an action is the universal arrow that the stabiliser fixes.

See more: Grothendieck, *Sur quelques points d'algèbre homologique*, Chapter 5.

## Main result

* `SatakeTheory.MainEquivalence.existsUnique_map_point`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along a section. -/
theorem colourPullback_of_comp_id {X Y : Prestack k} {φ : X ⟶ Y} {ψ : Y ⟶ X} (h : φ ≫ ψ = 𝟙 X) :
    colourPullback ψ ⋙ colourPullback φ = 𝟭 (sheafColours X) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_id h
  refine CategoryTheory.Functor.ext (colourPullback_obj_eq_self h) fun A B f => ?_
  have := e.hom.naturality f
  rw [he, he] at this
  rw [← cancel_mono (eqToHom (colourPullback_obj_eq_self h B)), this]
  simp

variable {S R : CommAlgCat.{u} k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

variable {V : ClassicalPrestack k} {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {H : Type*} [Group H] {a : H → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hφ : (affineMap φ).hom.toRingHom.Finite) (ha₁ : a 1 = BasedFunctor.id _)
  {ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)} {haφ : ∀ σ, (a σ).comp φ = φ}

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  (hq : ∀ x x' : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory,
    x.comp φ = x'.comp φ → ∃ σ, x.comp (a σ) = x')

include hφ ha₁ hq

/-- Universal invariant arrows at points of geometric fibres are the universal arrows that the
stabilisers fix. -/
theorem existsUnique_map_fibrePoint
    {q : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (M : ActedSheaf (deRhamMap_moveFirst_comp ha haφ q))
    {M' : sheafColours (affineBase (.of k K)).deRham}
    {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ q))).obj M'}
    (hκ : IsUniversalInvariant
      (fun _ : Unit => M.toBase fun σ => deRhamMap_moveFirst_snd q (haφ σ)) fun _ => κ)
    {x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    (hx : x.comp φ = q) {Z : sheafColours (affineBase (.of k K)).deRham}
    {χ : (colourPullback (deRhamMap (pairOfEq (B := BasedFunctor.id _) hx))).obj M.obj ⟶ Z}
    (hχ : ∀ σ, x.comp (a σ) = x → ∀ h, M.fixedMove
      (S₀ := colourPullback (deRhamMap (pairOfEq (B := BasedFunctor.id _) hx))) (σ := σ) h ≫
        χ = χ) :
    ∃! ψ, (colourPullback (deRhamMap (pairOfEq (B := BasedFunctor.id _) hx))).map κ ≫ ψ = χ := by
  let E := {x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory //
        x.comp φ = q}
  let S (e : E) := colourPullback (deRhamMap (pairOfEq (B := BasedFunctor.id _) e.2))
  have hS (e) : colourPullback (deRhamMap (fiberProductSnd φ q)) ⋙ S e = 𝟭 _ :=
    colourPullback_of_comp_id
      ((deRhamMap_comp' _ _).symm.trans (LanglandsTheory.deRhamMap_based_id _))
  let m (σ) : E := ⟨x.comp (a σ), (congrArg x.comp (haφ σ)).trans hx⟩
  have h {y z} {hy : y.comp φ = q} {hz : z.comp φ = q} {σ} (e : y.comp (a σ) = z) :
      colourPullback (deRhamMap (moveFirst q (haφ σ))) ⋙ S ⟨y, hy⟩ = S ⟨z, hz⟩ :=
    colourPullback_of_comp ((deRhamMap_comp' _ _).symm.trans
      (congrArg deRhamMap (fiberProduct_ext e rfl)))
  have := M.existsUnique_restrictArrow_comp (R := colourPullback (deRhamMap (fiberProductSnd φ q)))
    (fun σ => colourPullback_of_comp (deRhamMap_moveFirst_snd q (haφ σ))) (hS ⟨x, hx⟩) hS
    (m := m) (fun X => ?_) (fun e => ?_) (fun σ => h rfl) hκ (χ := χ) (fun σ τ e => ?_)
  · let e := eqToHom (Functor.congr_obj (hS ⟨x, hx⟩) M')
    obtain ⟨ψ, hψ, hψ'⟩ := this
    exact ⟨e ≫ ψ, (Category.assoc _ _ _).symm.trans hψ, fun ψ' h' => (IsIso.inv_comp_eq e).1
      (hψ' (inv e ≫ ψ') ((Category.assoc _ _ _).trans (by rwa [IsIso.hom_inv_id_assoc])))⟩
  · refine (congrArg Function.Bijective (funext fun y => funext fun e => ?_)).mpr
      ((Equiv.piCongrRight fun e => ((Iso.refl _).homCongr (eqToIso
        (Functor.congr_obj (hS e) X)))).bijective.comp (bijective_map_fibrePoints hφ q _ _))
    simp [restrictArrow, S]
  · obtain ⟨σ, hσ⟩ := hq x e.1 (hx.trans e.2.symm)
    exact ⟨σ, Subtype.ext hσ⟩
  · have h₁ : x.comp (a (σ * τ⁻¹)) = x := by
      rw [← ha]
      refine (congrArg (·.comp (a τ⁻¹)) (congrArg Subtype.val e)).trans ?_
      exact (congrArg x.comp ((ha τ τ⁻¹).trans (by rw [mul_inv_cancel, ha₁])))
    exact ⟨h h₁, hχ _ h₁ _⟩

variable [Finite H] (hr : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd φ π)))
  (M : ActedSheaf (deRhamMap_moveFirst_comp ha haφ π)) {M' : sheafColours V.deRham}
  {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ π))).obj M'}
  (hκ : IsUniversalInvariant
    (fun _ : Unit => M.toBase fun σ => deRhamMap_moveFirst_snd π (haφ σ)) fun _ => κ)
  (x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory)

include hr hκ

/-- **Universal invariant arrows at geometric points** are the universal arrows that the stabilisers
fix. -/
theorem existsUnique_map_point
    {Z : sheafColours (affineBase (.of k K)).deRham}
    {χ : (colourPullback (deRhamMap x)).obj M.obj ⟶ Z}
    (hχ : ∀ σ, x.comp (moveFirst π (haφ σ)) = x → ∀ h,
      M.fixedMove (S₀ := colourPullback (deRhamMap x)) (σ := σ) h ≫ χ = χ) :
    ∃! ψ, (colourPullback (deRhamMap x)).map κ ≫ ψ = χ := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let y := x.comp (fiberProductSnd φ π)
  let h := fiberProductMap φ π y
  have sq : deRhamMap h ≫ deRhamMap (fiberProductSnd φ π) =
      deRhamMap (fiberProductSnd φ (y.comp π)) ≫ deRhamMap y :=
    (deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)
  have hh (σ) : deRhamMap (moveFirst (y.comp π) (haφ σ)) ≫ deRhamMap h =
      deRhamMap h ≫ deRhamMap (moveFirst π (haφ σ)) :=
    (deRhamMap_comp' _ _).symm.trans
      ((congrArg deRhamMap (fiberProduct_ext (F := (moveFirst (y.comp π) (haφ σ)).comp h)
        (G := h.comp (moveFirst π (haφ σ))) rfl rfl)).trans (deRhamMap_comp' _ _))
  have hw {N : sheafColours V.deRham} {L}
      {η : L ⟶ (colourPullback (deRhamMap (fiberProductSnd φ π))).obj N}
      (hη : (colourPullback (deRhamMap (fiberProductSnd φ π))).IsUniversalArrowTo η) :
      (colourPullback (deRhamMap (fiberProductSnd φ (y.comp π)))).IsUniversalArrowTo
        (squareArrow ((colourPullback_of_comp sq).trans (colourPullback_comp rfl)) η) := by
    obtain ⟨e, -, he⟩ := exists_colourPullback_square sq
    have := isUniversalArrowTo_colourPullback_push sq (fun ζ hζ =>
      (hr.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
        (ClassicalPrestack.leftFibrations_points_deRhamMap _
          (leftFibrations_pointsMap_fiberProductSnd φ π))
        (ClassicalPrestack.isPullback_points_deRhamMap
          (isPullback_pointsMap_fiberProductMap φ π y) sq) sq hζ) hη he
    rwa [he] at this
  have hκ' := hκ.pullback (fun σ => deRhamMap_moveFirst_snd π (haφ σ)) hr _ hw
    (deRhamMap_moveFirst_comp ha haφ (y.comp π)) hh
    fun σ => deRhamMap_moveFirst_snd (y.comp π) (haφ σ)
  have hx : (x.comp (fiberProductFst φ π)).comp φ = y.comp π :=
    congrArg x.comp (fiberProduct_condition φ π)
  have hx' : deRhamMap (pairOfEq (B := BasedFunctor.id _) hx) ≫ deRhamMap h = deRhamMap x :=
    (deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap (fiberProduct_ext rfl rfl))
  exact M.existsUnique_map_of_squareArrow _ (colourPullback_of_comp hx')
    (N := {σ | x.comp (moveFirst π (haφ σ)) = x}) (fun χ hχ => existsUnique_map_fibrePoint hφ ha₁
      (ha := ha) hq _ hκ' hx fun σ hσ => hχ σ (fiberProduct_ext hσ rfl)) hχ

/-- Universal invariant arrows are isomorphisms at geometric points with trivial stabilisers. -/
theorem isIso_map_point (hM : ∀ σ, x.comp (moveFirst π (haφ σ)) = x →
      ∃ e, (colourPullback (deRhamMap x)).map (M.move σ).hom = eqToHom e) :
    IsIso ((colourPullback (deRhamMap x)).map κ) :=
  (isIso_iff_coyoneda_map_bijective _).2 fun _ => (Function.bijective_iff_existsUnique _).2 fun _ =>
    existsUnique_map_point hφ ha₁ (ha := ha) hq hr M hκ x fun σ hσ h =>
      (congrArg (· ≫ _) (M.fixedMove_eq_id h (hM σ hσ))).trans (Category.id_comp _)

end SatakeTheory.MainEquivalence

end
