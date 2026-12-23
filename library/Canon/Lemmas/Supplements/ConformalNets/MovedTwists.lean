/-
Maps of vacuum sectors along moved collapses.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeForms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.CellSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassWhisker
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Pass
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells

/-!
# Passes through moved quasi-identities

An identity sector that is a twisted vacuum sector by one collapse is one by each collapse that a
unitary element converts into it. The map of vacuum sectors along the new collapse is the one along
the old, moved by the element on both sides, and a pass through the old twists and quasi-identity is
one through the moved ones.

## Main results

* `Supplements.ConformalNets.exists_isCanonicalUnitary_moved`: moved canonical unitaries.
* `Supplements.ConformalNets.exists_isClosingMap_moved`: moved maps of vacuum sectors.
* `Supplements.ConformalNets.isPass_of_moved`: moved passes.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open FurtherTheory.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Moved

variable {M N : VonNeumannAlgCat.{0}} {S : StandardForm M.alg} {T : StandardForm N.alg}
  {α γ : NormalStarAlgHom M.alg N.alg} {W : S.space ≃ₗᵢ[ℂ] T.space}

/-- **A canonical unitary, moved by a unitary element on both sides,** is the canonical unitary over
the homomorphism moved by it. -/
theorem exists_isCanonicalUnitary_moved (hW : IsCanonicalUnitary S T α W) {x : N.Elements}
    (hx : x ∈ unitary N.Elements) (hxα : ∀ z, x * α z = γ z * x) :
    ∃ V : S.space ≃ₗᵢ[ℂ] T.space, IsCanonicalUnitary S T γ V ∧
      ∀ v, V v = T.rep x ((T.right (star x)).unop (W v)) := by
  have hR : (T.right (star x)).unop ∈ unitary (T.space →L[ℂ] T.space) := by
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 (Unitary.map_mem T.right (Unitary.star_mem hx))
    exact Unitary.mem_iff.2 ⟨congrArg MulOpposite.unop h₂, congrArg MulOpposite.unop h₁⟩
  let V := W.trans ((Unitary.linearIsometryEquiv ⟨_, hR⟩).trans
    (Unitary.linearIsometryEquiv ⟨_, Unitary.map_mem T.rep hx⟩))
  have hV : ∀ v, V v = T.rep x ((T.right (star x)).unop (W v)) := fun _ => rfl
  refine ⟨V, ⟨fun z v => ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, hV⟩
  · rw [hV, hV, hW.1, ← T.rep_right_comm, ← T.rep_mul_apply, hxα, T.rep_mul_apply]
  · exact T.mul_right_mem_cone x _ ((hW.2 v).1 hv)
  · have h := T.mul_right_mem_cone (star x) _ hv
    rw [hV, star_star, ← T.rep_right_comm, ← T.rep_mul_apply, Unitary.star_mul_self_of_mem hx,
      map_one] at h
    have e := right_star_right T.toBimodule (Unitary.star_mem hx) (W v)
    rw [star_star] at e
    exact (hW.2 v).2 ((congrArg (· ∈ T.cone) e).mp h)

end Moved

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet} {D E F G : Defect A B}
  {x : (D.net.alg standard).Elements}

/-- Two readings of one sector, one through a unitary element of the defect before the other, are
converted into each other by the element. -/
theorem conversion_of_reading {L : DefectSector F D}
    {α γ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    {s : (O.standard D).space ≃ₗᵢ[ℂ] L.sector.space}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    (hs : ∀ z w, s ((O.standard D).rep (α z) w) = L.sector.toBimodule.left z (s w))
    (hr : ∀ z ξ, r ((O.vacuum D).sector.upper _ isUpper_standard (γ z) ξ) =
      L.sector.upper _ isUpper_standard z (r ξ))
    (h : ∀ z, s z = r (O.vacuumIso D ((O.standard D).rep x z))) :
    x ∈ unitary (D.net.alg standard).Elements ∧ ∀ z, x * α z = γ z * x :=
  conversion_of_twists (t := (O.vacuumIso D).trans r) hs
    (fun z w => (congrArg r ((O.isBimoduleUnitary_vacuumIso D).1 (γ z) w)).trans (hr z _)) h

/-- **The map of vacuum sectors along a moved homomorphism** is the inverse of a map along the
homomorphism, moved by the element. -/
theorem exists_isClosingMap_moved {L : DefectSector F D}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    {α γ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    (hγ : Function.Bijective γ.toStarAlgHom)
    (hr : ∀ z ξ, r ((O.vacuum D).sector.upper _ isUpper_standard (γ z) ξ) =
      L.sector.upper _ isUpper_standard z (r ξ))
    (hx : x ∈ unitary (D.net.alg standard).Elements) (hxα : ∀ z, x * α z = γ z * x)
    {W : (O.standard F).space ≃ₗᵢ[ℂ] (O.standard D).space}
    (hW : IsCanonicalUnitary (O.standard F) (O.standard D) α W)
    {Q : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.vacuum F).sector.space}
    (hQ : ∀ z, Q (O.vacuumIso D (W z)) = O.vacuumIso F z) :
    ∃ c, IsClosingMap O r c ∧ ∀ k, c (Q (O.vacuumIso D k)) =
      O.vacuumIso D ((O.standard D).rep x (((O.standard D).right (star x)).unop k)) := by
  obtain ⟨V, hV, hVW⟩ := exists_isCanonicalUnitary_moved hW hx hxα
  let c : (O.vacuum F).sector.space →L[ℂ] (O.vacuum D).sector.space :=
    ((O.vacuumIso F).symm.trans V).trans (O.vacuumIso D)
  have hc : ∀ z, c (O.vacuumIso F z) = O.vacuumIso D (V z) :=
    fun z => congrArg (fun t => O.vacuumIso D (V t)) ((O.vacuumIso F).symm_apply_apply z)
  refine ⟨c, ⟨γ, hr, hγ, O.isBimoduleUnitary_vacuumIso F, O.isBimoduleUnitary_vacuumIso D, V, hV,
    hc⟩, fun k => ?_⟩
  obtain ⟨z, rfl⟩ := W.surjective k
  exact (congrArg c (hQ z)).trans ((hc z).trans (congrArg (O.vacuumIso D) (hVW z)))

/-- **A pass through moved twists.** A map that carries the second unit of the expanded twist, after
a quasi-identity, to the first unit of a twist is the pass through the quasi-identity moved by two
elements and the readings `r` and `r'` from which they move the twists. -/
theorem isPass_of_moved {H : DefectSector D E} {X : DefectSector F G} {L : DefectSector F D}
    {M : DefectSector G E} {x' : (E.net.alg standard).Elements}
    {s : (O.standard D).space ≃ₗᵢ[ℂ] L.sector.space}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    {s' : (O.standard E).space ≃ₗᵢ[ℂ] M.sector.space}
    {r' : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] M.sector.space}
    {v : (O.standard G).space ≃ₗᵢ[ℂ] M.sector.space}
    (hs : ∀ z, s z = r (O.vacuumIso D ((O.standard D).rep x z)))
    (hs' : ∀ z, s' z = r' (O.vacuumIso E ((O.standard E).rep x' z)))
    (hr : ∀ y ξ, r (((O.vacuum D).sector.toBimodule.right y).unop ξ) =
      (L.sector.toBimodule.right y).unop (r ξ))
    (hsr : ∀ y z, s (((O.standard D).right y).unop z) = (L.sector.toBimodule.right y).unop (s z))
    (hsr' : ∀ y z, s' (((O.standard E).right y).unop z) =
      (M.sector.toBimodule.right y).unop (s' z))
    {R : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.vacuum G).sector.space}
    (hv : ∀ z k, O.vacuumIso G z = R (O.vacuumIso E k) → v z = s' k)
    {Q : H.sector.space ≃ₗᵢ[ℂ] X.sector.space}
    {Υ₁ : H.sector.space ≃ₗᵢ[ℂ] (O.vertical L H).sector.space}
    (h₁ : IsFirstUnit (X := L.sector.toBimodule) (Y := H.sector.toBimodule) s
      (O.verticalFusion L H).product (O.verticalFusion L H).iso Υ₁)
    {Υ₂ : X.sector.space ≃ₗᵢ[ℂ] (O.vertical X M).sector.space}
    (h₂ : IsSecondUnit (X := X.sector.toBimodule) (Y := M.sector.toBimodule) v
      (O.verticalFusion X M).product (O.verticalFusion X M).iso Υ₂)
    {f : (⟨A, B, F, E, O.vertical X M⟩ : SectorObj) ≅ ⟨A, B, F, E, O.vertical L H⟩}
    (hf : SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (hfΥ : ∀ η, f.hom.toCLM (Υ₂ (Q η)) = Υ₁ η)
    {Ψ : X.sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : ∀ η, Ψ (Q η) = H.sector.upper _ isUpper_standard x
      ((H.sector.toBimodule.right (star x')).unop η))
    {c} (hc : IsClosingMap O r' c)
    (hcR : ∀ k, c (R (O.vacuumIso E k)) =
      O.vacuumIso E ((O.standard E).rep x' (((O.standard E).right (star x')).unop k))) :
    IsPassAlong O r r' Ψ f := by
  obtain ⟨i, hi⟩ := O.exists_isBottomUnit X
  obtain ⟨j, hj⟩ := O.exists_isTopUnit H
  obtain ⟨Υ, hΥ, hi'⟩ := hi.inv_apply
  obtain ⟨Υ', hΥ', hj'⟩ := hj.inv_apply
  let u : (O.vacuum D).sector.space →L[ℂ] L.sector.space := r
  let w : (O.vacuum E).sector.space →L[ℂ] M.sector.space := r'
  have hwc : ∀ z, w (c (O.vacuumIso G z)) = (M.sector.toBimodule.right (star x')).unop (v z) :=
    fun z => by
      obtain ⟨k, hk⟩ : ∃ k, O.vacuumIso G z = R (O.vacuumIso E k) :=
        ⟨(O.vacuumIso E).symm (R.symm (O.vacuumIso G z)), ((congrArg R
          ((O.vacuumIso E).apply_symm_apply _)).trans (R.apply_symm_apply _)).symm⟩
      refine (congrArg (fun y => w (c y)) hk).trans ((congrArg w (hcR k)).trans ?_)
      exact (hs' _).symm.trans ((hsr' _ _).trans (congrArg _ (hv z k hk).symm))
  obtain ⟨V, hV⟩ := exists_isVerticalMap (O.verticalFusion X (O.vacuum G)) (O.verticalFusion X M)
    (a := ContinuousLinearMap.id ℂ _) (b := w ∘L c) (fun _ => rfl) fun y => by
      obtain ⟨σ, hσ, -, hG, hE, V, hV, hc⟩ := hc
      refine ContinuousLinearMap.ext fun ξ => ?_
      obtain ⟨z, rfl⟩ := (O.vacuumIso G).surjective ξ
      refine (congrArg (fun ξ => w (c ξ)) (hG.1 y z).symm).trans ((congrArg w ((hc _).trans
        ((congrArg (O.vacuumIso E) (hV.1 y z)).trans (hE.1 (σ y) _)))).trans ?_)
      exact (hσ y _).trans (congrArg (fun ξ => M.sector.toBimodule.left y (w ξ)) (hc z).symm)
  obtain ⟨W, hW⟩ := exists_isVerticalMap (O.verticalFusion (O.vacuum D) H) (O.verticalFusion L H)
    (a := u) (b := ContinuousLinearMap.id ℂ _) (fun y => ContinuousLinearMap.ext (hr y))
    fun _ => rfl
  refine ⟨hf, i.hom, j.hom, V, W, c, hi.isBottomUnitMap, hj.isTopUnitMap, hc, hV, hW,
    fun ξ η h => ?_⟩
  have hVΥ : ∀ a, V (Υ a) = ((O.vertical X M).sector.toBimodule.right (star x')).unop (Υ₂ a) :=
    fun a => DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard G)
      (X := X.sector.toBimodule) (A := V ∘L Υ.toLinearIsometry.toContinuousLinearMap)
      (B := ((O.vertical X M).sector.toBimodule.right (star x')).unop ∘L
        Υ₂.toLinearIsometry.toContinuousLinearMap) fun θ z => by
      refine (congrArg V (hΥ θ z)).trans (((O.verticalFusion X M).iso.symm_apply_eq.1
        (hV.map_tmul θ θ _ fun _ => rfl)).trans ?_)
      refine (congrArg (fun y => (O.verticalFusion X M).iso
        ((O.verticalFusion X M).product.tmul θ y)) (hwc z)).trans ?_
      refine (congrArg (O.verticalFusion X M).iso
        ((O.verticalFusion X M).product.tmul_right (star x') θ (v z)).symm).trans ?_
      exact ((O.verticalFusion X M).isBimoduleUnitary.2 _ _).trans (congrArg _ (h₂ θ z).symm)) a
  let θ : (O.standard D).boundedVectors (O.vacuum D).sector.toBimodule :=
    ⟨((O.vacuumIso D : (O.standard D).space →L[ℂ] (O.vacuum D).sector.space) ∘L
        (O.standard D).rep x), StandardForm.mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun z =>
        (congrArg (O.vacuumIso D) ((O.standard D).rep_right_comm x y z)).trans
          ((O.isBimoduleUnitary_vacuumIso D).2 y _)⟩
  have hWΥ : ∀ b, W (Υ' (H.sector.toBimodule.left x b)) = Υ₁ b := fun b =>
    (congrArg W (hΥ' θ x b fun _ => rfl)).trans (((O.verticalFusion L H).iso.symm_apply_eq.1
      (hW.map_tmul θ (unitVector s hsr) b hs)).trans
        (h₁.apply hsr b).symm)
  obtain ⟨ζ, hζ⟩ := Q.surjective (i.hom.toCLM ξ)
  have hξ : ξ = Υ (Q ζ) := (DFunLike.congr_fun (congrArg SectorHom.toCLM i.hom_inv_id) ξ).symm.trans
    ((congrArg i.inv.toCLM hζ.symm).trans (hi' _))
  have hη : η = Υ' (Ψ (Q ζ)) :=
    (DFunLike.congr_fun (congrArg SectorHom.toCLM j.hom_inv_id) η).symm.trans
      ((congrArg j.inv.toCLM (h.symm.trans (congrArg Ψ hζ.symm))).trans (hj' _))
  rw [hξ, hη]
  refine (congrArg f.hom.toCLM (hVΥ (Q ζ))).trans
    ((DFunLike.congr_fun (SectorHom.comm_right_of_map f.hom hf.2 (star x')) (Υ₂ (Q ζ))).trans ?_)
  refine (congrArg _ (hfΥ ζ)).trans (((h₁.intertwines hsr (O.verticalFusion L H).isBimoduleUnitary
    (x := 1) (n := 1) (fun _ => by rw [map_one, map_one]; rfl) ζ).2 (star x')).symm.trans ?_)
  exact (hWΥ _).symm.trans (congrArg (fun b => W (Υ' b)) (hΨ ζ).symm)

end Supplements.ConformalNets

end
