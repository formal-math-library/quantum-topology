/-
The framed automorphism of an integral swirl about the filled hole.
-/
import Canon.Lemmas.StableMappingClass.Holed.DiscKernel
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneHole
import Canon.Lemmas.StableMappingClass.Holed.Proofs.PushTrack
import Canon.Lemmas.StableMappingClass.Holed.Proofs.SwirlRim
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.StableMappingClass.Closing.Push.DiscKernel

/-!
# Swirls about the filled hole

An integral swirl about the disc of a filling is the end of an isotopy fixing the centre, so its
class in the model is a power of the twist of the last hole; the swirl conjugates the loops at the
rim by the same power of the rim, so the exponent is the number of turns up to sign.

## Main results

* `StableMappingClass.DiscFilling.exists_isotopy_extend_swirl`: the isotopy.
* `StableMappingClass.HoledMarking.exists_action_swirl`: the class in the model.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {Φ : DiscFilling o o'} [T2Space S'] [CompactSpace S] {n : ℤ} {t : nearFixing o}

namespace DiscFilling

/-- A swirl is the end of an isotopy of the filled surface fixing the centre. -/
theorem exists_isotopy_extend_swirl
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x)) :
    ∃ F : ℝ → S' ≃ₜ S', (∀ s, F s ∈ Surface.diffeoGroup o' (∅ : Set S')) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => F w.1 w.2) ∧ F 0 = 1 ∧
      F 1 = (Φ.extend t : S' ≃ₜ S') ∧ ∀ s, F s Φ.centre = Φ.centre := by
  obtain ⟨P, hPs, hP0, hP⟩ := Φ.exists_isotopy_swirl (α := fun s => (n : ℝ) * s)
    (contDiff_const.mul contDiff_id) (mul_zero _)
  refine ⟨fun s => (P s : S' ≃ₜ S'), fun s => (P s).2, hPs, by simp only [hP0]; rfl,
    Homeomorph.ext fun y => ?_, fun s => ?_⟩
  · rw [hP, mul_one, extend_swirl_apply ht]
  · show (P s : S' ≃ₜ S') (Φ.disc 0) = Φ.disc 0
    rw [hP, swirl_apply Φ.injective_disc, planeSwirl_apply_zero]

end DiscFilling

namespace HoledMarking

variable {h q : ℕ} {M : HoledMarking (𝓡∂ 2) S h (q + 1)}
  (hlast : Φ.map '' range (M.circle (Fin.last (q + 1))) = Φ.disc '' sphere 0 1)
  (hS : Surface.IsOfType S h (q + 2) 0) (hS' : Surface.IsOfType S' h (q + 1) 0)
  (hbd : (𝓡∂ 2).boundary S' =
    Φ.map '' ((𝓡∂ 2).boundary S \ range (M.circle (Fin.last (q + 1)))))

include hlast hS hS' hbd in
/-- **The class of an integral swirl in the model** is the power of the twist of the last hole by
the number of turns, up to sign. -/
theorem exists_action_swirl [T2Space S] (hh : 2 ≤ h)
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x)) :
    ∃ m : ℤ, (m = n ∨ m = -n) ∧
      M.action (DiscFilling.classHom o t) = discTwist h (q + 1) (Fin.last (q + 1)) ^ m := by
  set f : Surface.diffeoGroup o (∅ : Set S) := ⟨t, nearFixing_le t.2⟩
  set l := Fin.last (q + 1)
  -- a power of the twist
  obtain ⟨F, hF, hFs, hF0, hF1, hFc⟩ := DiscFilling.exists_isotopy_extend_swirl ht
  have hker := diffeoAction_mem_fillKernel hlast hS hS' hbd t
    (Surface.SmoothIsotopicThrough.symm ⟨F, hF, hFs, hF0, hF1⟩)
  have hloop := pushLoop_diffeoAction hlast hS hS' hbd t hker hF hFs hF0 hF1 (Path.refl _)
    fun s => (hFc s).symm
  rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, pushLoop_apply]
    at hloop
  have hone : holedMap h (fillMap q) ((M.diffeoAction f).1.left l) = 1 :=
    hloop.trans ((congrArg _ (congrArg fromPath
      (Path.Homotopic.Quotient.trans_symm (toCentre hlast)))).trans (map_one _))
  obtain ⟨m, hm⟩ := exists_eq_holeTwist_zpow (twistKernel (g := h + (q + 1)) (by omega))
    (s := M.diffeoAction f) (MonoidHom.mem_ker.1 hker) hone
  have hnorm : holeTwist h (q + 1) l ^ m ∈ normalisedAut h (q + 1) 0 := by
    rw [mem_normalisedAut, SubgroupClass.coe_zpow, holeTwist_zpow]
    simp [l, Pi.mulSingle_eq_of_ne, Fin.last_pos.ne]
  have heq : M.diffeoAction f = holeTwist h (q + 1) l ^ m :=
    congrArg Subtype.val (normalisedToDisc_injective 0
      (a₁ := ⟨_, M.diffeoAction_mem_normalised f⟩) (a₂ := ⟨_, hnorm⟩) (hm.trans
        (map_zpow (QuotientGroup.mk' (innerPair h (q + 1)).range) (holeTwist h (q + 1) l) m).symm))
  refine ⟨m, ?_, hm⟩
  have hright : ∀ a, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) a = a := fun a => by
    refine M.marking.injective ((M.diffeoAction_right f a).symm.trans ?_)
    rw [heq, SubgroupClass.coe_zpow, holeTwist_zpow]
    rfl
  have hleft : M.marking (M.frameLoop f l) = Closing.circle h (q + 1) l ^ m := by
    rw [← M.diffeoAction_left, heq, SubgroupClass.coe_zpow, holeTwist_zpow]
    exact Pi.mulSingle_eq_same _ _
  -- the arc continued along the circle to the marked point of the rim
  obtain ⟨c, hci, hc, hcim⟩ := Φ.exists_rimCircle
  have hr : range (M.circle l) = range c := Φ.injective_map.image_injective (hlast.trans hcim.symm)
  obtain ⟨u, hu⟩ : c 1 ∈ range (M.circle l) := hr ▸ mem_range_self 1
  obtain ⟨s, hs⟩ := exists_unitInterval_exp_eq u
  let γ : Path (M.circle l 1) (c 1) :=
    { toFun := fun r => M.circle l (Circle.exp (2 * Real.pi * ((s : ℝ) * r)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [hs, hu] }
  obtain ⟨A, hA⟩ := Path.Homotopic.Quotient.mk_surjective (M.arc l)
  set e := fundamentalGroupMulEquivOfPath (A.trans γ)
  have hfc : (f : S ≃ₜ S) (c 1) = c 1 := hu ▸ M.apply_circle f l u
  set L := M.frameLoop f l
  have hW : mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) hfc
      (Path.Homotopic.Quotient.mk (A.trans γ)) =
        (toPath L).trans (Path.Homotopic.Quotient.mk (A.trans γ)) := by
    show _ = ((M.movedArc f l).trans (M.arc l).symm).trans _
    rw [Path.Homotopic.Quotient.mk_trans, mapClass_trans _ _ (M.apply_circle f l 1) _,
      mapClass_eq_self _ γ (fun r => M.apply_circle f l _), hA, ← movedArc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  have hnat : ∀ a, mapOfEq ((f : S ≃ₜ S) : C(S, S)) hfc (e a) = e (L * a * L⁻¹) := fun a => by
    have hW' : mapClass ((f : S ≃ₜ S) : C(S, S)) hfc (M.apply_circle f 0 1)
        (Path.Homotopic.Quotient.mk (A.trans γ).symm) =
          (Path.Homotopic.Quotient.mk (A.trans γ)).symm.trans (toPath L).symm := by
      rw [Path.Homotopic.Quotient.mk_symm, mapClass_symm, hW,
        Path.Homotopic.Quotient.symm_trans_eq]
    have ha : mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f 0 1)
        (toPath a) = toPath a :=
      congrArg toPath ((mapOfEq_eq_mapClass _ _ a).symm.trans (hright a))
    rw [mapOfEq_eq_mapClass, fundamentalGroupMulEquivOfPath_apply,
      fundamentalGroupMulEquivOfPath_apply]
    refine congrArg fromPath ?_
    change mapClass _ _ _ ((Path.Homotopic.Quotient.mk (A.trans γ).symm).trans
      ((toPath a).trans (Path.Homotopic.Quotient.mk (A.trans γ)))) = _
    rw [mapClass_trans _ _ (M.apply_circle f 0 1) _, mapClass_trans _ _ (M.apply_circle f 0 1) _,
      hW, hW', ha, Path.Homotopic.Quotient.mk_symm, mul_def, mul_def, inv_def]
    show _ = (Path.Homotopic.Quotient.mk (A.trans γ)).symm.trans
      (((toPath L).symm.trans ((toPath a).trans (toPath L))).trans _)
    simp only [Path.Homotopic.Quotient.trans_assoc]
  set D := e.symm (circleClass c)
  have hcomm : ∀ a, L * a * L⁻¹ = D ^ n * a * (D ^ n)⁻¹ := fun a => e.injective <| by
    rw [← hnat, map_mul, map_mul, map_inv, map_zpow, e.apply_symm_apply]
    exact DiscFilling.mapOfEq_swirl_rim ht c hc hfc (e a)
  have hL : L = D ^ n := by
    have hz : (D ^ n)⁻¹ * L ∈ Subgroup.center (FundamentalGroup S (M.circle 0 1)) :=
      Subgroup.mem_center_iff.2 fun a => by
        have h1 := hcomm a
        rw [mul_inv_eq_iff_eq_mul] at h1
        rw [mul_assoc, h1]
        group
    have h2 : ∀ a, M.marking ((D ^ n)⁻¹ * L) * a = a * M.marking ((D ^ n)⁻¹ * L) := fun a => by
      obtain ⟨b, rfl⟩ := M.marking.surjective a
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz b]
    refine (inv_mul_eq_one.1 (M.marking.map_eq_one_iff.1 ?_)).symm
    have hne : Sum.inl (Sum.inl ⟨0, by omega⟩) ≠
        (Sum.inl (Sum.inr ⟨0, by omega⟩) : (Fin h ⊕ Fin h) ⊕ Fin (q + 1)) := by simp
    exact FreeGroup.eq_one_of_commute_of hne (h2 _) (h2 _)
  -- count turns in an abelian quotient
  let v : holedGroup h (q + 1) →* Multiplicative ℤ :=
    FreeGroup.lift (Sum.elim (fun _ => 1) fun j => if j = 0 then Multiplicative.ofAdd 1 else 1)
  have hv : v (Closing.circle h (q + 1) l) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by
    have hH : v.comp (handleHom h (q + 1)) = 1 := FreeGroup.ext_hom _ _ fun s => by
      simp [v, handleHom]
    rw [Closing.circle, Fin.lastCases_last, map_inv, map_mul, handleProd, ← MonoidHom.comp_apply,
      hH, MonoidHom.one_apply, one_mul, map_list_prod, List.map_ofFn, List.prod_ofFn]
    simp [v]
  have hD : v (M.marking D) = v (Closing.circle h (q + 1) l) ∨
      v (M.marking D) = (v (Closing.circle h (q + 1) l))⁻¹ := by
    have hrepD : RepresentsLoop D c := (representsLoop_mulEquivOfPath_iff _).1
      (show RepresentsLoop (e D) c by rw [e.apply_symm_apply]; exact representsLoop_circleClass c)
    have hconj : ∀ G, RepresentsLoop G c → v (M.marking G) = v (M.marking D) := fun G hG => by
      obtain ⟨x, hx⟩ := isConj_iff.1 (hG.isConj hrepD)
      rw [← hx, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (v (M.marking x)),
        mul_inv_cancel_right]
    rcases (M.representsLoop_circle l).of_range_eq (M.injective_circle l) hci hr with h' | h'
    · exact Or.inl (by rw [← hconj _ h', M.marking.apply_symm_apply])
    · exact Or.inr (by rw [← hconj _ h', map_inv, map_inv, M.marking.apply_symm_apply])
  have hfin := congrArg v hleft
  rw [hL, map_zpow, map_zpow, map_zpow] at hfin
  rcases hD with hD | hD <;> rw [hD, hv] at hfin <;>
    have := congrArg Multiplicative.toAdd hfin <;> simp at this <;> omega

end HoledMarking

end StableMappingClass
