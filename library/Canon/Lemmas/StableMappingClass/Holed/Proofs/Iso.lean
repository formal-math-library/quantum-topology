/-
Mapping class groups of surfaces with several circles and the disc groups.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.StableMappingClass.Holed.Proofs.SwirlFrame

/-!
# The mapping class group of a surface with boundary circles

In genus at least two the action of a marking is an isomorphism of the mapping class group of a
surface with `p + 1` circles onto the disc group with `p + 1` holes.

Route: induction on the number of circles by filling the last one.  A class killed by filling is
the end of an isotopy; the loop of its class in the model is the track of the centre, every loop
is such a track, and the classes with trivial loop are the swirls about the disc, which are the
powers of the twist of the last hole.

## Main results

* `StableMappingClass.HoledMarking.bijective_action`: the isomorphism.
* `StableMappingClass.HoledMarking.actionEquiv`: the isomorphism as an equivalence.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing

variable {h : ℕ}

/-- Carrying a loop along a path class and back. -/
theorem trans_conj_symm {X : Type*} [TopologicalSpace X] {x y : X}
    (W : Path.Homotopic.Quotient x y) (P : Path.Homotopic.Quotient x x) :
    (W.trans (W.symm.trans (P.trans W))).trans W.symm = P := by
  simp only [Path.Homotopic.Quotient.trans_symm_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

namespace HoledMarking

section Step

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {Φ : DiscFilling o o'} [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S']
  {q : ℕ} {M : HoledMarking (𝓡∂ 2) S h (q + 1)}
  (hlast : Φ.map '' range (M.circle (Fin.last (q + 1))) = Φ.disc '' sphere 0 1)
  (hS : Surface.IsOfType S h (q + 2) 0) (hS' : Surface.IsOfType S' h (q + 1) 0)
  (hbd : (𝓡∂ 2).boundary S' =
    Φ.map '' ((𝓡∂ 2).boundary S \ range (M.circle (Fin.last (q + 1)))))
  (hh : 2 ≤ h)

include hlast hS hS' hbd hh

omit [CompactSpace S'] in
/-- A class acting trivially is trivial if this holds after filling. -/
theorem injective_action_step
    (hN : Injective ((fillMarking hlast hS hS' hbd).action (o := o'))) :
    Injective (M.action (o := o)) := by
  refine (injective_iff_map_eq_one _).2 fun φ hφ => ?_
  obtain ⟨k, rfl⟩ := DiscFilling.classHom_surjective o φ
  set f : Surface.diffeoGroup o (∅ : Set S) := ⟨k, nearFixing_le k.2⟩
  have hf : M.diffeoAction f = 1 :=
    congrArg Subtype.val ((map_eq_one_iff (normalisedEquiv h (q + 1) 0)
      (normalisedEquiv h (q + 1) 0).injective).1 hφ)
  have hfill : Φ.fill (DiscFilling.classHom o k) = 1 := hN (by
    rw [action_fill hlast hS hS' hbd, hφ, map_one, map_one])
  rw [Φ.fill_mk, QuotientGroup.eq_one_iff] at hfill
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.SmoothIsotopicThrough.symm hfill
  obtain ⟨p, hp⟩ := Surface.exists_path_track hFs
    (show F 0 Φ.centre = Φ.centre by rw [hF0]; rfl)
    (show F 1 Φ.centre = Φ.centre by rw [hF1]; exact Φ.extend_centre k)
  have hb : Φ.mapC (M.circle 0 1) ∈ (𝓡∂ 2).boundary S' :=
    (fillMarking hlast hS hS' hbd).circle_mem 0 1
  have hloop := map_frameLoop_last hlast hb k hF hFs hF0 hF1 p hp
  have hframe : M.frameLoop f (Fin.last (q + 1)) = 1 := by
    refine M.marking.map_eq_one_iff.1 ?_
    rw [← M.diffeoAction_left, hf]
    rfl
  have hloop1 := (map_one (FundamentalGroup.map Φ.mapC (M.circle 0 1))).symm.trans
    ((congrArg (FundamentalGroup.map Φ.mapC (M.circle 0 1)) hframe).symm.trans hloop)
  have hnull : p.Homotopic (Path.refl Φ.centre) := by
    have h1 : ((toCentre hlast).trans (Path.Homotopic.Quotient.mk p)).trans (toCentre hlast).symm =
        Path.Homotopic.Quotient.refl _ := hloop1.symm
    have h2 := congrArg (fun P => (toCentre hlast).symm.trans (P.trans (toCentre hlast))) h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans_trans,
      Path.Homotopic.Quotient.refl_trans] at h2
    exact Path.Homotopic.Quotient.eq.1
        (h2.trans (Path.Homotopic.Quotient.mk_refl (x := Φ.centre)).symm)
  have hiso := Surface.smoothIsotopicThrough_of_homotopic_tracks o' Φ.centre
      Φ.isInteriorPoint_centre hF hFs
    hF0 (F' := fun _ => 1) (fun _ => one_mem _) contMDiff_snd rfl hp (p' := Path.refl _)
    (fun _ => rfl) hnull
  rw [hF1] at hiso
  obtain ⟨n, t, ht, hkt⟩ := Φ.exists_classHom_eq_swirl hiso
  obtain ⟨m, hm, hact⟩ := exists_action_swirl hlast hS hS' hbd hh ht
  rw [← hkt, hφ] at hact
  have hm0 : m = 0 := (discTwist_zpow_eq_one_iff m).1 hact.symm
  obtain rfl : n = 0 := by omega
  have ht1 : t = 1 := Subtype.ext (Homeomorph.ext fun x => Φ.injective_map (by
    rw [ht x, Int.cast_zero, swirl_zero Φ.injective_disc]
    rfl))
  rw [hkt, ht1, map_one]

/-- Every class of the model is reached if this holds after filling. -/
theorem surjective_action_step [PreconnectedSpace S']
    (hN : Surjective ((fillMarking hlast hS hS' hbd).action (o := o'))) :
    Surjective (M.action (o := o)) := fun c => by
  set N := fillMarking hlast hS hS' hbd
  obtain ⟨ψ, hψ⟩ := hN (discMap h (fillMap q) c)
  obtain ⟨φ, rfl⟩ := Φ.fill_surjective ψ
  rw [action_fill hlast hS hS' hbd] at hψ
  have hmem : (M.action φ)⁻¹ * c ∈ discFillKernel h q := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψ, inv_mul_cancel]
  obtain ⟨b, hb⟩ : ∃ b : FundamentalGroup S' (Φ.mapC (M.circle 0 1)),
      N.marking b = discPushLoop h q ⟨_, hmem⟩ := N.marking.surjective _
  -- a push with that loop
  obtain ⟨k, F, p, hF, hFs, hF0, hF1, hp, hpb⟩ := Φ.exists_push
    (fromPath ((toCentre hlast).symm.trans ((toPath b).trans (toCentre hlast))))
  have hk := diffeoAction_mem_fillKernel hlast hS hS' hbd k
    (Surface.SmoothIsotopicThrough.symm ⟨F, hF, hFs, hF0, hF1⟩)
  have hk' : M.action (DiscFilling.classHom o k) = (fillKernelToDisc h q ⟨_, hk⟩).1 := rfl
  have hloop : discPushLoop h q (fillKernelToDisc h q ⟨_, hk⟩) =
      discPushLoop h q ⟨_, hmem⟩ := by
    rw [discPushLoop_toDisc, ← hb, pushLoop_diffeoAction hlast hS hS' hbd k hk hF hFs hF0 hF1 p hp]
    exact congrArg N.marking (congrArg fromPath (((congrArg
      (fun P => ((toCentre hlast).trans P).trans (toCentre hlast).symm)
      (congrArg toPath hpb : Path.Homotopic.Quotient.mk p =
        (toCentre hlast).symm.trans ((toPath b).trans (toCentre hlast)))).trans
      (trans_conj_symm (toCentre hlast) (toPath b)))))
  -- what is left is a power of the twist
  obtain ⟨s, hs⟩ := fillKernelToDisc_surjective
    ((fillKernelToDisc h q ⟨_, hk⟩)⁻¹ * ⟨_, hmem⟩)
  have hs1 : pushLoop h q s = 1 := by
    rw [← discPushLoop_toDisc, hs, map_mul, map_inv, hloop, inv_mul_cancel]
  obtain ⟨j, hj⟩ := exists_eq_holeTwist_zpow (twistKernel (g := h + (q + 1)) (by omega))
    (s := s.1) (MonoidHom.mem_ker.1 s.2) hs1
  obtain ⟨t, ht⟩ := Φ.exists_extend_eq_swirl 1
  obtain ⟨m, hm, hact⟩ := exists_action_swirl hlast hS hS' hbd hh ht
  have hs2 : (fillKernelToDisc h q s).1 =
      (M.action (DiscFilling.classHom o k))⁻¹ * ((M.action φ)⁻¹ * c) := by
    rw [hs, hk']
    rfl
  refine ⟨φ * DiscFilling.classHom o k * DiscFilling.classHom o t ^ (m * j), ?_⟩
  have hmm : m * (m * j) = j := by rcases hm with rfl | rfl <;> omega
  rw [map_mul, map_mul, map_zpow, hact, ← zpow_mul, hmm, discTwist, ← hj]
  rw [show (QuotientGroup.mk s.1 : discGroup h (q + 1)) = (fillKernelToDisc h q s).1 from rfl, hs2,
    mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]

end Step

/-- **The action of a marking is an isomorphism** in genus at least two. -/
theorem bijective_action (hh : 2 ≤ h) : ∀ (p : ℕ) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (_ : Surface.IsOfType S h (p + 1) 0)
    (M : HoledMarking (𝓡∂ 2) S h p), Bijective (M.action (o := o)) := by
  intro p
  induction p with
  | zero => exact fun hS M => M.bijective_action_zero hS hh
  | succ q ih =>
    intro S _ _ _ o hS M
    have := hS.compactSpace
    have := hS.t2Space
    obtain ⟨S', iT, iC, iM, o', Φ, hS', hlast, hbd⟩ := DiscFilling.exists_filling o
      (n := q + 1) hS (M.circle (Fin.last (q + 1))) (M.injective_circle _)
      (range_subset_iff.2 fun z => M.circle_mem _ z)
    have := hS'.compactSpace
    have := hS'.t2Space
    have := hS'.pathConnectedSpace
    have hN := ih (o := o') hS' (fillMarking hlast hS hS' hbd)
    exact ⟨injective_action_step hlast hS hS' hbd hh hN.1,
      surjective_action_step hlast hS hS' hbd hh hN.2⟩

/-- The mapping class group as the disc group. -/
def actionEquiv {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {p : ℕ} (hh : 2 ≤ h)
    (hS : Surface.IsOfType S h (p + 1) 0) (M : HoledMarking (𝓡∂ 2) S h p) :
    Surface.Mod o (∅ : Set S) ≃* discGroup h p :=
  MulEquiv.ofBijective M.action (bijective_action hh p hS M)

end HoledMarking

end StableMappingClass
