/-
A cylinder in the 4-ball with a framing that turns once around.
-/
import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Models.LasagnaBall.Transfer
import Canon.Models.FurtherNotions.BoundaryCylinder
import Canon.Models.FurtherNotions.TurnedAnnulus

/-!
# A turned cylinder in the 4-ball

The 4-ball is a handlebody without 2-handles.  The cylinder over the round unknot, framed as a
product, is a filling by cores of it; with the framing turned once around on the way from the inner
ball to the boundary it is none, though links, ball and oriented surface are the same.

## Main results

* `FurtherNotions.exists_turned_not_isCoreFilling`: the two fillings.
-/

open scoped Manifold ContDiff
open Metric Set Manifold.ClosedBall

noncomputable section

namespace FurtherNotions

open Lasagna

/-- The inclusion of the 4-ball moves the vectors of a sphere of radius `ρ` in the ball by scaling
those of the unit sphere. -/
theorem tangentMap_val_ofEuclidean {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    tangentMap (𝓡∂ 4) (𝓡 4) (val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4))
        (tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          ofEuclidean (ρ • (p : EuclideanSpace ℝ (Fin 4)))) v) =
      ⟨ρ • (v.proj : EuclideanSpace ℝ (Fin 4)), ρ • sphereVec v⟩ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 3) (𝓡 4) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_coe_sphere
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ fun q : EuclideanSpace ℝ (Fin 4) => ρ • q :=
    (contDiff_const_smul ρ).contMDiff
  have hn : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖ρ • (p : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.1]
    exact hρ.2
  have hg : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (ofEuclidean (ρ • (p : EuclideanSpace ℝ (Fin 4))) : Manifold.ClosedBall 4) :=
    ContMDiffOn.comp_contMDiff (fun _ hp => contMDiffWithinAt_ofEuclidean
      (mem_closedBall_zero_iff.1 hp)) (hs.comp hcoe) fun p => mem_closedBall_zero_iff.2 (hn p)
  rw [← tangentMap_comp_at v (contMDiff_val.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  have e : (val ∘ fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (ofEuclidean (ρ • (p : EuclideanSpace ℝ (Fin 4))) : Manifold.ClosedBall 4)) =
        (fun q : EuclideanSpace ℝ (Fin 4) => ρ • q) ∘
          fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (p : EuclideanSpace ℝ (Fin 4)) :=
    funext fun p => val_ofEuclidean (hn p)
  rw [e, tangentMap_comp_at v (hs.mdifferentiableAt (by simp)) (hcoe.mdifferentiableAt (by simp)),
    tangentMap_smul_apply]
  rfl

/-- **The framing of a filling by cores is that of a product.**  In the 4-ball two fillings relative
to a knot in the boundary, with the round unknot as input link, have the same ball and the same
oriented surface, a cylinder; one is by cores, the other, whose framing turns once around, is not. -/
theorem exists_turned_not_isCoreFilling
    {L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {T₀ : Knot.Tube L₀}
    (h : IsHandleMaps (Manifold.ClosedBall.orientation 4) T₀ ofEuclidean fun i => i.elim0) :
    ∃ (K : OrientedFramedLink (𝓡∂ 4) (Manifold.ClosedBall 4))
      (F F' : Filling (Manifold.ClosedBall.orientation 4) K fun _ : Fin 1 => roundUnknot),
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (F'.ball 0).toFun p = (F.ball 0).toFun p) ∧
      F'.surface.carrier = F.surface.carrier ∧ F'.surface.frames = F.surface.frames ∧
      IsCoreFilling ofEuclidean (fun i => i.elim0) T₀ F ∧
      ¬ IsCoreFilling ofEuclidean (fun i => i.elim0) T₀ F' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hj : IsUnitBall (Manifold.ClosedBall.orientation 4)
      (val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) :=
    ⟨inferInstance, contMDiff_val, fun x y h => Manifold.ClosedBall.ext h, Subtype.range_coe,
      preserves_val⟩
  have hT : T₀.closedTube = ∅ := iUnion_of_empty _
  obtain ⟨K, J, -, hJ⟩ := exists_isAddedLink h (0, 0) (C := roundUnknot) (hT ▸ disjoint_empty _)
  obtain ⟨K', hK'⟩ := exists_isMappedTo (I' := 𝓡 4) roundUnknot
    (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (p : EuclideanSpace ℝ (Fin 4)))
    isOpen_univ (subset_univ _) contMDiff_coe_sphere.contMDiffOn Subtype.val_injective.injOn
    fun x _ => injective_mvfderiv_subtypeVal_sphere (n := 3) x
  have h1 : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMap (𝓡∂ 4) (𝓡 4) (val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4))
        (tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          ofEuclidean (p : EuclideanSpace ℝ (Fin 4))) v) =
      tangentMap (𝓡 3) (𝓡 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p : EuclideanSpace ℝ (Fin 4))) v := fun v => by
    have e := tangentMap_val_ofEuclidean (ρ := 1) ⟨zero_le_one, le_rfl⟩ v
    simp only [one_smul] at e
    exact e.trans (Bundle.TotalSpace.ext (one_smul ℝ _) (HEq.refl (sphereVec v)))
  have hKj : K.IsMappedTo val K' :=
    ⟨by rw [← hJ.isMappedTo.1, image_image, image_congr fun v _ => h1 v, hK'.1],
      by rw [← hJ.isMappedTo.2, image_image, image_congr fun v _ => h1 v, hK'.2]⟩
  obtain ⟨D, hD, hr, hc, -, hn⟩ := RoundAnnulus.exists_diagram
  obtain ⟨D', hb', hc', hf', hn'⟩ := RoundAnnulus.exists_turned hD hr
  obtain ⟨F, hFb, hFc, hFf, hFn⟩ := hj.exists_filling hKj hK' D
  obtain ⟨F', hFb', hFc', hFf', hFn'⟩ := hj.exists_filling hKj hK' D'
  have hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F.ball ()).toFun p = ofEuclidean ((1 / 2 : ℝ) • p) := fun p hp => by
    refine Manifold.ClosedBall.ext ?_
    rw [← hFb () p hp, hr p hp, val_ofEuclidean]
    rw [norm_smul]
    have := mem_closedBall_zero_iff.1 hp
    norm_num
    linarith
  have hball' : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F'.ball ()).toFun p = (F.ball ()).toFun p := fun p hp =>
    Manifold.ClosedBall.ext (by rw [← hFb () p hp, ← hFb' () p hp, hb'])
  have hE : ∀ k, (cable T₀ k).tangents = ∅ ∧ (cable T₀ k).framing = ∅ := fun k =>
    ⟨eq_empty_iff_forall_notMem.2 fun _ h => h.choose.1.elim0,
      eq_empty_iff_forall_notMem.2 fun _ h => h.choose.1.elim0⟩
  have hle : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ρ ∈ Icc (0 : ℝ) 1 := fun ρ hρ => ⟨by linarith [hρ.1], hρ.2⟩
  have hnorm : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖ρ • (p : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := fun ρ hρ p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hle ρ hρ).1]
    exact hρ.2
  refine ⟨K, F.reindex (Equiv.ofUnique (Fin 1) Unit), F'.reindex (Equiv.ofUnique (Fin 1) Unit),
    hball', ?_, ?_, ?_, ?_⟩
  · exact hj.injective.image_injective (hFc'.trans (hc'.trans hFc.symm))
  · exact (hj.injective_tangentMap.prodMap hj.injective_tangentMap).image_injective
      (hFf'.trans (hf'.trans hFf.symm))
  · refine ⟨h, 1 / 2, ⟨by norm_num, by norm_num⟩, hball, (0, 0), roundUnknot, fun _ _ => 0,
      ⟨(hE (0, 0)).1 ▸ (empty_union _).symm, (hE (0, 0)).2 ▸ (empty_union _).symm,
        hT ▸ disjoint_empty _, hJ.isMappedTo, ?_⟩, ⟨1, ⟨one_pos, fun a => a.1.elim0,
        fun a => a.1.elim0⟩, fun a => a.1.elim0, fun a => a.1.elim0, fun a => a.1.elim0⟩, ?_⟩
    · rintro ρ hρ _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e⟩ : ⟨ρ • (v.proj : EuclideanSpace ℝ (Fin 4)), ρ • sphereVec v⟩ ∈
          tangentMap (𝓡∂ 4) (𝓡 4) val '' F.surface.normal := by
        rw [hFn, hn]
        exact ⟨v, hv, ρ, hρ, rfl⟩
      exact hj.injective_tangentMap (e.trans (tangentMap_val_ofEuclidean (hle ρ hρ) v).symm) ▸ hw
    · refine hj.injective.image_injective (hFc.trans (hc.trans (Set.ext fun x => ⟨?_, ?_⟩)))
      · rintro ⟨p, hp, ρ, hρ, rfl⟩
        exact ⟨_, Or.inl ⟨p, hp, ρ, hρ, rfl⟩, val_ofEuclidean (hnorm ρ hρ p)⟩
      · rintro ⟨_, ⟨p, hp, ρ, hρ, rfl⟩ | ⟨a, -⟩, rfl⟩
        exacts [⟨p, hp, ρ, hρ, val_ofEuclidean (hnorm ρ hρ p)⟩, a.1.elim0]
  · rintro ⟨-, r, hr0, hb, k, C, z, ⟨-, hfr, -, -, hC⟩, -⟩
    rw [(hE k).2, empty_union] at hfr
    have hr2 : r = 1 / 2 := by
      have e0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [PiLp.norm_single]
      have e := congrArg (fun x : Manifold.ClosedBall 4 => x.val 0)
        ((hb _ e0).symm.trans ((hball' _ e0).trans (hball _ e0)))
      dsimp only at e
      rw [val_ofEuclidean (by simpa [norm_smul, PiLp.norm_single, abs_of_pos hr0.1] using hr0.2.le),
        val_ofEuclidean (by norm_num [norm_smul, PiLp.norm_single])] at e
      simpa using e
    let v := (Knot.SphereTube.tube 0).coreField 1 0 0
    have hv : v ∈ C.framing := hfr ▸ mem_range_self 0
    have hm := mem_image_of_mem (tangentMap (𝓡∂ 4) (𝓡 4) val)
      (hC (3 / 4) ⟨by rw [hr2]; norm_num, by norm_num⟩ ⟨v, hv, rfl⟩)
    rw [tangentMap_val_ofEuclidean ⟨by norm_num, by norm_num⟩] at hm
    obtain ⟨x, -, e⟩ := (hFn'.trans hn').subset hm
    have hx : ‖x‖ = 3 / 4 := by
      rw [show x = (3 / 4 : ℝ) • (v.proj : EuclideanSpace ℝ (Fin 4)) from
        congrArg Bundle.TotalSpace.proj e, norm_smul, norm_eq_of_mem_sphere]
      norm_num
    have h3 := congrArg (fun q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (show EuclideanSpace ℝ (Fin 4) from q.2) 3) e
    have hpi : RoundAnnulus.angle x = 5 / 6 * Real.pi := by
      rw [RoundAnnulus.angle, hx]
      ring
    have hsin : 0 < Real.sin (5 / 6 * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    simp [v, RoundAnnulus.sphereVec_coreField, RoundAnnulus.rotate, FlatDisc.normalVector, hx,
      hpi, hsin.ne'] at h3

end FurtherNotions

end
