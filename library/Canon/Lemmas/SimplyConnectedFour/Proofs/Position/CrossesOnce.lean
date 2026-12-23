/-
Two sphere tubes whose cores meet in one fibre crossing cross once either way round.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Transverse
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Crossing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# A fibre crossing crosses once both ways

If near a point the core of the tube `G` is a fibre of the tube `F`, then near that point the core
of `F` is a graph over the fibres of `G`, by the inverse function theorem: the normal coordinate of
`G` restricted to the core of `F` has bijective differential there.

## Main results

* `SimplyConnectedFour.crossesOnce_and_swap_of_fibre`: also after a homeomorphism fixed near the
  crossing.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall
open TopManifold.SphereSurgery (CrossesOnce crossesOnce_of_fibre)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : ClosedFour} {F G : SphereModel → M.carrier}

/-- Along the core of `F` the normal coordinate of `G` is regular at a fibre crossing. -/
private theorem bijective_mfderiv_normal (hF : IsSphereTube M F) (hG : IsSphereTube M G) {p : S2}
    {V : Set M.carrier} (hV : IsOpen V) (hpV : F (p, 0) ∈ V)
    (hfib : sphereCore G ∩ V = F '' ({p} ×ˢ univ) ∩ V) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (fun s : S2 => (sphereCoords G (F (s, 0))).2) p) := by
  have hpG : F (p, 0) ∈ sphereCore G :=
    ((Set.ext_iff.1 hfib _).2 ⟨⟨(p, 0), ⟨rfl, mem_univ _⟩, rfl⟩, hpV⟩).1
  obtain ⟨q, -, hqp⟩ := id hpG
  -- the coordinates of the one tube in those of the other
  have hc : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (sphereCoords G) (F (p, 0)) := by
    rw [← hqp]
    refine (hG.isLocalDiffeomorph q).localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
    filter_upwards [(hG.isLocalDiffeomorph q).localInverse_eventuallyEq_right] with x hx
    calc sphereCoords G x
        = sphereCoords G (G ((hG.isLocalDiffeomorph q).localInverse x)) :=
          congrArg (sphereCoords G) hx.symm
      _ = (hG.isLocalDiffeomorph q).localInverse x := hG.sphereCoords_apply _
  have hA : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x => sphereCoords G (F x)) (p, 0) :=
    IsLocalDiffeomorphAt.comp (g := sphereCoords G) _ _ (hF.isLocalDiffeomorph _) hc
  have hAd := hA.contMDiffAt.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 2)
      (fun x => (sphereCoords G (F x)).2) (p, 0) :=
    MDifferentiableAt.comp _ mdifferentiableAt_snd hAd
  have hsurj : Surjective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2)
      (fun x => (sphereCoords G (F x)).2) (p, 0)) := by
    rw [show (fun x => (sphereCoords G (F x)).2) = Prod.snd ∘ fun x => sphereCoords G (F x) from rfl,
      mfderiv_comp _ mdifferentiableAt_snd hAd, mfderiv_snd]
    exact fun v => ⟨_, congrArg Prod.snd ((hA.bijective_mfderiv (by simp)).surjective (0, v)).choose_spec⟩
  -- along the fibre the normal coordinate vanishes
  have hzero : (fun w : R2 => (sphereCoords G (F (p, w))).2) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(hV.preimage (hF.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))).mem_nhds hpV] with w hw
    exact (hG.mem_core_iff_coords.1
      ((Set.ext_iff.1 hfib _).2 ⟨⟨(p, w), ⟨rfl, mem_univ _⟩, rfl⟩, hw⟩).1).2
  have hd0 : mfderiv (𝓡 2) (𝓡 2) (fun w : R2 => (sphereCoords G (F (p, w))).2) 0 = 0 := by
    rw [hzero.mfderiv_eq]
    exact mfderiv_const
  rw [mfderiv_prod_eq_add_comp hB, hd0] at hsurj
  have hs : Surjective (mfderiv (𝓡 2) (𝓡 2) (fun s : S2 => (sphereCoords G (F (s, 0))).2) p) :=
    fun v => by
      obtain ⟨w, hw⟩ := hsurj v
      refine ⟨w.1, Eq.trans ?_ hw⟩
      simp
      rfl
  have hinj : ∀ L : R2 →L[ℝ] R2, Surjective L → Injective L := fun L hL =>
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hL
  exact ⟨hinj _ hs, hs⟩

/-- **A fibre crossing crosses once both ways**, also after a homeomorphism which is fixed near
the crossing and leaves the cores no other common point. -/
theorem crossesOnce_and_swap_of_fibre (hF : IsSphereTube M F) (hG : IsSphereTube M G) {p : S2}
    {V : Set M.carrier} (hV : IsOpen V) (hpV : F (p, 0) ∈ V)
    (hfib : sphereCore G ∩ V = F '' ({p} ×ˢ univ) ∩ V) (ψ : M.carrier ≃ₜ M.carrier)
    (hψ : EqOn ψ id V) (hmeet : sphereCore F ∩ ψ '' sphereCore G = {F (p, 0)}) :
    CrossesOnce F (ψ ∘ G) ∧ CrossesOnce (ψ ∘ G) F := by
  have himg : (ψ ∘ G) '' {q | q.2 = 0} = ψ '' sphereCore G := image_comp _ _ _
  have hfix : ∀ {y}, ψ y ∈ V → ψ y = y := fun {y} hy => ψ.injective (hψ hy)
  refine ⟨crossesOnce_of_fibre hF.isOpenEmbedding (by rwa [himg]) hV hpV ?_, ?_⟩
  · rw [himg, ← hfib]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨by rwa [hfix hx], hx⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨⟨x, hx, hψ hxV⟩, hxV⟩
  have hpG : F (p, 0) ∈ sphereCore G :=
    ((Set.ext_iff.1 hfib _).2 ⟨⟨(p, 0), ⟨rfl, mem_univ _⟩, rfl⟩, hpV⟩).1
  have hcF : Continuous fun s : S2 => F (s, 0) :=
    hF.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  set g : S2 → R2 := fun s => (sphereCoords G (F (s, 0))).2
  -- the points of the core of `F` in the tube `G` near the crossing
  set W₀ : Set S2 := (fun s => F (s, 0)) ⁻¹' (V ∩ range G)
  have hW₀o : IsOpen W₀ := (hV.inter hG.isOpenEmbedding.isOpen_range).preimage hcF
  have hpW₀ : p ∈ W₀ := ⟨hpV, (hG.mem_core_iff_coords.1 hpG).1⟩
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (by
        filter_upwards [hW₀o.mem_nhds hpW₀] with s hs
        exact hG.contMDiffAt_normalAlong hF.contMDiff_core.contMDiffAt hs.2)
      (bijective_mfderiv_normal hF hG hV hpV hfib)
  obtain ⟨Φ, hpΦ, hΦ⟩ := hloc
  have hgp : Φ p = 0 := (hΦ hpΦ).symm.trans (hG.mem_core_iff_coords.1 hpG).2
  set W : Set S2 := Φ.source ∩ W₀
  have hWo : IsOpen W := Φ.open_source.inter hW₀o
  have hpW : p ∈ W := ⟨hpΦ, hpW₀⟩
  set T : Set R2 := Φ.target ∩ Φ.symm ⁻¹' W
  have hTo : IsOpen T := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hWo
  have hsymm0 : Φ.symm 0 = p := hgp ▸ Φ.toPartialEquiv.left_inv hpΦ
  have h0T : (0 : R2) ∈ T :=
    ⟨hgp ▸ Φ.toPartialEquiv.map_source hpΦ, by rw [mem_preimage, hsymm0]; exact hpW⟩
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 (hTo.mem_nhds h0T)
  set γ : R2 → S2 := fun v => (sphereCoords G (F (Φ.symm v, 0))).1
  have hγ0 : γ 0 = (sphereCoords G (F (p, 0))).1 := by simp only [γ, hsymm0]
  have hGγ : G (γ 0, 0) = F (p, 0) := by
    obtain ⟨h1, h2⟩ := hG.mem_core_iff_coords.1 hpG
    exact (congrArg G (Prod.ext (x := ((γ 0, 0) : SphereModel)) hγ0 h2.symm)).trans
      (hG.apply_sphereCoords h1)
  set U : Set SphereModel := G ⁻¹' (V ∩ F '' (W ×ˢ univ)) ∩ {q | q.2 ∈ ball (0 : R2) r}
  have hUo : IsOpen U :=
    ((hV.inter (hF.isOpenEmbedding.isOpenMap _ (hWo.prod isOpen_univ))).preimage
      hG.isOpenEmbedding.continuous).inter (isOpen_ball.preimage continuous_snd)
  have h0U : ((γ 0, 0) : SphereModel) ∈ U :=
    ⟨by rw [mem_preimage, hGγ]; exact ⟨hpV, (p, 0), ⟨hpW, mem_univ _⟩, rfl⟩, mem_ball_self hr⟩
  refine ⟨γ, U, r, hr, ?_, hUo, h0U, ?_, fun q hq => ?_⟩
  · intro v hv
    have hvT := hrT hv
    have h1 : ContinuousAt (fun s => (sphereCoords G (F (s, 0))).1) (Φ.symm v) :=
      continuous_fst.continuousAt.comp (ContinuousAt.comp (x := Φ.symm v)
        (f := fun s : S2 => F (s, 0))
        (hG.contMDiffAt_sphereCoords hvT.2.2.2).continuousAt hcF.continuousAt)
    exact (h1.comp (Φ.symm.toOpenPartialHomeomorph.continuousAt hvT.1)).continuousWithinAt
  · rw [himg, inter_comm]
    show sphereCore F ∩ ψ '' sphereCore G = {ψ (G (γ 0, 0))}
    rw [hGγ, hψ hpV, hmeet]
    rfl
  · have hqV : G q ∈ V := hq.1.1
    rw [show (ψ ∘ G) q = G q from hψ hqV]
    constructor
    · rintro ⟨⟨s, w⟩, (hw : w = 0), he⟩
      obtain ⟨⟨a, b⟩, ⟨ha, -⟩, hab⟩ := hq.1.2
      have hsa : s = a := congrArg Prod.fst (hF.injective (he.trans hab.symm))
      subst hw hsa
      have hcoord : sphereCoords G (F (s, 0)) = q := by rw [he, hG.sphereCoords_apply]
      have hinv : Φ.symm q.2 = s := by
        have : Φ s = q.2 := (hΦ ha.1).symm.trans (congrArg Prod.snd hcoord)
        exact this ▸ Φ.toPartialEquiv.left_inv ha.1
      simp only [γ, hinv, hcoord]
    · intro h1
      obtain ⟨hvΦ, hvW⟩ := hrT (ball_subset_closedBall hq.2)
      refine ⟨(Φ.symm q.2, 0), rfl, ?_⟩
      have hsnd : (sphereCoords G (F (Φ.symm q.2, 0))).2 = q.2 :=
        (hΦ hvW.1).trans (Φ.toPartialEquiv.right_inv hvΦ)
      refine (hG.apply_sphereCoords hvW.2.2).symm.trans ?_
      exact congrArg G (Prod.ext h1.symm hsnd)

end SimplyConnectedFour

end
