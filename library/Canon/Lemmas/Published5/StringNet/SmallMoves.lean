import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fragments
import Canon.Lemmas.Published5.StringNet.DiscMove
import Canon.Lemmas.Published5.StringNet.Slide

/-!
# Displacements keep the class of a graph

A small displacement of a disc that moves nothing near the points of the disc outside the surface
is composed of moves of small discs in the surface. So it keeps the class of every graph with a
boundary value.

## Main results

* `Published5.StringNet.exists_mk_eq_of_disp`: the class is kept.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {k : Type w} [Field k] [Preadditive C] [Linear k C] {L : LegFamily C U}

theorem mem_centredBox_iff {c z : ℂ} {r : ℝ} : z ∈ centredBox c r ↔ boxDist c z ≤ r := by
  simp only [Complex.mem_reProdIm, mem_Icc, boxDist, max_le_iff, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_interior_centredBox_iff {c z : ℂ} {r : ℝ} :
    z ∈ interior (centredBox c r) ↔ boxDist c z < r := by
  rw [interior_centredBox]
  simp only [Complex.mem_reProdIm, mem_Ioo, boxDist, max_lt_iff, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A move of the plane supported in a small box keeps the class of a graph. -/
theorem exists_mk_eq_of_box (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) {T : ℂ ≃ₜ ℂ}
    (hT : IsPlaneAut T) {c : ℂ} {r r' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hsq : centredBox c r' ⊆ openUnitSquare) (hU : MapsTo h (centredBox c r') U)
    (hfix : ∀ z, r ≤ boxDist c z → T z = z) (G : GraphWithLegs σ U L) :
    ∃ G' : GraphWithLegs σ U L, G'.toGraphData = mapData (discMap h T) G.toGraphData ∧
      SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  obtain ⟨B, hB, hBbox⟩ := exists_affineEquiv_box c (hr.trans hrr)
  have hBo : B '' openUnitSquare = interior (centredBox c r') := by
    rw [← interior_unitSquare, ← (affineEquiv_frontier B unitSquare).2, hBbox]
  have hd₁ := isEmbeddedDisc_comp_affineEquiv hd B hB (hBbox ▸ hsq)
  have hdB : IsEmbeddedDisc σ U (h ∘ B) :=
    ⟨hd₁.isPLMap, hd₁.injOn, fun z hz => hU (hBbox ▸ mem_image_of_mem B hz), hd₁.positive⟩
  have hout : ∀ z ∉ B '' openUnitSquare, T z = z := fun z hz => hfix z (hrr.le.trans
    (not_lt.1 fun h => hz (hBo ▸ mem_interior_centredBox_iff.2 h)))
  obtain ⟨F, hF, hBF⟩ := exists_isPlaneAut_conj B hT.selection hout
  have key : discMap (h ∘ B) F = discMap h T := by
    funext x
    by_cases hx : x ∈ (h ∘ B) '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [discMap_apply hdB _ hz, Function.comp_apply, Function.comp_apply, hBF,
        discMap_apply hd _ (openUnitSquare_subset (hsq (hBbox ▸ mem_image_of_mem B hz)))]
    · rw [discMap_of_notMem hx]
      by_cases hx' : x ∈ h '' unitSquare
      · obtain ⟨z, hz, rfl⟩ := hx'
        rw [discMap_apply hd _ hz, hout z]
        rintro ⟨w, hw, rfl⟩
        exact hx ⟨w, openUnitSquare_subset hw, rfl⟩
      · rw [discMap_of_notMem hx']
  rw [← key]
  refine exists_mk_eq_of_discMap hC hdB hF (K := B.symm '' centredBox c r)
    ((isCompact_centredBox c r).image (B.symm : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional) ?_
    (fun x hx => B.injective ?_) G
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ : z ∈ B '' openUnitSquare :=
      hBo ▸ mem_interior_centredBox_iff.2 ((mem_centredBox_iff.1 hz).trans_lt hrr)
    rwa [B.symm_apply_apply]
  · rw [hBF]
    refine hfix _ (le_of_not_ge fun h => hx ⟨B x, mem_centredBox_iff.2 h, B.symm_apply_apply x⟩)

/-- **A small displacement in a disc keeps the class of a graph** if it moves nothing near the
points of the disc outside the surface. -/
theorem exists_mk_eq_of_disp (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) {O K : Set ℂ}
    (hO : IsOpen O) (hOs : O ⊆ openUnitSquare) (hOU : MapsTo h O U) (hK : IsCompact K)
    (hKO : K ⊆ O) {f g : ℂ → ℝ} (hf : IsTameFun (1 / 4) f) (hg : IsTameFun (1 / 4) g)
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ x ∉ K, g x = 0) {F : ℂ ≃ₜ ℂ} (hF : ∀ x, F x = disp f g x)
    (G : GraphWithLegs σ U L) :
    ∃ G' : GraphWithLegs σ U L, G'.toGraphData = mapData (discMap h F) G.toGraphData ∧
      SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hKs : ∀ x, x ∉ openUnitSquare → x ∉ K := fun x hx h => hx (hOs (hKO h))
  obtain ⟨n, Φ, c, hΦ, hΦ0, hΦn, hΦd, -, hstep⟩ := exists_fragments hf hg
    (fun x hx => hf0 x (hKs x hx)) (fun x hx => hg0 x (hKs x hx)) (ε := δ / 256) (by positivity)
  have hfix : ∀ j, ∀ x ∉ K, Φ j x = x := fun j x hx => by
    have h1 := hΦd j x
    rw [hf0 x hx, hg0 x hx, abs_zero, max_self] at h1
    have h2 := dist_le_two_mul_boxDist x (Φ j x)
    exact dist_le_zero.1 (by linarith)
  obtain rfl : F = Φ n := Homeomorph.ext fun x => (hF x).trans (hΦn x).symm
  suffices H : ∀ j, ∃ G' : GraphWithLegs σ U L, G'.toGraphData = mapData (discMap h (Φ j))
      G.toGraphData ∧ SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' from H n
  intro j
  induction j with
  | zero =>
    refine ⟨G, ?_, rfl⟩
    rw [show Φ 0 = Homeomorph.refl ℂ from Homeomorph.ext hΦ0, discMap_refl hd]
    rfl
  | succ j ih =>
    obtain ⟨G₁, e₁, h₁⟩ := ih
    let T : ℂ ≃ₜ ℂ := (Φ j).symm.trans (Φ (j + 1))
    have hT : IsPlaneAut T := (hΦ j).symm.trans (hΦ (j + 1))
    have hΦT : (Φ j).trans T = Φ (j + 1) := Homeomorph.ext fun x => by simp [T]
    have hTK : ∀ x ∉ K, T x = x := fun x hx => by
      change Φ (j + 1) ((Φ j).symm x) = x
      rw [(Φ j).symm_apply_eq.2 (hfix j x hx).symm, hfix _ x hx]
    have hTc : ∀ x, δ / 8 ≤ boxDist (c j) x → T x = x := fun x hx => hstep j x (by linarith)
    suffices H : ∃ G' : GraphWithLegs σ U L, G'.toGraphData = mapData (discMap h T)
        G₁.toGraphData ∧ SpaceWithLegs.mk k G₁ = SpaceWithLegs.mk k G' by
      obtain ⟨G₂, e₂, h₂⟩ := H
      exact ⟨G₂, by rw [e₂, e₁, mapData_discMap_trans hd (hΦ j), hΦT], h₁.trans h₂⟩
    by_cases hne : ∃ y, T y ≠ y
    · obtain ⟨y, hy⟩ := hne
      have hyK : y ∈ K := by_contra fun h => hy (hTK y h)
      have hyc : boxDist (c j) y < δ / 8 := not_le.1 fun h => hy (hTc y h)
      have hbox : centredBox (c j) (δ / 4) ⊆ O := fun z hz => hδO (Metric.mem_cthickening_of_dist_le
        z y δ K hyK (by
          have h1 := mem_centredBox_iff.1 hz
          have h2 := boxDist_triangle y (c j) z
          have h3 := dist_le_two_mul_boxDist y z
          rw [boxDist_comm] at hyc
          linarith))
      exact exists_mk_eq_of_box hC hd hT (by positivity) (by linarith) (hbox.trans hOs)
        (fun z hz => hOU (hbox hz)) hTc G₁
    · push Not at hne
      refine ⟨G₁, ?_, rfl⟩
      rw [show T = Homeomorph.refl ℂ from Homeomorph.ext hne, discMap_refl hd]
      rfl

end Published5.StringNet
