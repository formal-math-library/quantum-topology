/-
Isotopies supported off two glued points lift to the glued surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Inverse
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy
import Canon.Bordism.MarkedSurfaceUnion

/-!
# Isotopies supported off the glued points

An isotopy of the cut surface which moves no point near the two glued points lifts to the glued
surface, moving no point near the seam.  When it ends at a diffeomorphism of marked surfaces the
lift ends at one glued from it.

## Main results

* `FarTopology.ConformalBlocks.isIsotopicToIdIn_sum_right`: isotopies of one summand.
* `FarTopology.ConformalBlocks.exists_isotopic_lift`: the lift.
-/

open Set Function Filter Topology
open BordismB BordismB.MarkedSurface
open Port (IsIsotopicToIdIn)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- An isotopy of one summand is one of the disjoint union. -/
theorem isIsotopicToIdIn_sum_right {A B : ClosedOrientedManifold 2} {U : Set B.carrier}
    {f : B.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.carrier} (hf : IsIsotopicToIdIn (𝓡 2) U f) :
    IsIsotopicToIdIn (𝓡 2) (Sum.inr '' U : Set (A.sum B).carrier)
      (ClosedOrientedManifold.sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) f) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, K, hK, hKU, hΦK⟩ := hf
  have hsm : ∀ Ψ : ℝ → B.carrier → B.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × B.carrier => Ψ p.1 p.2) →
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
          fun p : ℝ × (A.carrier ⊕ B.carrier) => Sum.map id (Ψ p.1) p.2 := fun Ψ hΨ => by
    have h := ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (M := ℝ) (N := A.carrier) (n := ∞)).sumMap
      hΨ).comp (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) A.carrier B.carrier ℝ ∞).contMDiff
    refine h.congr ?_
    rintro ⟨t, x | x⟩ <;> rfl
  refine ⟨fun t => ClosedOrientedManifold.sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) (Φ t),
    hsm (fun t => Φ t) hΦ, hsm (fun t => (Φ t).symm) hΦ', ?_, ?_, Sum.inr '' K, hK.image continuous_inr, image_mono hKU, ?_⟩
  · rintro (x | x)
    exacts [rfl, congrArg Sum.inr (hΦ0 x)]
  · funext x
    rcases x with x | x
    exacts [rfl, congrArg Sum.inr (congrFun hΦ1 x)]
  · rintro t (x | x) hx
    exacts [rfl, congrArg Sum.inr (hΦK t x fun h => hx (mem_image_of_mem _ h))]

/-- **An isotopy off the glued points lifts to the glued surface**, off the seam. -/
theorem exists_isotopic_lift (G : S.Glueing p q c S') (g : Morphism.MarkedDiffeo S S)
    (hg : IsIsotopicToIdIn (𝓡 2) ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ) g.1) :
    ∃ h : Morphism.MarkedDiffeo S' S',
      G.IsGluedMorphism G ⟨Quot.mk _ g, 0⟩ ⟨Quot.mk _ h, 0⟩ ∧
      IsIsotopicToIdIn (𝓡 2) (range G.seam)ᶜ h.1 ∧
      ∀ y ∉ range G.seam, G.collapse (h.1 y) = g.1 (G.collapse y) := by
  classical
  have : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  have hp : g.1 p = p := hg.apply_of_notMem (by simp)
  have hq : g.1 q = q := hg.apply_of_notMem (by simp)
  -- the marked lift
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, -, -, hΨ, hΨ0, hpos, hneg⟩ := G.exists_polar
  obtain ⟨h, hh⟩ := exists_glued_of_germs G G g hp hq hε hε hP hP0 hA hQ hQ0 hΨ hΨ0 hpos hneg hΨ
    hΨ0 hpos hneg
    ((hP.continuous.tendsto' 0 _ hP0).eventually
      (hg.eventually_eq_self (x := (p : S.surface.carrier)) (by simp)))
    ((hQ.continuous.tendsto' 0 _ hQ0).eventually
      (hg.eventually_eq_self (x := (q : S.surface.carrier)) (by simp)))
  refine ⟨h, ⟨rfl, g, h, rfl, rfl, hp, hq, hh⟩, ?_, hh⟩
  -- the lifted isotopy
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, K, hK, hKU, hΦK⟩ := hg
  set W : Set S'.surface.carrier := (range G.seam)ᶜ
  have hWo : IsOpen W := G.isClosed_range_seam.isOpen_compl
  set v := invFunOn G.collapse W
  have hv : ∀ {z}, z ≠ (p : S.surface.carrier) → z ≠ q → v z ∈ W ∧ G.collapse (v z) = z :=
    fun {z} h1 h2 => by
      have hz : ∃ a ∈ W, G.collapse a = z := G.bijOn_collapse.surjOn (by simp [h1, h2])
      exact ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hvl : ∀ {z}, z ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) →
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ v z := fun {z} hz => by
    obtain ⟨hm, he⟩ := hv (fun h => hz (.inl h)) fun h => hz (.inr h)
    rw [← he]
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hWo G.bijOn_collapse.injOn hm
      (isLocalDiffeomorphAt_collapse G hm)).contMDiffAt
  set K' := v '' K
  have hK' : IsCompact K' :=
    hK.image_of_continuousOn fun z hz => (hvl (hKU hz)).continuousAt.continuousWithinAt
  have hK'W : K' ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hv (fun h => hKU hz (.inl h)) fun h => hKU hz (.inr h)).1
  let F : (S.surface.carrier → S.surface.carrier) → S'.surface.carrier → S'.surface.carrier :=
    fun f y => if y ∈ W then v (f (G.collapse y)) else y
  have hmaps : ∀ f : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ {x}, x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) →
        f x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) := by
    intro f hf x hx hfx
    have h1 : f (f x) = f x := hf _ fun hk => hKU hk hfx
    exact hx (f.injective h1 ▸ hfx)
  have hFK : ∀ f : S.surface.carrier → S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ y ∉ K', F f y = y := fun f hf y hy => by
    by_cases hW : y ∈ W
    · refine (if_pos hW).trans ?_
      have hl : v (G.collapse y) = y := G.bijOn_collapse.injOn.leftInvOn_invFunOn hW
      rw [hf _ fun hk => hy ⟨_, hk, hl⟩, hl]
    · exact if_neg hW
  have hFW : ∀ f : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ {y}, y ∈ W → F f y ∈ W ∧ G.collapse (F f y) = f (G.collapse y) := fun f hf {y} hy => by
    have h1 := hmaps f hf (G.bijOn_collapse.mapsTo hy)
    rw [show F f y = _ from if_pos hy]
    exact hv (fun h => h1 (.inl h)) fun h => h1 (.inr h)
  have hinv : ∀ f f' : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      (∀ x ∉ K, f' x = x) → (∀ x, f' (f x) = x) → ∀ y, F f' (F f y) = y := by
    intro f f' hf hf' hff y
    by_cases hy : y ∈ W
    · obtain ⟨h1, h2⟩ := hFW f hf hy
      obtain ⟨h3, h4⟩ := hFW f' hf' h1
      exact G.bijOn_collapse.injOn h3 hy (by rw [h4, h2, hff])
    · rw [show F f y = y from if_neg hy, show F f' y = y from if_neg hy]
  have hsm : ∀ Θ : ℝ → S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S.surface.carrier => Θ z.1 z.2) →
      (∀ t, ∀ x ∉ K, Θ t x = x) →
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
          fun z : ℝ × S'.surface.carrier => F (Θ z.1) z.2 := by
    intro Θ hΘ hΘK z
    by_cases hy : z.2 ∈ W
    · have hc : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
          (fun z : ℝ × S'.surface.carrier => (z.1, G.collapse z.2)) z :=
        contMDiffAt_fst.prodMk ((G.contMDiffAt_collapse hy).comp z contMDiffAt_snd)
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun z : ℝ × S'.surface.carrier => v (Θ z.1 (G.collapse z.2))) z :=
        (hvl (hmaps _ (hΘK _) (G.bijOn_collapse.mapsTo hy))).comp z (hΘ.contMDiffAt.comp z hc)
      exact h1.congr_of_eventuallyEq (eventually_of_mem
        ((hWo.preimage continuous_snd).mem_nhds hy) fun w hw => if_pos hw)
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hK'.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hy (hK'W h))
          fun w hw => hFK _ (hΘK _) _ hw)
  have hΦK' : ∀ t, ∀ x ∉ K, (Φ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hΦK t x hx]
    exact (Φ t).symm_apply_apply x
  have h₁ := hsm Φ hΦ hΦK
  have h₂ := hsm (fun t => (Φ t).symm) hΦ' hΦK'
  refine ⟨fun t => ⟨⟨F (Φ t), F (Φ t).symm, hinv _ _ (hΦK t) (hΦK' t) (Φ t).symm_apply_apply,
      hinv _ _ (hΦK' t) (hΦK t) (Φ t).apply_symm_apply⟩,
      h₁.comp (contMDiff_const.prodMk contMDiff_id), h₂.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    h₁, h₂, fun y => ?_, ?_, K', hK', hK'W, fun t => hFK _ (hΦK t)⟩
  · show F (Φ 0) y = y
    by_cases hy : y ∈ W
    · rw [show F (Φ 0) y = _ from if_pos hy, hΦ0]
      exact G.bijOn_collapse.injOn.leftInvOn_invFunOn hy
    · exact if_neg hy
  · show F (Φ 1) = _
    refine Continuous.ext_on G.dense_compl_range_seam
      ((h₁.comp (contMDiff_const.prodMk contMDiff_id)).continuous) h.1.continuous fun y hy => ?_
    obtain ⟨h3, h4⟩ := hFW _ (hΦK 1) hy
    refine G.bijOn_collapse.injOn h3 (fun hs => ?_) ?_
    · have e := hh y hy
      rw [(G.mem_range_seam_iff _).1 hs, ← hp] at e
      exact G.bijOn_collapse.mapsTo hy (.inl (g.1.injective e).symm)
    · rw [hh y hy, h4, congrFun hΦ1]

end FarTopology.ConformalBlocks
