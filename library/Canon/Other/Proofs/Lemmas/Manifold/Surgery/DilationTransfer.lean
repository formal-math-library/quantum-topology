import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenericPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationGluing
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Surgery in the product of circle and sphere moved by an isotopy

An isotopy of the product of circle and sphere supported over one period of the dilation lifts to
a motion of space. The link moved by the inverse motion carries the composite of the gluing with
the isotopy, and keeps its framing numbers and signs.

## Main results

* `Canon.CircleSurgery.exists_diffeomorph_lift`
* `Canon.CircleSurgery.IsDilationGluing.exists_transfer`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Set CircleTimesSphere} {g : CircleTimesSphere → CircleTimesSphere}

open Classical in
/-- The lift of a self-map of the product to a period, extended by the identity. -/
private def lifted (f : CircleTimesSphere → CircleTimesSphere) (v : E3) : E3 :=
  if v ∈ periodShell then invFunOn shellProj periodShell (f (shellProj v)) else v

/-- An isotopy supported over a period lifts to a diffeomorphism of space that fixes the points
near the origin. -/
theorem exists_diffeomorph_lift (hg : IsIsotopicToIdIn (𝓡 3) W g)
    (hW : W ⊆ shellProj '' periodShell) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ v ∈ periodShell, D v ∈ periodShell ∧ shellProj (D v) = g (shellProj v)) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, D v = v := by
  classical
  obtain ⟨Φ, -, -, -, rfl, K, hK, hKW, hfix⟩ := hg
  have hld : ∀ v ∈ periodShell, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ shellProj v := fun v hv =>
    isLocalDiffeomorphAt_shellProj (periodShell_ne_zero hv)
  have hfix' : ∀ x ∉ K, (Φ 1).symm x = x := fun x hx => by
    conv_lhs => rw [← hfix 1 x hx]
    exact (Φ 1).symm_apply_apply x
  have hout : ∀ f : CircleTimesSphere → CircleTimesSphere, Bijective f → (∀ x ∉ K, f x = x) →
      ∀ x ∈ shellProj '' periodShell, f x ∈ shellProj '' periodShell := fun f hf hfK x hx => by
    by_contra h
    have := hf.1 (hfK _ fun hm => h (hW (hKW hm)))
    exact h (this.symm ▸ hx)
  have key : ∀ f : CircleTimesSphere → CircleTimesSphere, ContMDiff (𝓡 3) (𝓡 3) ∞ f →
      Bijective f → (∀ x ∉ K, f x = x) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (lifted f) ∧
      (∀ v ∈ periodShell, lifted f v ∈ periodShell ∧ shellProj (lifted f v) = f (shellProj v)) ∧
      ∀ v ∉ periodShell, lifted f v = v := by
    intro f hf hfb hfK
    have hin : ∀ v ∈ periodShell,
        lifted f v ∈ periodShell ∧ shellProj (lifted f v) = f (shellProj v) := fun v hv => by
      have hex := hout f hfb hfK _ (mem_image_of_mem shellProj hv)
      simp only [lifted, if_pos hv]
      exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩
    refine ⟨fun v => ?_, hin, fun v hv => if_neg hv⟩
    by_cases hv : v ∈ periodShell
    · obtain ⟨hw, he⟩ := hin v hv
      obtain ⟨S, hS, hSe⟩ := hld _ hw
      have hmem : shellProj (lifted f v) ∈ S.target := hSe hS ▸ S.map_source hS
      have hback : S.symm (f (shellProj v)) = lifted f v := by
        rw [← he, hSe hS]
        exact S.left_inv hS
      have hnhd : S.source ∩ periodShell ∈ 𝓝 (S.symm (f (shellProj v))) := by
        rw [hback]
        exact inter_mem (S.open_source.mem_nhds hS) (isOpen_periodShell.mem_nhds hw)
      have hmem' : f (shellProj v) ∈ S.target := he ▸ hmem
      have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun u => S.symm (f (shellProj u))) v :=
        (S.contMDiffOn_invFun.contMDiffAt (S.open_target.mem_nhds hmem')).comp v
          ((hf (shellProj v)).comp v (hld v hv).contMDiffAt)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_periodShell.mem_nhds hv, hc.continuousAt.eventually hnhd,
        ((hf.continuous.continuousAt).comp (hld v hv).contMDiffAt.continuousAt).eventually
          (S.open_target.mem_nhds hmem')] with u hu hu' hut
      refine shellProj_injOn (hin u hu).1 hu'.2 ((hin u hu).2.trans ?_)
      rw [hSe hu'.1]
      exact (S.right_inv hut).symm
    · have hC : IsClosed (periodShell ∩ shellProj ⁻¹' K) := by
        obtain ⟨C, hC, -, hCe⟩ : ∃ C, IsCompact C ∧ C ⊆ periodShell ∧
            periodShell ∩ shellProj ⁻¹' K = C := by
          refine ⟨_, ?_, inter_subset_left, rfl⟩
          have hcont :
              ContinuousOn (invFunOn shellProj periodShell) (shellProj '' periodShell) := by
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨S, hS, hSe⟩ := hld w hw
            have hmem : shellProj w ∈ S.target := hSe hS ▸ S.map_source hS
            have hsw : S.symm (shellProj w) = w := by rw [hSe hS]; exact S.left_inv hS
            have hsw' : S.toOpenPartialHomeomorph.symm (shellProj w) = w := hsw
            have hcS := S.toOpenPartialHomeomorph.continuousAt_symm hmem
            refine (hcS.congr ?_).continuousWithinAt
            filter_upwards [S.open_target.mem_nhds hmem, hcS.eventually
              (inter_mem (S.open_source.mem_nhds (show _ ∈ S.source from hsw'.symm ▸ hS))
                (isOpen_periodShell.mem_nhds (show _ ∈ periodShell from hsw'.symm ▸ hw)))]
              with z hz hz'
            have e : shellProj (S.symm z) = z := (hSe hz'.1).trans (S.right_inv hz)
            exact shellProj_injOn hz'.2 (invFunOn_mem ⟨_, hz'.2, e⟩)
              (e.trans (invFunOn_eq ⟨_, hz'.2, e⟩).symm)
          have he : periodShell ∩ shellProj ⁻¹' K = invFunOn shellProj periodShell '' K := by
            refine Set.ext fun u => ⟨fun hu => ⟨_, hu.2, shellProj_injOn.leftInvOn_invFunOn hu.1⟩,
              ?_⟩
            rintro ⟨x, hx, rfl⟩
            exact ⟨invFunOn_mem (hW (hKW hx)), show shellProj _ ∈ K from
              (invFunOn_eq (hW (hKW hx))).symm ▸ hx⟩
          rw [he]
          exact hK.image_of_continuousOn (hcont.mono (hKW.trans hW))
        exact hCe ▸ hC.isClosed
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hv h.1] with u hu
      by_cases hus : u ∈ periodShell
      · obtain ⟨hm, he⟩ := hin u hus
        rw [hfK _ fun hm' => hu ⟨hus, hm'⟩] at he
        exact shellProj_injOn hm hus he
      · exact if_neg hus
  obtain ⟨hs, hin, hfixv⟩ := key (Φ 1) (Φ 1).contMDiff (Φ 1).bijective (hfix 1)
  obtain ⟨hs', hin', hfixv'⟩ :=
    key (Φ 1).symm (Φ 1).symm.contMDiff (Φ 1).symm.bijective hfix'
  have hinv : ∀ {f f' : CircleTimesSphere → CircleTimesSphere}, (∀ x, f' (f x) = x) →
      (∀ v ∈ periodShell, lifted f v ∈ periodShell ∧ shellProj (lifted f v) = f (shellProj v)) →
      (∀ v ∈ periodShell,
        lifted f' v ∈ periodShell ∧ shellProj (lifted f' v) = f' (shellProj v)) →
      (∀ v ∉ periodShell, lifted f v = v) → (∀ v ∉ periodShell, lifted f' v = v) →
      ∀ v, lifted f' (lifted f v) = v := by
    intro f f' hff h1 h2 h3 h4 v
    by_cases hv : v ∈ periodShell
    · obtain ⟨hm, he⟩ := h1 v hv
      obtain ⟨hm', he'⟩ := h2 _ hm
      exact shellProj_injOn hm' hv (he'.trans (by rw [he, hff]))
    · rw [h3 v hv, h4 v hv]
  exact ⟨⟨⟨lifted (Φ 1), lifted (Φ 1).symm,
      hinv (Φ 1).symm_apply_apply hin hin' hfixv hfixv',
      hinv (Φ 1).apply_symm_apply hin' hin hfixv' hfixv⟩, hs, hs'⟩, hin,
    fun v hv => hfixv v fun h => lt_asymm h.1 (mem_ball_zero_iff.1 hv)⟩

/-- A motion of space keeps the framing numbers of a link. -/
lemma _root_.Canon.SpatialFramedLink.framingNumber_stage (L : SpatialFramedLink)
    (A : AmbientIsotopy) (i : Fin L.numComponents) :
    (L.stage A 1).framingNumber i = L.framingNumber i :=
  (dif_pos rfl).symm.trans ((SpatialFramedLink.IsIsotopicVia.linkingMatrix_eq (F := L)
    (G := L.stage A 1) (e := Equiv.refl _) ⟨A, fun _ => .id, fun _ _ => rfl,
      fun j => ((L.stage A 1).isFraming j).homotopic_refl⟩ i i).trans (dif_pos rfl))

namespace IsDilationGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {E : CircleTimesSphere → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- **Transfer along an isotopy.** A surgery in the product followed by an isotopy over one
period is a surgery on the link moved by a motion of space, of the same signs. -/
theorem exists_transfer (h : IsDilationGluing o L.toLink τ E σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hg : IsIsotopicToIdIn (𝓡 3) W g)
    (hW : W ⊆ shellProj '' periodShell) :
    ∃ (A : AmbientIsotopy) (τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      (∀ v ∈ periodShell, A.toFun 1 v ∈ periodShell ∧
        g (shellProj (A.toFun 1 v)) = shellProj v) ∧
      IsDilationGluing o (L.stage A 1).toLink τ' (E ∘ g) σ ∧
      (L.stage A 1).toLink.HasTubeFramings τ' (L.stage A 1).framingNumber ∧
      (L.stage A 1).sigmaPos = L.sigmaPos ∧ (L.stage A 1).sigmaNeg = L.sigmaNeg := by
  obtain ⟨k, hk, hkg, hgk⟩ := hg.exists_inverse
  obtain ⟨D, hD, hD0⟩ := exists_diffeomorph_lift hk hW
  have hdet : 0 < (fderiv ℝ D 0).det := by
    have : (D : E3 → E3) =ᶠ[𝓝 0] id :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self two_pos)) hD0
    rw [this.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  obtain ⟨A, hA⟩ := AmbientIsotopy.exists_eq_of_det_pos D.contDiff D.symm.contDiff
    D.symm_apply_apply D.apply_symm_apply hdet
  have hA' : ∀ v ∈ periodShell, A.toFun 1 v ∈ periodShell ∧
      g (shellProj (A.toFun 1 v)) = shellProj v := fun v hv => by
    rw [hA]; exact ⟨(hD v hv).1, by rw [(hD v hv).2, hgk]⟩
  have hmat : ∀ i j, (L.stage A 1).linkingMatrix i j = L.linkingMatrix i j := fun i j =>
    SpatialFramedLink.IsIsotopicVia.linkingMatrix_eq (F := L) (G := L.stage A 1)
      (e := Equiv.refl _)
      ⟨A, fun _ => .id, fun _ _ => rfl, fun j => ((L.stage A 1).isFraming j).homotopic_refl⟩ i j
  have hfr : (L.stage A 1).framingNumber = L.framingNumber :=
    funext (L.framingNumber_stage A)
  have hT : (L.stage A 1).toLink.HasTubeFramings (fun j p => A.toFun 1 (τ j p))
      (L.stage A 1).framingNumber := by
    rw [hfr]
    exact Link.HasTubeFramings.transport (L := L.toLink) (L' := (L.stage A 1).toLink)
      (e := Equiv.refl (Fin L.numComponents)) (φ := A) hτ fun _ _ => rfl
  have himg : shellProj '' (L.stage A 1).toLink.image = g ⁻¹' (shellProj '' L.toLink.image) := by
    have hi : (L.stage A 1).toLink.image = A.toFun 1 '' L.toLink.image := by
      simp only [Link.image, image_iUnion, ← range_comp]
      rfl
    rw [hi, image_image]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hA' v (h.image_subset hv)).2.symm⟩
    · rintro ⟨v, hv, e⟩
      refine ⟨v, hv, hg.bijective.1 ?_⟩
      rw [(hA' v (h.image_subset hv)).2, e]
  obtain ⟨gd, hgd⟩ := hg.exists_diffeomorph
  have hgo : IsOrientationPreserving flatOrientation flatOrientation g := hgd ▸
    (IsCompactlyIsotopicToId.isOrientationPreserving
      (hgd.symm ▸ hg.isCompactlyIsotopicToId) : IsOrientationPreserving _ _ gd)
  have hgl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x =>
    hgd ▸ gd.isLocalDiffeomorph x
  have hext : (E ∘ g) '' (g ⁻¹' (shellProj '' L.toLink.image))ᶜ =
      E '' (shellProj '' L.toLink.image)ᶜ := by
    rw [← preimage_compl, image_comp, image_preimage_eq _ hg.bijective.2]
  refine ⟨A, _, hA', ?_, hT, ?_, ?_⟩
  · exact
      { tubes := hT.1
        tube_mem := fun i p => (hA' _ (h.tube_mem i p)).1
        exterior_localDiffeomorph := fun x hx =>
          (hgl x).comp (hg := h.exterior_localDiffeomorph _ fun hm => hx (himg ▸ hm))
        exterior_injOn := fun a ha b hb e => hg.bijective.1
          (h.exterior_injOn (fun hm => ha (himg ▸ hm)) (fun hm => hb (himg ▸ hm)) e)
        exterior_oriented := fun x hx =>
          PreservesOrientationAt.comp (h.exterior_oriented _ fun hm => hx (himg ▸ hm)) (hgo x)
            ((h.exterior_localDiffeomorph _ fun hm => hx (himg ▸ hm)).mdifferentiableAt (by simp))
            ((hgl x).mdifferentiableAt (by simp))
        solid_localDiffeomorph := h.solid_localDiffeomorph
        solid_periodic := h.solid_periodic
        gluing := fun i t u s hs => by
          rw [h.gluing i t u s hs, comp_apply]
          exact congrArg E (hA' _ (h.tube_mem _ _)).2.symm
        core_eq_imp := h.core_eq_imp
        core_notMem := fun i t => by rw [himg, hext]; exact h.core_notMem i t
        cover := fun y => by rw [himg, hext]; exact h.cover y }
  · exact congrArg (fun M : Matrix (Fin L.numComponents) (Fin L.numComponents) ℤ =>
      sigPos (IntegralForm.realForm M)) (Matrix.ext hmat)
  · exact congrArg (fun M : Matrix (Fin L.numComponents) (Fin L.numComponents) ℤ =>
      sigNeg (IntegralForm.realForm M)) (Matrix.ext hmat)

end IsDilationGluing

end Canon.CircleSurgery

end
