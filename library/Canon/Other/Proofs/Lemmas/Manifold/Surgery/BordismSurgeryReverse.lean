import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Reverse
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.CompositeSurgery

/-!
# Surgery inside a bordism read backwards

Surgery inside a bordism, read through diffeomorphisms which reverse orientation and exchange the
collars, is surgery along the conjugated tubes. So surgery inside the second factor of a composite
is surgery inside the composite.

## Main results

* `Canon.Bordism.IsSurgeryAlong.map_reverse`
* `Canon.Bordism.IsSurgeryAlong.exists_comp_right`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y Z : ClosedOrientedManifold 2} {ι : Type*}

/-- A diffeomorphism keeps interior points. -/
private theorem isInteriorPoint_map {A : Bordism X Y} {B : Bordism Y X}
    (Φ : A.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier) {p : A.carrier}
    (hp : p ∈ (collarModel 2).interior A.carrier) :
    Φ p ∈ (collarModel 2).interior B.carrier :=
  ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
    ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hp
      (((Φ.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).2 hb)

/-- Surgery inside a bordism, carried by diffeomorphisms reversing orientation and exchanging the
collars, is surgery along the tubes with conjugated discs. -/
theorem map_reverse {A A' : Bordism X Y} {B B' : Bordism Y X} {τ : ι → Circle × ℂ → A.carrier}
    {σ : ι → Circle × ℂ → A'.carrier} {ψ : A.carrier → A'.carrier}
    (h : A.IsSurgeryAlong A' τ σ ψ) (Φ : A.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier)
    (Φ' : A'.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B'.carrier)
    (hΦ : IsOrientationReversing A.orientation B.orientation Φ)
    (hΦ' : IsOrientationReversing A'.orientation B'.orientation Φ')
    (hin : ∀ x, Φ ∘ A.inCollar =ᶠ[𝓝 (x, 0)] B.outCollar)
    (hout : ∀ y, Φ ∘ A.outCollar =ᶠ[𝓝 (y, 0)] B.inCollar)
    (hin' : ∀ x, Φ' ∘ A'.inCollar =ᶠ[𝓝 (x, 0)] B'.outCollar)
    (hout' : ∀ y, Φ' ∘ A'.outCollar =ᶠ[𝓝 (y, 0)] B'.inCollar) :
    B.IsSurgeryAlong B' (fun i => Φ ∘ τ i ∘ discConj) (fun i => Φ' ∘ σ i ∘ coreReversal)
      (Φ' ∘ ψ ∘ Φ.symm) := by
  have hg := h.gluing
  have hτ : ∀ i, coreCircle (Φ ∘ τ i ∘ discConj) = Φ '' coreCircle (τ i) := fun i => by
    rw [coreCircle, coreCircle, ← range_comp]
    exact congrArg range (funext fun z =>
      congrArg (fun q => Φ (τ i q)) (Prod.ext rfl (map_zero Complex.conjCLE)))
  have hσ : ∀ i, coreCircle (Φ' ∘ σ i ∘ coreReversal) = Φ' '' coreCircle (σ i) := fun i => by
    rw [coreCircle, coreCircle, ← range_comp]
    exact Subset.antisymm (range_subset_iff.2 fun z => ⟨z⁻¹, rfl⟩)
      (range_subset_iff.2 fun z => ⟨z⁻¹, by simp [coreReversal]⟩)
  have hC : ∀ p : A.carrier, Φ p ∉ ⋃ i, coreCircle (Φ ∘ τ i ∘ discConj) ↔
      p ∈ (⋃ i, coreCircle (τ i))ᶜ := fun p => by
    rw [iUnion_congr hτ, ← image_iUnion]
    exact not_congr Φ.injective.mem_set_image
  have hmem : ∀ y ∈ (⋃ i, coreCircle (Φ ∘ τ i ∘ discConj))ᶜ,
      Φ.symm y ∈ (⋃ i, coreCircle (τ i))ᶜ := fun y hy =>
    (hC _).1 (by rw [Φ.apply_symm_apply]; exact hy)
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_, hg.link.finite⟩, fun i => ?_, fun i q => ?_,
    fun i j hij => ?_, fun y hy => ?_, fun y hy y' hy' e => ?_, ?_, fun y hy => ?_,
    fun i z w hw => ?_, fun y hy _ => ?_⟩, fun i => ?_, fun i => ?_, fun y => ?_, fun x => ?_⟩
  · have hT : IsOrientedTube (-B.orientation) (coreCircle (Φ ∘ τ i)) (Φ ∘ τ i) :=
      (hg.link.tube i).comp_of_range_subset (subset_univ _) Φ.injective.injOn
        (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
    have e : coreCircle (Φ ∘ τ i ∘ discConj) = coreCircle (Φ ∘ τ i) :=
      congrArg range (funext fun z =>
        congrArg (fun q => Φ (τ i q)) (Prod.ext rfl (map_zero Complex.conjCLE)))
    rw [e, ← neg_neg B.orientation]
    exact hT.comp_discConj
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hg.link.disjoint hij)
      ⟨_, rfl⟩ ⟨_, Φ.injective (hq.trans hp.symm)⟩
  · exact Φ'.toHomeomorph.isOpenEmbedding.comp ((hg.newTube_isOpenEmbedding i).comp
      coreReversalDiffeo.toHomeomorph.isOpenEmbedding)
  · exact ((coreReversalDiffeo.isLocalDiffeomorph q).comp _ _
      (hg.newTube_isLocalDiffeomorph i _)).comp _ _ (Φ'.isLocalDiffeomorph _)
  · show Disjoint _ _
    rw [hσ, hσ]
    exact (disjoint_image_iff Φ'.injective).2 (hg.newTube_disjoint hij)
  · exact (((Φ'.contMDiff.contMDiffAt).comp _ (h.isLocalDiffeomorphAt (hmem y hy)).contMDiffAt).comp
      y Φ.symm.contMDiff.contMDiffAt).contMDiffWithinAt
  · exact Φ.symm.injective (hg.injOn (hmem y hy) (hmem y' hy') (Φ'.injective e))
  · have e : Φ.symm '' (⋃ i, coreCircle (Φ ∘ τ i ∘ discConj))ᶜ =
        (⋃ i, coreCircle (τ i))ᶜ :=
      Subset.antisymm (image_subset_iff.2 hmem) fun p hp =>
        ⟨Φ p, (hC p).2 hp, Φ.symm_apply_apply p⟩
    rw [image_comp, image_comp, e, hg.image_compl, iUnion_congr hσ, ← image_iUnion]
    exact image_compl_eq Φ'.bijective
  · have hp := hmem y fun hm => (mem_iUnion.1 hm).elim hy
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [Φ.symm_apply_apply] at hp
    have hψ := hg.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
    have hd := h.isLocalDiffeomorphAt hp
    have h1 : PreservesOrientationAt A.orientation (-B'.orientation) (Φ' ∘ ψ) p :=
      PreservesOrientationAt.comp (hΦ' _) hψ (Φ'.mdifferentiable (by simp) _)
        (hd.mdifferentiableAt (by simp))
    have h2 : PreservesOrientationAt A.orientation (-B'.orientation)
        ((Φ' ∘ ψ ∘ Φ.symm) ∘ Φ) p :=
      h1.congr (Eventually.of_forall fun q => congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply q))
    have h3 : MDifferentiableAt (collarModel 2) (collarModel 2) (Φ' ∘ ψ ∘ Φ.symm) (Φ p) :=
      (Φ'.mdifferentiable (by simp) _).comp _ (MDifferentiableAt.comp _
        (by rw [Φ.symm_apply_apply]; exact hd.mdifferentiableAt (by simp))
        (Φ.symm.mdifferentiable (by simp) _))
    exact preservesOrientationAt_neg_neg_iff.1
      (PreservesOrientationAt.of_comp_right (hΦ p) h2 h3 (Φ.mdifferentiable (by simp) p))
  · have hw' : Complex.conjCLE w ≠ 0 := (map_ne_zero_iff _ Complex.conjCLE.injective).2 hw
    show Φ' (ψ (Φ.symm (Φ (τ i (z, Complex.conjCLE w))))) =
      Φ' (σ i (coreReversal (exchangeCircles (z, w))))
    rw [Φ.symm_apply_apply, hg.gluing i z _ hw']
    refine congrArg (fun q => Φ' (σ i q)) (Prod.ext (Circle.ext ?_) ?_)
    · show (Circle.exp (Complex.conjCLE w).arg : ℂ) = ((Circle.exp w.arg)⁻¹ : Circle)
      rw [Circle.coe_inv_eq_conj, Complex.conjCLE_apply, coe_exp_arg_eq_div (by simpa using hw),
        coe_exp_arg_eq_div hw, map_div₀, Complex.norm_conj, Complex.conj_ofReal]
    · show (‖Complex.conjCLE w‖ : ℂ) * (z : ℂ) = (‖w‖ : ℂ) * z
      simp
  · have hp := hmem y fun hm => (mem_iUnion.1 hm).elim hy
    obtain ⟨Ψ, hΨy, hΨ⟩ := ((Φ.symm.isLocalDiffeomorph y).comp _ _
      (h.isLocalDiffeomorphAt hp)).comp _ _ (Φ'.isLocalDiffeomorph _)
    show 𝓝 ((Φ' ∘ ψ ∘ Φ.symm) y) ≤ _
    rw [Filter.map_congr (eventuallyEq_of_mem (Ψ.open_source.mem_nhds hΨy) hΨ), hΨ hΨy]
    exact (Ψ.toOpenPartialHomeomorph.map_nhds_eq hΨy).ge
  · rintro _ ⟨q, rfl⟩
    exact isInteriorPoint_map Φ (h.range_subset i (mem_range_self (discConj q)))
  · rintro _ ⟨q, rfl⟩
    exact isInteriorPoint_map Φ' (h.range_newTube_subset i (mem_range_self (coreReversal q)))
  · filter_upwards [h.comp_outCollar y, hout y, hout' y] with q h1 h2 h3
    show Φ' (ψ (Φ.symm (B.inCollar q))) = B'.inCollar q
    rw [← h2, ← h3]
    exact (congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply _)).trans (congrArg Φ' h1)
  · filter_upwards [h.comp_inCollar x, hin x, hin' x] with q h1 h2 h3
    show Φ' (ψ (Φ.symm (B.outCollar q))) = B'.outCollar q
    rw [← h2, ← h3]
    exact (congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply _)).trans (congrArg Φ' h1)

/-- Surgery inside a bordism is surgery inside its composite after a first one, by the gluing map
continued with the identity. -/
theorem exists_comp_right {W W' : Bordism Y Z} {τ : ι → Circle × ℂ → W.carrier}
    {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}
    (h : W.IsSurgeryAlong W' τ σ ψ) (U : Bordism X Y) :
    ∃ ψ' : (U.comp W).carrier → (U.comp W').carrier,
      (U.comp W).IsSurgeryAlong (U.comp W') (fun i => (U.gluing W).inr ∘ τ i)
        (fun i => (U.gluing W').inr ∘ σ i) ψ' ∧
      (∀ w ∈ (⋃ i, coreCircle (τ i))ᶜ,
        ψ' ((U.gluing W).inr w) = (U.gluing W').inr (ψ w)) ∧
      ∀ u, ψ' ((U.gluing W).inl u) = (U.gluing W').inl u := by
  have hrev : ∀ V : Bordism Y Z, IsOrientationReversing V.orientation V.reverse.orientation
      (Diffeomorph.refl (collarModel 2) V.carrier ∞) := fun V p => by
    show PreservesOrientationAt V.orientation (- -V.orientation) id p
    rw [neg_neg]
    exact preservesOrientationAt_id p
  have h₁ := h.map_reverse (B := W.reverse) (B' := W'.reverse) (Diffeomorph.refl _ _ ∞)
    (Diffeomorph.refl _ _ ∞) (hrev W) (hrev W') (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl)
    fun _ => .rfl
  obtain ⟨φ, h₂, hl, hr⟩ := h₁.exists_comp U.reverse
  have hPhi : ∀ V : Bordism Y Z, IsOrientationReversing (V.reverse.comp U.reverse).orientation
      (U.comp V).orientation (U.reverseGluing V).symm := fun V =>
    (U.isOrientationPreserving_reverseGluing V).symm_diffeomorph
  have h₃ := h₂.map_reverse (B := U.comp W) (B' := U.comp W') (U.reverseGluing W).symm
    (U.reverseGluing W').symm (hPhi W) (hPhi W') (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl)
    fun _ => .rfl
  have hc : ∀ q : Circle × ℂ, discConj (discConj q) = q := fun q => discConj.left_inv q
  have hcr : ∀ q : Circle × ℂ, coreReversal (coreReversal q) = q := fun q => by simp [coreReversal]
  refine ⟨(U.reverseGluing W').symm ∘ φ ∘ (U.reverseGluing W).symm.symm,
    ?_, fun w hw => ?_, fun u => ?_⟩
  · convert h₃ using 1
    · funext i q
      show (U.gluing W).inr (τ i q) = (U.gluing W).inr (τ i (discConj (discConj q)))
      rw [hc]
    · funext i q
      show (U.gluing W').inr (σ i q) = (U.gluing W').inr (σ i (coreReversal (coreReversal q)))
      rw [hcr]
    · rfl
  · show (U.reverseGluing W').symm (φ ((W.reverse.gluing U.reverse).inl w)) = _
    have hcore : ∀ i, coreCircle (τ i ∘ discConj) = coreCircle (τ i) := fun i =>
      congrArg range (funext fun z => congrArg (τ i) (Prod.ext rfl (map_zero Complex.conjCLE)))
    rw [hl w fun hm => hw (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, hcore i ▸ hi⟩)]
    rfl
  · show (U.reverseGluing W').symm (φ ((W.reverse.gluing U.reverse).inr u)) = _
    exact congrArg (U.reverseGluing W').symm (hr u)

end Canon.Bordism.IsSurgeryAlong

end
