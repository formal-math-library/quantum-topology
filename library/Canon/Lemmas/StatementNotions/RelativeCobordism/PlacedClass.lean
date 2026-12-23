/-
The class of framed tangles placed beside a seam.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.Tangle.Ribbon.StackingTensor

/-!
# The class of juxtaposed surgery presentations

Framed tangles placed left and right of the seam of a sum are a tensor product of the two, up to
isotopy with free ends: the seam is straightened.

## Main results

* `StatementNotions.RelativeCobordism.isClassOf_tensor_of_isPlacedBeside`.
-/

open Set FiniteTypeFoundations TangleB
open scoped ContDiff

noncomputable section

namespace StatementNotions.RelativeCobordism

variable {a a' c c' : ℕ} {v w v' w' : List Bool}

/-- Framed tangles with the same components, differently numbered, have the same image. -/
theorem image_eq_of_renumbered {T : FramedTangleB a c} {U : FramedTangleB a' c'}
    (ρ : Fin a ≃ Fin a') (π : Fin c ≃ Fin c')
    (ha : ∀ i t, U.arc (ρ i) t = T.arc i t ∧ U.arcFrame (ρ i) t = T.arcFrame i t)
    (hc : ∀ j t, U.circle (π j) t = T.circle j t ∧ U.circleFrame (π j) t = T.circleFrame j t) :
    T.orientedCarrier = U.orientedCarrier ∧ T.framing = U.framing := by
  have ea : ∀ i, U.arc (ρ i) = T.arc i := fun i => funext fun t => (ha i t).1
  have ec : ∀ j, U.circle (π j) = T.circle j := fun j => funext fun t => (hc j t).1
  constructor
  · simp only [TangleB.orientedCarrier, ρ.surjective.exists, π.surjective.exists, ea, ec]
  · simp only [FramedTangleB.framing, ρ.surjective.exists, π.surjective.exists, ha, hc]

/-- A straight map of a box, read on curves and their frames. -/
theorem layer_straight {r d q : ℝ} (p ν : ℝ × ℝ × ℝ) :
    layerMap (fun x => r * x.1 + d) (fun z => q * z) p = (r * p.1 + d, p.2.1, q * p.2.2) ∧
      layerVec (fun x => r * x.1 + d) (fun z => q * z) p ν = (r * ν.1, ν.2.1, q * ν.2.2) := by
  have h1 : HasDerivAt (fun x : ℝ => r * x + d) r p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul r).add_const d
  have h2 : HasDerivAt (fun z : ℝ => q * z) q p.2.2 := by
    simpa using (hasDerivAt_id p.2.2).const_mul q
  refine ⟨rfl, ?_⟩
  rw [layerVec, xShearVec_comp_fst p ν h1.differentiableAt, h1.deriv, h2.deriv]

variable {g f h k : ℕ} {S : FramedTangleB (g + f) c} {S' : FramedTangleB (h + k) c'}
  {S'' : FramedTangleB ((g + h) + (f + k)) (c + c')} {φ φ' : ℝ × ℝ → ℝ}

/-- Equal maps have equal images. -/
theorem image_congr {T : FramedTangleB a c} {χ χ' : ℝ × ℝ → ℝ} {q q' : ℝ → ℝ} {W H : ℝ}
    (E : IsLayerEmbedding T.toTangleB χ q W H) (E' : IsLayerEmbedding T.toTangleB χ' q' W H)
    (e : χ = χ') (e' : q = q') : E.image = E'.image := by
  subst e e'
  rfl

/-- A framed tangle is a reparametrisation of itself. -/
theorem isNumberedReparam_refl (T : FramedTangleB a c) : IsNumberedReparam T T :=
  ⟨fun _ t => t, fun _ t => t,
    ⟨rfl, rfl, fun _ => ⟨isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩,
      fun _ => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **Framed tangles placed beside a seam are a tensor product** of the two. -/
theorem isClassOf_tensor_of_isPlacedBeside (P : IsPlacedBeside S S' φ φ' S'') {F : FramedHom v w}
    {F' : FramedHom v' w'} (hS : F.IsClassOf S) (hS' : F'.IsClassOf S') :
    (FramedHom.tensor F F').IsClassOf S'' := by
  have hw := S.width_pos
  have hw' := S'.width_pos
  have hh := S.height_pos
  have hh' := S'.height_pos
  obtain ⟨E, hE, key⟩ := exists_stagedFamily (FramedTangleB.isSmoothFamily_const S)
    (isNumberedReparam_refl S) P.isLayerEmbedding_left le_rfl (by norm_num)
    P.isLayerEmbedding_left.diffeo (mul_zero _) (div_mul_cancel₀ _ hh.ne')
  obtain ⟨E', hE', key'⟩ := exists_stagedFamily (FramedTangleB.isSmoothFamily_const S')
    (isNumberedReparam_refl S') P.isLayerEmbedding_right (d := 1) zero_le_one (by norm_num)
    P.isLayerEmbedding_right.diffeo (mul_zero _) (div_mul_cancel₀ _ hh'.ne')
  have hdis : ∀ s, Disjoint (E s).image.carrier (E' s).image.carrier := fun s => by
    refine disjoint_image_of_seam
      (m := fun z => (1 - stage 2 s) * 1 + stage 2 s * boxSeam g f h k z)
      (E s) (E' s) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨h0, h1⟩ := key s p hp
      unfold mixedMap
      by_cases h2 : stage 2 s = 0
      · rw [h2]; linarith [h0.2]
      · rw [(h1 h2).2]
        have hlt := mul_lt_mul_of_pos_left (P.boxChart_lt_seam hp) ((stage_mem 2 s).1.lt_of_ne' h2)
        have := mul_le_mul_of_nonneg_left h0.2.le (sub_nonneg.2 (stage_mem 2 s).2)
        linarith
    · obtain ⟨h0, h1⟩ := key' s p hp
      unfold mixedMap
      by_cases h2 : stage 2 s = 0
      · rw [h2]; linarith [h0.1]
      · rw [(h1 h2).2]
        have hlt := mul_lt_mul_of_pos_left (P.seam_lt_boxChart hp) ((stage_mem 2 s).1.lt_of_ne' h2)
        have := mul_le_mul_of_nonneg_left h0.1.le (sub_nonneg.2 (stage_mem 2 s).2)
        linarith
  let G : ℝ → FramedTangleB ((g + h) + (f + k)) (c + c') := fun s =>
    disjointUnion (E s).image (E' s).image (sideArcs g f h k) finSumFinEquiv rfl rfl (hdis s)
  have hG : FramedTangleB.IsSmoothFamily G :=
    isSmoothFamily_disjointUnion hE hE' _ _ (fun _ => rfl) (fun _ => rfl) hdis
  have e2 : ∀ r s : ℝ, heightMap (fun z => r * z) r s = fun z => r * z := fun r s =>
    funext fun z => by unfold heightMap; ring
  have hG1 : G 1 = S'' := by
    have e1 : ∀ (χ : ℝ × ℝ → ℝ) (r d : ℝ), mixedMap χ r d (stage 2 1) = χ := fun χ r d =>
      funext fun p => by simp [mixedMap, stage_one le_rfl]
    rw [P.eq_disjointUnion]
    simp only [G, image_congr (E 1) P.isLayerEmbedding_left (e1 _ _ _) (e2 _ _),
      image_congr (E' 1) P.isLayerEmbedding_right (e1 _ _ _) (e2 _ _)]
  -- the two tangles in boxes of width one
  let S₁ := S.rescale (fun x => 2 / 2 / S.width * x) (fun z => 2 / S.height * z)
    (FramedTangleB.isIncrDiffeo_const_mul (by positivity)) P.isLayerEmbedding_left.diffeo
    (mul_zero _) (mul_zero _)
  let S₂ := S'.rescale (fun x => 2 / 2 / S'.width * x) (fun z => 2 / S'.height * z)
    (FramedTangleB.isIncrDiffeo_const_mul (by positivity)) P.isLayerEmbedding_right.diffeo
    (mul_zero _) (mul_zero _)
  have h₁ : F.IsClassOf S₁ :=
    hS.of_freeEndIsotopic (FramedTangleB.isotopic_rescale S _ _ _ _).freeEndIsotopic
  have h₂ : F'.IsClassOf S₂ :=
    hS'.of_freeEndIsotopic (FramedTangleB.isotopic_rescale S' _ _ _ _).freeEndIsotopic
  have hht : S₁.height = S₂.height :=
    (div_mul_cancel₀ _ hh.ne').trans (div_mul_cancel₀ _ hh'.ne').symm
  have hU := FramedTangleB.isTensor_tensor S₁ S₂ hht
  have hS₁ : S₁.width = 1 := by
    show 2 / 2 / S.width * S.width = 1
    field_simp
  have hS₂ : S₂.width = 1 := by
    show 2 / 2 / S'.width * S'.width = 1
    field_simp
  -- the straight position
  have hstart : ∀ (χ : ℝ × ℝ → ℝ) (r d : ℝ), mixedMap χ r d (stage 2 0) =
      fun p => r * p.1 + d := fun χ r d => funext fun p => by simp [mixedMap, stage_zero]
  have himg := image_eq_of_renumbered (T := S₁.tensor S₂ hht) (U := G 0)
    (finSumFinEquiv.symm.trans (sideArcs g f h k)) (Equiv.refl _) (fun i t => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, G, disjointUnion, Sum.elim_inl,
          Sum.elim_inr, IsLayerEmbedding.image, hstart, e2, layer_straight]
      · rw [finSumFinEquiv_apply_left, FramedTangleB.tensor_arcFrame_castAdd]
        refine ⟨Eq.trans ?_ (congrFun (TangleB.tensor_arc_castAdd S₁.toTangleB S₂.toTangleB hht i)
          t).symm, ?_⟩
        · exact Prod.ext (add_zero _) rfl
        · simp [S₁, FramedTangleB.rescale]
      · rw [finSumFinEquiv_apply_right, FramedTangleB.tensor_arcFrame_natAdd]
        refine ⟨Eq.trans ?_ (congrFun (TangleB.tensor_arc_natAdd S₁.toTangleB S₂.toTangleB hht i)
          t).symm, ?_⟩
        · rw [show S₁.toTangleB.width = 1 from hS₁]
          exact Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)
        · simp [S₂, FramedTangleB.rescale]) fun j t => by
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
        simp only [Equiv.refl_apply, Equiv.symm_apply_apply, G, disjointUnion, Sum.elim_inl,
          Sum.elim_inr, IsLayerEmbedding.image, hstart, e2, layer_straight]
      · rw [finSumFinEquiv_apply_left, FramedTangleB.tensor_circleFrame_castAdd]
        refine ⟨Eq.trans ?_ (congrFun (TangleB.tensor_circle_castAdd S₁.toTangleB S₂.toTangleB hht
          j) t).symm, ?_⟩
        · exact Prod.ext (add_zero _) rfl
        · simp [S₁, FramedTangleB.rescale]
      · rw [finSumFinEquiv_apply_right, FramedTangleB.tensor_circleFrame_natAdd]
        refine ⟨Eq.trans ?_ (congrFun (TangleB.tensor_circle_natAdd S₁.toTangleB S₂.toTangleB hht
          j) t).symm, ?_⟩
        · rw [show S₁.toTangleB.width = 1 from hS₁]
          exact Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)
        · simp [S₂, FramedTangleB.rescale]
  have hG0 : S₁.IsTensor S₂ (G 0) := by
    refine ⟨⟨hht, ?_, ?_, himg.1 ▸ hU.1.2.2.2⟩, himg.2 ▸ hU.2⟩
    · exact (div_mul_cancel₀ _ hh.ne').symm
    · rw [hS₁, hS₂]
      show (2 : ℝ) = 1 + 1
      norm_num
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  rw [FramedHom.tensor_mk g₁ g₂ hG0 (hG0.hasEnds g₁ g₂), ← hG1]
  exact (FramedHom.isClassOf_mk _ _).of_freeEndIsotopic ⟨G 0, FramedTangleB.IsRescaling.refl _, G,
    hG, FramedTangleB.IsReparam.refl _, FramedTangleB.IsReparam.refl _⟩

end StatementNotions.RelativeCobordism

end
