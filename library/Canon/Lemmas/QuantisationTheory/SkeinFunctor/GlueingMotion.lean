/-
Motions of a marked surface which carry the discs of a glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscFamily
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Motions along a glueing map

A motion along a glueing map is a smooth family of diffeomorphisms of a marked surface which
starts at the identity, fixes the two points of the glueing and the neighbourhoods of the other
marked points, keeps the ray at the first point and commutes with the glueing map on rays.
Families of the plane moved into the two discs of a glueing are such motions as soon as their
differentials at the origin correspond by conjugation.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion`: motions along a glueing map.
* `FarTopology.ConformalBlocks.Skein.transplant`: a family of the plane moved into a disc.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_glueingMotion_of_plane`: the motions of two discs.
-/

open BordismB BordismB.MarkedSurface Filter Function Manifold Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The plane of the charts of a surface. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The differential of a map of a surface at a point, between copies of the plane. -/
def pushAt (f : S.surface.carrier → S.surface.carrier) (x : S.surface.carrier) : E₂ →L[ℝ] E₂ :=
  mfderiv (𝓡 2) (𝓡 2) f x

/-- The differential of a disc at its centre, into the plane of the charts. -/
def discPush (R : ℂ → S.surface.carrier) : ℂ →L[ℝ] E₂ :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R 0

/-- A motion of `S` along the glueing map `c`. -/
structure IsGlueingMotion (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
    (H : ℝ → S.surface.carrier → S.surface.carrier) : Prop where
  /-- It is smooth in time and point. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry H)
  /-- It starts at the identity. -/
  zero : ∀ x, H 0 x = x
  /-- It has a smooth inverse. -/
  exists_inverse : ∃ H' : ℝ → S.surface.carrier → S.surface.carrier,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry H') ∧
      ∀ t x, H' t (H t x) = x ∧ H t (H' t x) = x
  /-- It fixes the first point. -/
  apply_left : ∀ t, H t p = p
  /-- It fixes the second point. -/
  apply_right : ∀ t, H t q = q
  /-- It fixes the neighbourhoods of the other marked points. -/
  eventually_fix : ∀ x : S.points, x ≠ p → x ≠ q →
    ∀ᶠ y in 𝓝 (x : S.surface.carrier), ∀ t, H t y = y
  /-- It keeps the ray at the first point. -/
  sameRay_left : ∀ t (v : E₂) (hv : v ≠ 0), rayOfNeZero ℝ (M := E₂) v hv = S.ray p →
    SameRay ℝ (pushAt (H t) p v) v
  /-- It commutes with the glueing map. -/
  map_glueing : ∀ t (v w : E₂) (hv : v ≠ 0) (hw : w ≠ 0),
    c (rayOfNeZero ℝ (M := E₂) v hv) = rayOfNeZero ℝ (M := E₂) w hw →
      ∃ (hv' : pushAt (H t) p v ≠ 0) (hw' : pushAt (H t) q w ≠ 0),
        c (rayOfNeZero ℝ (M := E₂) (pushAt (H t) p v) hv') =
          rayOfNeZero ℝ (M := E₂) (pushAt (H t) q w) hw'

namespace IsGlueingMotion

variable {H K : ℝ → S.surface.carrier → S.surface.carrier}

/-- The stages are smooth. -/
theorem contMDiff_stage (h : IsGlueingMotion c H) (t : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (H t) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The differential of a composite at a fixed point. -/
theorem pushAt_comp {f g : S.surface.carrier → S.surface.carrier} {x : S.surface.carrier}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hx : f x = x) (v : E₂) :
    pushAt (g ∘ f) x v = pushAt g x (pushAt f x v) := by
  unfold pushAt
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)), hx]
  rfl

/-- A left inverse inverts the differentials at a fixed point. -/
theorem pushAt_leftInverse {f g : S.surface.carrier → S.surface.carrier} {x : S.surface.carrier}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hx : f x = x)
    (hgf : ∀ y, g (f y) = y) (v : E₂) : pushAt g x (pushAt f x v) = v := by
  rw [← pushAt_comp hf hg hx]
  unfold pushAt
  rw [show g ∘ f = id from funext hgf, mfderiv_id]
  rfl

/-- Motions compose stage by stage. -/
theorem comp (hK : IsGlueingMotion c K) (hH : IsGlueingMotion c H) :
    IsGlueingMotion c fun t x => K t (H t x) := by
  obtain ⟨H', hH', hHH⟩ := hH.exists_inverse
  obtain ⟨K', hK', hKK⟩ := hK.exists_inverse
  refine ⟨hK.contMDiff.comp (contMDiff_fst.prodMk hH.contMDiff), fun x => by
      simp only [hH.zero, hK.zero], ⟨fun t x => H' t (K' t x),
        hH'.comp (contMDiff_fst.prodMk hK'), fun t x => ?_⟩, fun t => by
      simp only [hH.apply_left, hK.apply_left], fun t => by
      simp only [hH.apply_right, hK.apply_right], fun x hp hq => ?_, fun t v hv he => ?_,
    fun t v w hv hw he => ?_⟩
  · simp only [(hKK t _).1, (hHH t x).1, (hHH t _).2, (hKK t x).2, and_self]
  · filter_upwards [hH.eventually_fix x hp hq, hK.eventually_fix x hp hq] with y h₁ h₂ t
    rw [h₁, h₂]
  · have e := pushAt_comp (hH.contMDiff_stage t) (hK.contMDiff_stage t) (hH.apply_left t) v
    rw [show pushAt (fun x => K t (H t x)) p v = pushAt (K t ∘ H t) p v from rfl, e]
    have h₁ := hH.sameRay_left t v hv he
    have hne : pushAt (H t) p v ≠ 0 := fun h0 => hv (by
      have := pushAt_leftInverse (hH.contMDiff_stage t)
        (hH'.comp (contMDiff_const.prodMk contMDiff_id)) (hH.apply_left t)
        (fun y => (hHH t y).1) v
      rw [h0, map_zero] at this
      exact this.symm)
    refine (hK.sameRay_left t _ hne (((ray_eq_iff hne hv).2 h₁).trans he)).trans h₁
      fun h => absurd h hne
  · obtain ⟨hv₁, hw₁, e₁⟩ := hH.map_glueing t v w hv hw he
    obtain ⟨hv₂, hw₂, e₂⟩ := hK.map_glueing t _ _ hv₁ hw₁ e₁
    have ep := pushAt_comp (hH.contMDiff_stage t) (hK.contMDiff_stage t) (hH.apply_left t) v
    have eq := pushAt_comp (hH.contMDiff_stage t) (hK.contMDiff_stage t) (hH.apply_right t) w
    simp only [Function.comp_def] at ep eq
    simp only [ep, eq]
    exact ⟨hv₂, hw₂, e₂⟩

/-- The inverse of a motion is a motion. -/
theorem exists_symm (hH : IsGlueingMotion c H) :
    ∃ K, IsGlueingMotion c K ∧ ∀ t x, K t (H t x) = x ∧ H t (K t x) = x := by
  obtain ⟨H', hH', hHH⟩ := hH.exists_inverse
  have hs : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (H' t) := fun t =>
    hH'.comp (contMDiff_const.prodMk contMDiff_id)
  have hp' : ∀ t, H' t p = p := fun t => by
    conv_lhs => rw [← hH.apply_left t]
    exact (hHH t _).1
  have hq' : ∀ t, H' t q = q := fun t => by
    conv_lhs => rw [← hH.apply_right t]
    exact (hHH t _).1
  refine ⟨H', ⟨hH', fun x => ?_, ⟨H, hH.contMDiff, fun t x => (hHH t x).symm⟩, hp', hq',
    fun x hp hq => ?_, fun t v hv he => ?_, fun t v w hv hw he => ?_⟩, hHH⟩
  · simpa [hH.zero] using (hHH 0 x).1
  · filter_upwards [hH.eventually_fix x hp hq] with y h t
    conv_lhs => rw [← h t]
    exact (hHH t y).1
  · have e := pushAt_leftInverse (hH.contMDiff_stage t) (hs t) (hH.apply_left t)
      (fun y => (hHH t y).1) v
    obtain ⟨a, ha, ea⟩ := (hH.sameRay_left t v hv he).exists_pos_right
      (fun h0 => hv (by rw [h0, map_zero] at e; exact e.symm)) hv
    rw [ea, map_smul] at e
    conv_rhs => rw [← e]
    exact (SameRay.refl _).pos_smul_right ha
  · have ep := pushAt_leftInverse (hs t) (hH.contMDiff_stage t) (hp' t)
      (fun y => (hHH t y).2) v
    have eq := pushAt_leftInverse (hs t) (hH.contMDiff_stage t) (hq' t)
      (fun y => (hHH t y).2) w
    have hv' : pushAt (H' t) p v ≠ 0 := fun h0 => hv (by rw [h0, map_zero] at ep; exact ep.symm)
    have hw' : pushAt (H' t) q w ≠ 0 := fun h0 => hw (by rw [h0, map_zero] at eq; exact eq.symm)
    refine ⟨hv', hw', ?_⟩
    generalize hu : c (rayOfNeZero ℝ (M := E₂) (pushAt (H' t) p v) hv') = u
    induction u using Module.Ray.ind with
    | h u hu0 =>
      obtain ⟨hv'', hu'', e''⟩ := hH.map_glueing t _ u hv' hu0 hu
      have hray : rayOfNeZero ℝ (M := E₂) (pushAt (H t) q u) hu'' =
          rayOfNeZero ℝ (M := E₂) w hw := by
        rw [← e'', ← he]
        exact congrArg c ((ray_eq_iff hv'' hv).2 (by rw [ep]))
      have eu := pushAt_leftInverse (hH.contMDiff_stage t) (hs t) (hH.apply_right t)
        (fun y => (hHH t y).1) u
      refine (ray_eq_iff hu0 hw').2 ?_
      rw [← eu]
      exact ((ray_eq_iff hu'' hw).1 hray).map (pushAt (H' t) q).toLinearMap

end IsGlueingMotion

/-- A family of maps of the plane moved into the disc `P`: the identity outside the disc. -/
def transplant (P : ℂ → S.surface.carrier) (Θ : ℝ → ℂ → ℂ) (t : ℝ) :
    S.surface.carrier → S.surface.carrier :=
  Function.extend P (P ∘ Θ t) id

section Transplant

variable {x : S.points} {P : ℂ → S.surface.carrier} (hP : IsMarkedDisc S x P) {Θ : ℝ → ℂ → ℂ}

include hP in
/-- On the disc a moved family is the family. -/
theorem transplant_apply (t : ℝ) (z : ℂ) : transplant P Θ t (P z) = P (Θ t z) :=
  hP.2.2.1.extend_apply _ _ z

/-- Off the disc a moved family fixes every point. -/
theorem transplant_of_notMem (t : ℝ) {y : S.surface.carrier} (hy : y ∉ range P) :
    transplant P Θ t y = y :=
  Function.extend_apply' _ _ _ hy

include hP in
/-- Off the moved support a moved family fixes every point. -/
theorem transplant_of_notMem_image {C : Set ℂ} (hC : ∀ t, ∀ z ∉ C, Θ t z = z) (t : ℝ)
    {y : S.surface.carrier} (hy : y ∉ P '' C) : transplant P Θ t y = y := by
  by_cases h : y ∈ range P
  · obtain ⟨z, rfl⟩ := h
    rw [transplant_apply hP, hC t z fun hz => hy ⟨z, hz, rfl⟩]
  · exact transplant_of_notMem t h

include hP in
/-- A moved supported family is smooth. -/
theorem contMDiff_transplant (hΘ : IsSupportedFamily univ Θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry (transplant P Θ)) := by
  obtain ⟨hs, -, -, C, hC, -, hid⟩ := hΘ
  have hPs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P := fun z => (hP.2.1 z).contMDiffAt
  intro a
  by_cases ha : a.2 ∈ range P
  · obtain ⟨z, hz⟩ := ha
    have hinv : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFunOn P univ) a.2 := by
      rw [← hz]
      exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hP.2.2.1.injOn (mem_univ z)
        (hP.2.1 z)
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun b : ℝ × S.surface.carrier => P (uncurry Θ (b.1, invFunOn P univ b.2))) a :=
      (hPs _).comp a (hs.contDiffAt.contMDiffAt.comp a
        (contMDiffAt_fst.prodMk_space (hinv.contMDiffAt.comp a contMDiffAt_snd)))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hP.isOpenEmbedding.isOpen_range.preimage continuous_snd).mem_nhds
      (show a.2 ∈ range P from ⟨z, hz⟩)] with b hb
    obtain ⟨w, hw⟩ := hb
    show transplant P Θ b.1 b.2 = P (Θ b.1 (invFunOn P univ b.2))
    rw [← hw, transplant_apply hP, hP.2.2.1.injOn.leftInvOn_invFunOn (mem_univ w)]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [((hC.image hP.continuous).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds (show a.2 ∈ (P '' C)ᶜ from
        fun h => ha (image_subset_range _ _ h))] with b hb
    exact transplant_of_notMem_image hP hid b.1 hb

include hP in
/-- A moved supported family starts at the identity. -/
theorem transplant_zero (h0 : ∀ z, Θ 0 z = z) (y : S.surface.carrier) :
    transplant P Θ 0 y = y := by
  by_cases h : y ∈ range P
  · obtain ⟨z, rfl⟩ := h
    rw [transplant_apply hP, h0]
  · exact transplant_of_notMem 0 h

include hP in
/-- Inverse families of the plane give inverse moved families. -/
theorem transplant_leftInverse {Θ' : ℝ → ℂ → ℂ} (h : ∀ t z, Θ' t (Θ t z) = z) (t : ℝ)
    (y : S.surface.carrier) : transplant P Θ' t (transplant P Θ t y) = y := by
  by_cases hy : y ∈ range P
  · obtain ⟨z, rfl⟩ := hy
    rw [transplant_apply hP, transplant_apply hP, h]
  · rw [transplant_of_notMem t hy, transplant_of_notMem t hy]

end Transplant

/-- **The motion of two families of the plane in two discs of a glueing**: if they fix the origin,
keep the positive axis there on the first disc and have differentials there which correspond by
conjugation up to positive factors, they move into a motion along the glueing map. -/
theorem exists_glueingMotion_of_plane {P Q : ℂ → S.surface.carrier}
    (hD : IsGlueingDiscs c P Q) {Θ Θ' : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily univ Θ)
    (hΘ' : IsSupportedFamily univ Θ') (h0 : ∀ t, Θ t 0 = 0) (h0' : ∀ t, Θ' t 0 = 0)
    (haxis : ∀ t, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (Θ t) 0 1 = a • (1 : ℂ))
    (hconj : ∀ t, ∃ a : ℝ, 0 < a ∧ ∀ z, fderiv ℝ (Θ' t) 0 (starRingEnd ℂ z) =
      a • starRingEnd ℂ (fderiv ℝ (Θ t) 0 z)) :
    ∃ H, IsGlueingMotion c H ∧
      ∀ t z, H t (P z) = P (Θ t z) ∧ H t (Q z) = Q (Θ' t z) := by
  obtain ⟨hP, hQ, hd, hc⟩ := hD
  replace hc : ∀ z (h₁ : discPush P z ≠ 0) (h₂ : discPush Q (starRingEnd ℂ z) ≠ 0),
      c (rayOfNeZero ℝ (discPush P z) h₁) = rayOfNeZero ℝ (discPush Q (starRingEnd ℂ z)) h₂ := hc
  set H : ℝ → S.surface.carrier → S.surface.carrier := fun t y =>
    transplant Q Θ' t (transplant P Θ t y) with hH
  have happ : ∀ t z, H t (P z) = P (Θ t z) ∧ H t (Q z) = Q (Θ' t z) := fun t z => by
    refine ⟨?_, ?_⟩
    · show transplant Q Θ' t (transplant P Θ t (P z)) = _
      rw [transplant_apply hP, transplant_of_notMem t (Set.disjoint_left.1 hd (mem_range_self _))]
    · show transplant Q Θ' t (transplant P Θ t (Q z)) = _
      rw [transplant_of_notMem t (Set.disjoint_right.1 hd (mem_range_self _)),
        transplant_apply hQ]
  obtain ⟨Φ, hΦ, hinv⟩ := hΘ.exists_inverse
  obtain ⟨Φ', hΦ', hinv'⟩ := hΘ'.exists_inverse
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry H) :=
    (contMDiff_transplant hQ hΘ').comp (contMDiff_fst.prodMk (contMDiff_transplant hP hΘ))
  have hst : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (H t) := fun t =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hder : ∀ (R : ℂ → S.surface.carrier) (Λ : ℝ → ℂ → ℂ) (x : S.points),
      IsMarkedDisc S x R → IsSupportedFamily univ Λ → (∀ t, Λ t 0 = 0) →
      (∀ t z, H t (R z) = R (Λ t z)) → ∀ (t : ℝ) (z : ℂ),
        pushAt (H t) x (discPush R z) = discPush R (fderiv ℝ (Λ t) 0 z) := by
    intro R Λ x hR hΛ hΛ0 he t z
    have hRd : ∀ w, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) R w := fun w =>
      (hR.2.1 w).mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply (0 : ℂ) ((hst t).mdifferentiableAt (x := R 0) (by simp)) (hRd 0) z
    have e2 := mfderiv_comp_apply (0 : ℂ) (hRd (Λ t 0))
      ((hΛ.contDiff t).contMDiff.mdifferentiableAt (x := (0 : ℂ)) (by simp)) z
    rw [show H t ∘ R = R ∘ Λ t from funext (he t)] at e1
    rw [hΛ0, mfderiv_eq_fderiv] at e2
    rw [hR.1] at e1
    exact e1.symm.trans e2
  have hdP := hder P Θ p hP hΘ h0 fun t z => (happ t z).1
  have hdQ := hder Q Θ' q hQ hΘ' h0' fun t z => (happ t z).2
  have hbij : ∀ (R : ℂ → S.surface.carrier) (x : S.points), IsMarkedDisc S x R →
      Bijective (discPush R) := fun R x hR => by
    have e := (hR.2.1 0).mfderivToContinuousLinearEquiv_coe (by simp)
    have hb := ((hR.2.1 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← ContinuousLinearEquiv.coe_coe, e] at hb
    exact hb
  refine ⟨H, ⟨hsm, fun y => ?_, ⟨fun t y => transplant P Φ t (transplant Q Φ' t y),
    (contMDiff_transplant hP hΦ).comp (contMDiff_fst.prodMk (contMDiff_transplant hQ hΦ')),
    fun t y => ⟨?_, ?_⟩⟩, fun t => ?_, fun t => ?_, fun x hp hq => ?_, fun t v hv he => ?_,
    fun t v w hv hw he => ?_⟩, happ⟩
  · show transplant Q Θ' 0 (transplant P Θ 0 y) = y
    rw [transplant_zero hP hΘ.2.1, transplant_zero hQ hΘ'.2.1]
  · show transplant P Φ t (transplant Q Φ' t (transplant Q Θ' t (transplant P Θ t y))) = y
    rw [transplant_leftInverse hQ fun t z => (hinv' t z).1,
      transplant_leftInverse hP fun t z => (hinv t z).1]
  · show transplant Q Θ' t (transplant P Θ t (transplant P Φ t (transplant Q Φ' t y))) = y
    rw [transplant_leftInverse hP fun t z => (hinv t z).2,
      transplant_leftInverse hQ fun t z => (hinv' t z).2]
  · rw [← hP.1, (happ t 0).1, h0]
  · rw [← hQ.1, (happ t 0).2, h0']
  · obtain ⟨-, -, -, C, hC, -, hid⟩ := id hΘ
    obtain ⟨-, -, -, C', hC', -, hid'⟩ := id hΘ'
    filter_upwards [(hC.image hP.continuous).isClosed.isOpen_compl.mem_nhds
        (show (x : S.surface.carrier) ∈ (P '' C)ᶜ from
          fun h => hp (hP.2.2.2.2.2 x (image_subset_range _ _ h))),
      (hC'.image hQ.continuous).isClosed.isOpen_compl.mem_nhds
        (show (x : S.surface.carrier) ∈ (Q '' C')ᶜ from
          fun h => hq (hQ.2.2.2.2.2 x (image_subset_range _ _ h)))] with y hy hy' t
    show transplant Q Θ' t (transplant P Θ t y) = y
    rw [transplant_of_notMem_image hP hid t hy, transplant_of_notMem_image hQ hid' t hy']
  · obtain ⟨hne, hray⟩ : ∃ h : discPush P 1 ≠ 0,
        rayOfNeZero ℝ (M := E₂) (discPush P 1) h = S.ray p := hP.2.2.2.2.1
    obtain ⟨b, hb, rfl⟩ := ((ray_eq_iff hv hne).1 (he.trans hray.symm)).exists_pos_right hv hne
    obtain ⟨a, ha, ea⟩ := haxis t
    rw [map_smul, hdP, ea, map_smul]
    exact ((SameRay.refl _).pos_smul_left ha).pos_smul_left hb |>.pos_smul_right hb
  · obtain ⟨z, rfl⟩ := (hbij P p hP).2 v
    have hQz : discPush Q (starRingEnd ℂ z) ≠ 0 := fun h => by
      have := (hbij Q q hQ).1 (h.trans (map_zero _).symm)
      exact hv (by rw [(map_eq_zero _).1 this]; exact map_zero _)
    obtain ⟨b, hb, rfl⟩ :=
      ((ray_eq_iff hw hQz).1 (he.symm.trans (hc z hv hQz))).exists_pos_right hw hQz
    have hz : z ≠ 0 := fun h => hv (by rw [h]; exact map_zero _)
    have hLz : fderiv ℝ (Θ t) 0 z ≠ 0 := fun h =>
      hz ((hΘ.bijective_fderiv t 0).1 (h.trans (map_zero _).symm))
    obtain ⟨a, ha, ea⟩ := hconj t
    rw [map_smul, hdP, hdQ, ea, map_smul]
    have h₁ : discPush P (fderiv ℝ (Θ t) 0 z) ≠ 0 := fun h =>
      hLz ((hbij P p hP).1 (h.trans (map_zero _).symm))
    have h₂ : discPush Q (starRingEnd ℂ (fderiv ℝ (Θ t) 0 z)) ≠ 0 :=
      fun h => hLz ((map_eq_zero _).1 ((hbij Q q hQ).1 (h.trans (map_zero _).symm)))
    refine ⟨h₁, smul_ne_zero hb.ne' (smul_ne_zero ha.ne' h₂), (hc _ h₁ h₂).trans ?_⟩
    exact (ray_eq_iff _ _).2 (((SameRay.refl _).pos_smul_right ha).pos_smul_right hb)

end FarTopology.ConformalBlocks.Skein

end
