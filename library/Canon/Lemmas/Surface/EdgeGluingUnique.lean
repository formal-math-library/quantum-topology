/-
The surface obtained by gluing two boundary edges is unique up to diffeomorphism.
-/
import Canon.Lemmas.Surface.EdgeGluingSection
import Canon.Lemmas.Surface.LineExtension
import Canon.Lemmas.Surface.PuncturedBorderedTransfer
import Canon.Lemmas.Surface.SeamChart

/-!
# The glued surface is unique

Let two surfaces be obtained from one surface by gluing the same two boundary edges.  The
identifications of the edges may differ, and so may the smooth structures along the seams.

In each of the glued surfaces two half-planes along the edges become, after a correction near the
edges, the two sides of an embedded plane (`Surface.IsEdgeGluing.exists_chart`).  The orientations
show that the edges are glued in opposite directions.  The two planes are identified with each
other, and what is left of the two surfaces is the same.

## Main result

* `Surface.IsEdgeGluing.exists_diffeomorph`
-/

open Set Function Topology Module
open scoped Manifold ContDiff

universe u

namespace Surface

namespace HalfPlanes

/-- The point of the boundary line of the half-plane with coordinate `t`. -/
def linePoint (t : ℝ) : EuclideanHalfSpace 2 := ⟨!₂[0, t], by simp⟩

/-- Every point of the boundary line is given by its coordinate. -/
theorem linePoint_eq {p : EuclideanHalfSpace 2} (hp : p.1 0 = 0) : linePoint (p.1 1) = p := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact hp.symm
  · rfl

/-- Different coordinates belong to different points of the boundary line. -/
theorem linePoint_injective : Injective linePoint := fun _ _ h =>
  congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h

/-- The parametrisation of the boundary line is smooth. -/
theorem contMDiff_linePoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ linePoint := by
  rw [← contMDiffOn_univ]
  refine Manifold.HalfPlaneCollar.contMDiffOn_halfPlane_of_eqOn (g := fun t => !₂[0, t])
    (ContDiff.contMDiff ?_).contMDiffOn fun t _ => rfl
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

end HalfPlanes

namespace IsEdgeGluing

open HalfPlanes

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}
  {φ φ' : EuclideanHalfSpace 2 → S₀}

/-- The identification of the two edges, read in half-planes along them, is smooth. -/
theorem contDiff_of_forall_eq (h : IsEdgeGluing o₀ o a b pr)
    (hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (hφ' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ')
    (hφi : Injective φ') (hb : φ' '' {p | p.1 0 = 0} = b) {ρ : ℝ → ℝ}
    (hρ : ∀ t, pr (φ (linePoint t)) = pr (φ' (linePoint (ρ t)))) : ContDiff ℝ ∞ ρ := by
  have hF : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (pr ∘ φ') := h.contMDiff.comp hφ'.contMDiff
  have hl := contMDiff_linePoint
  -- the second edge in the glued surface
  have hbr : range (φ' ∘ linePoint) = b := by
    rw [← hb, range_comp]
    refine congrArg (φ' '' ·) (Subset.antisymm ?_ fun p hp => ⟨p.1 1, linePoint_eq hp⟩)
    rintro _ ⟨t, rfl⟩
    rfl
  have hl1 : Continuous fun p : EuclideanHalfSpace 2 => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hemb' : IsClosedEmbedding (φ' ∘ linePoint) :=
    ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hφ'.contMDiff.continuous hφi
      hφ'.isOpenMap).isEmbedding.comp
      (Function.LeftInverse.isEmbedding (f := fun p : EuclideanHalfSpace 2 => p.1 1)
        (fun t => rfl) hl1 hl.continuous), hbr ▸ h.symm.isClosed_left⟩
  have hemb : IsClosedEmbedding (pr ∘ φ' ∘ linePoint) := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (h.contMDiff.continuous.comp hemb'.continuous) (fun s t hst => ?_)
      (h.isClosedMap.comp hemb'.isClosedMap)
    exact hemb'.injective (h.symm.injOn_left (hbr ▸ mem_range_self s) (hbr ▸ mem_range_self t) hst)
  have hρc : Continuous ρ := by
    rw [hemb.isEmbedding.continuous_iff,
      show (pr ∘ φ' ∘ linePoint) ∘ ρ = pr ∘ φ ∘ linePoint from (funext hρ).symm]
    exact h.contMDiff.continuous.comp (hφ.continuous.comp hl.continuous)
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  obtain ⟨U, g, hU, hxU, -, hg, hgs⟩ := Manifold.HalfSpace.exists_contMDiffOn_leftInverse hF
    (x := linePoint (ρ t)) (by
      rw [mfderiv_comp _ (h.contMDiff.mdifferentiable (by simp) _)
        (hφ'.contMDiff.mdifferentiable (by simp) _)]
      exact (h.bijective_mfderiv _).comp
        ((hφ' _).mfderivToContinuousLinearEquiv (by simp)).bijective) Filter.univ_mem
  have hN : IsOpen {s | linePoint (ρ s) ∈ U} := hU.preimage (hl.continuous.comp hρc)
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g ∘ pr ∘ φ ∘ linePoint) {s | linePoint (ρ s) ∈ U} :=
    hgs.comp (h.contMDiff.comp (hφ.comp hl)).contMDiffOn fun s hs =>
      ⟨_, hs, (hρ s).symm⟩
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s => ((g ∘ pr ∘ φ ∘ linePoint) s).1 1) t :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_incl 2)).contMDiffAt.comp t (h1.contMDiffAt (hN.mem_nhds hxU))
  refine (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq ?_
  filter_upwards [hN.mem_nhds hxU] with s hs
  have h3 : g (pr (φ (linePoint s))) = linePoint (ρ s) := (congrArg g (hρ s)).trans (hg _ hs)
  exact (congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h3).symm

/-- The identification of the two edges, read in half-planes along them, is a diffeomorphism of the
line. -/
theorem exists_edgeParam (h : IsEdgeGluing o₀ o a b pr)
    (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (hφi : Injective φ)
    (ha : φ '' {p | p.1 0 = 0} = a) (hφ' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ')
    (hφ'i : Injective φ') (hb : φ' '' {p | p.1 0 = 0} = b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Bijective ρ ∧ (∀ t, deriv ρ t ≠ 0) ∧
      ∀ t, pr (φ (linePoint t)) = pr (φ' (linePoint (ρ t))) := by
  have hla : ∀ t, φ (linePoint t) ∈ a := fun t => ha ▸ mem_image_of_mem φ rfl
  have hlb : ∀ t, φ' (linePoint t) ∈ b := fun t => hb ▸ mem_image_of_mem φ' rfl
  have h1 : ∀ t, ∃ s, pr (φ (linePoint t)) = pr (φ' (linePoint s)) := fun t => by
    obtain ⟨_, hx, hxt⟩ := h.image_eq ▸ mem_image_of_mem pr (hla t)
    obtain ⟨p, hp, rfl⟩ := hb ▸ hx
    exact ⟨p.1 1, by rw [linePoint_eq hp, hxt]⟩
  have h2 : ∀ t, ∃ s, pr (φ' (linePoint t)) = pr (φ (linePoint s)) := fun t => by
    obtain ⟨_, hx, hxt⟩ := h.image_eq.symm ▸ mem_image_of_mem pr (hlb t)
    obtain ⟨p, hp, rfl⟩ := ha ▸ hx
    exact ⟨p.1 1, by rw [linePoint_eq hp, hxt]⟩
  choose ρ hρ using h1
  choose σ hσ using h2
  have hρs := h.contDiff_of_forall_eq hφ.contMDiff hφ' hφ'i hb hρ
  have hσs := h.symm.contDiff_of_forall_eq hφ'.contMDiff hφ hφi ha hσ
  have hσρ : LeftInverse σ ρ := fun t =>
    linePoint_injective (hφi (h.injOn_left (hla _) (hla _) ((hσ _).symm.trans (hρ t).symm)))
  have hρσ : LeftInverse ρ σ := fun t =>
    linePoint_injective (hφ'i (h.symm.injOn_left (hlb _) (hlb _) ((hρ _).symm.trans (hσ t).symm)))
  refine ⟨ρ, hρs, ⟨hσρ.injective, hρσ.surjective⟩, fun t ht => ?_, hρ⟩
  have h3 : deriv (σ ∘ ρ) t = deriv σ (ρ t) * deriv ρ t :=
    deriv_comp t (hσs.differentiable (by simp) _) (hρs.differentiable (by simp) _)
  rw [ht, mul_zero, hσρ.comp_eq_id, deriv_id] at h3
  exact one_ne_zero h3

/-- **A chart along the seam.**  If the second edge is glued to the first one in the opposite
direction, the two half-planes along the edges agree off strips with the two sides of an embedded
plane in the glued surface. -/
theorem exists_chart_of_deriv_neg (h : IsEdgeGluing o₀ o a b pr)
    (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (ha : φ '' {p | p.1 0 = 0} = a)
    (hφ' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ') (hb : φ' '' {p | p.1 0 = 0} = b)
    (hi : Injective (Sum.elim φ φ')) {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρb : Surjective ρ)
    (hρ' : ∀ t, deriv ρ t < 0) (hρ : ∀ t, pr (φ (linePoint t)) = pr (φ' (linePoint (ρ t)))) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → S, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ ∧ Injective χ ∧
      range χ = pr '' range (Sum.elim φ φ') ∧
      ∀ p, 1 ≤ |glue p 0| → χ (glue p) = pr (Sum.elim φ φ' p) := by
  obtain ⟨G, hG, hGb, hG0, hG1, hGi⟩ := exists_lineExtension (τ := fun s => ρ (-s))
    (hρs.comp contDiff_neg) (fun t => by
      rw [deriv_comp_neg, neg_pos]
      exact hρ' _) (hρb.comp neg_surjective)
  let Ψ : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → S₀ := Sum.elim φ (φ' ∘ G)
  have hΨ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ Ψ :=
    isLocalDiffeomorph_sum_iff.2 ⟨hφ, fun p => (hG p).comp (hg := hφ' _)⟩
  have hΨG : Ψ = Sum.elim φ φ' ∘ Sum.map id G := by
    funext p
    rcases p with p | p <;> rfl
  have hGs : Bijective (Sum.map id G : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → _) :=
    Sum.map_bijective.2 ⟨bijective_id, hGb⟩
  have hΨi : Injective Ψ := hΨG ▸ hi.comp hGs.1
  have haΨ : Ψ '' (Sum.inl '' {p | p.1 0 = 0}) = a := by
    rw [← image_comp]
    exact ha
  have hbΨ : Ψ '' (Sum.inr '' {p | p.1 0 = 0}) = b := by
    rw [← image_comp, ← hb, show Ψ ∘ Sum.inr = φ' ∘ G from rfl, image_comp]
    refine congrArg (φ' '' ·) (Subset.antisymm ?_ fun p hp => ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact (hG0 p).trans hp
    · obtain ⟨p, rfl⟩ := hGb.2 p
      exact ⟨p, (hG0 p).symm.trans hp, rfl⟩
  -- the identifications are those of the plane
  have hk : ∀ p p' : EuclideanHalfSpace 2, p.1 0 = 0 → p'.1 0 = 0 →
      (pr (φ p) = pr (φ' (G p')) ↔ p'.1 1 = -p.1 1) := fun p p' hp hp' => by
    have h1 : G p' = linePoint (ρ (-p'.1 1)) := by
      rw [← linePoint_eq ((hG0 p').trans hp'), hG1 p' hp']
    have hlb : ∀ t, φ' (linePoint t) ∈ b := fun t => hb ▸ mem_image_of_mem φ' rfl
    have h0 : pr (φ p) = pr (φ' (linePoint (ρ (p.1 1)))) :=
      (congrArg (fun x => pr (φ x)) (linePoint_eq hp)).symm.trans (hρ _)
    rw [h1, h0]
    refine ⟨fun e => ?_, fun e => by rw [e, neg_neg]⟩
    have h2 := (strictAnti_of_deriv_neg hρ').injective
      (linePoint_injective (hi.comp Sum.inr_injective (h.symm.injOn_left (hlb _) (hlb _) e)))
    rw [h2, neg_neg]
  have hfib : ∀ p q, pr (Ψ p) = pr (Ψ q) ↔ glue p = glue q := fun p q => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases h.eq_or_mem_of_eq e with e1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hΨi e1]
      · rw [← haΨ, hΨi.mem_set_image] at e1
        rw [← hbΨ, hΨi.mem_set_image] at e2
        obtain ⟨p, hp, rfl⟩ := e1
        obtain ⟨q, hq, rfl⟩ := e2
        exact (glue_inl_eq_inr_iff p q).2 ⟨hp, hq, (hk p q hp hq).1 e⟩
      · rw [← hbΨ, hΨi.mem_set_image] at e1
        rw [← haΨ, hΨi.mem_set_image] at e2
        obtain ⟨p, hp, rfl⟩ := e1
        obtain ⟨q, hq, rfl⟩ := e2
        exact ((glue_inl_eq_inr_iff q p).2 ⟨hq, hp, (hk q p hq hp).1 e.symm⟩).symm
    · rcases p with p | p <;> rcases q with q | q
      · rw [(glue_inl_eq_inl_iff p q).1 e]
      · obtain ⟨hp, hq, hpq⟩ := (glue_inl_eq_inr_iff p q).1 e
        exact (hk p q hp hq).2 hpq
      · obtain ⟨hq, hp, hqp⟩ := (glue_inl_eq_inr_iff q p).1 e.symm
        exact ((hk q p hq hp).2 hqp).symm
      · rw [(glue_inr_eq_inr_iff p q).1 e]
  let q : EuclideanSpace ℝ (Fin 2) → S := fun z => pr (Ψ (surjInv surjective_glue z))
  have hq : q ∘ glue = pr ∘ Ψ := funext fun p => (hfib _ _).2 (surjInv_eq surjective_glue _)
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (q ∘ glue) := hq ▸ h.contMDiff.comp hΨ.contMDiff
  have hqo : IsOpenEmbedding q := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (isQuotientMap_glue.continuous_iff.2 hs.continuous) (fun z z' hz => ?_) fun U hU => ?_
    · rw [← surjInv_eq surjective_glue z, ← surjInv_eq surjective_glue z']
      exact (hfib _ _).1 hz
    · have h1 : pr ⁻¹' (q '' U) = Ψ '' (glue ⁻¹' U) := by
        refine Subset.antisymm ?_ ?_
        · rintro x ⟨z, hz, hzx⟩
          obtain ⟨p, rfl⟩ : x ∈ range Ψ := by
            rcases h.eq_or_mem_of_eq hzx with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
            · exact ⟨_, h1⟩
            · exact image_subset_range _ _ (hbΨ ▸ h1)
            · exact image_subset_range _ _ (haΨ ▸ h1)
          refine mem_image_of_mem Ψ ?_
          rw [mem_preimage, ← (hfib _ _).1 hzx, surjInv_eq surjective_glue]
          exact hz
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨glue p, hp, congrFun hq p⟩
      rw [← h.isQuotientMap.isOpen_preimage, h1]
      exact hΨ.isOpenMap _ (hU.preimage contMDiff_glue.continuous)
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_seamChart hqo hs (fun p => by
    rw [hq, mfderiv_comp _ (h.contMDiff.mdifferentiable (by simp) _)
      (hΨ.contMDiff.mdifferentiable (by simp) _)]
    exact (h.bijective_mfderiv _).comp
      ((hΨ _).mfderivToContinuousLinearEquiv (by simp)).bijective) fun z hz => by
    refine h.image_subset_interior ⟨φ ⟨z, hz.ge⟩, ha ▸ mem_image_of_mem φ hz, ?_⟩
    exact (congrFun hq (Sum.inl ⟨z, hz.ge⟩)).symm
  refine ⟨χ, h1, h2, ?_, fun p hp => ?_⟩
  · rw [h3, ← surjective_glue.range_comp, hq, range_comp, hΨG, hGs.2.range_comp]
  · rw [h4 _ hp]
    refine (congrFun hq p).trans (congrArg pr ?_)
    rcases p with p | p
    · rfl
    · change 1 ≤ |-(p.1 0)| at hp
      rw [abs_neg, abs_of_nonneg p.2] at hp
      exact congrArg φ' (hGi p hp)

/-- **A chart along the seam**, for half-planes that preserve orientation. -/
theorem exists_chart (h : IsEdgeGluing o₀ o a b pr)
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (ha : φ '' {p | p.1 0 = 0} = a)
    (hφo : (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ)
    (hφ' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ') (hb : φ' '' {p | p.1 0 = 0} = b)
    (hφ'o : (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ')
    (hi : Injective (Sum.elim φ φ')) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → S, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ ∧ Injective χ ∧
      (Manifold.Orientation.ofModel (𝓡 2) w).Preserves o χ ∧
      range χ = pr '' range (Sum.elim φ φ') ∧
      ∀ p, 1 ≤ |glue p 0| → χ (glue p) = pr (Sum.elim φ φ' p) := by
  obtain ⟨ρ, hρs, hρb, hρ0, hρ⟩ := h.exists_edgeParam hφ (hi.comp Sum.inl_injective) ha hφ'
    (hi.comp Sum.inr_injective) hb
  -- off the strip the chart has the orientation of the half-planes
  have hloc : ∀ {φ₂ : EuclideanHalfSpace 2 → S₀}, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ₂ →
      ∀ {χ : EuclideanSpace ℝ (Fin 2) → S}, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ →
      (∀ p, 1 ≤ |glue p 0| → χ (glue p) = pr (Sum.elim φ φ₂ p)) → ∀ p, 1 < |glue p 0| →
      ∀ o' : Manifold.Orientation (𝓡∂ 2) S, ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
        (Manifold.Orientation.ofModel (𝓡∂ 2) w)).PreservesAt o' (pr ∘ Sum.elim φ φ₂) p →
      (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt o' χ (glue p) := by
    intro φ₂ hφ₂ χ hχ hχp p hp o' ho'
    refine (preserves_glue w p).of_comp_right (ho'.congr_of_eventuallyEq ?_)
      (hχ.contMDiff.mdifferentiable (by simp) _) (contMDiff_glue.mdifferentiable (by simp) _)
    have hc : Continuous fun r => |glue r 0| :=
      continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp contMDiff_glue.continuous)
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with r hr
    exact (hχp r (le_of_lt hr)).symm
  let x : EuclideanHalfSpace 2 := ⟨!₂[2, 0], by simp⟩
  have hori : ∀ {φ₂ : EuclideanHalfSpace 2 → S₀}, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ₂ →
      ∀ {χ : EuclideanSpace ℝ (Fin 2) → S}, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ →
      (∀ p, 1 ≤ |glue p 0| → χ (glue p) = pr (Sum.elim φ φ₂ p)) →
      (Manifold.Orientation.ofModel (𝓡 2) w).Preserves o χ := by
    intro φ₂ hφ₂ χ hχ hχp z
    have h1 := hloc hφ₂ hχ hχp (Sum.inl x) (by simp [glue_inl, x]) o
      ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ x).1 ((h.2.2.2.2.1 _).comp (hφo x)
        (h.contMDiff.mdifferentiable (by simp) _) (hφ.contMDiff.mdifferentiable (by simp) _)))
    exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun q _ => hχ q) (mem_univ _) (mem_univ _)
  have hsign : ∀ s t, deriv ρ s < 0 → deriv ρ t < 0 := fun s t hs => by
    by_contra ht
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (hρs.continuous_deriv (by simp))
      ⟨s, hs.le⟩ ⟨t, not_lt.1 ht⟩
    exact hρ0 c hc
  by_cases hneg : deriv ρ 0 < 0
  · obtain ⟨χ, h1, h2, h3, h4⟩ := h.exists_chart_of_deriv_neg hφ ha hφ' hb hi hρs hρb.2
      (fun t => hsign 0 t hneg) hρ
    exact ⟨χ, h1, h2, hori hφ' h1 h4, h3, h4⟩
  -- otherwise the second half-plane would have the wrong orientation
  · exfalso
    have hpos : ∀ t, 0 < deriv ρ t := fun t =>
      lt_of_le_of_ne (not_lt.1 fun ht => hneg (hsign t 0 ht)) (hρ0 t).symm
    let m : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
      ⟨⟨Skein.mirror, Skein.mirror, Skein.mirror_mirror, Skein.mirror_mirror⟩,
        Skein.contMDiff_mirror, Skein.contMDiff_mirror⟩
    have hφ₂ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (φ' ∘ m) := fun p =>
      (m.isLocalDiffeomorph p).comp (hg := hφ' _)
    have hm : m '' {p | p.1 0 = 0} = {p | p.1 0 = 0} := by
      refine Subset.antisymm ?_ fun p hp => ⟨m p, (Skein.mirror_val_zero p).trans hp,
        Skein.mirror_mirror p⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (Skein.mirror_val_zero p).trans hp
    have hi₂ : Injective (Sum.elim φ (φ' ∘ m)) := by
      rw [show Sum.elim φ (φ' ∘ m) = Sum.elim φ φ' ∘ Sum.map id m by
        funext p
        rcases p with p | p <;> rfl]
      exact hi.comp (Sum.map_injective.2 ⟨injective_id, m.injective⟩)
    obtain ⟨χ, h1, -, -, h4⟩ := h.exists_chart_of_deriv_neg (ρ := fun t => -ρ t) hφ ha hφ₂
      (by rw [image_comp, hm, hb]) hi₂ hρs.neg (neg_surjective.comp hρb.2) (fun t => by
        rw [deriv.fun_neg]
        exact neg_lt_zero.2 (hpos t)) fun t => by
        refine (hρ t).trans (congrArg (fun p => pr (φ' p)) ?_)
        refine Subtype.ext ?_
        ext i
        fin_cases i
        · exact (Skein.mirror_val_zero (linePoint (-ρ t))).symm
        · exact ((Skein.mirror_val_one (linePoint (-ρ t))).trans (neg_neg (ρ t))).symm
    have h5 := hloc hφ₂ h1 h4 (Sum.inr x) (by simp [glue_inr, x]) (-o)
      ((Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ x).1
        ((h.2.2.2.2.1 _).neg_neg.comp ((hφ'o _).neg_neg.comp (Skein.preserves_neg_mirror w x)
          (hφ'.contMDiff.mdifferentiable (by simp) _)
          (Skein.contMDiff_mirror.mdifferentiable (by simp) _))
          (h.contMDiff.mdifferentiable (by simp) _) (hφ₂.contMDiff.mdifferentiable (by simp) _)))
    exact (hori hφ₂ h1 h4 _).not_neg h5

/-- Two gluings of the same edges, with charts along their seams, are compared by a smooth map. -/
theorem exists_comparison {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {o' : Manifold.Orientation (𝓡∂ 2) S'} {pr' : S₀ → S'}
    (h : IsEdgeGluing o₀ o a b pr) (h' : IsEdgeGluing o₀ o' a b pr')
    {w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {Ψ : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → S₀} {T : Set S₀} (hT : IsClosed T)
    (hab : a ∪ b ⊆ T) (hΨT : ∀ p, Ψ p ∉ T → 1 ≤ |glue p 0|)
    {χ : EuclideanSpace ℝ (Fin 2) → S} (hχ : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ)
    (hχi : Injective χ) (hχo : (Manifold.Orientation.ofModel (𝓡 2) w).Preserves o χ)
    (hχr : range χ = pr '' range Ψ) (hχp : ∀ p, 1 ≤ |glue p 0| → χ (glue p) = pr (Ψ p))
    (hTr : T ⊆ range Ψ)
    {χ' : EuclideanSpace ℝ (Fin 2) → S'} (hχ' : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ')
    (hχ'o : (Manifold.Orientation.ofModel (𝓡 2) w).Preserves o' χ')
    (hχ'p : ∀ p, 1 ≤ |glue p 0| → χ' (glue p) = pr' (Ψ p)) :
    ∃ F : S → S', ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ F ∧ o.Preserves o' F ∧ (∀ z, F (χ z) = χ' z) ∧
      (∀ s ∉ T, F (pr s) = pr' s) ∧ ∀ G : S' → S, (∀ z, G (χ' z) = χ z) →
        (∀ s ∉ T, G (pr' s) = pr s) → LeftInverse G F := by
  have hsep : ∀ {s t}, s ∉ T → pr s = pr t → s = t := fun {s t} hs e => by
    rcases h.eq_or_mem_of_eq e with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (hab (Or.inl h1)) hs
    · exact absurd (hab (Or.inr h1)) hs
  classical
  let F : S → S' := fun z => if hz : z ∈ range χ then χ' hz.choose else
    pr' (surjInv h.isQuotientMap.surjective z)
  have hF1 : F ∘ χ = χ' := funext fun z => by
    have hz : χ z ∈ range χ := mem_range_self z
    exact (dif_pos hz).trans (congrArg χ' (hχi hz.choose_spec))
  have hF2 : ∀ s ∉ T, F (pr s) = pr' s := fun s hs => by
    by_cases hz : pr s ∈ range χ
    · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hχr ▸ hz
      obtain rfl := hsep hs hp.symm
      rw [← hχp p (hΨT p hs), ← hχ'p p (hΨT p hs)]
      exact congrFun hF1 _
    · exact (dif_neg hz).trans (congrArg pr' (hsep hs
        (surjInv_eq h.isQuotientMap.surjective _).symm).symm)
  have hcov : ∀ z, (∃ v, χ v = z) ∨ ∃ s ∉ T, pr s = z := fun z => by
    obtain ⟨s, rfl⟩ := h.isQuotientMap.surjective z
    by_cases hs : s ∈ T
    · exact Or.inl (hχr.symm.subset (mem_image_of_mem pr (hTr hs)))
    · exact Or.inr ⟨s, hs, rfl⟩
  have hFs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ F := fun z => by
    rcases hcov z with ⟨v, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (hχ v).contMDiffAt_of_comp (hF1 ▸ hχ'.contMDiff v)
    · choose σ hσ using h.exists_notMem_right
      have hsa : pr s ∉ pr '' a := fun ⟨t, ht, e⟩ => hs (hsep hs e.symm ▸ hab (Or.inl ht))
      have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (pr' ∘ σ) (pr s) :=
        (h'.contMDiff _).comp _ ((h.contMDiffOn_section_compl hσ).contMDiffAt
          (h.isClosed_image.isOpen_compl.mem_nhds hsa))
      have hV : IsOpen (pr '' Tᶜ) := by
        rw [← h.isQuotientMap.isOpen_preimage]
        convert! hT.isOpen_compl
        refine Subset.antisymm ?_ fun t ht => ⟨t, ht, rfl⟩
        rintro t ⟨t', ht', e⟩
        exact hsep ht' e ▸ ht'
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds ⟨s, hs, rfl⟩]
      rintro _ ⟨t, ht, rfl⟩
      exact (hF2 t ht).trans (congrArg pr' (hsep ht (hσ _).1.symm))
  refine ⟨F, hFs, fun z => ?_, congrFun hF1, hF2, fun G hG hG' z => ?_⟩
  swap
  · rcases hcov z with ⟨v, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [show F (χ v) = χ' v from congrFun hF1 v, hG]
    · rw [hF2 s hs, hG' s hs]
  rcases hcov z with ⟨v, rfl⟩ | ⟨s, hs, rfl⟩
  · exact (hχo v).of_comp_right (hF1 ▸ hχ'o v) (hFs.mdifferentiable (by simp) _)
      (hχ.contMDiff.mdifferentiable (by simp) _)
  · refine Manifold.Orientation.PreservesAt.of_comp_right (h.2.2.2.2.1 s)
      ((h'.2.2.2.2.1 s).congr_of_eventuallyEq ?_) (hFs.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) _)
    filter_upwards [hT.isOpen_compl.mem_nhds hs] with t ht
    exact (hF2 t ht).symm

/-- **The glued surface is unique.**  Two oriented surfaces obtained from a punctured bordered
surface by gluing the same two boundary edges are diffeomorphic, with their orientations. -/
theorem exists_diffeomorph {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {o' : Manifold.Orientation (𝓡∂ 2) S'} {pr' : S₀ → S'}
    (h : IsEdgeGluing o₀ o a b pr) (h' : IsEdgeGluing o₀ o' a b pr') :
    ∃ F : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' F := by
  let w := Basis.orientation (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨φ, φ', hφ, hφ', hφo, hφ'o, hi, ha, hb, hc⟩ : ∃ φ φ' : EuclideanHalfSpace 2 → S₀,
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ' ∧
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ ∧
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ' ∧ Injective (Sum.elim φ φ') ∧
      φ '' {p | p.1 0 = 0} = a ∧ φ' '' {p | p.1 0 = 0} = b ∧
      ∀ r : ℝ, IsClosed (φ '' {p | p.1 0 ≤ r}) ∧ IsClosed (φ' '' {p | p.1 0 ≤ r}) := by
    obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy, -, -, -, -, -, -, -, S₁, _, _, _, o₁, e, hS₁, he⟩ := h
    exact (hS₁.of_diffeomorph e.symm he.diffeomorph_symm).exists_halfPlanes w hx hy hxy
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_chart w hφ ha hφo hφ' hb hφ'o hi
  obtain ⟨χ', h1', h2', h3', h4', h5'⟩ := h'.exists_chart w hφ ha hφo hφ' hb hφ'o hi
  -- the strips along the edges
  let T : Set S₀ := φ '' {p | p.1 0 ≤ 1} ∪ φ' '' {p | p.1 0 ≤ 1}
  have hT : IsClosed T := (hc 1).1.union (hc 1).2
  have hab : a ∪ b ⊆ T := by
    have h0 : {p : EuclideanHalfSpace 2 | p.1 0 = 0} ⊆ {p | p.1 0 ≤ 1} := fun p hp =>
      le_of_eq_of_le hp zero_le_one
    rw [← ha, ← hb]
    exact union_subset_union (image_mono h0) (image_mono h0)
  have hΨT : ∀ p, Sum.elim φ φ' p ∉ T → 1 ≤ |glue p 0| := fun p hp => by
    by_contra h0
    rcases p with p | p
    · exact hp (Or.inl ⟨p, (le_abs_self (p.1 0)).trans (not_le.1 h0).le, rfl⟩)
    · exact hp (Or.inr ⟨p, (neg_neg (p.1 0)).symm.le.trans
        ((neg_le_abs (-p.1 0)).trans (not_le.1 h0).le), rfl⟩)
  have hTr : T ⊆ range (Sum.elim φ φ') := by
    rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    exacts [⟨Sum.inl p, rfl⟩, ⟨Sum.inr p, rfl⟩]
  obtain ⟨F, hF, hFo, hF1, hF2, hF3⟩ :=
    h.exists_comparison h' hT hab hΨT h1 h2 h3 h4 h5 hTr h1' h3' h5'
  obtain ⟨G, hG, -, hG1, hG2, hG3⟩ :=
    h'.exists_comparison h hT hab hΨT h1' h2' h3' h4' h5' hTr h1 h3 h5
  exact ⟨⟨⟨F, G, hF3 G hG1 hG2, hG3 F hF1 hF2⟩, hF, hG⟩, hFo⟩

end IsEdgeGluing

end Surface
