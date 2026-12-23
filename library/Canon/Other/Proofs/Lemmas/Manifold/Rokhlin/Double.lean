import Canon.Other.Proofs.Lemmas.Manifold.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# The double of a filling with the reflected height

A filling glued to itself along the collar of its boundary is a closed manifold. An adapted
function which near the boundary is one minus the collar coordinate extends to it by two minus the
function on the second copy, as a Morse function with the first copy as the sublevel of one.

## Main results

* `Canon.isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt`;
* `Canon.Bordism.exists_double`: the double with the reflected function.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {g : N → ℝ} {x : M}

/-- A point is non-degenerate critical when it is so after composing with a local
diffeomorphism. -/
theorem isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt
    (hφ : IsLocalDiffeomorphAt I J ∞ φ x) (hint : J.IsInteriorPoint (φ x))
    (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x))
    (h : IsNondegenerateCriticalPoint I (g ∘ φ) x) :
    IsNondegenerateCriticalPoint J g (φ x) := by
  have hc := (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hφ
    (hg.mdifferentiableAt (by simp))).1 h.2.2.1
  refine ⟨hint, hg, hc, fun u hu => ?_⟩
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J φ x v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hφ (by simp)) v
  obtain ⟨u, rfl⟩ := e.surjective u
  refine (congrArg e (h.2.2.2 u fun v => ?_)).trans (map_zero e)
  refine (chartHessian_comp_isLocalDiffeomorphAt hφ hint hg hc u v).trans ?_
  exact (congrArg₂ (fun a b : E' => chartHessian J g (φ x) a b) (he u) (he v)).symm.trans (hu _)

end Transfer

namespace Bordism

variable {d : ℕ} {X : ClosedOrientedManifold d} (W : Bordism X (ClosedOrientedManifold.empty d))

/-- The boundary of a filling is the zero section of its collar. -/
theorem boundary_eq_inBoundary_of_empty : (collarModel d).boundary W.carrier = W.inBoundary := by
  rw [W.boundary_eq]
  ext x
  constructor
  · rintro (⟨⟨y, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, -, -⟩)
    · exact ⟨y, congrArg (fun s => W.inCollar (y, s)) (mem_ofPred_eq ▸ ht).symm⟩
    · exact isEmptyElim y
  · rintro ⟨y, rfl⟩
    exact Or.inl ⟨(y, 0), rfl, rfl⟩

/-- The gluing of a filling with a second copy of itself along the collar. -/
def selfGluing : Manifold.CollarGluing (𝓡 d) X.carrier W.carrier W.carrier where
  collar₁ := W.inCollar
  collar₂ := W.inCollar
  injective₁ := W.isOpenEmbedding_inCollar.injective
  injective₂ := W.isOpenEmbedding_inCollar.injective
  isLocalDiffeomorph₁ := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph₂ := W.isLocalDiffeomorph_inCollar
  isClosed₁ := (isCompact_range (W.isOpenEmbedding_inCollar.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ := (isCompact_range (W.isOpenEmbedding_inCollar.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- Interior points of a filling are off the glued boundary. -/
theorem mem_away₁_selfGluing {w : W.carrier} :
    w ∈ W.selfGluing.away₁ ↔ (collarModel d).IsInteriorPoint w := by
  rw [(collarModel d).isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr ((Set.ext_iff.1 W.boundary_eq_inBoundary_of_empty w).symm)

variable {W} {f : W.carrier → ℝ}

/-- An adapted function of a filling which near the boundary is one minus the collar coordinate
extends to a Morse function on a closed manifold of which the filling is the sublevel of one. -/
theorem exists_double (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary)
    (hfc : ∀ x, (fun p ↦ f (W.inCollar p)) =ᶠ[𝓝 (x, 0)]
      fun p ↦ 1 - Manifold.halfLineCoord p.2) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (_ : CompactSpace D)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) D) (_ : IsManifold (𝓡 (d + 1)) ∞ D)
      (j : W.carrier → D) (F : D → ℝ),
      ContMDiff (collarModel d) (𝓡 (d + 1)) ∞ j ∧
      (∀ x, (collarModel d).IsInteriorPoint x →
        IsLocalDiffeomorphAt (collarModel d) (𝓡 (d + 1)) ∞ j x) ∧
      IsMorseFunction (𝓡 (d + 1)) F ∧ (∀ x, F (j x) = f x) ∧
      (∀ y, F y ≤ 1 → y ∈ range j) ∧ ∀ y, F y = 1 → ¬IsCriticalPoint (𝓡 (d + 1)) F y := by
  classical
  set G := W.selfGluing
  have hf1 : ∀ x, f (W.inCollar (x, 0)) = 1 := fun x => by
    simpa using (hfc x).eq_of_nhds
  let F₀ : G.Space → ℝ := G.desc f (fun w => 2 - f w) fun x => by
    show f (W.inCollar (x, 0)) = 2 - f (W.inCollar (x, 0))
    rw [hf1]; norm_num
  -- near the seam the function is the height
  have hseam : ∀ x, F₀ ∘ G.seam =ᶠ[𝓝 (x, 0)] fun q => 1 + q.2 := fun x => by
    have hm : ∀ σ : ℝ, Tendsto (fun q : X.carrier × ℝ => (q.1, Manifold.halfLineMk (σ * q.2)))
        (𝓝 (x, 0)) (𝓝 (x, 0)) := fun σ => by
      refine (continuous_fst.prodMk (Manifold.continuous_halfLineMk.comp
        (continuous_const.mul continuous_snd))).tendsto' _ _ ?_
      simp [Manifold.halfLineMk_of_nonpos]
    filter_upwards [(hm 1).eventually (hfc x), (hm (-1)).eventually (hfc x)] with q h₁ h₂
    rcases le_total q.2 0 with hq | hq
    · rw [comp_apply, G.seam_of_nonpos hq]
      simp only [neg_one_mul] at h₂
      show f (W.inCollar _) = _
      rw [h₂, Manifold.halfLineCoord_mk, max_eq_left (neg_nonneg.2 hq)]
      ring
    · rw [comp_apply, G.seam_of_nonneg hq]
      simp only [one_mul] at h₁
      show 2 - f (W.inCollar _) = _
      rw [h₁, Manifold.halfLineCoord_mk, max_eq_left hq]
      ring
  have hF₀ : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ F₀ := by
    refine G.contMDiff_iff.2 ⟨fun w _ => hf.isMorse.1.contMDiffAt,
      fun w _ => (contMDiff_const.sub hf.isMorse.1).contMDiffAt, fun ⟨x, s⟩ => ?_⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h : IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
          (fun q : X.carrier × ℝ => (q.1, Manifold.halfLineMk (-q.2))) (x, s) :=
        ((Diffeomorph.refl (𝓡 d) X.carrier ∞).isLocalDiffeomorph x).prodMap
          ((((ContinuousLinearEquiv.neg ℝ).toDiffeomorph).isLocalDiffeomorph s).comp
            (K := 𝓡∂ 1) (P := EuclideanHalfSpace 1)
            (Manifold.isLocalDiffeomorphAt_halfLineMk (neg_pos.2 hs)))
      refine ((hf.isMorse.1.comp W.isLocalDiffeomorph_inCollar.contMDiff).contMDiffAt.comp _
        h.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show (x, s).2 < 0 from hs)] with q (hq : q.2 < 0)
      simp [F₀, G.seam_of_nonpos hq.le]
      rfl
    · exact (contMDiff_const.add contMDiff_snd).contMDiffAt.congr_of_eventuallyEq (hseam x)
    · have h : IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
          (fun q : X.carrier × ℝ => (q.1, Manifold.halfLineMk q.2)) (x, s) :=
        ((Diffeomorph.refl (𝓡 d) X.carrier ∞).isLocalDiffeomorph x).prodMap
          (Manifold.isLocalDiffeomorphAt_halfLineMk hs)
      refine (((contMDiff_const (c := (2 : ℝ))).sub (hf.isMorse.1.comp
        W.isLocalDiffeomorph_inCollar.contMDiff)).contMDiffAt.comp _
        h.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 0 < (x, s).2 from hs)] with q (hq : 0 < q.2)
      simp [F₀, G.seam_of_nonneg hq.le]
      rfl
  have hint : ∀ p : G.Space, (collarModel d).IsInteriorPoint p := fun p => by
    have he : ∀ w : W.carrier, ¬((collarModel d).IsBoundaryPoint w ∧ w ∈ G.away₁) := fun w h =>
      ((collarModel d).isInteriorPoint_iff_not_isBoundaryPoint w).1
        (W.mem_away₁_selfGluing.1 h.2) h.1
    rw [(collarModel d).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hp
    rcases (Set.ext_iff.1 G.boundary_eq p).1 hp with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ <;> exact he w hw
  obtain ⟨D, _, _, _, _, ι, hι, he, hr⟩ :=
    exists_interiorManifold_of_equiv (collarModel d) G.Space (modelEquiv (d := d))
  have hsurj : Surjective ι := fun p => by
    rw [← Set.mem_range, hr]
    exact hint p
  have : CompactSpace D := ⟨by
    rw [he.isEmbedding.isInducing.isCompact_iff, image_univ, hsurj.range_eq]
    exact isCompact_univ⟩
  choose s hs using hsurj
  have hsc : Continuous s :=
    he.isEmbedding.isInducing.continuous_iff.2 (continuous_id.congr fun p => (hs p).symm)
  set j : W.carrier → D := s ∘ G.inl
  have hj : ∀ x, ι (j x) = G.inl x := fun x => hs _
  have hjc : ContMDiff (collarModel d) (𝓡 (d + 1)) ∞ j := by
    refine fun x => (hι _).contMDiffAt_of_comp_o (hsc.comp G.continuous_inl).continuousAt ?_
    rw [show ι ∘ j = G.inl from funext hj]
    by_cases hx : x ∈ G.away₁
    · exact (G.isLocalDiffeomorphAt_inl hx).contMDiffAt
    · obtain ⟨y, rfl⟩ := not_not.1 hx
      refine (W.isLocalDiffeomorph_inCollar (y, 0)).contMDiffAt_comp_iff_o.1 ?_
      rw [show G.inl ∘ W.inCollar =
        fun p => G.seam (p.1, -Manifold.halfLineCoord p.2) from
        funext fun p => G.inl_collar₁ p.1 p.2]
      exact (G.isLocalDiffeomorph_seam.contMDiff.comp (contMDiff_fst.prodMk
        (Manifold.contMDiff_halfLineCoord.comp contMDiff_snd).neg)).contMDiffAt
  have hFm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (F₀ ∘ ι) := hF₀.comp hι.contMDiff
  have hcrit : ∀ y, IsCriticalPoint (𝓡 (d + 1)) (F₀ ∘ ι) y ↔
      IsCriticalPoint (collarModel d) F₀ (ι y) := fun y =>
    isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hι y) (hF₀.mdifferentiableAt (by simp))
  -- no point of the seam is critical
  have hnone : ∀ x, ¬IsCriticalPoint (collarModel d) F₀ (G.seam (x, 0)) := fun x hx => by
    have h1 := ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (G.isLocalDiffeomorph_seam _)
      (hF₀.mdifferentiableAt (by simp))).2 hx).2
    rw [(hseam x).mfderiv_eq] at h1
    have h2 : HasMFDerivAt ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) (fun q : X.carrier × ℝ => 1 + q.2) (x, 0)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :=
      ((hasMFDerivAt_const (1 : ℝ) (x, (0 : ℝ))).add (hasMFDerivAt_snd _)).congr_mfderiv
        (zero_add _)
    rw [h2.mfderiv] at h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (DFunLike.congr_fun h1 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))
  have hpiece : ∀ p : G.Space, (∃ w, (collarModel d).IsInteriorPoint w ∧ G.inl w = p) ∨
      (∃ w, (collarModel d).IsInteriorPoint w ∧ G.inr w = p) ∨ ∃ x, G.seam (x, 0) = p := fun p => by
    rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> by_cases hw : w ∈ G.away₁
    · exact Or.inl ⟨w, W.mem_away₁_selfGluing.1 hw, rfl⟩
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      exact Or.inr (Or.inr ⟨y, by
        rw [G.seam_of_nonpos le_rfl, neg_zero, Manifold.halfLineMk_of_nonpos le_rfl]⟩)
    · exact Or.inr (Or.inl ⟨w, W.mem_away₁_selfGluing.1 hw, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      exact Or.inr (Or.inr ⟨y, by
        rw [G.seam_of_nonneg le_rfl, Manifold.halfLineMk_of_nonpos le_rfl]; rfl⟩)
  have hmorse : IsMorseFunction (collarModel d) F₀ := by
    refine ⟨hF₀, fun p hp => ?_⟩
    have h2 : ContMDiffAt (collarModel d) 𝓘(ℝ, ℝ) 2 F₀ p :=
      hF₀.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    rcases hpiece p with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨x, rfl⟩
    · have hd := G.isLocalDiffeomorphAt_inl (W.mem_away₁_selfGluing.2 hw)
      exact isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt hd (hint _) h2 <|
        hf.isMorse.2 w ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff hd
          (hF₀.mdifferentiableAt (by simp))).2 hp)
    · have hd : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G.inr w :=
        G.isLocalDiffeomorphAt_inr (W.mem_away₁_selfGluing.2 hw :)
      refine isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt hd (hint _) h2 ?_
      have hc := (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hd
        (hF₀.mdifferentiableAt (by simp))).2 hp
      change IsCriticalPoint (collarModel d) (fun w => 2 - f w) w at hc
      change IsNondegenerateCriticalPoint (collarModel d) (fun w => 2 - f w) w
      have h1 : HasMFDerivAt (collarModel d) 𝓘(ℝ, ℝ) (fun z => 2 - f z) w
          (-mfderiv (collarModel d) 𝓘(ℝ, ℝ) f w) :=
        ((hasMFDerivAt_const (2 : ℝ) w).sub
          (hf.isMorse.1.mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv (zero_sub _)
      obtain ⟨k₁, k₂, -, k₄⟩ := hf.isMorse.2 w
        ⟨hf.isMorse.1.mdifferentiableAt (by simp), neg_eq_zero.1 (h1.mfderiv.symm.trans hc.2)⟩
      refine ⟨k₁, contMDiffAt_const.sub k₂, hc, fun u hu => k₄ u fun v => ?_⟩
      have e1 : fderiv ℝ ((fun z => 2 - f z) ∘ (extChartAt (collarModel d) w).symm) =
          -fderiv ℝ (f ∘ (extChartAt (collarModel d) w).symm) :=
        funext fun z => fderiv_const_sub (2 : ℝ)
      have e2 : chartHessian (collarModel d) (fun z => 2 - f z) w =
          -chartHessian (collarModel d) f w := by
        rw [chartHessian, chartHessian, e1, fderiv_neg]
      simpa [e2] using hu v
    · exact absurd hp (hnone x)
  refine ⟨D, _, inferInstance, inferInstance, _, inferInstance, j, F₀ ∘ ι, hjc,
    fun x hx => ?_, ⟨hFm, fun y hy => ?_⟩, fun x => congrArg F₀ (hj x), fun y hy => ?_,
    fun y hy hc => ?_⟩
  · refine (hι _).of_comp (hsc.comp G.continuous_inl).continuousAt ?_
    rw [show ι ∘ j = G.inl from funext hj]
    exact G.isLocalDiffeomorphAt_inl (W.mem_away₁_selfGluing.2 hx)
  · exact (hmorse.2 _ ((hcrit y).1 hy)).comp_isLocalDiffeomorphAt (hι y)
  · rcases G.exists_inl_or_inr (ι y) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨w, he.injective ((hj w).trans hw)⟩
    · have h1 : f w = 1 := le_antisymm (hf.mem_Icc w).2 (by
        have : F₀ (ι y) ≤ 1 := hy
        rw [← hw] at this
        change 2 - f w ≤ 1 at this
        linarith)
      have hb : w ∈ W.inBoundary := hf.preimage_one ▸ h1
      obtain ⟨x, rfl⟩ := hb
      exact ⟨W.inCollar (x, 0), he.injective ((hj _).trans ((G.inl_collar_zero x).trans hw))⟩
  · rcases hpiece (ι y) with ⟨w, hw, hwy⟩ | ⟨w, hw, hwy⟩ | ⟨x, hxy⟩
    · have h1 : f w = 1 := by simpa [F₀, ← hwy] using hy
      exact ((collarModel d).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw <| by
        show w ∈ (collarModel d).boundary W.carrier
        rw [W.boundary_eq_inBoundary_of_empty, ← hf.preimage_one]
        exact h1
    · have h1 : 2 - f w = 1 := by simpa [F₀, ← hwy] using hy
      exact ((collarModel d).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw <| by
        show w ∈ (collarModel d).boundary W.carrier
        rw [W.boundary_eq_inBoundary_of_empty, ← hf.preimage_one]
        show f w = 1
        linarith
    · exact hnone x (hxy ▸ (hcrit y).1 hc)

end Bordism

end Canon

end
