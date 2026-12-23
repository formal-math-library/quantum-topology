/-
Isotopy extension for families of relative framed links in a manifold with boundary.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Skein.Relative.Ambient.Displacement
import Canon.Lemmas.Skein.Relative.Ambient.Patch
import Canon.Lemmas.Skein.Relative.AmbientThin
import Canon.Lemmas.Skein.Wall.StripSlice

/-!
# Isotopy extension for relative framed links

Let `b u`, `a u` be a smooth family of parametrised relative framed links in a manifold with
boundary.  The ends of the rectangles do not move, and at every time the rectangles are transverse
to the boundary at their ends.  Then an ambient isotopy which fixes every point of the boundary
carries the link of the time `0` to the link of the time `1`, point by point.

Near each of its points the moving link is a moving patch of a surface, which gives displacements
of the ambient space (`Skein.exists_displacement_of_patch`).  At an end these vanish on the
boundary, because the patch crosses the boundary transversally and along a line which does not
move.

## Main results

* `Skein.HasDisplacementAt.of_patch`: displacements from a moving patch.
* `Skein.hasDisplacementAt_rect`, `Skein.hasDisplacementAt_annulus`: the bands of a moving link.
* `Skein.isotopyCarriesFixing_relFamily`: the isotopy extension theorem.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a map from a normed space into a manifold is the derivative of its
reading in the chart at the image point. -/
theorem mfderivWithin_eq_fderivWithin_extChartAt {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E' → M} {s : Set E'} {q : E'}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') I f s q) :
    mfderivWithin 𝓘(ℝ, E') I f s q = fderivWithin ℝ (extChartAt I (f q) ∘ f) s q := by
  rw [hf.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq,
    Function.comp_id]
  rfl

end General

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] {α : Type*}

/-- **Displacements from a moving patch.**  Let `c (w, q)` be a moving patch of a surface in the
model vector space as in `Skein.exists_displacement_of_patch`, for the first coordinate, and suppose
that it describes the family `G` after the time `u₀` in the chart at `p₀`: the relation `ν x q`
says that the parameter `x` of the family names the parameter `q` of the patch, the parameters which
name points of an open set form an open set, every parameter which `G u₀` sends to `p₀` names `q₀`,
and if `x` names `q`, then `G (u₀ + w) x` is read as `c (w, q)`.  Then near `p₀` the motion is given
by displacements which vanish on the boundary. -/
theorem HasDisplacementAt.of_patch [T2Space M] [TopologicalSpace α] {A : Set α} (hA : IsCompact A)
    {G : ℝ → α → M} {u₀ : ℝ} (hG : ContinuousOn (G u₀) A) (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {p₀ : M}
    {c : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ V) (hc : ContDiffOn ℝ ∞ c (Ioo (-δ) δ ×ˢ V))
    (hinj : Injective (fderiv ℝ (fun q => c (0, q)) q₀))
    (hℓ : 0 < c (0, q₀) 0 ∨ ((∀ w ∈ Ioo (-δ) δ, ∀ t, (q₀.1, t) ∈ V →
      c (w, q₀.1, t) 0 = 0 ∧ c (w, q₀.1, t) = c (0, q₀.1, t)) ∧
      fderiv ℝ (fun q => c (0, q)) q₀ (1, 0) 0 ≠ 0))
    (hp₀ : c (0, q₀) = extChartAt (𝓡∂ n) p₀ p₀) (ν : α → ℝ × ℝ → Prop)
    (hν : ∀ Q, IsOpen Q → IsOpen {x | ∃ q ∈ Q, ν x q}) (hν₀ : ∀ x ∈ A, G u₀ x = p₀ → ν x q₀)
    (hcG : ∀ x ∈ A, ∀ q ∈ V, ν x q → ∀ w ∈ Ioo (-δ) δ, u₀ + w ∈ Icc (0 : ℝ) 1 →
      G (u₀ + w) x ∈ (extChartAt (𝓡∂ n) p₀).source ∧
        extChartAt (𝓡∂ n) p₀ (G (u₀ + w) x) = c (w, q)) :
    HasDisplacementAt n A G u₀ p₀ := by
  obtain ⟨d, O, Q, hO, hQ, hqQ, hQV, hd, hd0, hdb, hdc⟩ := exists_displacement_of_patch hδ hV hq₀ hc
    hinj (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) hℓ
  -- the other parameters stay away
  have hfar : IsCompact (G u₀ '' (A \ {x | ∃ q ∈ Q, ν x q})) :=
    (hA.diff (hν Q hQ)).image_of_continuousOn (hG.mono sdiff_subset)
  have hp : p₀ ∉ G u₀ '' (A \ {x | ∃ q ∈ Q, ν x q}) := by
    rintro ⟨x, ⟨hx, hxn⟩, e⟩
    exact hxn ⟨q₀, hqQ, hν₀ x hx e⟩
  have hsymm : (extChartAt (𝓡∂ n) p₀).symm ⁻¹' (G u₀ '' (A \ {x | ∃ q ∈ Q, ν x q}))ᶜ ∈
      𝓝[range (𝓡∂ n)] extChartAt (𝓡∂ n) p₀ p₀ := by
    rw [← nhdsWithin_extChartAt_target_eq]
    refine (continuousOn_extChartAt_symm p₀ _ (mem_extChartAt_target p₀)).preimage_mem_nhdsWithin
      (hfar.isClosed.isOpen_compl.mem_nhds ?_)
    rwa [extChartAt_to_inv]
  obtain ⟨B, hB, hpB, hBr⟩ := mem_nhdsWithin.1 hsymm
  refine ⟨d, O ∩ B, δ, hδ, hO.inter hB, ⟨hp₀ ▸ (hdc q₀ hqQ).1, hpB⟩,
    hd.mono (prod_mono_right inter_subset_left), fun y _ => hd0 y,
    fun w hw y hy hy0 => hdb w hw y hy.1 hy0, fun x hx hxs hxO w hw hwI => ?_⟩
  have hxn : ∃ q ∈ Q, ν x q := by
    by_contra hxn
    have h1 := hBr ⟨hxO.2,
      extChartAt_target_subset_range p₀ ((extChartAt (𝓡∂ n) p₀).map_source hxs)⟩
    refine h1 ?_
    rw [(extChartAt (𝓡∂ n) p₀).left_inv hxs]
    exact ⟨x, ⟨hx, hxn⟩, rfl⟩
  obtain ⟨q, hq, hxq⟩ := hxn
  have h0 := hcG x hx q (hQV hq) hxq 0 ⟨by linarith, hδ⟩ (by rwa [add_zero])
  rw [add_zero] at h0
  have h1 := hcG x hx q (hQV hq) hxq w hw hwI
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h0.2]
  exact (hdc q hq).2 w

/-- A moving rectangle, read in the chart at one of its points, extends near this point and time
across the sides of the rectangle. -/
theorem exists_contDiff_extension_rect_nhds [IsManifold (𝓡∂ n) ∞ M] {f : ℝ × ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ f (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (u₀ : ℝ) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ g ∧
      ∀ w ∈ Ioo (-δ) δ, ∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        f (u₀ + w, q) ∈ (extChartAt (𝓡∂ n) (f (u₀, q₀))).source ∧
        g (w, q) = extChartAt (𝓡∂ n) (f (u₀, q₀)) (f (u₀ + w, q)) := by
  obtain ⟨O, hO, hOeq, hg⟩ := KRel.exists_isOpen_contDiffOn_extChartAt_comp hf (f (u₀, q₀))
  have hmem : (u₀, q₀) ∈ O := by
    have h1 : (u₀, q₀) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ O :=
      hOeq ▸ ⟨⟨mem_univ _, hq₀⟩, mem_extChartAt_source (I := 𝓡∂ n) _⟩
    exact h1.2
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hmem)
  let b : ContDiffBump ((u₀, q₀) : ℝ × ℝ × ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  obtain ⟨g, hgs, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect (P := ℝ)
    (fun x => b x • extChartAt (𝓡∂ n) (f (u₀, q₀)) (f x)) (by
      intro x hx
      by_cases hxO : x ∈ O
      · exact b.contDiff.contDiffAt.contDiffWithinAt.smul
          ((hg x ⟨hx, hxO⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hO.mem_nhds hxO)))
      · refine (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq
          ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds
            (show x ∈ (closedBall ((u₀, q₀) : ℝ × ℝ × ℝ) ρ)ᶜ from fun h => hxO (hball h)))]
            with y hy
          rw [b.zero_of_le_dist (by
            rw [mem_compl_iff, mem_closedBall, not_le] at hy
            exact hy.le), zero_smul]
        · rw [b.zero_of_le_dist (by
            have h1 : x ∉ closedBall ((u₀, q₀) : ℝ × ℝ × ℝ) ρ := fun h => hxO (hball h)
            rw [mem_closedBall, not_le] at h1
            exact h1.le), zero_smul])
  refine ⟨fun x => g (u₀ + x.1, x.2), ρ / 2, by positivity,
    hgs.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd), fun w hw q hq => ?_⟩
  have hd : dist (u₀ + w, q) (u₀, q₀) < ρ / 2 := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hq.1⟩
    show dist (u₀ + w) u₀ < ρ / 2
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact hw
  refine ⟨?_, ?_⟩
  · have h1 : (u₀ + w, q) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
        f ⁻¹' (extChartAt (𝓡∂ n) (f (u₀, q₀))).source := by
      rw [hOeq]
      exact ⟨⟨mem_univ _, hq.2⟩, hball (mem_closedBall.2 (by linarith))⟩
    exact h1.2
  · show g (u₀ + w, q) = _
    rw [hgf _ _ hq.2, b.one_of_mem_closedBall (mem_closedBall.2 hd.le), one_smul]

/-- The boundary of the whole manifold. -/
theorem mem_regionBoundary_univ_iff {x : M} :
    x ∈ regionBoundary (𝓡∂ n) (univ : Set M) ↔ x ∈ (𝓡∂ n).boundary M := by
  simp [regionBoundary]

variable [T2Space M] [IsManifold (𝓡∂ n) ∞ M] {N m k : ℕ} {b : ℝ → Fin N → ℝ × ℝ → M}
  {a : ℝ → Fin m → ℝ × ℝ → M} {ξ : Fin k → ℝ → M} {u₀ : ℝ}

/-- **The displacements at a point of a moving rectangle** of a family of relative framed links
whose ends do not move and are transverse to the boundary. -/
theorem hasDisplacementAt_rect
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h : IsRelLinkParam (𝓡∂ n) univ ξ (b u₀) (a u₀))
    (hends : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a u j (e, t) = a u₀ j (e, t))
    (htr : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      fderivWithin ℝ (extChartAt (𝓡∂ n) (a u₀ j (e, t)) ∘ a u₀ j)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (e, t) (1, 0) 0 ≠ 0)
    (j : Fin m) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    HasDisplacementAt n ((univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun u x => Sum.elim (b u) (a u) x.1 x.2) u₀ (a u₀ j q₀) := by
  obtain ⟨hbf, hbN, hasm, hainj, haemb, hba, haN, hξ, -⟩ := h
  have hA : IsCompact ((univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hG := continuousOn_sumElim (fun i => (hbf.1 i).continuous) fun j => (hasm j).continuousOn
  obtain ⟨g, δ, hδ, hg, hgf⟩ := exists_contDiff_extension_rect_nhds (ha j) u₀ hq₀
  simp only at hgf
  set κ := extChartAt (𝓡∂ n) (a u₀ j q₀) with hκ
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hR : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))
  have hg0 : ∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g (0, q) = κ (a u₀ j q) :=
    fun q hq => by
      have := (hgf 0 h0δ q hq).2
      rwa [add_zero] at this
  -- the derivative of an extension
  have hder : ∀ c : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c →
      (∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c (0, q) = κ (a u₀ j q)) →
      fderiv ℝ (fun q => c (0, q)) q₀ =
        fderivWithin ℝ (κ ∘ a u₀ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀ := fun c hc hcκ => by
    have h1 : ContDiff ℝ ∞ fun q => c (0, q) := hc.comp (contDiff_const.prodMk contDiff_id)
    rw [← (h1.differentiable (by simp) q₀).fderivWithin (hR q₀ hq₀)]
    refine Filter.EventuallyEq.fderivWithin_eq ?_ (hcκ q₀ ⟨mem_ball_self hδ, hq₀⟩)
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds q₀ hδ)] with q hq
    exact hcκ q ⟨hq.2, hq.1⟩
  have hinj : Injective (fderivWithin ℝ (κ ∘ a u₀ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀) := by
    have h1 := hainj j q₀ hq₀
    rwa [mfderivWithin_eq_fderivWithin_extChartAt
      ((hasm j q₀ hq₀).mdifferentiableWithinAt (by simp))] at h1
  -- the parameters of the point
  have hν : ∀ Q : Set (ℝ × ℝ), IsOpen Q →
      IsOpen {x : (Fin N ⊕ Fin m) × ℝ × ℝ | ∃ q ∈ Q, x = (Sum.inr j, q)} := fun Q hQ => by
    have e : {x : (Fin N ⊕ Fin m) × ℝ × ℝ | ∃ q ∈ Q, x = (Sum.inr j, q)} =
        ({Sum.inr j} : Set (Fin N ⊕ Fin m)) ×ˢ Q := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨rfl, hq⟩
      · rintro ⟨hx, hq⟩
        exact ⟨x.2, hq, Prod.ext hx rfl⟩
    rw [e]
    exact (isOpen_discrete _).prod hQ
  have hν₀ : ∀ x ∈ (univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      Sum.elim (b u₀) (a u₀) x.1 x.2 = a u₀ j q₀ → x = (Sum.inr j, q₀) := by
    rintro ⟨i | j', q⟩ ⟨-, hq⟩ e
    · exact absurd e (hba i j q.1 q.2 (abs_le.2 hq.2) q₀ hq₀)
    · obtain ⟨rfl, rfl⟩ := haemb j' j q hq q₀ hq₀ e
      rfl
  have hbd : ∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (q.1 = 0 ∨ q.1 = 1) ↔ κ (a u₀ j q) 0 = 0 := fun q hq => by
    have hs := (hgf 0 h0δ q hq).1
    rw [add_zero] at hs
    rw [← (haN j q hq.2).2, mem_regionBoundary_univ_iff]
    exact Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs
  by_cases hend : q₀.1 = 0 ∨ q₀.1 = 1
  · -- a point of an end
    obtain ⟨π, hπ⟩ : ∃ π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ y, π y = y - y 0 • EuclideanSpace.single 0 1 :=
      ⟨ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).smulRight
        (EuclideanSpace.single 0 1), fun y => rfl⟩
    have hπ0 : ∀ y, π y 0 = 0 := fun y => by simp [hπ]
    let c : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun x =>
      g x - g (x.1, q₀.1, x.2.2) + π (g (0, q₀.1, x.2.2))
    have hc : ContDiff ℝ ∞ c := (hg.sub (hg.comp (contDiff_fst.prodMk (contDiff_const.prodMk
      contDiff_snd.snd)))).add (π.contDiff.comp (hg.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_snd.snd))))
    have hcend : ∀ w t, c (w, q₀.1, t) = π (g (0, q₀.1, t)) := fun w t => by
      simp only [c, sub_self, zero_add]
    have hcg : ∀ w ∈ Ioo (-δ) δ, u₀ + w ∈ Icc (0 : ℝ) 1 →
        ∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c (w, q) = g (w, q) := by
      intro w hw hwI q hq
      have hq' : (q₀.1, q.2) ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
        refine ⟨?_, hq₀.1, hq.2.2⟩
        have h1 := hq.1
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at h1 ⊢
        exact ⟨by rwa [dist_self], h1.2⟩
      have e1 : g (w, q₀.1, q.2) = g (0, q₀.1, q.2) := by
        rw [(hgf w hw _ hq').2, hg0 _ hq', hends j q₀.1 hend q.2 hq.2.2 _ hwI]
      have e2 : g (0, q₀.1, q.2) 0 = 0 := by
        rw [hg0 _ hq']
        exact (hbd _ hq').1 hend
      simp only [c, e1, hπ, e2, zero_smul, sub_zero, sub_add_cancel]
    have hc0 : ∀ q ∈ ball q₀ δ ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c (0, q) = κ (a u₀ j q) :=
      fun q hq => (hcg 0 h0δ (by rwa [add_zero]) q hq).trans (hg0 q hq)
    refine HasDisplacementAt.of_patch hA hG hu₀ hδ isOpen_ball (mem_ball_self hδ) hc.contDiffOn
      (by rw [hder c hc hc0]; exact hinj) (Or.inr ⟨fun w _ t _ => ⟨?_, ?_⟩, ?_⟩)
      (hc0 q₀ ⟨mem_ball_self hδ, hq₀⟩) (fun x q => x = (Sum.inr j, q)) hν hν₀ ?_
    · rw [hcend, hπ0]
    · rw [hcend, hcend]
    · rw [hder c hc hc0]
      exact htr j q₀.1 hend q₀.2 hq₀.2
    · rintro x hx q hq rfl w hw hwI
      refine ⟨(hgf w hw q ⟨hq, hx.2⟩).1, ?_⟩
      rw [hcg w hw hwI q ⟨hq, hx.2⟩]
      exact (hgf w hw q ⟨hq, hx.2⟩).2.symm
  · -- an inner point
    have hint : 0 < g (0, q₀) 0 := by
      rw [hg0 q₀ ⟨mem_ball_self hδ, hq₀⟩]
      refine lt_of_le_of_ne (Manifold.zero_le_extChartAt_apply_zero _ _) fun h0 => hend ?_
      exact (hbd q₀ ⟨mem_ball_self hδ, hq₀⟩).2 h0.symm
    refine HasDisplacementAt.of_patch hA hG hu₀ hδ isOpen_ball (mem_ball_self hδ) hg.contDiffOn
      (by rw [hder g hg hg0]; exact hinj) (Or.inl hint) (hg0 q₀ ⟨mem_ball_self hδ, hq₀⟩)
      (fun x q => x = (Sum.inr j, q)) hν hν₀ ?_
    rintro x hx q hq rfl w hw -
    exact ⟨(hgf w hw q ⟨hq, hx.2⟩).1, (hgf w hw q ⟨hq, hx.2⟩).2.symm⟩

/-- **The displacements at a point of a moving annulus** of a family of relative framed links. -/
theorem hasDisplacementAt_annulus
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t))
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (h : IsRelLinkParam (𝓡∂ n) univ ξ (b u₀) (a u₀)) (i : Fin N)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    HasDisplacementAt n ((univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun u x => Sum.elim (b u) (a u) x.1 x.2) u₀ (b u₀ i q₀) := by
  obtain ⟨hbf, -, hasm, -, -, hba, -, -, -⟩ := h
  have hA : IsCompact ((univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hG := continuousOn_sumElim (fun i => (hbf.1 i).continuous) fun j => (hasm j).continuousOn
  set κ := extChartAt (𝓡∂ n) (b u₀ i q₀) with hκ
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ fun x : ℝ × ℝ × ℝ => b (u₀ + x.1) i x.2 :=
    (hb i).comp (((contDiff_const (c := u₀)).add contDiff_fst).prodMk contDiff_snd).contMDiff
  obtain ⟨O, hO, hOeq, hg⟩ := KRel.exists_isOpen_contDiffOn_extChartAt_comp hf.contMDiffOn
    (D := univ) (b u₀ i q₀)
  rw [univ_inter, univ_inter] at hOeq
  rw [univ_inter] at hg
  have hmem : ((0 : ℝ), q₀) ∈ O := by
    rw [← hOeq]
    show b (u₀ + 0) i q₀ ∈ (extChartAt (𝓡∂ n) (b u₀ i q₀)).source
    rw [add_zero]
    exact mem_extChartAt_source (I := 𝓡∂ n) _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hsub : Ioo (-δ) δ ×ˢ ball q₀ δ ⊆ O := fun x hx => hball (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hx.2⟩
    show dist x.1 0 < δ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hx.1)
  have hsrc : ∀ w ∈ Ioo (-δ) δ, ∀ q ∈ ball q₀ δ, b (u₀ + w) i q ∈ κ.source := fun w hw q hq => by
    have h1 : (w, q) ∈ (fun x : ℝ × ℝ × ℝ => b (u₀ + x.1) i x.2) ⁻¹'
        (extChartAt (𝓡∂ n) (b u₀ i q₀)).source := by
      rw [hOeq]
      exact hsub ⟨hw, hq⟩
    exact h1
  have hint : (𝓡∂ n).IsInteriorPoint (b u₀ i q₀) := hbf.2.2.2.2 i q₀.1 q₀.2 (abs_le.2 hq₀.2)
  have e₀ : (fun q => (κ ∘ fun x : ℝ × ℝ × ℝ => b (u₀ + x.1) i x.2) (0, q)) = κ ∘ b u₀ i := by
    funext q
    simp only [comp_apply, add_zero]
  refine HasDisplacementAt.of_patch hA hG hu₀ hδ isOpen_ball (mem_ball_self hδ) (hg.mono hsub) ?_
    (Or.inl ?_) (congrFun e₀ q₀)
    (fun x q => x.1 = Sum.inl i ∧ x.2.2 = q.2 ∧ ∃ l : ℤ, q.1 = x.2.1 + l) (fun Q hQ => ?_) ?_ ?_
  · have h1 := hbf.2.2.1 i q₀.1 q₀.2 (abs_le.2 hq₀.2)
    rw [← mfderivWithin_univ, mfderivWithin_eq_fderivWithin_extChartAt
      (((hbf.1 i).mdifferentiable (by simp) q₀).mdifferentiableWithinAt), fderivWithin_univ] at h1
    rw [e₀]
    exact h1
  · rw [show (κ ∘ fun x : ℝ × ℝ × ℝ => b (u₀ + x.1) i x.2) (0, q₀) = κ (b u₀ i q₀) from
      congrFun e₀ q₀]
    refine lt_of_le_of_ne (Manifold.zero_le_extChartAt_apply_zero _ _) fun h0 => ?_
    exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
      ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).2 h0.symm)
  · have e : {x : (Fin N ⊕ Fin m) × ℝ × ℝ | ∃ q ∈ Q, x.1 = Sum.inl i ∧ x.2.2 = q.2 ∧
        ∃ l : ℤ, q.1 = x.2.1 + l} = ({Sum.inl i} : Set (Fin N ⊕ Fin m)) ×ˢ
          ⋃ l : ℤ, (fun p : ℝ × ℝ => (p.1 + l, p.2)) ⁻¹' Q := by
      ext x
      constructor
      · rintro ⟨q, hq, hx, h2, l, hl⟩
        refine ⟨hx, mem_iUnion.2 ⟨l, ?_⟩⟩
        show (x.2.1 + l, x.2.2) ∈ Q
        rwa [← hl, h2]
      · rintro ⟨hx, hq⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 hq
        exact ⟨_, hl, hx, rfl, l, rfl⟩
    rw [e]
    exact (isOpen_discrete _).prod (isOpen_iUnion fun l => hQ.preimage (by fun_prop))
  · rintro ⟨i' | j', q⟩ ⟨-, hq⟩ e
    · obtain ⟨rfl, h2, l, hl⟩ :=
        hbf.2.2.2.1 i' i q.1 q.2 q₀.1 q₀.2 (abs_le.2 hq.2) (abs_le.2 hq₀.2) e
      exact ⟨rfl, h2, l, hl⟩
    · exact absurd e.symm (hba i j' q₀.1 q₀.2 (abs_le.2 hq₀.2) q hq)
  · rintro ⟨c, q'⟩ - q hq ⟨rfl, h2, l, hl⟩ w hw hwI
    have e : b (u₀ + w) i q' = b (u₀ + w) i q := by
      have hp : Function.Periodic (fun s => b (u₀ + w) i (s, q'.2)) 1 := fun s =>
        hper _ hwI i s q'.2
      have h3 := hp.int_mul l q'.1
      simp only [mul_one] at h3
      rw [show q = (q'.1 + l, q'.2) from Prod.ext hl h2.symm, h3]
    refine ⟨?_, ?_⟩
    · show b (u₀ + w) i q' ∈ _
      rw [e]
      exact hsrc w hw q hq
    · show κ (b (u₀ + w) i q') = κ (b (u₀ + w) i q)
      rw [e]

/-- **Isotopy extension for relative framed links.**  Let `b u`, `a u`, `u ∈ ℝ`, be a smooth family
of bands in a Hausdorff manifold with boundary which for every `u ∈ [0, 1]` are the bands of a
relative framed link, such that the ends of the rectangles do not move and the rectangles leave the
boundary transversally: in the chart at an end point the first coordinate of the derivative along
the rectangle is not zero.  Then an ambient isotopy which fixes every point of the boundary at all
times carries the bands of the time `0` to the bands of the time `1`, point by point. -/
theorem isotopyCarriesFixing_relFamily
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ n) ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ ξ : Fin k → ℝ → M, IsRelLinkParam (𝓡∂ n) univ ξ (b u) (a u))
    (hends : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a u j (e, t) = a 0 j (e, t))
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      fderivWithin ℝ (extChartAt (𝓡∂ n) (a u j (e, t)) ∘ a u j)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (e, t) (1, 0) 0 ≠ 0) :
    IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M)
      ((univ : Set (Fin N ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun x => Sum.elim (b 0) (a 0) x.1 x.2) (fun x => Sum.elim (b 1) (a 1) x.1 x.2) := by
  refine isotopyCarriesFixing_of_displacement (G := fun u x => Sum.elim (b u) (a u) x.1 x.2)
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)) ?_ fun u₀ hu₀ => ?_
  · have h1 : ContinuousOn (fun y : (Fin N ⊕ Fin m) × ℝ × ℝ × ℝ =>
        Sum.elim (fun i (q : ℝ × ℝ × ℝ) => b q.1 i q.2) (fun j (q : ℝ × ℝ × ℝ) => a q.1 j q.2)
          y.1 y.2) (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
      rw [continuousOn_prod_of_discrete_left]
      rintro (i | j)
      · exact (hb i).continuous.continuousOn
      · refine (ha j).continuousOn.mono fun q hq => ?_
        exact hq.2
    have h2 : Continuous fun z : ℝ × (Fin N ⊕ Fin m) × ℝ × ℝ => (z.2.1, z.1, z.2.2) := by fun_prop
    refine (h1.comp h2.continuousOn fun z hz => ⟨mem_univ _, mem_univ _, hz.2.2⟩).congr
      fun z _ => ?_
    obtain ⟨u, i | j, q⟩ := z
    · rfl
    · rfl
  · obtain ⟨ξ, hξ⟩ := h u₀ hu₀
    rintro ⟨i | j, q⟩ ⟨-, hq⟩
    · exact hasDisplacementAt_annulus hb (fun u hu => (h u hu).choose_spec.1.2.1) hu₀ hξ i hq
    · exact hasDisplacementAt_rect ha hu₀ hξ (fun j e he t ht u hu =>
        (hends j e he t ht u hu).trans (hends j e he t ht u₀ hu₀).symm) (htr u₀ hu₀) j hq

end Skein
