/-
Changes of the heights of diagrams over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Changes of height

A change of heights `(p, t) ↦ (p, φ t)` that increases and is the identity near the heights `0`
and `1` moves a diagram over a surface to an isomorphic one. Since a diagram consists of
vertical ribbons near its bottom and near its top, the image of its figure only depends on the
change of heights between the collars and on its values at `0` and `1`.

## Main definitions

* `RibbonGraphB.surfaceHeightMap`: the map `(p, t) ↦ (p, φ t)`.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_collar_mapSpace_congr`: changes that agree between the
  collars give one figure.
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_surfaceHeightMap`: a change fixed near the ends gives
  an isomorphic diagram.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The map `(p, t) ↦ (p, φ t)` of `M × ℝ`. -/
def surfaceHeightMap (φ : ℝ → ℝ) (q : M × ℝ) : M × ℝ :=
  (q.1, φ q.2)

/-- A smooth change of heights is a smooth map. -/
theorem contMDiff_surfaceHeightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (surfaceHeightMap φ : M × ℝ → M × ℝ) :=
  contMDiff_fst.prodMk (hφ.contMDiff.comp contMDiff_snd)

/-- The differential of a change of heights. -/
theorem spaceMapDeriv_surfaceHeightMap {φ : ℝ → ℝ} {q : M × ℝ} (hφ : DifferentiableAt ℝ φ q.2)
    (v : ℝ × ℝ × ℝ) : spaceMapDeriv (surfaceHeightMap φ) q v = (v.1, v.2.1, deriv φ q.2 * v.2.2) :=
  spaceMapCLM_height hφ v

variable {C : Type u} [Category.{v} C]

/-- Changes of heights in succession. -/
theorem SurfaceFigure.mapSpace_surfaceHeightMap_comp (T : SurfaceFigure M C) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    (T.mapSpace (surfaceHeightMap φ)).mapSpace (surfaceHeightMap ψ) = T.mapSpace (surfaceHeightMap (ψ ∘ φ)) :=
  T.mapSpace_comp (fun _ _ => (contMDiff_surfaceHeightMap hψ).mdifferentiableAt (by simp))
    fun _ _ => (contMDiff_surfaceHeightMap hφ).mdifferentiableAt (by simp)

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- **Changes of height that agree between the collars give one figure.** -/
theorem exists_collar_mapSpace_congr (T : SurfaceDiagram U A B) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ g g' : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
      (∀ t, 0 < deriv g t) → (∀ t, 0 < deriv g' t) → g 0 = g' 0 → g 1 = g' 1 →
      EqOn g g' (Icc δ (1 - δ)) →
      T.figure.mapSpace (surfaceHeightMap g) = T.figure.mapSpace (surfaceHeightMap g') := by
  obtain ⟨ε, hε, hε2, hend, hpl⟩ := T.exists_end_collar
  refine ⟨ε / 2, half_pos hε, by linarith, fun g g' hg hg' hpos hpos' h0 h1 heq => ?_⟩
  set mid : SurfaceFigure M C :=
    ({z | z ∈ T.figure.1 ∧ z.1.2 ∈ Ioo ε (1 - ε)}, T.figure.2) with hmid
  have hsplit : T.figure = mid ⊔ A.segments (Icc 0 ε) ⊔ B.segments (Icc (1 - ε) 1) := by
    have e1 := congrArg Prod.fst
      (T.figure_eq_sup_segments_bottom (by linarith : ε < 1) fun z hz => hend false z hz)
    have e2 := congrArg Prod.fst
      (T.figure_eq_sup_segments_top (by linarith : ε < 1) fun z hz => hend true z hz)
    refine Prod.ext (Set.ext fun z => ?_) ((union_empty _).trans (union_empty _)).symm
    simp only [hmid, Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq] at e1 e2 ⊢
    constructor
    · intro hz
      rcases (e1 ▸ hz : _) with ⟨-, ha⟩ | ha
      · rcases (e2 ▸ hz : _) with ⟨-, hb⟩ | hb
        · exact Or.inl (Or.inl ⟨hz, ha, hb⟩)
        · exact Or.inr hb
      · exact Or.inl (Or.inr ha)
    · rintro ((⟨hz, -⟩ | hz) | hz)
      · exact hz
      · rw [e1]; exact Or.inr hz
      · rw [e2]; exact Or.inr hz
  have hseg : ∀ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {l r : ℝ}, l ≤ r → g l = g' l → g r = g' r →
      (X.segments (Icc l r)).mapSpace (surfaceHeightMap g) =
        (X.segments (Icc l r)).mapSpace (surfaceHeightMap g') := by
    intro X l r hlr hl hr
    have e : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        (X.segments (Icc l r)).mapSpace (surfaceHeightMap φ) = X.segments (Icc (φ l) (φ r)) := by
      intro φ hφ hp
      refine (X.segments_across_height (hφ.differentiable (by simp)) fun t _ => hp t).trans ?_
      rw [ContinuousOn.image_Icc_of_monotoneOn hlr hφ.continuous.continuousOn
        ((strictMono_of_deriv_pos hp).monotone.monotoneOn _)]
    rw [e g hg hpos, e g' hg' hpos', hl, hr]
  have hmideq : mid.mapSpace (surfaceHeightMap g) = mid.mapSpace (surfaceHeightMap g') := by
    refine SurfaceFigure.mapSpace_congr _ (fun z hz => ?_) fun w hw q => ?_
    · filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show z.1 ∈ Prod.snd ⁻¹' Ioo ε (1 - ε) from hz.2)] with y hy
      exact Prod.ext rfl (heq ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    · have hy := hpl w hw q
      exact Prod.ext rfl (heq ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [hsplit]
  simp only [SurfaceFigure.mapSpace_sup, hmideq]
  rw [hseg A hε.le h0 (heq ⟨by linarith, by linarith⟩),
    hseg B (by linarith) (heq ⟨by linarith, by linarith⟩) h1]

/-- **A change of heights fixed near the bottom and the top gives an isomorphic diagram.** -/
theorem exists_isomorphic_surfaceHeightMap [T2Space M] (T : SurfaceDiagram U A B) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t) (h0 : ∀ᶠ t in 𝓝 0, φ t = t)
    (h1 : ∀ᶠ t in 𝓝 1, φ t = t) :
    ∃ E : SurfaceDiagram U A B, T.SpaceIsotopic E ∧
      E.figure = T.figure.mapSpace (surfaceHeightMap φ) := by
  set ψ : ℝ → ℝ → ℝ := fun σ t => (1 - σ) * t + σ * φ t with hψ
  have hψs : ∀ σ, ContDiff ℝ ∞ (ψ σ) := fun σ =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)
  have hψp : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t, 0 < deriv (ψ σ) t := by
    intro σ hσ t
    rw [hψ, deriv_fun_add (differentiableAt_fun_id.const_mul _)
      ((hφ.differentiable (by simp) t).const_mul _), deriv_const_mul _ differentiableAt_fun_id,
      deriv_const_mul _ (hφ.differentiable (by simp) t), deriv_id'', mul_one]
    rcases hσ.2.eq_or_lt with rfl | h
    · simpa using hpos t
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg hσ.1 (hpos t).le)
  obtain ⟨E, hE, hfig⟩ := T.exists_isomorphic_of_motion (F := fun σ => surfaceHeightMap (ψ σ))
    (W := univ) isOpen_univ (subset_univ _)
    (by
      refine ContMDiff.contMDiffOn ?_
      refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
      exact ((contMDiff_const.sub contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)).add
        (contMDiff_fst.mul (hφ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))))
    (fun x _ => Prod.ext rfl (by simp [hψ, surfaceHeightMap]))
    (fun σ hσ x _ y _ h => Prod.ext (congrArg Prod.fst h :)
      ((strictMono_of_deriv_pos (hψp σ hσ)).injective (congrArg Prod.snd h :)))
    (fun σ hσ x _ => by
      rw [spaceMapDeriv_surfaceHeightMap ((hψs σ).differentiable (by simp) _),
        spaceMapDeriv_surfaceHeightMap ((hψs σ).differentiable (by simp) _),
        spaceMapDeriv_surfaceHeightMap ((hψs σ).differentiable (by simp) _)]
      simpa [det3] using hψp σ hσ x.2)
    (fun σ hσ c q hq => by
      rw [spaceMapDeriv_surfaceHeightMap ((hψs σ).differentiable (by simp) _)]
      exact mul_pos (hψp σ hσ _) (T.plaque_upward c q hq))
    (fun σ hσ x _ hx hx' => by
      have hm := strictMono_of_deriv_pos (hψp σ hσ)
      have e0 : ψ σ 0 = 0 := by simp [hψ, h0.self_of_nhds]
      have e1 : ψ σ 1 = 1 := by simp [hψ, h1.self_of_nhds]
      exact ⟨hx, e0 ▸ hm hx'.1, e1 ▸ hm hx'.2⟩)
    (fun top a _ => by
      have h : ∀ᶠ t in 𝓝 (level top), φ t = t := by
        cases top
        exacts [h0, h1]
      filter_upwards [(continuousAt_snd.tendsto (x := ((a.1.proj, level top) : M × ℝ))).eventually h]
        with x hx σ
      exact Prod.ext rfl (by simp [hψ, surfaceHeightMap, hx]; ring))
  refine ⟨E, hE, hfig.trans ?_⟩
  simp [hψ]

end SurfaceDiagram

end RibbonGraphB

end
