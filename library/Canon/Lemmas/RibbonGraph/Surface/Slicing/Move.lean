/-
A motion inside a slab of a diagram over a surface moves the piece in the slab isotopically.
-/
import Canon.Lemmas.RibbonGraph.Surface.FigureFrame
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack

/-!
# Motions inside a slab

Let a motion of `M × ℝ` keep the part of a diagram between the levels `a` and `b` there and over
an open subset `W`, and be fixed near its points on the two levels. Then the piece of the diagram
over `W` is isomorphic over `W` to the stretched image of that part.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_slabPart_of_motion`
* `RibbonGraphB.SurfaceDiagram.inside_mapSpace_eq`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U W : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B) {a b : ℝ}

/-- **A motion inside a slab.** The piece of a diagram in a slab over `W` is isomorphic over `W`
to the stretched image, under the end of the motion, of the part of the diagram in the slab. -/
theorem exists_isomorphic_slabPart_of_motion [T2Space M] (hab : a < b)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram W X Y)
    (hT : T.figure = S.figure.slabPart a b) {F : ℝ → M × ℝ → M × ℝ} {V : Set (M × ℝ)}
    (hV : IsOpen V) (hSV : ∀ x ∈ S.support, x.2 ∈ Icc a b → x ∈ V)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ V))
    (hF0 : ∀ x ∈ V, F 0 x = x)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) (S.support ∩ (univ : Set M) ×ˢ Icc a b))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.2 ∈ Icc a b →
      0 < det3 (spaceMapDeriv (F t) x (1, 0, 0)) (spaceMapDeriv (F t) x (0, 1, 0))
        (spaceMapDeriv (F t) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (S.plaque c q).2 ∈ Icc a b →
      0 < (spaceMapDeriv (F t) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.2 ∈ Ioo a b →
      (F t x).1 ∈ W ∧ (F t x).2 ∈ Ioo a b)
    (hface : ∀ top : Bool, ∀ p ∈ (if top then Y else X).pts,
      ∀ᶠ x in 𝓝 ((p.1.proj, if top then b else a) : M × ℝ), ∀ t, F t x = x) :
    ∃ T' : SurfaceDiagram W X Y, T.SpaceIsotopic T' ∧ T'.figure =
      ((S.figure.inside ((univ : Set M) ×ˢ Icc a b)).mapSpace (F 1)).mapSpace (slabMap a b) := by
  have hpos : 0 < b - a := sub_pos.2 hab
  set un : M × ℝ → M × ℝ := surfaceHeightMap fun t => a + (b - a) * t with hun
  have hun' : ∀ x : M × ℝ, un (slabMap a b x) = x := fun x => Prod.ext rfl (by
    simp only [hun, surfaceHeightMap, slabMap]
    field_simp
    ring)
  have hsu : ∀ x : M × ℝ, slabMap a b (un x) = x := fun x => Prod.ext rfl (by
    simp only [hun, surfaceHeightMap, slabMap]
    field_simp
    ring)
  have huns : ContDiff ℝ ∞ fun t : ℝ => a + (b - a) * t := by fun_prop
  have hund : ∀ x v, spaceMapDeriv un x v = (v.1, v.2.1, (b - a) * v.2.2) := fun x v => by
    refine (spaceMapDeriv_surfaceHeightMap (huns.differentiable (by simp) _) v).trans ?_
    simp
  have hsl : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (slabMap a b : M × ℝ → M × ℝ) :=
    contMDiff_surfaceHeightMap ((contDiff_id.sub contDiff_const).div_const _)
  set G : ℝ → M × ℝ → M × ℝ := fun t y => slabMap a b (F t (un y)) with hG
  have hFd : ∀ t, ∀ x ∈ V, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t) x := fun t x hx =>
    ((hF.contMDiffAt ((isOpen_univ.prod hV).mem_nhds
      (show (t, x) ∈ (univ : Set ℝ) ×ˢ V from ⟨mem_univ _, hx⟩))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hGd : ∀ t x, x ∈ V → ∀ v, spaceMapDeriv (G t) (slabMap a b x) v =
      slabDeriv a b (spaceMapDeriv (F t) x (v.1, v.2.1, (b - a) * v.2.2)) := by
    intro t x hx v
    have h1 := (contMDiff_surfaceHeightMap (M := M) huns).mdifferentiableAt
      (x := slabMap a b x) (by simp)
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t)
        (un (slabMap a b x)) := by
      rw [hun']
      exact hFd t x hx
    rw [hG, spaceMapDeriv_comp (Θ := fun y => F t (un y)) (hsl.mdifferentiableAt (by simp))
        (h2.comp _ h1), spaceMapDeriv_comp (Θ := un) h2 h1, spaceMapDeriv_slabMap, hund, hun']
  -- the points of the piece
  have hband : ∀ y ∈ T.support, ∃ x ∈ S.support, x.2 ∈ Icc a b ∧ y = slabMap a b x := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S.support, y = slabMap a b x := by
      rw [support_eq_figure, hT] at hy
      rcases hy with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | hy
      · exact ⟨z.1, S.fst_mem_support_of_mem_figure hz.1, rfl⟩
      · obtain ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hy
        exact ⟨_, S.apply_mem_support_of_mem_figure hw.1 q, rfl⟩
    obtain ⟨h4, h5⟩ : 0 ≤ (x.2 - a) / (b - a) ∧ (x.2 - a) / (b - a) ≤ 1 :=
      T.snd_mem_Icc_of_mem_support hy
    rw [le_div_iff₀ hpos, zero_mul] at h4
    rw [div_le_iff₀ hpos, one_mul] at h5
    exact ⟨x, hx, ⟨by linarith, by linarith⟩, rfl⟩
  have hW₀ : IsOpen (un ⁻¹' V) :=
    hV.preimage (contMDiff_surfaceHeightMap (M := M) huns).continuous
  obtain ⟨T', hT', hfig⟩ := T.exists_isomorphic_of_motion (F := G) (W := un ⁻¹' V) hW₀
    (fun y hy => by
      obtain ⟨x, hx, hxI, rfl⟩ := hband y hy
      show un (slabMap a b x) ∈ V
      rw [hun']
      exact hSV x hx hxI)
    (hsl.comp_contMDiffOn (hF.comp (contMDiff_fst.prodMk
      ((contMDiff_surfaceHeightMap huns).comp contMDiff_snd)).contMDiffOn
        fun z hz => ⟨mem_univ _, hz.2⟩))
    (fun y hy => by
      show slabMap a b (F 0 (un y)) = y
      rw [hF0 _ hy, hsu])
    (fun t ht y hy y' hy' h => by
      obtain ⟨x, hx, hxI, rfl⟩ := hband y hy
      obtain ⟨x', hx', hxI', rfl⟩ := hband y' hy'
      have h' : F t (un (slabMap a b x)) = F t (un (slabMap a b x')) := slabMap_injective hab h
      rw [hun', hun'] at h'
      rw [hinj t ht ⟨hx, mem_univ _, hxI⟩ ⟨hx', mem_univ _, hxI'⟩ h'])
    (fun t ht y hy => by
      obtain ⟨x, hx, hxI, rfl⟩ := hband y hy
      have h3 : spaceMapDeriv (F t) x ((0 : ℝ), (0 : ℝ), (b - a)) =
          (b - a) • spaceMapDeriv (F t) x (0, 0, 1) := by
        rw [← spaceMapCLM_apply, ← spaceMapCLM_apply, ← map_smul]
        simp
      rw [hGd t x (hSV x hx hxI), hGd t x (hSV x hx hxI), hGd t x (hSV x hx hxI),
        det3_slabDeriv]
      simp only [mul_zero, mul_one, h3]
      refine mul_pos (inv_pos.2 hpos) ((mul_pos hpos (hdet t ht x hx hxI)).trans_eq ?_)
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun t ht c q hq => by
      have hmem : (unitSquare.domRestrict (T.plaque c), Arrow.mk (T.colouring.coupon c)) ∈
          (S.figure.slabPart a b).2 := hT ▸ mem_range_self c
      obtain ⟨w, ⟨hw, -⟩, e⟩ := hmem
      obtain ⟨c₀, hc₀⟩ := S.exists_plaque_eq_of_mem_figure hw
      have hval : ∀ y ∈ unitSquare, T.plaque c y = slabMap a b (S.plaque c₀ y) := fun y hy => by
        rw [hc₀ y hy]
        exact (congrFun (congrArg Prod.fst e) ⟨y, hy⟩).symm
      have hd : spaceDeriv (T.plaque c) q (0, 1) =
          spaceMapDeriv (slabMap a b) (S.plaque c₀ q) (spaceDeriv (S.plaque c₀) q (0, 1)) :=
        spaceDeriv_eq_spaceMapDeriv_of_eqOn hq hval
          ((S.plaque_contMDiff c₀).1.mdifferentiableAt (by simp))
          ((S.plaque_contMDiff c₀).2.differentiable (by simp) q)
          ((T.plaque_contMDiff c).1.mdifferentiableAt (by simp))
          ((T.plaque_contMDiff c).2.differentiable (by simp) q)
          (hsl.mdifferentiableAt (by simp)).fst (hsl.mdifferentiableAt (by simp)).snd (0, 1)
      have hx : (S.plaque c₀ q).2 ∈ Icc a b := by
        obtain ⟨x, hx, hxI, e'⟩ := hband _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
        rw [hval q hq] at e'
        rwa [slabMap_injective hab e']
      have hxS : S.plaque c₀ q ∈ S.support := Or.inr (mem_iUnion.2 ⟨c₀, q, hq, rfl⟩)
      rw [hd, hval q hq, hGd t _ (hSV _ hxS hx), spaceMapDeriv_slabMap, slabDeriv_apply,
        slabDeriv_apply]
      refine mul_pos (inv_pos.2 hpos) ((hup t ht c₀ q hq hx).trans_eq ?_)
      simp only [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, Prod.mk.eta])
    (fun t ht y hy _ hy' => by
      obtain ⟨x, hx, -, rfl⟩ := hband y hy
      have h4 : (x.2 - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := hy'
      obtain ⟨h1, h2⟩ := hin t ht x hx
        ⟨by have := h4.1; rw [lt_div_iff₀ hpos] at this; linarith,
          by have := h4.2; rw [div_lt_iff₀ hpos] at this; linarith⟩
      show (slabMap a b (F t (un (slabMap a b x)))).1 ∈ W ∧
        (slabMap a b (F t (un (slabMap a b x)))).2 ∈ Ioo (0 : ℝ) 1
      rw [hun']
      exact ⟨h1, slabMap_snd_mem_Ioo hab h2⟩)
    (fun top p hp => by
      have hc : Tendsto un (𝓝 (p.1.proj, level top)) (𝓝 (p.1.proj, if top then b else a)) := by
        have e : un (p.1.proj, level top) = (p.1.proj, if top then b else a) := by
          cases top <;> simp [hun, surfaceHeightMap, level]
        exact e ▸ (contMDiff_surfaceHeightMap huns).continuous.tendsto _
      filter_upwards [hc.eventually (hface top p hp)] with y hy t
      show slabMap a b (F t (un y)) = y
      rw [hy t, hsu])
  refine ⟨T', hT', hfig.trans ?_⟩
  rw [hT, SurfaceFigure.slabPart]
  have hmem : ∀ z ∈ (S.figure.inside ((univ : Set M) ×ˢ Icc a b)).1, z.1 ∈ V := fun z hz =>
    hSV _ (S.fst_mem_support_of_mem_figure hz.1) hz.2.2
  rw [SurfaceFigure.mapSpace_comp _ (fun z hz => by
      refine (hsl.mdifferentiableAt (by simp)).comp _ ?_
      refine MDifferentiableAt.comp _ ?_
        ((contMDiff_surfaceHeightMap huns).mdifferentiableAt (by simp))
      rw [hun']
      exact hFd 1 _ (hmem z hz)) (fun z _ => hsl.mdifferentiableAt (by simp)),
    SurfaceFigure.mapSpace_comp _ (fun z _ => hsl.mdifferentiableAt (by simp))
      (fun z hz => hFd 1 _ (hmem z hz))]
  congr 1
  funext x
  simp only [hG, hun']

/-- A map that keeps the points of a diagram in a band and those outside it outside commutes with
taking the part in the band. -/
theorem inside_mapSpace_eq {Θ : M × ℝ → M × ℝ}
    (h : ∀ x ∈ S.support, (Θ x).2 ∈ Icc a b ↔ x.2 ∈ Icc a b) :
    (S.figure.mapSpace Θ).inside ((univ : Set M) ×ˢ Icc a b) =
      (S.figure.inside ((univ : Set M) ×ˢ Icc a b)).mapSpace Θ := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, mem_univ _, (h _ (S.fst_mem_support_of_mem_figure hx)).1 hi.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mem_univ _, (h _ (S.fst_mem_support_of_mem_figure hx)).2 hi.2⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, _, ⟨q, rfl⟩, mem_univ _,
        (h _ (S.apply_mem_support_of_mem_figure hx q)).1 hi.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, _, ⟨q, rfl⟩, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, mem_univ _,
        (h _ (S.apply_mem_support_of_mem_figure hx q)).2 hi.2⟩

end SurfaceDiagram

end RibbonGraphB

end
