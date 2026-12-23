/-
Stacks and juxtapositions of coloured ribbon graphs in the strip.
-/
import Canon.Lemmas.RibbonDiagram.StripUpright
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Stacks and juxtapositions of ribbon graphs in the strip

Let motions between the two planes carry two ribbon graphs in the strip to upright forms.  The
first motion, run in the lower half of the strip, and the second one, run in the upper half,
together carry a stack of the graphs to a stack of the upright forms.  In the same way motions over
the two halves of the unit square carry a juxtaposition of two graphs to a juxtaposition of upright
forms.

## Main results

* `RibbonGraphB.Figure.map_conjugate_sup`: two motions that move the two parts of a figure.
* `RibbonGraphB.StripGraph.exists_isIsotopy_stack`,
  `RibbonGraphB.StripGraph.exists_isIsotopy_tensor`: the motions of a stack and of a juxtaposition.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology
open CompactFamily (IsIsotopy)

universe v u

noncomputable section

/-- An isotopy read through a diffeomorphism with positive Jacobian. -/
theorem CompactFamily.IsIsotopy.conjugate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} {φ : ℝ → F → F} (h : IsIsotopy K φ) {σ τ : F → F} (hσ : ContDiff ℝ ∞ σ)
    (hτ : ContDiff ℝ ∞ τ) (hστ : ∀ p, σ (τ p) = p) (hτσ : ∀ p, τ (σ p) = p)
    (hd : ∀ p, 0 < (fderiv ℝ σ p).det) : IsIsotopy (σ '' K) fun s p => σ (φ s (τ p)) where
  contDiff := hσ.comp (h.contDiff.comp (contDiff_fst.prodMk (hτ.comp contDiff_snd)))
  zero p := by rw [h.zero, hστ]
  isCompact := h.isCompact.image hσ.continuous
  eq_self s p hp := by rw [h.eq_self s _ fun hm => hp ⟨_, hm, hστ p⟩, hστ]
  bijective s := (Function.bijective_iff_has_inverse.2 ⟨τ, hτσ, hστ⟩).comp
    ((h.bijective s).comp (Function.bijective_iff_has_inverse.2 ⟨σ, hστ, hτσ⟩))
  det_pos s p := by
    have dσ := hσ.differentiable (n := ∞) (by simp)
    have dτ := hτ.differentiable (n := ∞) (by simp)
    have dφ := (h.contDiff_apply s).differentiable (n := ∞) (by simp)
    have e : fderiv ℝ (fun p => σ (φ s (τ p))) p =
        (fderiv ℝ σ (φ s (τ p))).comp ((fderiv ℝ (φ s) (τ p)).comp (fderiv ℝ τ p)) :=
      ((dσ _).hasFDerivAt.comp p ((dφ _).hasFDerivAt.comp p (dτ p).hasFDerivAt)).fderiv
    have e' : (fderiv ℝ σ (τ p)).comp (fderiv ℝ τ p) = ContinuousLinearMap.id ℝ F := by
      rw [← fderiv_comp p (dσ _) (dτ p), show σ ∘ τ = id from funext hστ, fderiv_id]
    have hτd : 0 < (fderiv ℝ τ p).det := by
      have := congrArg ContinuousLinearMap.det e'
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at this
      have h1 : (fderiv ℝ σ (τ p)).det * (fderiv ℝ τ p).det = 1 := this.trans (by
        simp [ContinuousLinearMap.det])
      exact (mul_pos_iff_of_pos_left (hd (τ p))).1 (h1 ▸ one_pos)
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hd _) (mul_pos (h.det_pos s _) hτd)

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The points of a figure. -/
def Figure.pointSet (T : Figure C) : Set (ℝ × ℝ × ℝ) :=
  Prod.fst '' T.1 ∪ ⋃ w ∈ T.2, range w.1

/-- Two motions, each read through a diffeomorphism, move the two parts of a figure. -/
theorem Figure.map_conjugate_sup {K₁ K₂ : Set (ℝ × ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h₁ : IsIsotopy K₁ φ₁) (h₂ : IsIsotopy K₂ φ₂) {σ₁ σ₂ τ₁ τ₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hσ₁ : ContDiff ℝ ∞ σ₁) (hσ₂ : ContDiff ℝ ∞ σ₂) (hτ₁ : ContDiff ℝ ∞ τ₁) (hτ₂ : ContDiff ℝ ∞ τ₂)
    (hi₁ : ∀ p, σ₁ (τ₁ p) = p) (hi₂ : ∀ p, σ₂ (τ₂ p) = p)
    (hj₁ : ∀ p, τ₁ (σ₁ p) = p) (hj₂ : ∀ p, τ₂ (σ₂ p) = p) (T₁ T₂ : Figure C) (s : ℝ)
    (hT₁ : ∀ p ∈ T₁.pointSet, σ₁ p ∉ σ₂ '' K₂)
    (hT₂ : ∀ p ∈ T₂.pointSet, σ₂ (φ₂ s p) ∉ σ₁ '' K₁) :
    (T₁.map σ₁ ⊔ T₂.map σ₂).map (fun p => σ₁ (φ₁ s (τ₁ (σ₂ (φ₂ s (τ₂ p)))))) =
      (T₁.map (φ₁ s)).map σ₁ ⊔ (T₂.map (φ₂ s)).map σ₂ := by
  have d : ∀ {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f := fun h =>
    h.differentiable (by simp)
  have f₁ := h₁.contDiff_apply s
  have f₂ := h₂.contDiff_apply s
  have hf : ContDiff ℝ ∞ fun p => σ₁ (φ₁ s (τ₁ (σ₂ (φ₂ s (τ₂ p))))) :=
    hσ₁.comp (f₁.comp (hτ₁.comp (hσ₂.comp (f₂.comp hτ₂))))
  have c₂ : ∀ p ∉ σ₂ '' K₂, σ₂ (φ₂ s (τ₂ p)) = p := fun p hp => by
    rw [h₂.eq_self s _ fun hm => hp ⟨_, hm, hi₂ p⟩, hi₂]
  have c₁ : ∀ p ∉ σ₁ '' K₁, σ₁ (φ₁ s (τ₁ p)) = p := fun p hp => by
    rw [h₁.eq_self s _ fun hm => hp ⟨_, hm, hi₁ p⟩, hi₁]
  have o₁ : IsClosed (σ₁ '' K₁) := (h₁.isCompact.image hσ₁.continuous).isClosed
  have o₂ : IsClosed (σ₂ '' K₂) := (h₂.isCompact.image hσ₂.continuous).isClosed
  have g₁ : ∀ p ∈ T₁.pointSet,
      (fun p => σ₁ (φ₁ s (τ₁ (σ₂ (φ₂ s (τ₂ p)))))) ∘ σ₁ =ᶠ[𝓝 p] σ₁ ∘ φ₁ s := fun p hp => by
    filter_upwards [hσ₁.continuous.continuousAt.preimage_mem_nhds
      (o₂.isOpen_compl.mem_nhds (hT₁ p hp))] with q hq
    simp only [Function.comp_apply, c₂ _ hq, hj₁]
  have g₂ : ∀ p ∈ T₂.pointSet,
      (fun p => σ₁ (φ₁ s (τ₁ (σ₂ (φ₂ s (τ₂ p)))))) ∘ σ₂ =ᶠ[𝓝 p] σ₂ ∘ φ₂ s := fun p hp => by
    filter_upwards [(hσ₂.continuous.comp f₂.continuous).continuousAt.preimage_mem_nhds
      (o₁.isOpen_compl.mem_nhds (hT₂ p hp))] with q hq
    simp only [Function.comp_apply, hj₂]
    exact c₁ _ hq
  rw [Figure.map_sup, Figure.map_map (d hσ₁) (d hf), Figure.map_map (d hσ₂) (d hf),
    Figure.map_map (d f₁) (d hσ₁), Figure.map_map (d f₂) (d hσ₂)]
  refine congrArg₂ (· ⊔ ·) (Figure.map_congr ?_ ?_) (Figure.map_congr ?_ ?_)
  · exact fun z hz => g₁ _ (.inl ⟨z, hz, rfl⟩)
  · exact fun w hw q => (g₁ _ (.inr (mem_biUnion hw ⟨q, rfl⟩))).self_of_nhds
  · exact fun z hz => g₂ _ (.inl ⟨z, hz, rfl⟩)
  · exact fun w hw q => (g₂ _ (.inr (mem_biUnion hw ⟨q, rfl⟩))).self_of_nhds

/-- The retraction onto a half of the heights keeps the orientation. -/
theorem det_fderiv_squeeze_pos (top : Bool) (p : ℝ × ℝ × ℝ) :
    0 < (fderiv ℝ (squeeze top) p).det := by
  have h : HasFDerivAt (squeeze top) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk
      (((hasFDerivAt_snd.snd).const_add (level top)).const_mul (1 / 2)))).congr_of_eventuallyEq
        (.of_forall fun q => by simp [squeeze, div_eq_inv_mul])
  rw [clm_det_eq_det3, h.fderiv]
  norm_num [det3]

/-- A block with positive determinant, at all heights, keeps the orientation. -/
theorem det_fderiv_tube_pos {m : Block} (hm : 0 < m.det) (p : ℝ × ℝ × ℝ) :
    0 < (fderiv ℝ (Block.tube fun _ => m) p).det := by
  rw [clm_det_eq_det3, Block.fderiv_tube_const, Block.fderiv_tube_const, Block.fderiv_tube_const,
    Block.det3_linTube]
  simpa [det3] using hm

namespace StripGraph

variable [MonoidalCategory C] [RightRigidCategory C] {A B A' B' : Boundary C}

/-- The heights of the points of a ribbon graph in the strip. -/
theorem height_mem_Icc (E : StripGraph A B) {p : ℝ × ℝ × ℝ} (hp : p ∈ E.figure.pointSet) :
    p.2.2 ∈ Icc (0 : ℝ) 1 := by
  rcases hp with ⟨_, ⟨r, s, hs, a, _, b, _, c, rfl⟩, rfl⟩ | hp
  · by_cases h : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · exact Ioo_subset_Icc_self (E.strand_height r s hs h)
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, -, -, -, h, -⟩ := E.free_end (r, e) he
      show (E.strand r (level e)).2.2 ∈ _
      rw [h]
      exact level_mem_Icc top
  · obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hp
    exact Ioo_subset_Icc_self (E.plaque_height c q q.2)

/-- A motion carries a stack of two graphs to a stack of upright forms. -/
theorem exists_isIsotopy_stack {D : StripGraph A B} {E : StripGraph B B'} {D₁ : Diagram A B}
    {E₁ : Diagram B B'} {S₁ : Diagram A B'} (hD : D.IsUpright D₁) (hE : E.IsUpright E₁)
    (h₁ : D₁.IsStack E₁ S₁) : ∃ K G, IsIsotopy K G ∧ K ⊆ inner ∧
      S₁.figure = (D.figure.map (squeeze false) ⊔ E.figure.map (squeeze true)).map (G 1) := by
  obtain ⟨K, G, hG, hK, hD⟩ := hD
  obtain ⟨K', G', hG', hK', hE⟩ := hE
  have h := hG.conjugate (contDiff_squeeze false) (contDiff_unsqueeze false)
    (squeeze_unsqueeze false) (unsqueeze_squeeze false) (det_fderiv_squeeze_pos false)
  have h' := hG'.conjugate (contDiff_squeeze true) (contDiff_unsqueeze true)
    (squeeze_unsqueeze true) (unsqueeze_squeeze true) (det_fderiv_squeeze_pos true)
  have hK₁ : ∀ p ∈ squeeze false '' K, p.2.2 ∈ Ioo (0 : ℝ) (1 / 2) := by
    rintro _ ⟨p, hp, rfl⟩
    have := hK hp
    simp only [inner, mem_ofPred_eq, mem_Ioo] at this
    simp only [squeeze, level, mem_Ioo]
    constructor <;> simp <;> linarith
  have hK₂ : ∀ p ∈ squeeze true '' K', p.2.2 ∈ Ioo (1 / 2 : ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    have := hK' hp
    simp only [inner, mem_ofPred_eq, mem_Ioo] at this
    simp only [squeeze, level, mem_Ioo]
    constructor <;> simp <;> linarith
  refine ⟨_, _, h.comp h', ?_, ?_⟩
  · rintro p (hp | hp)
    · exact ⟨(hK₁ p hp).1, by linarith [(hK₁ p hp).2]⟩
    · exact ⟨by linarith [(hK₂ p hp).1], (hK₂ p hp).2⟩
  · refine (Diagram.isStack_iff.1 h₁).trans (Eq.trans ?_ (Figure.map_conjugate_sup hG hG'
      (contDiff_squeeze false) (contDiff_squeeze true) (contDiff_unsqueeze false)
      (contDiff_unsqueeze true) (squeeze_unsqueeze false) (squeeze_unsqueeze true)
      (unsqueeze_squeeze false) (unsqueeze_squeeze true) D.figure E.figure 1
      (fun p hp hm => ?_) fun p hp hm => ?_).symm)
    · rw [hD, hE]
    · have h2 := (hK₂ _ hm).1
      have h3 := (D.height_mem_Icc hp).2
      simp only [squeeze, level] at h2
      norm_num at h2
      linarith
    · have h2 := (hK₁ _ hm).2
      have h3 : 0 ≤ (G' 1 p).2.2 := by
        by_cases hp' : p ∈ K'
        · exact (hK' (hG'.apply_mem hp')).1.le
        · rw [hG'.eq_self 1 p hp']
          exact (E.height_mem_Icc hp).1
      simp only [squeeze, level] at h2
      norm_num at h2
      linarith

/-- A graph over the open square has an upright form that a motion of the open cube brings about. -/
theorem exists_isIsotopy_openCube (D : StripGraph A B)
    (hD : ∀ p ∈ D.support, p ∈ inner → p ∈ openCube) :
    ∃ (D₁ : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      IsIsotopy K G ∧ K ⊆ openCube ∧ D₁.figure = D.figure.map (G 1) := by
  obtain ⟨K, G, hG, hK, hup⟩ := exists_uprightMotion D.plaque_contDiff D.plaque_immersion
    (fun c c' q hq q' hq' h => D.plaque_injective c c' q q' hq hq' h) isOpen_openCube'
    fun c q hq => hD _ (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (D.plaque_height c q hq)
  have h : D.IsStraightening K G := ⟨hG, fun p hp => (hK hp).2, hup, fun p hp hp' => by
    by_cases hpK : p ∈ K
    · exact hK (hG.apply_mem hpK)
    · rw [hG.eq_self 1 p hpK]
      exact hD p hp hp'⟩
  exact ⟨(D.map h.isMap).toDiagram h.map_upward h.map_mem_openCube, K, G, hG, hK,
    figure_map D h.isMap⟩

/-- The points of a graph over the open square. -/
theorem mem_openSquare (E : StripGraph A B) (hE : ∀ p ∈ E.support, p ∈ inner → p ∈ openCube)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ E.figure.pointSet) : (p.1, p.2.1) ∈ openSquare := by
  rcases hp with ⟨_, ⟨r, s, hs, a, _, b, _, c, rfl⟩, rfl⟩ | hp
  · by_cases h : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · exact (hE _ (.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) (E.strand_height r s hs h)).1
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, h, -⟩ := E.free_end (r, e) he
      show ((E.strand r (level e)).1, (E.strand r (level e)).2.1) ∈ _
      rw [h]
      cases top
      · exact A.mem_openSquare a ha
      · exact B.mem_openSquare a ha
  · obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hp
    exact (hE _ (.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)) (E.plaque_height c q q.2)).1

/-- A motion carries the juxtaposition of two graphs over the open square to a juxtaposition of
upright forms. -/
theorem exists_isIsotopy_tensor {D : StripGraph A B} {E : StripGraph A' B'}
    (hD : ∀ p ∈ D.support, p ∈ inner → p ∈ openCube)
    (hE : ∀ p ∈ E.support, p ∈ inner → p ∈ openCube)
    {D₁ : Diagram A B} {E₁ : Diagram A' B'} {S₁ : Diagram (A.tensor A') (B.tensor B')}
    {K K' : Set (ℝ × ℝ × ℝ)} {G G' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsIsotopy K G)
    (hK : K ⊆ openCube) (hD₁ : D₁.figure = D.figure.map (G 1)) (hG' : IsIsotopy K' G')
    (hK' : K' ⊆ openCube) (hE₁ : E₁.figure = E.figure.map (G' 1)) (h₁ : D₁.IsTensor E₁ S₁) :
    ∃ K G, IsIsotopy K G ∧ K ⊆ inner ∧
      S₁.figure = (D.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        E.figure.map (Block.tube fun _ => Block.rHalf)).map (G 1) := by
  have dl : Block.lHalf.det = 1 / 2 := by simp [Block.lHalf, Block.rect, Block.det]
  have dr : Block.rHalf.det = 1 / 2 := by simp [Block.rHalf, Block.rect, Block.det]
  have cl := Block.contDiff_tube_const Block.lHalf
  have cr := Block.contDiff_tube_const Block.rHalf
  have cl' := Block.contDiff_tube_const Block.lHalf.inv
  have cr' := Block.contDiff_tube_const Block.rHalf.inv
  have il := Block.tube_tube_inv (P := fun _ => Block.lHalf) fun _ => by rw [dl]; norm_num
  have ir := Block.tube_tube_inv (P := fun _ => Block.rHalf) fun _ => by rw [dr]; norm_num
  have jl := Block.tube_inv_tube (P := fun _ => Block.lHalf) fun _ => by rw [dl]; norm_num
  have jr := Block.tube_inv_tube (P := fun _ => Block.rHalf) fun _ => by rw [dr]; norm_num
  have h := hG.conjugate cl cl' il jl (det_fderiv_tube_pos (by rw [dl]; norm_num))
  have h' := hG'.conjugate cr cr' ir jr (det_fderiv_tube_pos (by rw [dr]; norm_num))
  have hK₁ : ∀ p ∈ (Block.tube fun _ => Block.lHalf) '' K,
      p.2.1 < 1 / 2 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨-, h2⟩, h3⟩ := hK hp
    refine ⟨?_, h3⟩
    simp only [Block.tube, Block.lHalf, Block.app_rect]
    linarith [h2.2]
  have hK₂ : ∀ p ∈ (Block.tube fun _ => Block.rHalf) '' K',
      1 / 2 < p.2.1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨-, h2⟩, h3⟩ := hK' hp
    refine ⟨?_, h3⟩
    simp only [Block.tube, Block.rHalf, Block.app_rect]
    linarith [h2.1]
  refine ⟨_, _, h.comp h', ?_, ?_⟩
  · rintro p (hp | hp)
    exacts [(hK₁ p hp).2, (hK₂ p hp).2]
  · refine Eq.trans h₁ (Eq.trans ?_ (Figure.map_conjugate_sup hG hG' cl cr cl' cr' il ir jl jr
      D.figure E.figure 1 (fun p hp hm => ?_) fun p hp hm => ?_).symm)
    · rw [hD₁, hE₁]
    · have h2 := (hK₂ _ hm).1
      have h3 := (D.mem_openSquare hD hp).2.2
      simp only [Block.tube, Block.lHalf, Block.app_rect] at h2 h3
      linarith
    · have h2 := (hK₁ _ hm).1
      have h3 : 0 < (G' 1 p).2.1 := by
        by_cases hp' : p ∈ K'
        · exact (hK' (hG'.apply_mem hp')).1.2.1
        · rw [hG'.eq_self 1 p hp']
          exact (E.mem_openSquare hE hp).2.1
      simp only [Block.tube, Block.rHalf, Block.app_rect] at h2
      linarith

end StripGraph

end RibbonGraphB

end
