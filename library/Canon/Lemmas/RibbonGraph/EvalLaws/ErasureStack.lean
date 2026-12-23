/-
A mark of a stack or of a juxtaposition of ribbon diagrams is a mark of one of the two diagrams.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.RibbonGraph.Monoidal

/-!
# Marks of a stack and of a juxtaposition

Let a diagram `H` be a stack, or a juxtaposition, of two diagrams `F` and `G`, and let `H` be a
diagram `W` with a mark erased. If the square of the mark lies in the half of the cube that
holds `F`, then `F` is a diagram `F'` with a mark erased, and `W` is the stack, or the
juxtaposition, of `F'` and `G`; likewise for `G`.

All four statements follow from one statement on figures, for an invertible smooth map of space
that keeps the orientation and the direction of growing height.

## Main results

* `RibbonGraphB.Diagram.HasChord.comap`: a chord of a square in the image of a diagram under
  such a map gives a chord of the preimage of the square in the diagram.
* `RibbonGraphB.Diagram.IsErasure.exists_of_map_union`: the statement on figures.
* `RibbonGraphB.Diagram.IsStack.exists_isErasure_lower`,
  `RibbonGraphB.Diagram.IsStack.exists_isErasure_upper`: marks of a stack.
* `RibbonGraphB.Diagram.IsTensor.exists_isErasure_left`,
  `RibbonGraphB.Diagram.IsTensor.exists_isErasure_right`: marks of a juxtaposition.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- The derivative of a left inverse of a map undoes the derivative of the map. -/
theorem fderiv_fderiv_of_leftInverse {φ χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ)
    (hχ : Differentiable ℝ χ) (h : ∀ p, χ (φ p) = p) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ χ (φ p) (fderiv ℝ φ p v) = v := by
  have h1 : fderiv ℝ (χ ∘ φ) p = (fderiv ℝ χ (φ p)).comp (fderiv ℝ φ p) :=
    fderiv_comp p hχ.differentiableAt hφ.differentiableAt
  have h2 : χ ∘ φ = id := funext h
  rw [h2, fderiv_id] at h1
  exact (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) h1).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- A chord in the image of a diagram. Let `φ` be a differentiable map of space with a smooth
inverse `χ`, which keeps the orientation and the direction of growing height. If a diagram `H`
has the chord of a square, on which the ribbons of `H` are the images under `φ` of the ribbons
of a diagram `F`, and if the preimage of the square lies in the open cube and off the coupons of
`F`, then `F` has the chord of the preimage of the square. -/
theorem HasChord.comap {F : Diagram A B} {H : Diagram A' B'} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    {x₀ x₁ : ℝ} {X : C} {up : Bool} (h : H.HasChord κ x₀ x₁ X up)
    {φ χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ) (hχ : ContDiff ℝ ∞ χ)
    (hχφ : ∀ p, χ (φ p) = p) (hφχ : ∀ p, φ (χ p) = p)
    (hdet : ∀ p u v w, 0 < det3 (fderiv ℝ φ p u) (fderiv ℝ φ p v) (fderiv ℝ φ p w) →
      0 < det3 u v w)
    (hup : ∀ p v, 0 < (fderiv ℝ φ p v).2.2 → 0 < v.2.2)
    (hcube : ∀ q ∈ unitSquare, χ (κ q) ∈ openCube)
    (hpl : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, κ q ≠ φ (F.plaque c q'))
    (hfig : ∀ z, z.1 ∈ κ '' unitSquare → (z ∈ H.figure.1 ↔ z ∈ (F.figure.map φ).1)) :
    F.HasChord (χ ∘ κ) x₀ x₁ X up := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hκd : Differentiable ℝ κ := h.contDiff.differentiable (by simp)
  have hd : ∀ q, fderiv ℝ (χ ∘ κ) q = (fderiv ℝ χ (κ q)).comp (fderiv ℝ κ q) := fun q =>
    fderiv_comp q hχd.differentiableAt hκd.differentiableAt
  have hinv : ∀ p v, fderiv ℝ χ (φ p) (fderiv ℝ φ p v) = v :=
    fderiv_fderiv_of_leftInverse hφ hχd hχφ
  have hinv' : ∀ p v, fderiv ℝ φ (χ p) (fderiv ℝ χ p v) = v :=
    fderiv_fderiv_of_leftInverse hχd hφ hφχ
  -- an element of the figure of `F` on the preimage of the square gives an element of `H`
  have hmem : ∀ z ∈ F.figure.1, ∀ q ∈ unitSquare, z.1 = χ (κ q) →
      (φ z.1, fderiv ℝ φ z.1 z.2.1, fderiv ℝ φ z.1 z.2.2.1, z.2.2.2) ∈ H.figure.1 ∧
        φ z.1 = κ q := by
    intro z hz q hq e
    have e' : φ z.1 = κ q := by rw [e, hφχ]
    exact ⟨(hfig _ ⟨q, hq, e'.symm⟩).2 (mem_image_of_mem _ hz), e'⟩
  refine ⟨hχ.comp h.contDiff, ?_, ?_, ?_, hcube, ?_, h.mem₀, h.mem₁, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hd]
    apply hup (χ (κ q))
    rw [ContinuousLinearMap.comp_apply, hinv']
    exact h.upward q hq
  · intro q hq
    rw [hd]
    intro v v' hv
    apply h.immersion q hq
    have h1 := congrArg (fderiv ℝ φ (χ (κ q))) hv
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinv', hinv'] at h1
  · intro q hq q' hq' e
    apply h.injOn hq hq'
    have h1 := congrArg φ e
    simp only [Function.comp_apply, hφχ] at h1
    exact h1
  · intro q hq c q' hq' e
    refine hpl q hq c q' hq' ?_
    rw [← e]
    exact (hφχ _).symm
  · intro z hz q hq e
    obtain ⟨h1, h2⟩ := hmem z hz q hq e
    exact h.meets _ h1 q hq h2
  · intro q hq
    obtain ⟨z', hz', e⟩ := h.chord_mem q hq
    obtain ⟨z, hz, rfl⟩ := (hfig z' ⟨_, h.chord_mem_unitSquare hq, e.symm⟩).1 hz'
    refine ⟨z, hz, ?_⟩
    show z.1 = χ (κ (chord x₀ x₁ q))
    rw [← e]
    exact (hχφ _).symm
  · intro z hz q hq e
    obtain ⟨h1, h2⟩ := hmem z hz _ (h.chord_mem_unitSquare hq) e
    have h3 := h.front _ h1 q hq h2
    rw [hd]
    apply hdet z.1
    have e' : z.1 = χ (κ (chord x₀ x₁ q)) := e
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [e', hinv', hinv', ← e']
    exact h3
  · intro z hz top e
    obtain ⟨h1, h2⟩ := hmem z hz _ (h.chord_mem_unitSquare (level_mem_Icc top)) e
    obtain ⟨hX, a, b, hb, hv⟩ := h.foot _ h1 top h2
    refine ⟨hX, a, b, hb, ?_⟩
    have hv' : fderiv ℝ φ z.1 z.2.1 =
        a • fderiv ℝ κ (chord x₀ x₁ (level top)) (1, 0) +
          (b * outward up) • fderiv ℝ κ (chord x₀ x₁ (level top)) (0, 1) := hv
    have h5 : fderiv ℝ χ (κ (chord x₀ x₁ (level top))) (fderiv ℝ φ z.1 z.2.1) = z.2.1 := by
      rw [← h2]
      exact hinv _ _
    rw [hd, ← h5, hv']
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul]

/-- A mark of a union of figures, on the image of a diagram. Let `φ` be a differentiable map
of space with a smooth inverse, which keeps the orientation and the direction of growing
height. Let the figure of `H` be the union of the image under `φ` of the figure of `F` and of a
figure `R`, and let `H` be the diagram `W` with the mark `c` erased. If the square of `c` lies
in the image of the open cube and off the ribbons of `R`, then `F` is a diagram `F'` with a
mark erased, and the figure of `W` is the union of the image of the figure of `F'` and of
`R`. -/
theorem IsErasure.exists_of_map_union {F : Diagram A B} {H W : Diagram A' B'}
    {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (h : W.IsErasure c x₀ x₁ H)
    {φ χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ) (hχ : ContDiff ℝ ∞ χ)
    (hχφ : ∀ p, χ (φ p) = p) (hφχ : ∀ p, φ (χ p) = p)
    (hdet : ∀ p u v w, 0 < det3 (fderiv ℝ φ p u) (fderiv ℝ φ p v) (fderiv ℝ φ p w) →
      0 < det3 u v w)
    (hup : ∀ p v, 0 < (fderiv ℝ φ p v).2.2 → 0 < v.2.2) {R : Figure C}
    (hH₁ : H.figure.1 = (F.figure.map φ).1 ∪ R.1) (hH₂ : H.figure.2 = (F.figure.map φ).2 ∪ R.2)
    (hcube : ∀ q ∈ unitSquare, W.plaque c q ∈ φ '' openCube)
    (hR : ∀ z ∈ R.1, ∀ q ∈ unitSquare, z.1 ≠ W.plaque c q) :
    ∃ (F' : Diagram A B) (c' : Fin F'.graph.coupons), F'.IsErasure c' x₀ x₁ F ∧
      W.figure.1 = (F'.figure.map φ).1 ∪ R.1 ∧ W.figure.2 = (F'.figure.map φ).2 ∪ R.2 := by
  obtain ⟨X, up, hch, harr⟩ := h.hasChord
  have hchord : ∀ q ∈ Ioo (0 : ℝ) 1, chord x₀ x₁ q ∈ unitSquare := fun q hq =>
    hch.chord_mem_unitSquare (Ioo_subset_Icc_self hq)
  -- the chord in the diagram `F`
  have hchF : F.HasChord (χ ∘ W.plaque c) x₀ x₁ X up := by
    refine hch.comap hφ hχ hχφ hφχ hdet hup ?_ ?_ ?_
    · intro q hq
      obtain ⟨p, hp, e⟩ := hcube q hq
      rw [← e, hχφ]
      exact hp
    · intro q hq d q' hq' e
      have h1 : (φ ∘ unitSquare.domRestrict (F.plaque d), Arrow.mk (F.colouring.coupon d)) ∈
          H.figure.2 := by
        rw [hH₂]
        exact Or.inl ⟨_, ⟨d, rfl⟩, rfl⟩
      obtain ⟨d', hd'⟩ := h1
      have h2 : H.plaque d' q' = φ (F.plaque d q') := congrFun (congrArg Prod.fst hd') ⟨q', hq'⟩
      exact hch.ne_plaque q hq d' q' hq' (e.trans h2.symm)
    · rintro z ⟨q, hq, e⟩
      rw [hH₁]
      exact ⟨fun hz => hz.resolve_right fun hzR => hR z hzR q hq e.symm, Or.inl⟩
  obtain ⟨F', c', her, hsq, harr'⟩ := hchF.exists_isErasure
  have hsq' : ∀ q ∈ unitSquare, F'.plaque c' q = χ (W.plaque c q) := fun q hq =>
    congrFun hsq ⟨q, hq⟩
  refine ⟨F', c', her, ?_, ?_⟩
  · -- the ribbons
    ext z'
    rw [h.ribbons, mem_ofPred_eq, hH₁]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩ | hz', hn⟩
      · refine Or.inl (mem_image_of_mem _ ?_)
        rw [her.ribbons]
        refine ⟨hz, ?_⟩
        rintro ⟨q, hq, e⟩
        refine hn ⟨q, hq, ?_⟩
        show W.plaque c (chord x₀ x₁ q) = φ z.1
        rw [← e]
        show _ = φ (F'.plaque c' (chord x₀ x₁ q))
        rw [hsq' _ (hchord q hq), hφχ]
      · exact Or.inr hz'
    · rintro (⟨z, hz, rfl⟩ | hz')
      · rw [her.ribbons] at hz
        refine ⟨Or.inl (mem_image_of_mem _ hz.1), ?_⟩
        rintro ⟨q, hq, e⟩
        refine hz.2 ⟨q, hq, ?_⟩
        show F'.plaque c' (chord x₀ x₁ q) = z.1
        have e' : W.plaque c (chord x₀ x₁ q) = φ z.1 := e
        rw [hsq' _ (hchord q hq), e', hχφ]
      · refine ⟨Or.inr hz', ?_⟩
        rintro ⟨q, hq, e⟩
        exact hR z' hz' _ (hchord q hq) e.symm
  · -- the coupons
    have hW : W.figure.2 = insert (unitSquare.domRestrict (W.plaque c),
        Arrow.mk (W.colouring.coupon c)) H.figure.2 := by
      rw [h.coupons, insert_sdiff_singleton, insert_eq_of_mem]
      exact ⟨c, rfl⟩
    have hF' : F'.figure.2 = insert (unitSquare.domRestrict (F'.plaque c'),
        Arrow.mk (F'.colouring.coupon c')) F.figure.2 := by
      rw [her.coupons, insert_sdiff_singleton, insert_eq_of_mem]
      exact ⟨c', rfl⟩
    have hk : ((φ ∘ unitSquare.domRestrict (F'.plaque c'),
        Arrow.mk (F'.colouring.coupon c')) : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) =
        (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c)) := by
      refine Prod.ext (funext fun q => ?_) (harr'.trans harr.symm)
      show φ (F'.plaque c' q) = W.plaque c q
      rw [hsq' q q.2, hφχ]
    show W.figure.2 = (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (φ ∘ w.1, w.2)) ''
      F'.figure.2 ∪ R.2
    rw [hF', image_insert_eq, hk, insert_union, hW, hH₂]
    rfl

/-! ### Stacks -/

/-- The retractions of the cube onto its halves do not reverse the orientation. -/
theorem det3_pos_of_fderiv_squeeze (top : Bool) (p u v w : ℝ × ℝ × ℝ)
    (h : 0 < det3 (fderiv ℝ (squeeze top) p u) (fderiv ℝ (squeeze top) p v)
      (fderiv ℝ (squeeze top) p w)) : 0 < det3 u v w := by
  rw [fderiv_squeeze, det3_squeezeL] at h
  linarith

/-- The retractions of the cube onto its halves keep the direction of growing height. -/
theorem pos_of_fderiv_squeeze (top : Bool) (p v : ℝ × ℝ × ℝ)
    (h : 0 < (fderiv ℝ (squeeze top) p v).2.2) : 0 < v.2.2 := by
  rw [fderiv_squeeze, squeezeL_apply] at h
  have h1 : 0 < v.2.2 / 2 := h
  linarith

/-- A mark of a stack below the middle plane is a mark of the lower diagram: if the stack `H`
of `F` below `G` is the diagram `W` with a mark erased, and the square of the mark lies below
the height `1 / 2`, then `F` is a diagram `F'` with a mark erased, and `W` is a stack of `F'`
below `G`. -/
theorem IsStack.exists_isErasure_lower {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {H W : Diagram A E} (hS : F.IsStack G H) {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (h : W.IsErasure c x₀ x₁ H) (hlow : ∀ q ∈ unitSquare, (W.plaque c q).2.2 < 1 / 2) :
    ∃ (F' : Diagram A B) (c' : Fin F'.graph.coupons),
      F'.IsErasure c' x₀ x₁ F ∧ F'.IsStack G W := by
  have hcube : ∀ q ∈ unitSquare, W.plaque c q ∈ squeeze false '' openCube := by
    intro q hq
    have hp := W.plaque_mem_openCube c q hq
    have hl := hlow q hq
    have h0 : level false = 0 := by simp [level]
    refine ⟨unsqueeze false (W.plaque c q), ⟨hp.1, ?_, ?_⟩, squeeze_unsqueeze false _⟩
    · show 0 < 2 * (W.plaque c q).2.2 - level false
      rw [h0]
      linarith [hp.2.1]
    · show 2 * (W.plaque c q).2.2 - level false < 1
      rw [h0]
      linarith
  have hR : ∀ z ∈ (G.figure.map (squeeze true)).1, ∀ q ∈ unitSquare, z.1 ≠ W.plaque c q := by
    rintro _ ⟨z, hz, rfl⟩ q hq e
    have h3 := (G.mem_openSquare_and_mem_Icc_of_mem_support
      (G.fst_mem_support_of_mem_figure hz)).2.1
    have h4 := hlow q hq
    rw [← e] at h4
    have h5 : (level true + z.1.2.2) / 2 < 1 / 2 := h4
    rw [show level true = 1 by simp [level]] at h5
    linarith
  obtain ⟨F', c', her, h1, h2⟩ := h.exists_of_map_union
    ((contDiff_squeeze false).differentiable (by simp)) (contDiff_unsqueeze false)
    (unsqueeze_squeeze false) (squeeze_unsqueeze false) (det3_pos_of_fderiv_squeeze false)
    (pos_of_fderiv_squeeze false) hS.1 hS.2 hcube hR
  exact ⟨F', c', her, h1, h2⟩

/-- A mark of a stack above the middle plane is a mark of the upper diagram: if the stack `H`
of `F` below `G` is the diagram `W` with a mark erased, and the square of the mark lies above
the height `1 / 2`, then `G` is a diagram `G'` with a mark erased, and `W` is a stack of `F`
below `G'`. -/
theorem IsStack.exists_isErasure_upper {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {H W : Diagram A E} (hS : F.IsStack G H) {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (h : W.IsErasure c x₀ x₁ H) (hup : ∀ q ∈ unitSquare, 1 / 2 < (W.plaque c q).2.2) :
    ∃ (G' : Diagram B E) (c' : Fin G'.graph.coupons),
      G'.IsErasure c' x₀ x₁ G ∧ F.IsStack G' W := by
  have hcube : ∀ q ∈ unitSquare, W.plaque c q ∈ squeeze true '' openCube := by
    intro q hq
    have hp := W.plaque_mem_openCube c q hq
    have hl := hup q hq
    have h0 : level true = 1 := by simp [level]
    refine ⟨unsqueeze true (W.plaque c q), ⟨hp.1, ?_, ?_⟩, squeeze_unsqueeze true _⟩
    · show 0 < 2 * (W.plaque c q).2.2 - level true
      rw [h0]
      linarith
    · show 2 * (W.plaque c q).2.2 - level true < 1
      rw [h0]
      linarith [hp.2.2]
  have hR : ∀ z ∈ (F.figure.map (squeeze false)).1, ∀ q ∈ unitSquare, z.1 ≠ W.plaque c q := by
    rintro _ ⟨z, hz, rfl⟩ q hq e
    have h3 := (F.mem_openSquare_and_mem_Icc_of_mem_support
      (F.fst_mem_support_of_mem_figure hz)).2.2
    have h4 := hup q hq
    rw [← e] at h4
    have h5 : 1 / 2 < (level false + z.1.2.2) / 2 := h4
    rw [show level false = 0 by simp [level]] at h5
    linarith
  obtain ⟨G', c', her, h1, h2⟩ := h.exists_of_map_union
    ((contDiff_squeeze true).differentiable (by simp)) (contDiff_unsqueeze true)
    (unsqueeze_squeeze true) (squeeze_unsqueeze true) (det3_pos_of_fderiv_squeeze true)
    (pos_of_fderiv_squeeze true) (hS.1.trans (union_comm _ _)) (hS.2.trans (union_comm _ _))
    hcube hR
  exact ⟨G', c', her, h1.trans (union_comm _ _), h2.trans (union_comm _ _)⟩

/-! ### Juxtapositions -/

/-- The map of space given by the inverse of a block undoes the map given by the block. -/
theorem tube_inv_tube {m : Block} (hm : m.det ≠ 0) (p : ℝ × ℝ × ℝ) :
    Block.tube (fun _ => m.inv) (Block.tube (fun _ => m) p) = p := by
  simp only [Block.tube, Prod.mk.eta, Block.app_inv_app hm]

/-- The map of space given by a block undoes the map given by the inverse of the block. -/
theorem tube_tube_inv {m : Block} (hm : m.det ≠ 0) (p : ℝ × ℝ × ℝ) :
    Block.tube (fun _ => m) (Block.tube (fun _ => m.inv) p) = p := by
  simp only [Block.tube, Prod.mk.eta, Block.app_app_inv hm]

/-- A mark of a union of two diagrams moved by blocks, over the image of the first block: if
the figure of `H` is the union of the figures of `F` and `G` moved by the blocks `m` and `m'`,
`H` is the diagram `W` with a mark erased, and the square of the mark lies over the image of
the open square under `m` and not over its image under `m'`, then `F` is a diagram `F'` with a
mark erased, and the figure of `W` is the union of the figures of `F'` and `G` moved by `m` and
`m'`. -/
theorem IsErasure.exists_of_tube_union {A₁ B₁ X Y : Boundary C} {F : Diagram A B}
    {G : Diagram A₁ B₁} {H W : Diagram X Y} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (h : W.IsErasure c x₀ x₁ H) {m m' : Block} (hm : 0 < m.det)
    (hH : H.figure = F.figure.map (Block.tube fun _ => m) ⊔
      G.figure.map (Block.tube fun _ => m'))
    (hin : ∀ q ∈ unitSquare, ∃ p ∈ openSquare,
      m.app p = ((W.plaque c q).1, (W.plaque c q).2.1))
    (hne : ∀ p ∈ openSquare, ∀ q ∈ unitSquare,
      m'.app p ≠ ((W.plaque c q).1, (W.plaque c q).2.1)) :
    ∃ (F' : Diagram A B) (c' : Fin F'.graph.coupons), F'.IsErasure c' x₀ x₁ F ∧
      W.figure = F'.figure.map (Block.tube fun _ => m) ⊔
        G.figure.map (Block.tube fun _ => m') := by
  have hcube : ∀ q ∈ unitSquare, W.plaque c q ∈ (Block.tube fun _ => m) '' openCube := by
    intro q hq
    obtain ⟨p, hp, e⟩ := hin q hq
    refine ⟨(p.1, p.2, (W.plaque c q).2.2), ⟨hp, (W.plaque_mem_openCube c q hq).2⟩, ?_⟩
    have e1 : (m.app p).1 = (W.plaque c q).1 := congrArg Prod.fst e
    have e2 : (m.app p).2 = (W.plaque c q).2.1 := congrArg Prod.snd e
    exact Prod.ext e1 (Prod.ext e2 rfl)
  have hR : ∀ z ∈ (G.figure.map (Block.tube fun _ => m')).1, ∀ q ∈ unitSquare,
      z.1 ≠ W.plaque c q := by
    rintro _ ⟨z, hz, rfl⟩ q hq e
    refine hne _ (G.fst_mem_openSquare_of_mem_support (G.fst_mem_support_of_mem_figure hz))
      q hq ?_
    exact Prod.ext (congrArg (fun w : ℝ × ℝ × ℝ => w.1) e)
      (congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) e)
  obtain ⟨F', c', her, h1, h2⟩ := h.exists_of_map_union
    ((Block.contDiff_tube_const m).differentiable (by simp)) (Block.contDiff_tube_const m.inv)
    (tube_inv_tube hm.ne') (tube_tube_inv hm.ne')
    (fun p u v w huvw => by
      rw [Block.fderiv_tube_const, Block.fderiv_tube_const, Block.fderiv_tube_const,
        Block.det3_linTube] at huvw
      exact (mul_pos_iff_of_pos_left hm).1 huvw)
    (fun p v hv => by
      rw [Block.fderiv_tube_const] at hv
      exact hv)
    (congrArg Prod.fst hH) (congrArg Prod.snd hH) hcube hR
  exact ⟨F', c', her, Prod.ext h1 h2⟩

/-- A mark of a juxtaposition in the first half of the cube is a mark of the first diagram: if
the juxtaposition `H` of `F` and `G` is the diagram `W` with a mark erased, and the square of
the mark lies in the half `y < 1 / 2` of the cube, then `F` is a diagram `F'` with a mark
erased, and `W` is a juxtaposition of `F'` and `G`. -/
theorem IsTensor.exists_isErasure_left {F : Diagram A B} {G : Diagram A' B'}
    {H W : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (h : W.IsErasure c x₀ x₁ H)
    (hl : ∀ q ∈ unitSquare, (W.plaque c q).2.1 < 1 / 2) :
    ∃ (F' : Diagram A B) (c' : Fin F'.graph.coupons),
      F'.IsErasure c' x₀ x₁ F ∧ F'.IsTensor G W := by
  refine h.exists_of_tube_union (m := Block.lHalf) (m' := Block.rHalf)
    (by simp [Block.lHalf]) hT ?_ ?_
  · intro q hq
    have hp := (W.plaque_mem_openCube c q hq).1
    have h1 := hl q hq
    refine ⟨((W.plaque c q).1, 2 * (W.plaque c q).2.1), ⟨hp.1, ?_, ?_⟩, ?_⟩
    · show 0 < 2 * (W.plaque c q).2.1
      linarith [hp.2.1]
    · show 2 * (W.plaque c q).2.1 < 1
      linarith
    · rw [Block.lHalf, Block.app_rect]
      refine Prod.ext ?_ ?_
      · show 0 + 1 * (W.plaque c q).1 = (W.plaque c q).1
        ring
      · show 0 + 1 / 2 * (2 * (W.plaque c q).2.1) = (W.plaque c q).2.1
        ring
  · intro p hp q hq e
    have h1 := hl q hq
    have h2 : (Block.rHalf.app p).2 = (W.plaque c q).2.1 := congrArg Prod.snd e
    rw [Block.rHalf, Block.app_rect] at h2
    have h3 : 1 / 2 + 1 / 2 * p.2 = (W.plaque c q).2.1 := h2
    linarith [hp.2.1]

/-- A mark of a juxtaposition in the second half of the cube is a mark of the second diagram:
if the juxtaposition `H` of `F` and `G` is the diagram `W` with a mark erased, and the square of
the mark lies in the half `y > 1 / 2` of the cube, then `G` is a diagram `G'` with a mark
erased, and `W` is a juxtaposition of `F` and `G'`. -/
theorem IsTensor.exists_isErasure_right {F : Diagram A B} {G : Diagram A' B'}
    {H W : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (h : W.IsErasure c x₀ x₁ H)
    (hr : ∀ q ∈ unitSquare, 1 / 2 < (W.plaque c q).2.1) :
    ∃ (G' : Diagram A' B') (c' : Fin G'.graph.coupons),
      G'.IsErasure c' x₀ x₁ G ∧ F.IsTensor G' W := by
  obtain ⟨G', c', her, hW⟩ := h.exists_of_tube_union (m := Block.rHalf) (m' := Block.lHalf)
    (F := G) (G := F) (by simp [Block.rHalf]) (hT.trans (sup_comm _ _)) (by
      intro q hq
      have hp := (W.plaque_mem_openCube c q hq).1
      have h1 := hr q hq
      refine ⟨((W.plaque c q).1, 2 * (W.plaque c q).2.1 - 1), ⟨hp.1, ?_, ?_⟩, ?_⟩
      · show 0 < 2 * (W.plaque c q).2.1 - 1
        linarith
      · show 2 * (W.plaque c q).2.1 - 1 < 1
        linarith [hp.2.2]
      · rw [Block.rHalf, Block.app_rect]
        refine Prod.ext ?_ ?_
        · show 0 + 1 * (W.plaque c q).1 = (W.plaque c q).1
          ring
        · show 1 / 2 + 1 / 2 * (2 * (W.plaque c q).2.1 - 1) = (W.plaque c q).2.1
          ring) (by
      intro p hp q hq e
      have h1 := hr q hq
      have h2 : (Block.lHalf.app p).2 = (W.plaque c q).2.1 := congrArg Prod.snd e
      rw [Block.lHalf, Block.app_rect] at h2
      have h3 : 0 + 1 / 2 * p.2 = (W.plaque c q).2.1 := h2
      linarith [hp.2.2])
  exact ⟨G', c', her, hW.trans (sup_comm _ _)⟩

end Diagram

end RibbonGraphB
