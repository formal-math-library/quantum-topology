/-
Every diagram of a Kirby tangle draws one.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.KirbyDrawing.Planar
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDirections
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnErased

/-!
# Kirby tangles of diagrams

Every diagram with compatible directions draws a Kirby tangle, which is vertical near its ends.

## Main results

* `StatementNotions.DrawsClass.exists_draws`.
-/

open CategoryTheory MonoidalCategory Kirby Metric Set TangleB StatementNotions.KirbyDrawing
open scoped ContDiff

noncomputable section

namespace StatementNotions

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ}

theorem range_fin_append {α : Type*} (f : Fin m₁ → α) (g : Fin m₂ → α) :
    range (Fin.append f g) = range f ∪ range g := by
  refine Subset.antisymm (range_subset_iff.2 fun i => ?_) (union_subset ?_ ?_)
  · induction i using Fin.addCases <;> simp
  · exact range_subset_iff.2 fun i => ⟨_, Fin.append_left f g i⟩
  · exact range_subset_iff.2 fun i => ⟨_, Fin.append_right f g i⟩

/-! ### Spanning disks -/

section Disks

variable {Δ : Fin m → ℂ → ℝ × ℝ × ℝ} {Δ₁ : Fin m₁ → ℂ → ℝ × ℝ × ℝ} {Δ₂ : Fin m₂ → ℂ → ℝ × ℝ × ℝ}
  {T : TangleB a c} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}

theorem AreSpanningDisks.of_orientedCarrier_eq (h : AreSpanningDisks T₁ Δ)
    (hw : T₁.width = T₂.width) (hh : T₁.height = T₂.height)
    (hT : T₁.orientedCarrier = T₂.orientedCarrier) : AreSpanningDisks T₂ Δ := by
  unfold AreSpanningDisks at *
  rwa [← hw, ← hh, ← hT]

/-- Spanning disks in a rescaled box. -/
theorem AreSpanningDisks.rescale (h : AreSpanningDisks T Δ) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    AreSpanningDisks (T.rescale f g hf hg hf0 hg0) fun i w =>
      (f (Δ i w).1, (Δ i w).2.1, g (Δ i w).2.2) := by
  have hΔ := fun i => (h.1 i).differentiable (by simp)
  have hfd := hf.1.differentiable (by simp)
  have hgd := hg.1.differentiable (by simp)
  have key : ∀ {x y : ℝ × ℝ × ℝ}, (f x.1, x.2.1, g x.2.2) = (f y.1, y.2.1, g y.2.2) → x = y := by
    intro x y e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (hf.strictMono.injective e.1)
      (Prod.ext e.2.1 (hg.strictMono.injective e.2.2))
  have key' : ∀ (p : ℝ × ℝ × ℝ) {x y : ℝ × ℝ × ℝ}, (deriv f p.1 * x.1, x.2.1,
      deriv g p.2.2 * x.2.2) = (deriv f p.1 * y.1, y.2.1, deriv g p.2.2 * y.2.2) → x = y := by
    intro p x y e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (mul_left_cancel₀ (hf.deriv_pos _).ne' e.1)
      (Prod.ext e.2.1 (mul_left_cancel₀ (hg.deriv_pos _).ne' e.2.2))
  refine ⟨fun i => ?_, fun i j w hw w' hw' e => h.2.1 i j w hw w' hw' (key e),
    fun i w hw => ⟨fun u u' e => ?_, ?_⟩, fun i w hw v hv => ?_⟩
  · exact (hf.1.comp (h.1 i).fst).prodMk ((h.1 i).snd.fst.prodMk (hg.1.comp (h.1 i).snd.snd))
  · rw [fderiv_rescaled hfd hgd (hΔ i), fderiv_rescaled hfd hgd (hΔ i)] at e
    exact (h.2.2.1 i w hw).1 (key' _ e)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (h.2.2.1 i w hw).2
    exact ⟨hf0 ▸ hf.strictMono h1, hf.strictMono h2, h3, h4, hg0 ▸ hg.strictMono h5,
      hg.strictMono h6⟩
  · rw [orientedCarrier_rescale] at hv
    obtain ⟨⟨p, v'⟩, hq, e⟩ := hv
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain rfl := key e1
    obtain ⟨h1, h2⟩ := h.2.2.2 i w hw v' hq
    refine ⟨h1, ?_⟩
    rintro ⟨u, e⟩
    rw [fderiv_rescaled hfd hgd (hΔ i)] at e
    exact h2 ⟨u, key' _ e⟩

/-- Spanning disks of two tangles in boxes that do not overlap. -/
theorem AreSpanningDisks.append (h₁ : AreSpanningDisks T₁ Δ₁) (h₂ : AreSpanningDisks T₂ Δ₂)
    {d : ℝ × ℝ × ℝ}
    (hT : T.orientedCarrier = T₁.orientedCarrier ∪ (fun q => (q.1 + d, q.2)) '' T₂.orientedCarrier)
    (hb₁ : ∀ p ∈ openBox T₁.width T₁.height, p ∈ openBox T.width T.height ∧
      ∀ q ∈ T₂.orientedCarrier, p ≠ q.1 + d)
    (hb₂ : ∀ p ∈ openBox T₂.width T₂.height, p + d ∈ openBox T.width T.height ∧
      p + d ∉ openBox T₁.width T₁.height ∧ ∀ q ∈ T₁.orientedCarrier, p + d ≠ q.1) :
    AreSpanningDisks T (Fin.append Δ₁ fun i w => Δ₂ i w + d) := by
  refine ⟨fun i => ?_, fun i j w hw w' hw' e => ?_, fun i w hw => ?_, fun i w hw v hv => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h₁.1 i
    | right i => simpa using (h₂.1 i).add contDiff_const
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        obtain ⟨rfl, hw⟩ := h₁.2.1 i j w hw w' hw' (by simpa using e)
        exact ⟨rfl, hw⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact absurd (e ▸ (h₁.2.2.1 i w hw).2) (hb₂ _ (h₂.2.2.1 j w' hw').2).2.1
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact absurd (e ▸ (h₁.2.2.1 j w' hw').2) (hb₂ _ (h₂.2.2.1 i w hw).2).2.1
      | right j =>
        obtain ⟨rfl, hw⟩ := h₂.2.1 i j w hw w' hw' (by simpa using e)
        exact ⟨rfl, hw⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨(h₁.2.2.1 i w hw).1, (hb₁ _ (h₁.2.2.1 i w hw).2).1⟩
    | right i =>
      rw [Fin.append_right, fderiv_add_const]
      exact ⟨(h₂.2.2.1 i w hw).1, (hb₂ _ (h₂.2.2.1 i w hw).2).1⟩
  · rw [hT] at hv
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hv ⊢
      obtain hv | ⟨q, hq, e⟩ := hv
      · exact h₁.2.2.2 i w hw v hv
      · exact absurd (Prod.mk.inj e).1.symm ((hb₁ _ (h₁.2.2.1 i w hw).2).2 q hq)
    | right i =>
      rw [Fin.append_right] at hv ⊢
      rw [fderiv_add_const]
      obtain hv | ⟨q, hq, e⟩ := hv
      · exact absurd rfl ((hb₂ _ (h₂.2.2.1 i w hw).2).2.2 _ hv)
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact h₂.2.2.2 i w hw _ (add_right_cancel e1 ▸ hq)

end Disks

/-! ### The pieces and their composites -/

/-- The diagram `D` draws a Kirby tangle with vertical ends that has the class `F` without its
dots. -/
def DrawsVertical {p q : ℕ} (D : KirbyDiagram p q) {v w : FT} (F : v ⟶ w) : Prop :=
  ∃ (a c m : ℕ) (K : KirbyTangle a c m), Draws D K ∧ K.toTangleB.HasVerticalEnds ∧
    FT.IsMember F K.eraseDots

/-- An elementary diagram without dotted unknots draws the class of its framed tangle. -/
theorem DrawsVertical.of_piece {p q : ℕ} {D : KirbyDiagram p q} {T : FramedTangleB a c}
    (h : ∀ {K : KirbyTangle a c 0}, K.toFramedTangleB = T → Draws D K) (hb : T.IsBlackboard)
    (hv : T.toTangleB.HasVerticalEnds) {v w : FT} {F : v ⟶ w} (hF : FT.IsMember F T) :
    DrawsVertical D F := by
  let K : KirbyTangle a c 0 := .ofDisks T (fun i => i.elim0) hb
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact ⟨a, c, 0, K, h rfl, hv, isMember_eraseDots (K := K) hF⟩

namespace KirbyTangle

variable (K : KirbyTangle a c m)

/-- The image of a Kirby tangle under a rescaling of the box. -/
def rescale {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) : KirbyTangle a c m :=
  .ofDisks (K.toFramedTangleB.rescale f g hf hg hf0 hg0)
    (fun i w => (f (K.disk i w).1, (K.disk i w).2.1, g (K.disk i w).2.2))
    (K.isBlackboard.rescale hf hg hf0 hg0) (K.areSpanningDisks.rescale hf hg hf0 hg0)

theorem isRescaling_rescale {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : K.IsRescaling (K.rescale hf hg hf0 hg0) :=
  ⟨f, g, ⟨hf, hg, hf0, rfl, hg0, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- A change of the parametrisation of a Kirby tangle. -/
def reparam {T : FramedTangleB a c} (h : K.toFramedTangleB.IsReparam T) : KirbyTangle a c m :=
  .ofDisks T K.disk (K.isBlackboard.of_isReparam h) (K.areSpanningDisks.of_orientedCarrier_eq
    h.toTangleB.width_eq h.toTangleB.height_eq h.toTangleB.orientedCarrier_eq.symm)

variable {K} {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂} {T : FramedTangleB a c}

/-- The Kirby tangle `K₂` on top of `K₁`. -/
def stack (h : K₂.toFramedTangleB.IsProduct K₁.toFramedTangleB T) : KirbyTangle a c (m₁ + m₂) where
  toFramedTangleB := T
  source := endSet T.toTangleB false
  target := endSet T.toTangleB true
  disk := Fin.append K₁.disk fun i w => K₂.disk i w + (0, 0, K₁.height)
  card_source_add_card_target := card_endSet_add_card_endSet _
  arc_end_mem := arc_end_mem_endSet _
  isBlackboard := h.isBlackboard K₂.isBlackboard K₁.isBlackboard
  areSpanningDisks := by
    obtain ⟨h1, h2, h3, -, h5⟩ := h.1
    have p₁ := K₁.height_pos
    have p₂ := K₂.height_pos
    refine K₁.areSpanningDisks.append K₂.areSpanningDisks h5 (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
      refine ⟨⟨q1, by linarith, q3, q4, q5, by linarith⟩, ?_⟩
      rintro q hq rfl
      have := (K₂.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
      have q6' : q.1.2.2 + K₁.height < K₁.height := q6
      linarith
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
      have e1 : (p + (0, 0, K₁.height)).1 = p.1 := add_zero _
      have e2 : (p + (0, 0, K₁.height)).2.1 = p.2.1 := add_zero _
      have e3 : (p + (0, 0, K₁.height)).2.2 = p.2.2 + K₁.height := rfl
      refine ⟨⟨by rwa [e1], by rw [e1]; linarith, by rwa [e2], by rwa [e2], by rw [e3]; linarith,
        by rw [e3]; linarith⟩, fun h => ?_, fun q hq e => ?_⟩
      · have := h.2.2.2.2.2
        rw [e3] at this
        linarith
      · have := (K₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
        rw [← e, e3] at this
        linarith

theorem range_disk_stack (h : K₂.toFramedTangleB.IsProduct K₁.toFramedTangleB T) :
    range (stack h).disk =
      range K₁.disk ∪ (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk := by
  rw [← range_comp]
  exact range_fin_append K₁.disk fun i w => K₂.disk i w + (0, 0, K₁.height)

/-- The Kirby tangle `K₁` with `K₂` on its right. -/
def juxtapose (h : K₁.toFramedTangleB.IsTensor K₂.toFramedTangleB T) :
    KirbyTangle a c (m₁ + m₂) where
  toFramedTangleB := T
  source := endSet T.toTangleB false
  target := endSet T.toTangleB true
  disk := Fin.append K₁.disk fun i w => K₂.disk i w + (K₁.width, 0, 0)
  card_source_add_card_target := card_endSet_add_card_endSet _
  arc_end_mem := arc_end_mem_endSet _
  isBlackboard := by
    have h₁ := FramedTangleB.isBlackboard_iff_forall_mem_framing.1 K₁.isBlackboard
    have h₂ := FramedTangleB.isBlackboard_iff_forall_mem_framing.1 K₂.isBlackboard
    rw [FramedTangleB.isBlackboard_iff_forall_mem_framing, h.2]
    rintro q (hq | ⟨q', hq', rfl⟩)
    · exact h₁ q hq
    · exact h₂ q' hq'
  areSpanningDisks := by
    obtain ⟨h1, h2, h3, h5⟩ := h.1
    have p₁ := K₁.width_pos
    have p₂ := K₂.width_pos
    refine K₁.areSpanningDisks.append K₂.areSpanningDisks h5 (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
      refine ⟨⟨q1, by linarith, q3, q4, q5, by linarith⟩, ?_⟩
      rintro q hq rfl
      have := (K₂.fst_mem_Ioo_of_mem_orientedCarrier hq).1
      have q2' : q.1.1 + K₁.width < K₁.width := q2
      linarith
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
      have e1 : (p + (K₁.width, 0, 0)).1 = p.1 + K₁.width := rfl
      have e2 : (p + (K₁.width, 0, 0)).2 = p.2 := add_zero _
      refine ⟨⟨by rw [e1]; linarith, by rw [e1]; linarith, by rwa [e2], by rwa [e2], by rwa [e2],
        by rw [e2]; linarith⟩, fun h => ?_, fun q hq e => ?_⟩
      · have := h.2.1
        rw [e1] at this
        linarith
      · have := (K₁.fst_mem_Ioo_of_mem_orientedCarrier hq).2
        rw [← e, e1] at this
        linarith

theorem range_disk_juxtapose (h : K₁.toFramedTangleB.IsTensor K₂.toFramedTangleB T) :
    range (juxtapose h).disk =
      range K₁.disk ∪ (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk := by
  rw [← range_comp]
  exact range_fin_append K₁.disk fun i w => K₂.disk i w + (K₁.width, 0, 0)

end KirbyTangle

/-- Drawn Kirby tangles with matching directions can be stacked. -/
theorem DrawsVertical.comp {p q r : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram q r} {u v w : FT}
    {F : u ⟶ v} {G : v ⟶ w} (hD : DrawsVertical D F) (hE : DrawsVertical E G) :
    DrawsVertical (D.comp E) (F ≫ G) := by
  obtain ⟨a₁, c₁, m₁, K₁, hK₁, hv₁, hF⟩ := hD
  obtain ⟨a₂, c₂, m₂, K₂, hK₂, hv₂, hG⟩ := hE
  -- the width of the upper tangle is rescaled so that the end points match
  obtain ⟨f, hf, hf0, hfw, hm⟩ := exists_isIncrDiffeo_ends_match K₂.toTangleB K₁.toTangleB
    (hG.1.1.trans hF.1.2.symm)
  set R := K₂.rescale hf isIncrDiffeo_id hf0 rfl
  have hR : K₂.IsRescaling R := K₂.isRescaling_rescale hf isIncrDiffeo_id hf0 rfl
  have hRv : R.toTangleB.HasVerticalEnds := hv₂.rescale hf isIncrDiffeo_id hf0 rfl
  have hend : ∀ (x' : ℝ) (s : Bool),
      (∃ i, R.arc i (if s = false then 0 else 1) = (x', 0, 0)) ↔
        ∃ i, K₁.arc i (if s = true then 0 else 1) = (x', 0, K₁.height) := by
    intro x' s
    obtain ⟨x, rfl⟩ := hf.surjective x'
    rw [← hm x s]
    refine exists_congr fun i => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (hf.strictMono.injective e1) e2
    · exact congrArg (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, p.2.2)) e
  -- both are reparametrised so that their ends are straight
  obtain ⟨S₂, hS₂, hs₂, hvS₂, hbS₂, hi₂⟩ :=
    R.exists_isReparam_hasStraightEnds hRv R.isBlackboard.hasBlackboardEnds
  obtain ⟨S₁, hS₁, hs₁, hvS₁, hbS₁, hi₁⟩ :=
    K₁.exists_isReparam_hasStraightEnds hv₁ K₁.isBlackboard.hasBlackboardEnds
  have hh : S₁.height = K₁.height := hS₁.toTangleB.height_eq.symm
  have hw : S₂.width = S₁.width :=
    hS₂.toTangleB.width_eq.symm.trans (hfw.trans hS₁.toTangleB.width_eq)
  have hends := ends_iff_of_hasStraightEnds hs₂ hs₁ hvS₂.deriv_ends hvS₁.deriv_ends
    (fun x => by
      simp only [fun i => (hi₂ i).1, fun i => (hi₁ i).2, hh]
      simpa using hend x false)
    (fun x => by
      simp only [fun i => (hi₂ i).2, fun i => (hi₁ i).1, hh]
      simpa using hend x true)
  -- and they are glued
  obtain ⟨a, c, T, -, -, hP⟩ := FramedTangleB.exists_isProduct hw hends hs₂ hs₁ hbS₂ hbS₁
  have hP' : (R.reparam hS₂).toFramedTangleB.IsProduct (K₁.reparam hS₁).toFramedTangleB T := hP
  have i₁ : K₁.IsPlanarIsotopic (K₁.reparam hS₁) :=
    isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws hK₁) (isRescaling_refl K₁) hS₁ rfl
  have i₂ : K₂.IsPlanarIsotopic (R.reparam hS₂) :=
    isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws hK₂) hR hS₂ rfl
  have hd := KirbyTangle.range_disk_stack hP'
  exact ⟨a, c, _, KirbyTangle.stack hP', (hK₁.planarIsotopy i₁).comp (hK₂.planarIsotopy i₂) hP.1 hd
    (hasRegularProjection_of_isProduct (hasRegularProjection_of_isPlanarIsotopic i₁)
      (hasRegularProjection_of_isPlanarIsotopic i₂) hP.1 hd), hP.1.hasVerticalEnds hvS₂ hvS₁,
    isMember_comp (hF.of_freeEndIsotopic i₁.freeEndIsotopic_eraseDots)
      (hG.of_freeEndIsotopic i₂.freeEndIsotopic_eraseDots)
      (KirbyTangle.isProduct_eraseDots hP.1 hd)⟩

/-- Drawn Kirby tangles can be put side by side. -/
theorem DrawsVertical.tensor {p q r s : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram r s}
    {v w v' w' : FT} {F : v ⟶ w} {G : v' ⟶ w'} (hD : DrawsVertical D F) (hE : DrawsVertical E G) :
    DrawsVertical (D.tensor E) (F ⊗ₘ G) := by
  obtain ⟨a₁, c₁, m₁, K₁, hK₁, hv₁, hF⟩ := hD
  obtain ⟨a₂, c₂, m₂, K₂, hK₂, hv₂, hG⟩ := hE
  -- the height of the right tangle is rescaled
  have hr : 0 < K₁.height / K₂.height := div_pos K₁.height_pos K₂.height_pos
  have hg := FramedTangleB.isIncrDiffeo_const_mul hr
  have hg0 : K₁.height / K₂.height * 0 = 0 := mul_zero _
  have hR := K₂.isRescaling_rescale isIncrDiffeo_id hg rfl hg0
  have hh : K₁.height = (K₂.rescale isIncrDiffeo_id hg rfl hg0).height :=
    (div_mul_cancel₀ _ K₂.height_pos.ne').symm
  have hP := FramedTangleB.isTensor_tensor K₁.toFramedTangleB
    (K₂.rescale isIncrDiffeo_id hg rfl hg0).toFramedTangleB hh
  have hd := KirbyTangle.range_disk_juxtapose hP
  have h₂ := hasRegularProjection_of_draws hK₂
  exact ⟨_, _, _, KirbyTangle.juxtapose hP, hK₁.tensor
    (hK₂.planarIsotopy (isPlanarIsotopic_of_isReparam h₂ hR (.refl _) rfl)) hP.1 hd
      (hasRegularProjection_of_isTensor (hasRegularProjection_of_draws hK₁)
        (hasRegularProjection_of_isRescaling h₂ hR) hP.1 hd),
    tensor_hasVerticalEnds hh hv₁ (hv₂.rescale isIncrDiffeo_id hg rfl hg0), isMember_tensor hF
      (hG.of_freeEndIsotopic hR.freeEndIsotopic_eraseDots)
      (KirbyTangle.isTensor_eraseDots hP.1 hd)⟩

/-- The strands through the disk of one dotted unknot are drawn for each class of encircled
strands. -/
theorem DrawsVertical.ring {v : List Bool} {F : FT.of v ⟶ FT.of v}
    (h : DrawsClass (KirbyDiagram.meridianCircle v.length) F) :
    DrawsVertical (KirbyDiagram.ring v.length) F := by
  obtain ⟨r, hr⟩ := (drawsClass_meridianCircle v).exists_isMember_reverse h
    (isMember_eraseDots_ring v)
  exact ⟨_, _, _, KirbyTangle.ring v (!r 0), .ring v _, strands_hasVerticalEnds _,
    hr.of_freeEndIsotopic
      (isReparam_reverse_eraseDots_ring v r).fixedEndIsotopic.isotopic.freeEndIsotopic⟩

/-- Parallel strands are drawn. -/
theorem DrawsVertical.strands (v : List Bool) :
    DrawsVertical (KirbyDiagram.id v.length) (𝟙 (FT.of v)) :=
  .of_piece (.id v) (FramedTangleB.strands_isBlackboard v) (strands_hasVerticalEnds v)
    (FramedHom.isClassOf_mk _ (FramedTangleB.strands_hasEnds v))

/-- Crossings of bundles are drawn as composites of crossings of two strands. -/
theorem DrawsVertical.bundleCrossing (o : Bool) (v w : List Bool) :
    DrawsVertical (KirbyDiagram.bundleCrossing o v.length w.length) (FT.braid o v w) := by
  have hX (s t : Bool) : DrawsVertical (KirbyDiagram.bundleCrossing o 1 1) (FT.braid o [s] [t]) := by
    rw [FT.braid_singleton]
    exact .of_piece (.crossing o (!s) (!t)) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      (hasVerticalEnds_of_isUpright (isUpright_crossing_arc o (!s) (!t)))
      (FramedHom.isClassOf_mk _ _)
  obtain ⟨a, c, m, K, hK, h⟩ := simpleCrossings_induction (P := DrawsVertical) .strands .comp
    .tensor hX (v := v) (w := w) rfl rfl
  rw [FT.braidedOf_braiding_hom] at h
  exact ⟨a, c, m, K, .bundleCrossing o _ _ hK, h⟩

/-- **Every class that a diagram draws without its dots is that of a drawn Kirby tangle.** -/
theorem DrawsClass.exists_draws {p q : ℕ} {D : KirbyDiagram p q} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) : DrawsVertical D F := by
  induction h with
  | id v => exact .strands v
  | crossing v w => exact .bundleCrossing true v w
  | crossingInv v w => exact .bundleCrossing false w v
  | cup s =>
    exact .of_piece (.cup s) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      (hasVerticalEnds_of_isUpright (isUpright_cup_arc s)) (FramedHom.isClassOf_mk _ _)
  | cap s =>
    exact .of_piece (.cap s) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      (hasVerticalEnds_of_isUpright (isUpright_cap_arc s)) (FramedHom.isClassOf_mk _ _)
  | ring h _ =>
    obtain ⟨rfl, rfl⟩ := hasDirections_meridianCircle h.hasDirections
    exact .ring h
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

end StatementNotions

end
