/-
Relations between compact metric spaces all of whose singular points are modelled on a map.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.BallToBall.Patch
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Removing singular values from a relation

* `TopologicalFour.BallToBall.IsState`: a closed relation, onto both sides, fixed over closed
  sets, whose countably many singular points of either side have models.
* `TopologicalFour.BallToBall.IsState.exists_step`: one value with a big preimage is removed.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace TopologicalFour.BallToBall

variable {E : Type*} [NormedAddCommGroup E] {f : E → E}

/-- The image of an open piece under a map injective on a compact set, when the image of a larger
piece is open. -/
theorem isOpen_image_of_subset {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    {g : α → β} {M W O : Set α} (hM : IsCompact M) (hg : ContinuousOn g M) (hinj : InjOn g M)
    (hW : IsOpen (g '' W)) (hWM : W ⊆ M) (hOW : O ⊆ W) (hO : IsClosed (M \ O)) :
    IsOpen (g '' O) := by
  have : g '' O = g '' W \ g '' (M \ O) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem g (hOW hx), ?_⟩
      rintro ⟨x', ⟨hx'M, hx'O⟩, e⟩
      exact hx'O (hinj hx'M (hWM (hOW hx)) e ▸ hx)
    · rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
      refine mem_image_of_mem g ?_
      by_contra hxO
      exact hn (mem_image_of_mem g ⟨hWM hx, hxO⟩)
  rw [this]
  exact hW.sdiff ((hM.of_isClosed_subset hO sdiff_subset).image_of_continuousOn
    (hg.mono sdiff_subset)).isClosed

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- An open part of a model's source has open image. -/
theorem IsModel.isOpen_image_source {Γ : Set (X × Y)} {y : Y} {z : E} {r : ℝ} {a : E → X}
    {c : E → Y} (h : IsModel f Γ y z r a c) (hf : IsBallMap f) {O : Set E} (hO : IsOpen O)
    (hO' : O ⊆ over f (ball z r)) : IsOpen (a '' O) :=
  isOpen_image_of_subset (hf.isCompact_over isClosed_closedBall) h.continuousOn_a h.injOn_a
    h.isOpen_a (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)) hO'
    ((hf.isCompact_over isClosed_closedBall).isClosed.sdiff hO)

/-- An open part of a model's target has open image. -/
theorem IsModel.isOpen_image_target {Γ : Set (X × Y)} {y : Y} {z : E} {r : ℝ} {a : E → X}
    {c : E → Y} (h : IsModel f Γ y z r a c) {O : Set E} (hO : IsOpen O) (hO' : O ⊆ ball z r) :
    IsOpen (c '' O) :=
  isOpen_image_of_subset (isCompact_closedBall z r) h.continuousOn_c h.injOn_c h.isOpen_c
    ball_subset_closedBall hO' (isClosed_closedBall.sdiff hO)

/-- A model restricts to smaller radii. -/
theorem IsModel.mono {Γ : Set (X × Y)} {y : Y} {z : E} {r : ℝ} {a : E → X} {c : E → Y}
    (h : IsModel f Γ y z r a c) (hf : IsBallMap f) {r' : ℝ} (hr : 0 < r') (hle : r' ≤ r) :
    IsModel f Γ y z r' a c := by
  have hsub : closedBall z r' ⊆ closedBall z r := closedBall_subset_closedBall hle
  have hov : over f (closedBall z r') ⊆ over f (closedBall z r) :=
    inter_subset_inter_right _ (preimage_mono hsub)
  have hball : ball z r' ⊆ ball (0 : E) 1 :=
    (ball_subset_closedBall.trans hsub).trans h.subset
  exact
    { pos := hr
      mem_singular := h.mem_singular
      subset := hsub.trans h.subset
      continuousOn_a := h.continuousOn_a.mono hov
      injOn_a := h.injOn_a.mono hov
      isOpen_a := h.isOpen_image_source hf (hf.isOpen_over isOpen_ball hball)
        (inter_subset_inter_right _ (preimage_mono (ball_subset_ball hle)))
      continuousOn_c := h.continuousOn_c.mono hsub
      injOn_c := h.injOn_c.mono hsub
      isOpen_c := h.isOpen_image_target isOpen_ball (ball_subset_ball hle)
      center := h.center
      mem := fun m hm => h.mem m (hov hm)
      eq_of_mem := fun p hp hside => by
        obtain ⟨m, hm, rfl⟩ := h.eq_of_mem p hp
          (hside.imp (fun h' => image_mono hov h') fun h' => image_mono hsub h')
        refine ⟨m, ?_, rfl⟩
        rcases hside with ⟨m', hm', e⟩ | ⟨q, hq, e⟩
        · rwa [← h.injOn_a (hov hm') hm e]
        · exact ⟨hm.1, show f m ∈ _ by rwa [← h.injOn_c (hsub hq) hm.2 e]⟩ }

/-- A model can be shrunk into any neighbourhood of its value. -/
theorem IsModel.exists_mono {Γ : Set (X × Y)} {y : Y} {z : E} {r : ℝ} {a : E → X} {c : E → Y}
    (h : IsModel f Γ y z r a c) (hf : IsBallMap f) {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∃ r', IsModel f Γ y z r' a c ∧ c '' closedBall z r' ⊆ V := by
  have hmem := h.continuousOn_c z (mem_closedBall_self h.pos.le)
  rw [ContinuousWithinAt, h.center] at hmem
  obtain ⟨s, hs, hsV⟩ := mem_nhdsWithin_iff.1 (hmem hV)
  refine ⟨min r (s / 2), h.mono hf (lt_min h.pos (half_pos hs)) (min_le_left _ _), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_closedBall] at hq
  refine hsV ⟨mem_ball.2 (hq.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hs))), ?_⟩
  exact mem_closedBall.2 (hq.trans (min_le_left _ _))

/-- The values whose preimage under the relation has two points at distance at least `η`. -/
def big (Γ : Set (X × Y)) (η : ℝ) : Set Y :=
  {y | ∃ x x', (x, y) ∈ Γ ∧ (x', y) ∈ Γ ∧ η ≤ dist x x'}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isCompact_big {Γ : Set (X × Y)} (hΓ : IsCompact Γ) (η : ℝ) : IsCompact (big Γ η) := by
  have : big Γ η = (fun w : (X × Y) × (X × Y) => w.1.2) ''
      ((Γ ×ˢ Γ) ∩ {w | w.1.2 = w.2.2 ∧ η ≤ dist w.1.1 w.2.1}) := by
    refine Subset.antisymm (fun y ⟨x, x', h, h', hd⟩ => ⟨((x, y), (x', y)), ⟨⟨h, h'⟩, rfl, hd⟩,
      rfl⟩) ?_
    rintro _ ⟨⟨⟨x, y⟩, ⟨x', y'⟩⟩, ⟨⟨h, h'⟩, he, hd⟩, rfl⟩
    change y = y' at he
    exact ⟨x, x', h, he ▸ h', hd⟩
  rw [this]
  refine ((hΓ.prod hΓ).inter_right ?_).image (continuous_snd.comp continuous_fst)
  exact (isClosed_eq (continuous_snd.comp continuous_fst)
    (continuous_snd.comp continuous_snd)).inter
    (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist
      (continuous_fst.comp continuous_snd)))

/-- What stays fixed: pairs between two closed sets, single on both sides. -/
structure IsFrame (FX : Set X) (FY : Set Y) (P : Set (X × Y)) : Prop where
  isClosed_left : IsClosed FX
  isClosed_right : IsClosed FY
  subset : P ⊆ FX ×ˢ FY
  left_unique : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q
  right_unique : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q

variable (E) in
/-- A closed relation onto both sides which is `P` over the frame and whose countably many
singular points on either side are modelled on maps of the ball. -/
structure IsState (FX : Set X) (FY : Set Y) (P Γ : Set (X × Y)) : Prop where
  isCompact : IsCompact Γ
  exists_right : ∀ x, ∃ y, (x, y) ∈ Γ
  exists_left : ∀ y, ∃ x, (x, y) ∈ Γ
  fixed : ∀ p ∈ Γ, p.1 ∈ FX ∨ p.2 ∈ FY → p ∈ P
  countable_left : {y | ¬ {x | (x, y) ∈ Γ}.Subsingleton}.Countable
  countable_right : {x | ¬ {y | (x, y) ∈ Γ}.Subsingleton}.Countable
  model_left : ∀ y, ¬ {x | (x, y) ∈ Γ}.Subsingleton →
    ∃ (f : E → E) (z : E) (r : ℝ) (a : E → X) (c : E → Y), IsBallMap f ∧ IsModel f Γ y z r a c
  model_right : ∀ x, ¬ {y | (x, y) ∈ Γ}.Subsingleton →
    ∃ (f : E → E) (z : E) (r : ℝ) (a : E → Y) (c : E → X),
      IsBallMap f ∧ IsModel f (Prod.swap ⁻¹' Γ) x z r a c

variable {FX : Set X} {FY : Set Y} {P Γ : Set (X × Y)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem IsFrame.swap (h : IsFrame FX FY P) : IsFrame FY FX (Prod.swap ⁻¹' P) where
  isClosed_left := h.isClosed_right
  isClosed_right := h.isClosed_left
  subset := fun _ hp => ⟨(h.subset hp).2, (h.subset hp).1⟩
  left_unique := fun _ hp _ hq e => Prod.swap_injective (h.right_unique _ hp _ hq e)
  right_unique := fun _ hp _ hq e => Prod.swap_injective (h.left_unique _ hp _ hq e)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem IsState.swap (h : IsState E FX FY P Γ) :
    IsState E FY FX (Prod.swap ⁻¹' P) (Prod.swap ⁻¹' Γ) where
  isCompact := by
    rw [← image_swap_eq_preimage_swap]
    exact h.isCompact.image continuous_swap
  exists_right := h.exists_left
  exists_left := h.exists_right
  fixed := fun p hp hs => h.fixed p.swap hp hs.symm
  countable_left := h.countable_right
  countable_right := h.countable_left
  model_left := h.model_right
  model_right := h.model_left

/-- **One step.**  A value with a big preimage is removed; every pair moves by at most `δ` on the
side of the values, and new images are smaller than `δ`. -/
theorem IsState.exists_step (hP : IsFrame FX FY P) (h : IsState E FX FY P Γ)
    {η : ℝ} (hη : 0 < η) (y : Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Γ', IsState E FX FY P Γ' ∧ (∀ p ∈ Γ', ∃ q ∈ Γ, q.1 = p.1 ∧ dist p.2 q.2 ≤ δ) ∧
      (∀ p ∈ Γ', ∀ q ∈ Γ', p.1 = q.1 → dist p.2 q.2 ≤ δ ∨ (p ∈ Γ ∧ q ∈ Γ)) ∧
      big Γ' η ⊆ big Γ η ∧ y ∉ big Γ' η := by
  by_cases hy : y ∈ big Γ η
  swap
  · exact ⟨Γ, h, fun p hp => ⟨p, hp, rfl, by simpa using hδ.le⟩,
      fun p hp q hq _ => Or.inr ⟨hp, hq⟩, Subset.rfl, hy⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hd⟩ := hy
  have hyns : ¬ {x | (x, y) ∈ Γ}.Subsingleton := fun hs =>
    hη.not_ge (by simpa [hs hx₁ hx₂] using hd)
  have hyF : y ∉ FY := fun hyF => hyns fun x hx x' hx' =>
    congrArg Prod.fst (hP.left_unique _ (h.fixed _ hx (Or.inr hyF)) _
      (h.fixed _ hx' (Or.inr hyF)) rfl)
  obtain ⟨f, z, r₀, a, c, hf, hm₀⟩ := h.model_left y hyns
  obtain ⟨r, hm, hrV⟩ := hm₀.exists_mono hf (inter_mem (hP.isClosed_right.isOpen_compl.mem_nhds hyF)
    (closedBall_mem_nhds y (half_pos hδ)))
  -- the big values inside the model
  set K : Set E := closedBall z r ∩ c ⁻¹' big Γ η
  have hKc : IsClosed K :=
    hm.continuousOn_c.preimage_isClosed_of_isClosed isClosed_closedBall
      (isCompact_big h.isCompact η).isClosed
  have hfib : ∀ q ∈ closedBall z r, ∀ x, (x, c q) ∈ Γ → x ∈ a '' over f {q} := by
    intro q hq x hx
    obtain ⟨m, hm', e⟩ := hm.eq_of_mem _ hx (Or.inr (mem_image_of_mem c hq))
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    exact mem_image_of_mem a ⟨hm'.1, (hm.injOn_c hq hm'.2 e2).symm⟩
  have hKS : K ⊆ singular f := by
    rintro q ⟨hq, x, x', hx, hx', hxx⟩ hs
    obtain ⟨m, hm1, rfl⟩ := hfib q hq x hx
    obtain ⟨m', hm2, rfl⟩ := hfib q hq x' hx'
    rw [hs hm1 hm2, dist_self] at hxx
    exact hη.not_ge hxx
  obtain ⟨B, U, G, g, g', hh, ⟨hBc, hUo, hzU, hUB, hBρ⟩, ⟨hGc, hGsub⟩, hGfr, hGl, hGr, hBreg, hhc,
    hGmodY, hGmodX⟩ := hf.exists_patch hm.mem_singular (half_pos hm.pos) hKc hKS
  have hBz : B ⊆ closedBall z r := fun u hu =>
    closedBall_subset_closedBall (half_le_self hm.pos.le) (hBρ hu).1
  have hUball : U ⊆ ball z r := fun u hu =>
    closedBall_subset_ball (half_lt_self hm.pos) (hBρ (hUB hu)).1
  have hoB : over f B ⊆ over f (closedBall z r) := inter_subset_inter_right _ (preimage_mono hBz)
  have hcU : IsOpen (c '' U) := hm.isOpen_image_target hUo hUball
  have haB : IsClosed (a '' over f B) :=
    ((hf.isCompact_over hBc.isClosed).image_of_continuousOn (hm.continuousOn_a.mono hoB)).isClosed
  have hcB : IsClosed (c '' B) :=
    (hBc.image_of_continuousOn (hm.continuousOn_c.mono hBz)).isClosed
  have hcBF : ∀ q ∈ B, c q ∉ FY ∧ dist (c q) y ≤ δ / 2 := fun q hq =>
    ⟨(hrV (mem_image_of_mem c (hBz hq))).1,
      mem_closedBall.1 (hrV (mem_image_of_mem c (hBz hq))).2⟩
  let T : E × E → X × Y := fun p => (a p.1, c p.2)
  set Γ' : Set (X × Y) := Γ ∩ Prod.snd ⁻¹' (c '' U)ᶜ ∪ T '' G with hΓ'
  -- near the patch only its pairs occur
  have hpatch : ∀ p ∈ Γ', p.1 ∈ a '' over f B ∨ p.2 ∈ c '' B → p ∈ T '' G := by
    rintro p (⟨hp, hpU⟩ | hp) hside
    · obtain ⟨m, hm', rfl⟩ := hm.eq_of_mem p hp
        (hside.imp (fun h' => image_mono hoB h') fun h' => image_mono hBz h')
      have hmB : f m ∈ B := by
        rcases hside with ⟨m', hm'', e⟩ | ⟨q, hq, e⟩
        · rw [← hm.injOn_a (hoB hm'') hm' e]; exact hm''.2
        · rw [← hm.injOn_c (hBz hq) hm'.2 e]; exact hq
      have hmU : f m ∉ U := fun h' => hpU (mem_image_of_mem c h')
      obtain ⟨b, hb⟩ := hGl m ⟨hm'.1, hmB⟩
      obtain rfl : b = f m := hGfr _ hb (Or.inl ⟨hmB, hmU⟩)
      exact ⟨_, hb, rfl⟩
    · exact hp
  have hold : ∀ p ∈ Γ', p.1 ∉ a '' over f B → p ∈ Γ := by
    rintro p (hp | ⟨⟨m, b⟩, hb, rfl⟩) hn
    · exact hp.1
    · exact absurd (mem_image_of_mem a (hGsub _ hb).1) hn
  have hold' : ∀ p ∈ Γ', p.2 ∉ c '' B → p ∈ Γ := by
    rintro p (hp | ⟨⟨m, b⟩, hb, rfl⟩) hn
    · exact hp.1
    · exact absurd (mem_image_of_mem c (hGsub _ hb).2) hn
  have hnew : ∀ m b, (m, b) ∈ G → (a m, c b) ∈ Γ' := fun m b hb =>
    Or.inr (mem_image_of_mem T hb)
  -- preimages and images in the patch
  have hfibY : ∀ y' ∈ c '' B, ∀ x, (x, y') ∈ Γ' → ∃ b ∈ B, y' = c b ∧
      ∃ m, (m, b) ∈ G ∧ x = a m := by
    rintro y' hy' x hx
    obtain ⟨⟨m, b⟩, hb, e⟩ := hpatch _ hx (Or.inr hy')
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨b, (hGsub _ hb).2, e2.symm, m, hb, e1.symm⟩
  have hsingY : ∀ y', y' ∈ c '' B → ¬ {x | (x, y') ∈ Γ'}.Subsingleton →
      ∃ b ∈ B, y' = c b ∧ ¬ {m | (m, b) ∈ G}.Subsingleton := by
    intro y' hy' hns
    obtain ⟨x, hx, x', hx', hne⟩ := not_subsingleton_iff.1 hns
    obtain ⟨b, hb, rfl, m, hmb, rfl⟩ := hfibY y' hy' x hx
    obtain ⟨b', hb', e, m', hmb', rfl⟩ := hfibY _ hy' x' hx'
    obtain rfl := hm.injOn_c (hBz hb') (hBz hb) e.symm
    exact ⟨b', hb', rfl, fun hs => hne (congrArg a (hs hmb hmb'))⟩
  have hsingX : ∀ x ∈ a '' over f B, ¬ {y' | (x, y') ∈ Γ'}.Subsingleton →
      ∃ m ∈ over f B, x = a m ∧ ¬ {b | (m, b) ∈ G}.Subsingleton := by
    intro x hx hns
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := not_subsingleton_iff.1 hns
    obtain ⟨⟨m₁, b₁⟩, hb₁, e₁⟩ := hpatch _ hy₁ (Or.inl hx)
    obtain ⟨⟨m₂, b₂⟩, hb₂, e₂⟩ := hpatch _ hy₂ (Or.inl hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    obtain ⟨e, rfl⟩ := Prod.mk.inj e₂
    obtain rfl : m₂ = m₁ := hm.injOn_a (hoB (hGsub _ hb₂).1) (hoB (hGsub _ hb₁).1) e
    exact ⟨m₂, (hGsub _ hb₁).1, rfl, fun hs => hne (congrArg c (hs hb₁ hb₂))⟩
  refine ⟨Γ', ?_, ?_, ?_, ?_, ?_⟩
  · exact
    { isCompact := by
        refine (h.isCompact.inter_right (hcU.isClosed_compl.preimage continuous_snd)).union ?_
        exact hGc.image_of_continuousOn
          (((hm.continuousOn_a.mono hoB).comp continuousOn_fst fun p hp => (hGsub p hp).1).prodMk
            ((hm.continuousOn_c.mono hBz).comp continuousOn_snd fun p hp => (hGsub p hp).2))
      exists_right := fun x => by
        obtain ⟨y', hy'⟩ := h.exists_right x
        by_cases hU : y' ∈ c '' U
        · obtain ⟨q, hq, rfl⟩ := hU
          obtain ⟨m, hm', e⟩ := hm.eq_of_mem _ hy'
            (Or.inr (mem_image_of_mem c (hBz (hUB hq))))
          obtain ⟨rfl, e2⟩ := Prod.mk.inj e
          obtain ⟨b, hb⟩ := hGl m ⟨hm'.1, show f m ∈ B by
            rw [← hm.injOn_c (hBz (hUB hq)) hm'.2 e2]; exact hUB hq⟩
          exact ⟨c b, hnew m b hb⟩
        · exact ⟨y', Or.inl ⟨hy', hU⟩⟩
      exists_left := fun y' => by
        by_cases hU : y' ∈ c '' U
        · obtain ⟨q, hq, rfl⟩ := hU
          obtain ⟨m, hmq⟩ := hGr q (hUB hq)
          exact ⟨a m, hnew m q hmq⟩
        · obtain ⟨x, hx⟩ := h.exists_left y'
          exact ⟨x, Or.inl ⟨hx, hU⟩⟩
      fixed := by
        rintro p (hp | ⟨⟨m, b⟩, hb, rfl⟩) hside
        · exact h.fixed p hp.1 hside
        · rcases hside with hX | hY
          · exact absurd (hP.subset (h.fixed _ (hm.mem m (hoB (hGsub _ hb).1)) (Or.inl hX))).2
              (hcBF _ (hGsub _ hb).1.2).1
          · exact absurd hY (hcBF _ (hGsub _ hb).2).1
      countable_left := by
        refine (h.countable_left.union (hf.countable_singular.image (c ∘ g))).mono fun y' hy' => ?_
        by_cases hyB : y' ∈ c '' B
        · obtain ⟨b, -, rfl, hns⟩ := hsingY y' hyB hy'
          obtain ⟨z', hz', -, -, rfl, -⟩ := hGmodY b hns
          exact Or.inr ⟨z', hz', rfl⟩
        · exact Or.inl fun hs => hy' fun x hx x' hx' => hs (hold' _ hx hyB) (hold' _ hx' hyB)
      countable_right := by
        refine (h.countable_right.union (hf.countable_singular.image (a ∘ g'))).mono fun x hx => ?_
        by_cases hxB : x ∈ a '' over f B
        · obtain ⟨m, -, rfl, hns⟩ := hsingX x hxB hx
          obtain ⟨u, hu, rfl, -⟩ := hGmodX m hns
          exact Or.inr ⟨u, hu, rfl⟩
        · exact Or.inl fun hs => hx fun y₁ h₁ y₂ h₂ => hs (hold _ h₁ hxB) (hold _ h₂ hxB)
      model_left := fun y' hy' => by
        by_cases hyB : y' ∈ c '' B
        · obtain ⟨b, -, rfl, hns⟩ := hsingY y' hyB hy'
          obtain ⟨z₁, -, -, -, -, r₁, c₁, h₁, hc₁, hcl⟩ := hGmodY b hns
          have hov : over f (closedBall z₁ r₁) ⊆ over f (closedBall z r) :=
            inter_subset_inter_right _ (preimage_mono (hcl.trans (hUB.trans hBz)))
          have hcz : c₁ '' closedBall z₁ r₁ ⊆ closedBall z r := hc₁.trans (hUB.trans hBz)
          exact ⟨f, z₁, r₁, a, c ∘ c₁, hf,
            { pos := h₁.pos
              mem_singular := h₁.mem_singular
              subset := h₁.subset
              continuousOn_a := hm.continuousOn_a.mono hov
              injOn_a := hm.injOn_a.mono hov
              isOpen_a := hm.isOpen_image_source hf
                (hf.isOpen_over isOpen_ball (ball_subset_closedBall.trans h₁.subset))
                (inter_subset_inter_right _ (preimage_mono
                  ((ball_subset_closedBall.trans hcl).trans hUball)))
              continuousOn_c :=
                hm.continuousOn_c.comp h₁.continuousOn_c (mapsTo_iff_image_subset.2 hcz)
              injOn_c := hm.injOn_c.comp h₁.injOn_c (mapsTo_iff_image_subset.2 hcz)
              isOpen_c := by
                rw [image_comp]
                exact hm.isOpen_image_target h₁.isOpen_c
                  ((image_mono ball_subset_closedBall).trans (hc₁.trans hUball))
              center := congrArg c h₁.center
              mem := fun m hm' => hnew _ _ (h₁.mem m hm')
              eq_of_mem := fun p hp hside => by
                obtain ⟨⟨m, b'⟩, hb', rfl⟩ := hpatch p hp (hside.imp
                  (fun h' => image_mono (inter_subset_inter_right _ (preimage_mono
                    (hcl.trans hUB))) h')
                  fun h' => by rw [image_comp] at h'; exact image_mono (hc₁.trans hUB) h')
                obtain ⟨m', hm'', e⟩ := h₁.eq_of_mem _ hb' (hside.imp
                  (fun ⟨m', hm', e⟩ => ⟨m', hm', hm.injOn_a (hov hm') (hoB (hGsub _ hb').1) e⟩)
                  fun ⟨q, hq, e⟩ => ⟨q, hq,
                    hm.injOn_c (hcz (mem_image_of_mem c₁ hq)) (hBz (hGsub _ hb').2) e⟩)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
                exact ⟨m, hm'', rfl⟩ }⟩
        · obtain ⟨f', z', r', a', c', hf', h'₀⟩ := h.model_left y'
            fun hs => hy' fun x hx x' hx' => hs (hold' _ hx hyB) (hold' _ hx' hyB)
          obtain ⟨r'', h', hV⟩ := h'₀.exists_mono hf' (hcB.isOpen_compl.mem_nhds hyB)
          refine ⟨f', z', r'', a', c', hf', { h' with
            mem := fun m hm' => Or.inl ⟨h'.mem m hm', fun hU =>
              hV (mem_image_of_mem c' hm'.2) (image_mono hUB hU)⟩
            eq_of_mem := ?_ }⟩
          rintro p (hp | ⟨⟨m, b⟩, hb, rfl⟩) hside
          · exact h'.eq_of_mem p hp.1 hside
          · rcases hside with hX | hY
            · exfalso
              obtain ⟨m', hm', e⟩ := h'.eq_of_mem _ (hm.mem m (hoB (hGsub _ hb).1)) (Or.inl hX)
              exact hV (mem_image_of_mem c' hm'.2)
                ((Prod.mk.inj e).2 ▸ mem_image_of_mem c (hGsub _ hb).1.2)
            · exact absurd (mem_image_of_mem c (hGsub _ hb).2) (hV hY)
      model_right := fun x hx => by
        by_cases hxB : x ∈ a '' over f B
        · obtain ⟨m, -, rfl, hns⟩ := hsingX x hxB hx
          obtain ⟨u, -, -, r₁, c₁, h₁, hc₁, hh₁⟩ := hGmodX m hns
          have hcz : c₁ '' closedBall u r₁ ⊆ over f (closedBall z r) :=
            hc₁.trans (inter_subset_inter_right _ (preimage_mono (hUB.trans hBz)))
          have hhz : MapsTo hh (over f (closedBall u r₁)) (closedBall z r) :=
            mapsTo_iff_image_subset.2 (hh₁.trans (hUB.trans hBz))
          exact ⟨f, u, r₁, c ∘ hh, a ∘ c₁, hf,
            { pos := h₁.pos
              mem_singular := h₁.mem_singular
              subset := h₁.subset
              continuousOn_a := hm.continuousOn_c.comp h₁.continuousOn_a hhz
              injOn_a := hm.injOn_c.comp h₁.injOn_a hhz
              isOpen_a := by
                rw [image_comp]
                exact hm.isOpen_image_target h₁.isOpen_a
                  ((image_mono (inter_subset_inter_right _ (preimage_mono
                    ball_subset_closedBall))).trans (hh₁.trans hUball))
              continuousOn_c := hm.continuousOn_a.comp h₁.continuousOn_c
                (mapsTo_iff_image_subset.2 hcz)
              injOn_c := hm.injOn_a.comp h₁.injOn_c (mapsTo_iff_image_subset.2 hcz)
              isOpen_c := by
                rw [image_comp]
                exact hm.isOpen_image_source hf h₁.isOpen_c
                  (((image_mono ball_subset_closedBall).trans hc₁).trans
                    (inter_subset_inter_right _ (preimage_mono hUball)))
              center := congrArg a h₁.center
              mem := fun m' hm' => hnew _ _ (h₁.mem m' hm')
              eq_of_mem := fun p hp hside => by
                obtain ⟨p₁, p₂⟩ := p
                obtain ⟨⟨m', b⟩, hb, e⟩ := hpatch (p₂, p₁) hp (hside.symm.imp
                  (fun h' => by
                    rw [image_comp] at h'
                    exact image_mono
                      (hc₁.trans (inter_subset_inter_right _ (preimage_mono hUB))) h')
                  fun h' => by rw [image_comp] at h'; exact image_mono (hh₁.trans hUB) h')
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
                obtain ⟨m'', hm'', e''⟩ := h₁.eq_of_mem (b, m') hb (hside.imp
                  (fun ⟨x', hx', e'⟩ => ⟨x', hx', hm.injOn_c (hhz hx') (hBz (hGsub _ hb).2) e'⟩)
                  fun ⟨q, hq, e'⟩ => ⟨q, hq,
                    hm.injOn_a (hcz (mem_image_of_mem c₁ hq)) (hoB (hGsub _ hb).1) e'⟩)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
                exact ⟨m'', hm'', rfl⟩ }⟩
        · obtain ⟨f', z', r', a', c', hf', h'₀⟩ := h.model_right x
            fun hs => hx fun y₁ h₁ y₂ h₂ => hs (hold _ h₁ hxB) (hold _ h₂ hxB)
          obtain ⟨r'', h', hV⟩ := h'₀.exists_mono hf' (haB.isOpen_compl.mem_nhds hxB)
          refine ⟨f', z', r'', a', c', hf', { h' with
            mem := fun m hm' => Or.inl ⟨h'.mem m hm', fun hU => ?_⟩
            eq_of_mem := ?_ }⟩
          · obtain ⟨q, hq, e⟩ := hU
            obtain ⟨m', hm'', e'⟩ := hm.eq_of_mem _ (h'.mem m hm') (Or.inr ⟨q, hBz (hUB hq), e⟩)
            obtain ⟨e1, e2⟩ := Prod.mk.inj e'
            refine hV (mem_image_of_mem c' hm'.2) ⟨m', ⟨hm''.1, ?_⟩, e1.symm⟩
            have e3 : c q = c (f m') := e.trans e2
            change f m' ∈ B
            rw [← hm.injOn_c (hBz (hUB hq)) hm''.2 e3]
            exact hUB hq
          · rintro ⟨p₁, p₂⟩ (hp | ⟨⟨m, b⟩, hb, e⟩) hside
            · exact h'.eq_of_mem _ hp.1 hside
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
              rcases hside with hY | hX
              · exfalso
                obtain ⟨q, hq, e'⟩ := hY
                obtain ⟨m', hm'', e''⟩ := hm.eq_of_mem _ (h'.mem q hq)
                  (Or.inr ⟨b, hBz (hGsub _ hb).2, e'.symm⟩)
                obtain ⟨e1, e2⟩ := Prod.mk.inj e''
                refine hV (mem_image_of_mem c' hq.2) ⟨m', ⟨hm''.1, ?_⟩, e1.symm⟩
                change f m' ∈ B
                rw [← hm.injOn_c (hBz (hGsub _ hb).2) hm''.2 (e'.symm.trans e2)]
                exact (hGsub _ hb).2
              · exact absurd (mem_image_of_mem a (hGsub _ hb).1) (hV hX) }
  · rintro p (hp | ⟨⟨m, b⟩, hb, rfl⟩)
    · exact ⟨p, hp.1, rfl, by simpa using hδ.le⟩
    · refine ⟨_, hm.mem m (hoB (hGsub _ hb).1), rfl, ?_⟩
      calc dist (c b) (c (f m)) ≤ dist (c b) y + dist (c (f m)) y := dist_triangle_right _ _ _
        _ ≤ δ := by linarith [(hcBF b (hGsub _ hb).2).2, (hcBF _ (hGsub _ hb).1.2).2]
  · intro p hp q hq e
    by_cases hX : p.1 ∈ a '' over f B
    · obtain ⟨⟨m, b⟩, hb, rfl⟩ := hpatch p hp (Or.inl hX)
      obtain ⟨⟨m', b'⟩, hb', rfl⟩ := hpatch q hq (Or.inl (e ▸ hX))
      refine Or.inl ?_
      calc dist (c b) (c b') ≤ dist (c b) y + dist (c b') y := dist_triangle_right _ _ _
        _ ≤ δ := by linarith [(hcBF b (hGsub _ hb).2).2, (hcBF _ (hGsub _ hb').2).2]
    · exact Or.inr ⟨hold p hp hX, hold q hq (e ▸ hX)⟩
  · rintro y' ⟨x, x', hx, hx', hxx⟩
    by_cases hyB : y' ∈ c '' B
    · exfalso
      obtain ⟨b, -, rfl, m, hmb, rfl⟩ := hfibY y' hyB x hx
      obtain ⟨b', hb', e, m', hmb', rfl⟩ := hfibY _ hyB x' hx'
      obtain rfl : b = b' := hm.injOn_c (hBz (hGsub _ hmb).2) (hBz hb') e
      have hns : ¬ {m | (m, b) ∈ G}.Subsingleton := fun hs =>
        hη.not_ge (by rwa [hs hmb hmb', dist_self] at hxx)
      obtain ⟨z₁, -, hz₁U, hz₁K, -, r₁, c₁, h₁, -, -⟩ := hGmodY b hns
      have hmem : ∀ m, (m, b) ∈ G → (a m, c z₁) ∈ Γ := fun m hmb => by
        obtain ⟨m₀, ⟨hm₀, hm₀z : f m₀ = z₁⟩, rfl⟩ :=
          (h₁.fibre_eq.subset hmb : m ∈ id '' over f {z₁})
        have := hm.mem m₀ ⟨hm₀, show f m₀ ∈ _ by rw [hm₀z]; exact hBz (hUB hz₁U)⟩
        rwa [hm₀z] at this
      exact hz₁K ⟨hBz (hUB hz₁U), _, _, hmem m hmb, hmem m' hmb', hxx⟩
    · exact ⟨x, x', hold' _ hx hyB, hold' _ hx' hyB, hxx⟩
  · rintro ⟨x, x', hx, hx', hxx⟩
    have hyc : y = c z := hm.center.symm
    have hyB : y ∈ c '' B := ⟨z, hUB hzU, hyc.symm⟩
    obtain ⟨b, -, eb, m, hmb, rfl⟩ := hfibY y hyB x hx
    obtain ⟨b', hb', eb', m', hmb', rfl⟩ := hfibY _ hyB x' hx'
    obtain rfl : b = z := hm.injOn_c (hBz (hGsub _ hmb).2) (mem_closedBall_self hm.pos.le)
      (eb.symm.trans hyc)
    obtain rfl : b' = b := hm.injOn_c (hBz hb') (mem_closedBall_self hm.pos.le)
      (eb'.symm.trans hyc)
    have hns : ¬ {m | (m, b') ∈ G}.Subsingleton := fun hs =>
      hη.not_ge (by rwa [hs hmb hmb', dist_self] at hxx)
    obtain ⟨z₁, -, hz₁U, hz₁K, -, r₁, c₁, h₁, -, -⟩ := hGmodY b' hns
    have hmem : ∀ m, (m, b') ∈ G → (a m, c z₁) ∈ Γ := fun m hmb => by
      obtain ⟨m₀, ⟨hm₀, hm₀z : f m₀ = z₁⟩, rfl⟩ :=
        (h₁.fibre_eq.subset hmb : m ∈ id '' over f {z₁})
      have := hm.mem m₀ ⟨hm₀, show f m₀ ∈ _ by rw [hm₀z]; exact hBz (hUB hz₁U)⟩
      rwa [hm₀z] at this
    exact hz₁K ⟨hBz (hUB hz₁U), _, _, hmem m hmb, hmem m' hmb', hxx⟩

end TopologicalFour.BallToBall
