/-
The value of a list of regular levels, for the locality of skein categories in Cooke, Excision
of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.CutOff
import Canon.Lemmas.RibbonGraph.Surface.Locality.Rooms

/-!
# Values of lists of regular levels

The value of a list of regular levels of a diagram from `0` to `1` is the value of the list of
cuts obtained by straightening the diagram just above the inner levels. It does not depend on
the straightening, agrees with the value of a list of cuts, and is unchanged by refinement.

## Main definitions

* `RibbonGraphB.SkeinSystem.diagramValue`: the value of cuts from the bottom to the top.
* `RibbonGraphB.SkeinSystem.HasValue`: the value of a list of regular levels.

## Main statements

* `RibbonGraphB.SkeinSystem.exists_hasValue`, `RibbonGraphB.SkeinSystem.HasValue.unique`
* `RibbonGraphB.SkeinSystem.HasValue.of_refines`
* `RibbonGraphB.SkeinSystem.hasValue_of_isCutList`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

namespace SkeinSystem

variable (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P) {S : SurfaceDiagram U A B}
  {l l' : List (Opens M × ℝ)}

/-- The value of a list of cuts from the bottom to the top of a diagram. -/
def diagramValue (h : S.IsCutList P 0 l 1) : Ψ.base hP A ⟶ Ψ.base hP B :=
  Ψ.cutValue hP (X := A) (Z := B) (S.isSection_level false) (S.isSection_level true) h

/-- The list of regular levels `l` of `S` has the value `v`: in some room every straightening
just above the inner levels has that value. -/
def HasValue (S : SurfaceDiagram U A B) (l : List (Opens M × ℝ))
    (v : Ψ.base hP A ⟶ Ψ.base hP B) : Prop :=
  ∃ V ε, S.IsRoom P l V ε ∧ ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ S', ∀ h : S.IsStraightened P l V δ S',
    Ψ.diagramValue hP h.isCutList = v

/-- A horizontal motion away from the cuts, after a stage of a family, keeps the value. -/
theorem exists_diagramValue_horizontal {D D' : SurfaceDiagram U A B}
    {K F : ℝ → M × ℝ → M × ℝ} {V L : Set (M × ℝ)} (hK : S.IsEmbeddingFamily K V) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hD : D.figure = S.figure.mapSpace (K r))
    (hF : IsHorizontalMotion F L)
    (hD' : D'.figure = S.figure.mapSpace fun x => F 1 (K r x))
    (hst : ∀ x ∈ L, ∀ t ∈ slabs 0 l, x.2 ≠ t.1 ∧ x.2 ≠ t.2.2 ∧
      (x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1))
    (h : D.IsCutList P 0 l 1) :
    ∃ g : D'.IsCutList P 0 l 1, Ψ.diagramValue hP h = Ψ.diagramValue hP g := by
  have hfam := hK.comp_horizontal hF (r := fun _ => r) (s := fun σ => σ) contDiff_const contDiff_id
    fun _ _ => hr
  refine Ψ.cutValue_eq_of_family hP hfam (by simp only [hF.zero]; exact hD) hD'
    (D.isSection_level true) (D'.isSection_level true) (D.isSection_level false)
    (D'.isSection_level false) h fun t ht => ⟨fun x hx hxt => ?_, fun σ _ x _ h _ => ?_,
      fun σ _ x hx hxI => ?_⟩
  · have hn : K r x ∉ L := fun hL => by
      simp only [hF.zero] at hxt
      rcases hxt with e | e
      · exact (hst _ hL t ht).1 e
      · exact (hst _ hL t ht).2.1 e
    filter_upwards [((hK.mdifferentiableAt r (hK.support_subset hx)).continuousAt).eventually
      (hF.isCompact.isClosed.isOpen_compl.eventually_mem hn)] with y hy σ
    rw [hF.eq_self σ _ hy, hF.eq_self 0 _ hy]
  · simp only [hF.snd_eq, and_self]
  · simp only [hF.zero] at hxI
    by_cases hL : K r x ∈ L
    · exact (hst _ ((hF.apply_mem_iff σ).2 hL) t ht).2.2 (by rw [hF.snd_eq]; exact hxI)
    · show (F σ (K r x)).1 ∈ t.2.1
      rw [hF.eq_self σ _ hL]
      refine (h.of_mem_slabs ht).2.2.2.2.2.2.2.2 _ ?_ hxI
      rw [D.support_eq_figure, hD, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
      exact mem_image_of_mem _ hx

/-- **Straightenings of two lists compare in their common straightening.** -/
theorem diagramValue_eq_of_pair {S₁ S₂ : SurfaceDiagram U A B}
    {F₁ F₂ : ℝ → M × ℝ → M × ℝ} {K₁ K₂ : Set (M × ℝ)} (hF₁ : IsHorizontalMotion F₁ K₁)
    (hF₂ : IsHorizontalMotion F₂ K₂)
    (hK₂U : K₂ ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1) (hd : Disjoint K₁ K₂)
    (e₁ : S₁.figure = S.figure.mapSpace (F₁ 1)) (e₂ : S₂.figure = S.figure.mapSpace (F₂ 1))
    (h₁ : S₁.IsCutList P 0 l 1) (h₂ : S₂.IsCutList P 0 l' 1)
    (hst₁ : ∀ x ∈ K₂, ∀ t ∈ slabs 0 l, x.2 ≠ t.1 ∧ x.2 ≠ t.2.2 ∧
      (x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1))
    (hst₂ : ∀ x ∈ K₁, ∀ t ∈ slabs 0 l', x.2 ≠ t.1 ∧ x.2 ≠ t.2.2 ∧
      (x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1))
    (hZ : ∀ (Z : SurfaceDiagram U A B) (g : Z.IsCutList P 0 l 1) (g' : Z.IsCutList P 0 l' 1),
      (∀ x ∈ Z.support, ∃ y ∈ S.support, y.2 = x.2 ∧ (x = y ∨ x ∈ K₁ ∨ x ∈ K₂)) →
      Ψ.diagramValue hP g = Ψ.diagramValue hP g') :
    Ψ.diagramValue hP h₁ = Ψ.diagramValue hP h₂ := by
  have hcomm : ∀ x, F₁ 1 (F₂ 1 x) = F₂ 1 (F₁ 1 x) := by
    intro x
    by_cases hx₁ : x ∈ K₁
    · rw [hF₂.eq_self 1 x fun h => Set.disjoint_left.1 hd hx₁ h,
        hF₂.eq_self 1 _ fun h => Set.disjoint_left.1 hd ((hF₁.apply_mem_iff 1).2 hx₁) h]
    · rw [hF₁.eq_self 1 x hx₁, hF₁.eq_self 1]
      intro h
      by_cases hx₂ : x ∈ K₂
      · exact Set.disjoint_left.1 hd h ((hF₂.apply_mem_iff 1).2 hx₂)
      · rw [hF₂.eq_self 1 x hx₂] at h
        exact hx₁ h
  have hmd : ∀ {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)}, IsHorizontalMotion F K → ∀ t x,
      MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t) x :=
    fun hF t x => (hF.contMDiff_apply t).mdifferentiableAt (by simp)
  obtain ⟨Z, -, hZ'⟩ := S₁.exists_isomorphic_of_horizontalMotion hF₂ hK₂U
  rw [e₁, S.figure.mapSpace_comp (fun z _ => hmd hF₂ 1 _) (fun z _ => hmd hF₁ 1 _)] at hZ'
  have hid : S.IsEmbeddingFamily (fun _ x => x) univ :=
    ⟨isOpen_univ, subset_univ _, contMDiff_snd.contMDiffOn, fun _ _ => injOn_id _,
      fun _ _ x _ => by simp [spaceMapDeriv_id, det3],
      fun _ _ c q hq => by rw [spaceMapDeriv_id]; exact S.plaque_upward c q hq⟩
  have h0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK : ∀ {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)}, IsHorizontalMotion F K →
      S.IsEmbeddingFamily (fun σ x => F σ x) univ := fun hF =>
    hid.comp_horizontal hF contDiff_id contDiff_id fun σ hσ => hσ
  obtain ⟨g, hg⟩ := Ψ.exists_diagramValue_horizontal hP (hK hF₁) h0 e₁ hF₂ hZ' hst₁ h₁
  obtain ⟨g', hg'⟩ := Ψ.exists_diagramValue_horizontal hP (hK hF₂) h0 e₂ hF₁
    (hZ'.trans (by simp only [hcomm])) hst₂ h₂
  refine hg.trans ((hZ Z g g' fun x hx => ?_).trans hg'.symm)
  rw [Z.support_eq_figure, hZ', SurfaceFigure.points_mapSpace, ← S.support_eq_figure] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  show ∃ y' ∈ S.support, y'.2 = (F₂ 1 (F₁ 1 y)).2 ∧
    (F₂ 1 (F₁ 1 y) = y' ∨ F₂ 1 (F₁ 1 y) ∈ K₁ ∨ F₂ 1 (F₁ 1 y) ∈ K₂)
  refine ⟨y, hy, by rw [hF₂.snd_eq, hF₁.snd_eq], ?_⟩
  by_cases h₂ : F₁ 1 y ∈ K₂
  · exact Or.inr (Or.inr ((hF₂.apply_mem_iff 1).2 h₂))
  · rw [hF₂.eq_self 1 _ h₂]
    by_cases h₁ : y ∈ K₁
    · exact Or.inr (Or.inl ((hF₁.apply_mem_iff 1).2 h₁))
    · exact Or.inl (hF₁.eq_self 1 _ h₁)

/-- Values of equal lists agree. -/
theorem cutValue_list_congr {a b : ℝ} {X Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.IsSection S.figure a) (hZ : Z.IsSection S.figure b) (h : S.IsCutList P a l b)
    (h' : S.IsCutList P a l' b) (e : l = l') :
    Ψ.cutValue hP hX hZ h = Ψ.cutValue hP hX hZ h' := by
  subst e
  rfl

/-- **Two shifts of a list of levels on one diagram.** -/
theorem diagramValue_shift {V : ℝ → Opens M} {ε δ δ' : ℝ} (hR : S.IsRoom P l V ε)
    (hlt : δ' < δ) {Z : SurfaceDiagram U A B}
    (g : Z.IsCutList P 0 (shiftList δ l) 1) (g' : Z.IsCutList P 0 (shiftList δ' l) 1)
    (hband : ∀ p ∈ l, p.2 < 1 → ∀ x ∈ Z.support, x.2 ∈ Icc (p.2 + δ') (p.2 + δ) →
      x.1 ∈ V p.2) :
    Ψ.diagramValue hP g = Ψ.diagramValue hP g' := by
  have key : ∀ {m : List (Opens M × ℝ)} {a₀ c : ℝ} {W : Opens M}
      {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X.IsSection Z.figure a₀),
      S.IsSlabList P S.IsRegularLevel c m 1 → (∃ t ∈ slabs 0 l, t.2 = (W, c)) →
      (∀ t ∈ slabs c m, t ∈ slabs 0 l) →
      ∀ (h : Z.IsCutList P a₀ ((W, shiftLevel δ c) :: shiftList δ m) 1)
        (h' : Z.IsCutList P a₀ ((W, shiftLevel δ' c) :: shiftList δ' m) 1),
      Ψ.cutValue hP hX (Z.isSection_level true) h =
        Ψ.cutValue hP hX (Z.isSection_level true) h' := by
    intro m
    induction m with
    | nil =>
      intro a₀ c W X hX hm _ _ h h'
      obtain rfl : c = 1 := hm
      exact Ψ.cutValue_list_congr hP hX _ h h' (by simp [shiftList, shiftLevel_one])
    | cons p m ih =>
      obtain ⟨W₂, c₂⟩ := p
      intro a₀ c W X hX hm ht hsub h h'
      obtain ⟨t₀, ht₀, e₀⟩ := ht
      have ht₁ : (c, W₂, c₂) ∈ slabs 0 l := hsub _ List.mem_cons_self
      obtain ⟨-, -, hcc, hc2, -, -, -, hm'⟩ := hm
      have hp : (W, c) ∈ l := e₀ ▸ mem_of_mem_slabs l 0 ht₀
      have hc1 : c < 1 := hcc.trans_le hc2
      have hc0 : 0 < c := by linarith [(hR.inner_mem hp hc1).1, hR.pos]
      have ec : shiftLevel δ c = c + δ := if_pos ⟨hc0, hc1⟩
      have ec' : shiftLevel δ' c = c + δ' := if_pos ⟨hc0, hc1⟩
      have hVW : V c ≤ W := by
        have := hR.le _ hp hc1 t₀ ht₀ (Or.inr (congrArg Prod.snd e₀))
        rwa [show t₀.2.1 = W from congrArg Prod.fst e₀] at this
      have hVW₂ : V c ≤ W₂ := hR.le _ hp hc1 _ ht₁ (Or.inl rfl)
      obtain ⟨hW, h2, h3, h4, h5, h6, h7, hrest⟩ := id h
      obtain ⟨-, -, h3', h4', -, h6', h7', hrest'⟩ := id h'
      obtain ⟨Y, hY⟩ := h6.exists_isSection ⟨h2.trans h3.le, h4⟩
      obtain ⟨Y', hY'⟩ := h6'.exists_isSection ⟨h2.trans h3'.le, h4'⟩
      obtain ⟨hW₂, g2, g3, g4, g5, g6, g7, g8⟩ := id hrest
      have hv : ∀ x ∈ Z.support, x.2 ∈ Icc (shiftLevel δ' c) (shiftLevel δ c) → x.1 ∈ V c := by
        rw [ec, ec']
        exact hband _ hp hc1
      have hlt' : shiftLevel δ' c < shiftLevel δ c := by rw [ec, ec']; linarith
      have hsmall : Z.IsCutList P (shiftLevel δ' c) [(V c, shiftLevel δ c)] (shiftLevel δ c) :=
        ⟨hR.member _ hp hc1, h2.trans h3'.le, hlt', h4, h6', h6, hv, rfl⟩
      have hjoin : Z.IsCutList P (shiftLevel δ' c) [(W₂, shiftLevel δ c₂)] (shiftLevel δ c₂) :=
        ⟨hW₂, h2.trans h3'.le, hlt'.trans g3, g4, h6', g6, fun x hx hxI => by
          rcases le_total x.2 (shiftLevel δ c) with e | e
          · exact hVW₂ (hv x hx ⟨hxI.1, e⟩)
          · exact g7 x hx ⟨e, hxI.2⟩, rfl⟩
      have hmid : Z.IsCutList P (shiftLevel δ' c)
          ((W₂, shiftLevel δ c₂) :: shiftList δ m) 1 := hjoin.append g8
      have ih' := ih (a₀ := shiftLevel δ' c) hY' hm' ⟨_, ht₁, rfl⟩
        (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hmid hrest'
      have hone : Z.IsCutList P a₀ [(W, shiftLevel δ' c)] (shiftLevel δ' c) :=
        ⟨hW, h2, h3', h4', h5, h6', h7', rfl⟩
      have honeδ : Z.IsCutList P a₀ [(W, shiftLevel δ c)] (shiftLevel δ c) :=
        ⟨hW, h2, h3, h4, h5, h6, h7, rfl⟩
      obtain ⟨Y₂, hY₂⟩ := g6.exists_isSection ⟨g2.trans g3.le, g4⟩
      have g₁ : Z.IsCutList P (shiftLevel δ c) [(W₂, shiftLevel δ c₂)] (shiftLevel δ c₂) :=
        ⟨hW₂, g2, g3, g4, g5, g6, g7, rfl⟩
      have e₁ : Ψ.cutValue hP hY' (Z.isSection_level true) hmid =
          Ψ.cutValue hP hY' hY hsmall ≫ Ψ.cutValue hP hY (Z.isSection_level true) hrest := by
        refine (Ψ.cutValue_append hP hY' (Z.isSection_level true) (l₁ := [_]) hY₂ hjoin g8
          hmid).trans (Eq.trans ?_ (congrArg _ (Ψ.cutValue_append hP hY (Z.isSection_level true)
            (l₁ := [_]) hY₂ g₁ g8 hrest)).symm)
        rw [← Category.assoc, ← Ψ.cutValue_append hP hY' hY₂ hY hsmall g₁
            (hsmall.append g₁),
          Ψ.cutValue_absorb hP hY₂ hY' (by simp [hVW₂]) (hsmall.append g₁) hjoin]
      refine (Ψ.cutValue_append hP hX (Z.isSection_level true) (l₁ := [_]) hY honeδ hrest h).trans
        (Eq.trans ?_ (Ψ.cutValue_append hP hX (Z.isSection_level true) (l₁ := [_]) hY' hone hrest'
          h').symm)
      refine Eq.trans ?_ (congrArg _ (e₁.symm.trans ih'))
      rw [← Category.assoc, ← Ψ.cutValue_append hP hX hY hY' hone hsmall
          (hone.append hsmall),
        Ψ.cutValue_absorb hP hY hX (by simp [hVW]) (hone.append hsmall) honeδ]
  cases l with
  | nil => exact absurd (show (0 : ℝ) = 1 from hR.isSlabList) zero_ne_one
  | cons p m =>
    obtain ⟨W, c⟩ := p
    exact key (Z.isSection_level false) hR.isSlabList.2.2.2.2.2.2.2
      ⟨_, List.mem_cons_self, rfl⟩ (fun t ht => List.mem_cons_of_mem _ ht) g g'

/-- Straightenings in one room at shifts far apart have one value. -/
theorem diagramValue_eq_of_le_half {V : ℝ → Opens M} {ε δ δ' : ℝ} (hR : S.IsRoom P l V ε)
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ' : 0 < δ') (hh : δ' ≤ δ / 2) {S₁ S₂ : SurfaceDiagram U A B}
    (h₁ : S.IsStraightened P l V δ S₁) (h₂ : S.IsStraightened P l V δ' S₂) :
    Ψ.diagramValue hP h₁.isCutList = Ψ.diagramValue hP h₂.isCutList := by
  obtain ⟨F₁, K₁, hF₁, -, e₁, hK₁⟩ := h₁.motion
  obtain ⟨F₂, K₂, hF₂, hK₂U, e₂, hK₂⟩ := h₂.motion
  have hd : Disjoint K₁ K₂ := Set.disjoint_left.2 fun x hx₁ hx₂ => by
    obtain ⟨p, hp, hp1, -, hpx⟩ := hK₁ x hx₁
    obtain ⟨q, hq, hq1, -, hqx⟩ := hK₂ x hx₂
    obtain ⟨t, ht, htp⟩ := exists_mem_slabs l 0 hp
    have e : t.2.2 = p.2 := congrArg Prod.snd htp
    have hgap := hR.gap t ht
    obtain ⟨a1, a2⟩ := abs_lt.1 hpx
    obtain ⟨b1, b2⟩ := abs_lt.1 hqx
    rcases hR.isSlabList.height_cases hR.gap t ht q hq with h | h | h | h <;>
      linarith [hδ.1, hδ.2]
  refine Ψ.diagramValue_eq_of_pair hP hF₁ hF₂ hK₂U hd e₁ e₂ _ _ (fun x hx => ?_)
    (fun x hx => ?_) fun Z g g' hZS => Ψ.diagramValue_shift hP hR (by linarith) g g'
      fun p hp hp1 x hx hxI => ?_
  · obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₂ x hx
    exact hR.stays hδ.1.le hδ.2 hδ' (by linarith [hδ.2]) (le_abs.2 (Or.inl (by linarith))) hp hp1
      hpV hpx
  · obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₁ x hx
    exact hR.stays hδ'.le (by linarith [hδ.2]) hδ.1 hδ.2 (le_abs.2 (Or.inr (by linarith))) hp hp1
      hpV hpx
  · obtain ⟨y, hy, hyx, hor⟩ := hZS x hx
    have hband : ∀ {D : ℝ} {q : Opens M × ℝ}, D ≤ ε → q ∈ l →
        |x.2 - (q.2 + D)| < D / 4 → q.2 = p.2 := by
      intro D q hD hq hqx
      obtain ⟨t, ht, htq⟩ := exists_mem_slabs l 0 hq
      have e : t.2.2 = q.2 := congrArg Prod.snd htq
      have hgap := hR.gap t ht
      obtain ⟨b1, b2⟩ := abs_lt.1 hqx
      rcases hR.isSlabList.height_cases hR.gap t ht p hp with h | h | h | h <;>
        linarith [hδ.2, hxI.1, hxI.2]
    rcases hor with rfl | hK | hK
    · exact hR.band p hp hp1 x hy (abs_le.2 ⟨by linarith [hxI.1, hR.pos], by linarith [hxI.2, hδ.2, hR.pos]⟩)
    · obtain ⟨q, hq, -, hqV, hqx⟩ := hK₁ x hK
      rwa [hband hδ.2 hq hqx] at hqV
    · obtain ⟨q, hq, -, hqV, hqx⟩ := hK₂ x hK
      rwa [hband (by linarith [hδ.2]) hq hqx] at hqV

/-- Straightenings in one room have one value. -/
theorem diagramValue_eq_of_isRoom {V : ℝ → Opens M} {ε δ δ' : ℝ} (hR : S.IsRoom P l V ε)
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ' : δ' ∈ Ioc (0 : ℝ) ε) {S₁ S₂ : SurfaceDiagram U A B}
    (h₁ : S.IsStraightened P l V δ S₁) (h₂ : S.IsStraightened P l V δ' S₂) :
    Ψ.diagramValue hP h₁.isCutList = Ψ.diagramValue hP h₂.isCutList := by
  have hm : 0 < min δ δ' / 2 := half_pos (lt_min hδ.1 hδ'.1)
  obtain ⟨S₃, h₃⟩ := hR.exists_isStraightened hm
    (by linarith [min_le_left δ δ', hδ.1, hδ.2])
  exact (Ψ.diagramValue_eq_of_le_half hP hR hδ hm (by linarith [min_le_left δ δ']) h₁ h₃).trans
    (Ψ.diagramValue_eq_of_le_half hP hR hδ' hm (by linarith [min_le_right δ δ']) h₂ h₃).symm

variable {Ψ hP} in
/-- A smaller room computes the same value. -/
theorem HasValue.eq_of_le {v : Ψ.base hP A ⟶ Ψ.base hP B} {V V' : ℝ → Opens M} {ε ε' δ : ℝ}
    (hR : S.IsRoom P l V ε)
    (hv : ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ S', ∀ h : S.IsStraightened P l V δ S',
      Ψ.diagramValue hP h.isCutList = v)
    (hR' : S.IsRoom P l V' ε') (hle : ∀ p ∈ l, p.2 < 1 → V' p.2 ≤ V p.2)
    (hδ : δ ∈ Ioc (0 : ℝ) ε') {S' : SurfaceDiagram U A B} (h : S.IsStraightened P l V' δ S') :
    Ψ.diagramValue hP h.isCutList = v := by
  have hm : 0 < min ε ε' := lt_min hR.pos hR'.pos
  obtain ⟨S₃, h₃⟩ := hR'.exists_isStraightened hm (min_le_right _ _)
  rw [Ψ.diagramValue_eq_of_isRoom hP hR' hδ ⟨hm, min_le_right _ _⟩ h h₃]
  exact hv _ ⟨hm, min_le_left _ _⟩ S₃ (h₃.mono hle)

/-- **Every list of regular levels has a value.** -/
theorem exists_hasValue (hl : S.IsSlabList P S.IsRegularLevel 0 l 1) :
    ∃ v, Ψ.HasValue hP S l v := by
  obtain ⟨V, ε, hR, -⟩ := SurfaceDiagram.exists_isRoom hP hl (fun _ => U)
    fun _ _ _ x hx _ => S.fst_mem_of_mem_support hx
  obtain ⟨S₁, h₁⟩ := hR.exists_isStraightened hR.pos le_rfl
  exact ⟨_, V, ε, hR, fun δ hδ S' h => Ψ.diagramValue_eq_of_isRoom hP hR hδ ⟨hR.pos, le_rfl⟩ h h₁⟩

/-- **A list of regular levels has one value.** -/
theorem HasValue.unique {v v' : Ψ.base hP A ⟶ Ψ.base hP B} (h : Ψ.HasValue hP S l v)
    (h' : Ψ.HasValue hP S l v') : v = v' := by
  obtain ⟨V, ε, hR, hv⟩ := h
  obtain ⟨V', ε', hR', hv'⟩ := h'
  obtain ⟨V'', ε'', hR'', hle⟩ := SurfaceDiagram.exists_isRoom hP hR.isSlabList
    (fun c => V c ⊓ V' c) fun p hp hp1 x hx hxp =>
      ⟨hR.band p hp hp1 x hx (by rw [hxp, sub_self, abs_zero]; linarith [hR.pos]),
        hR'.band p hp hp1 x hx (by rw [hxp, sub_self, abs_zero]; linarith [hR'.pos])⟩
  obtain ⟨S₁, h₁⟩ := hR''.exists_isStraightened hR''.pos le_rfl
  have hm := (⟨hR''.pos, le_rfl⟩ : ε'' ∈ Ioc (0 : ℝ) ε'')
  rw [← HasValue.eq_of_le hR hv hR'' (fun p hp hp1 => (hle p hp hp1).trans inf_le_left) hm h₁,
    ← HasValue.eq_of_le hR' hv' hR'' (fun p hp hp1 => (hle p hp hp1).trans inf_le_right) hm h₁]

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The list with every height moved by zero is the list. -/
theorem shiftList_zero : shiftList 0 l = l := by
  refine (List.map_congr_left fun p _ => ?_).trans (List.map_id l)
  exact Prod.ext rfl (show shiftLevel 0 p.2 = p.2 by simp [shiftLevel])

/-- **A list of cuts is a list of regular levels of the same value.** -/
theorem hasValue_of_isCutList (h : S.IsCutList P 0 l 1) :
    Ψ.HasValue hP S l (Ψ.diagramValue hP h) := by
  obtain ⟨v, hv⟩ := Ψ.exists_hasValue hP (h.mono fun t ht => ht.isRegularLevel)
  suffices e : Ψ.diagramValue hP h = v by rwa [e]
  obtain ⟨V, ε, hR, hv⟩ := hv
  obtain ⟨S₁, h₁⟩ := hR.exists_isStraightened hR.pos le_rfl
  obtain ⟨F₁, K₁, hF₁, hK₁U, e₁, hK₁⟩ := h₁.motion
  refine Eq.trans ?_ (hv ε ⟨hR.pos, le_rfl⟩ S₁ h₁)
  refine Ψ.diagramValue_eq_of_pair hP (IsHorizontalMotion.refl) hF₁ hK₁U
    disjoint_bot_left (by
      show S.figure = S.figure.mapSpace fun y => y
      rw [SurfaceFigure.mapSpace_id]) e₁ h h₁.isCutList (fun x hx => ?_)
    (fun x hx => absurd hx (Set.notMem_empty x)) fun Z g g' hZS => ?_
  · obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₁ x hx
    have := hR.stays le_rfl hR.pos.le hR.pos le_rfl
      (by rw [zero_sub, abs_neg, abs_of_pos hR.pos]; linarith [hR.pos]) hp hp1 hpV hpx
    rwa [shiftList_zero] at this
  · have g₀ : Z.IsCutList P 0 (shiftList 0 l) 1 := by rwa [shiftList_zero]
    refine Eq.trans (Ψ.cutValue_list_congr hP _ _ g g₀ shiftList_zero.symm)
      (Ψ.diagramValue_shift hP hR hR.pos g' g₀ fun p hp hp1 x hx hxI => ?_).symm
    obtain ⟨y, hy, -, rfl | hK | hK⟩ := hZS x hx
    · exact hR.band p hp hp1 x hy (abs_le.2 ⟨by linarith [hxI.1, hR.pos],
        by linarith [hxI.2, hR.pos]⟩)
    · exact absurd hK (Set.notMem_empty x)
    · obtain ⟨q, hq, -, hqV, hqx⟩ := hK₁ x hK
      obtain ⟨t, ht, htq⟩ := exists_mem_slabs l 0 hq
      have e : t.2.2 = q.2 := congrArg Prod.snd htq
      obtain ⟨b1, b2⟩ := abs_lt.1 hqx
      have hgap := hR.gap t ht
      rcases hR.isSlabList.height_cases hR.gap t ht p hp with h' | h' | h' | h'
      · linarith [hxI.1, hxI.2, hR.pos]
      · linarith [hxI.1, hxI.2, hR.pos]
      · rwa [← e, ← h'] at hqV
      · linarith [hxI.1, hxI.2, hR.pos]

/-- **Refining a list of regular levels keeps its value.** -/
theorem HasValue.of_refines {v : Ψ.base hP A ⟶ Ψ.base hP B} (hv : Ψ.HasValue hP S l' v)
    (hl : S.IsSlabList P S.IsRegularLevel 0 l 1) (hr : SlabRefines l l') :
    Ψ.HasValue hP S l v := by
  obtain ⟨v₀, hv₀⟩ := Ψ.exists_hasValue hP hl
  suffices e : v₀ = v by rwa [← e]
  obtain ⟨V₀, ε₀, hR₀, hw₀⟩ := hv₀
  obtain ⟨V', ε', hR', hw'⟩ := hv
  have hmem : ∀ p ∈ l, p.2 < 1 → ∃ q ∈ l', q.2 = p.2 := fun p hp _ => by
    obtain ⟨t, ht, rfl⟩ := exists_mem_slabs l 0 hp
    obtain ⟨-, -, ⟨t', ht', e⟩, -⟩ := hR'.isSlabList.exists_slab_of_refines hr t ht
    exact ⟨t'.2, mem_of_mem_slabs l' 0 ht', e⟩
  classical
  obtain ⟨V, ε₁, hR, hle⟩ := SurfaceDiagram.exists_isRoom hP hR'.isSlabList
    (fun c => V' c ⊓ if ∃ p ∈ l, p.2 = c then V₀ c else ⊤) fun q hq hq1 x hx hxq => by
      refine ⟨hR'.band q hq hq1 x hx (by rw [hxq, sub_self, abs_zero]; linarith [hR'.pos]), ?_⟩
      show x.1 ∈ ((if ∃ p ∈ l, p.2 = q.2 then V₀ q.2 else ⊤ : Opens M) : Set M)
      split
      · next h =>
        obtain ⟨p, hp, hpq⟩ := h
        rw [← hpq]
        exact hR₀.band p hp (hpq ▸ hq1) x hx
          (by rw [hxq, hpq, sub_self, abs_zero]; linarith [hR₀.pos])
      · trivial
  have hle₀ : ∀ p ∈ l, p.2 < 1 → V p.2 ≤ V₀ p.2 := fun p hp hp1 => by
    obtain ⟨q, hq, e⟩ := hmem p hp hp1
    have := (hle q hq (e ▸ hp1)).trans inf_le_right
    rw [e, if_pos ⟨p, hp, rfl⟩] at this
    exact this
  set δ := min ε₁ ε₀ with hδ
  have hδ0 : 0 < δ := lt_min hR.pos hR₀.pos
  obtain ⟨S₁, h₁⟩ := hR.exists_isStraightened hδ0 (min_le_left _ _)
  obtain ⟨S₂, h₂⟩ := hR₀.exists_isStraightened (half_pos hδ0)
    (by linarith [min_le_right ε₁ ε₀])
  rw [← hw₀ _ ⟨half_pos hδ0, by linarith [min_le_right ε₁ ε₀]⟩ S₂ h₂,
    ← HasValue.eq_of_le hR' hw' hR (fun q hq hq1 => (hle q hq hq1).trans inf_le_left)
      ⟨hδ0, min_le_left _ _⟩ h₁]
  -- the straightening of the refinement is one of the list
  have hmemP : ∀ p ∈ shiftList δ l, P p.1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, ht, rfl⟩ := exists_mem_slabs l 0 hq
    exact (hl.of_mem_slabs ht).1
  have g₁ : S₁.IsCutList P 0 (shiftList δ l) 1 :=
    h₁.isCutList.of_refines (hr.map _) hmemP
  rw [show Ψ.diagramValue hP h₁.isCutList = Ψ.diagramValue hP g₁ from
    Ψ.cutValue_refines hP _ _ g₁ h₁.isCutList (hr.map _)]
  obtain ⟨F₁, K₁, hF₁, -, e₁, hK₁⟩ := h₁.motion
  obtain ⟨F₂, K₂, hF₂, hK₂U, e₂, hK₂⟩ := h₂.motion
  have hδε : δ ≤ ε₁ := min_le_left _ _
  have hδε₀ : δ ≤ ε₀ := min_le_right _ _
  have hd : Disjoint K₁ K₂ := Set.disjoint_left.2 fun x hx₁ hx₂ => by
    obtain ⟨p, hp, hp1, -, hpx⟩ := hK₁ x hx₁
    obtain ⟨q, hq, hq1, -, hqx⟩ := hK₂ x hx₂
    obtain ⟨q', hq', e'⟩ := hmem q hq hq1
    obtain ⟨t, ht, htp⟩ := exists_mem_slabs l' 0 hp
    have e : t.2.2 = p.2 := congrArg Prod.snd htp
    have hgap := hR.gap t ht
    obtain ⟨a1, a2⟩ := abs_lt.1 hpx
    obtain ⟨b1, b2⟩ := abs_lt.1 hqx
    rcases hR.isSlabList.height_cases hR.gap t ht q' hq' with h | h | h | h <;> linarith
  refine (Ψ.diagramValue_eq_of_pair hP hF₁ hF₂ hK₂U hd e₁ e₂ g₁ h₂.isCutList (fun x hx => ?_)
    (fun x hx => ?_) fun Z g g' hZS => Ψ.diagramValue_shift hP hR₀ (by linarith) g g'
      fun p hp hp1 x hx hxI => ?_).symm
  · obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₂ x hx
    exact hR₀.stays hδ0.le hδε₀ (half_pos hδ0) (by linarith)
      (le_abs.2 (Or.inl (by linarith))) hp hp1 hpV hpx
  · obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₁ x hx
    intro t ht
    have hfine := hR.stays (δ := δ / 2) (by linarith) (by linarith) hδ0 hδε
      (le_abs.2 (Or.inr (by linarith))) hp hp1 hpV hpx
    rw [shiftList, ← shiftLevel_zero (δ / 2), slabs_map] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨-, ⟨u, hu, eu⟩, ⟨w, hw, ew⟩, hcov⟩ := hR'.isSlabList.exists_slab_of_refines hr s hs
    have hmap : ∀ u ∈ slabs 0 l', (shiftLevel (δ / 2) u.1, u.2.1, shiftLevel (δ / 2) u.2.2) ∈
        slabs 0 (shiftList (δ / 2) l') := fun u hu => by
      rw [shiftList, ← shiftLevel_zero (δ / 2), slabs_map]
      exact List.mem_map.2 ⟨u, hu, rfl⟩
    refine ⟨eu ▸ (hfine _ (hmap u hu)).1, ew ▸ (hfine _ (hmap w hw)).2.1, fun hxI => ?_⟩
    replace hxI : x.2 ∈ Icc (shiftLevel (δ / 2) s.1) (shiftLevel (δ / 2) s.2.2) := hxI
    obtain ⟨b1, b2⟩ := abs_lt.1 hpx
    obtain ⟨c1, -⟩ := SurfaceDiagram.shiftLevel_mem_Icc (half_pos hδ0).le s.1
    obtain ⟨-, c2⟩ := SurfaceDiagram.shiftLevel_mem_Icc (half_pos hδ0).le s.2.2
    rcases le_or_gt x.2 s.2.2 with hle' | hgt
    · obtain ⟨u', hu', huI, hus⟩ := hcov x.2 ⟨c1.trans hxI.1, hle'⟩
      exact hus (hR.le p hp hp1 u' hu' (hR.adjacent hp hu' (h := x.2)
        (abs_le.2 ⟨by linarith, by linarith⟩) ⟨by linarith [huI.1], by linarith [huI.2]⟩) hpV)
    · obtain ⟨-, -, g3, -⟩ := hl.of_mem_slabs hs
      obtain ⟨u', hu', huI, hus⟩ := hcov s.2.2 ⟨g3.le, le_rfl⟩
      exact hus (hR.le p hp hp1 u' hu' (hR.adjacent hp hu' (h := x.2)
        (abs_le.2 ⟨by linarith, by linarith⟩)
        ⟨by linarith [huI.1], by linarith [huI.2, hxI.2]⟩) hpV)
  · obtain ⟨y, hy, -, hor⟩ := hZS x hx
    rcases hor with rfl | hK | hK
    · exact hR₀.band p hp hp1 x hy (abs_le.2 ⟨by linarith [hxI.1, hR₀.pos],
        by linarith [hxI.2, hR₀.pos]⟩)
    · obtain ⟨q, hq, -, hqV, hqx⟩ := hK₁ x hK
      obtain ⟨p', hp', e'⟩ := hmem p hp hp1
      obtain ⟨t, ht, htq⟩ := exists_mem_slabs l' 0 hq
      have e : t.2.2 = q.2 := congrArg Prod.snd htq
      have hgap := hR.gap t ht
      obtain ⟨b1, b2⟩ := abs_lt.1 hqx
      refine hle₀ p hp hp1 ?_
      rcases hR.isSlabList.height_cases hR.gap t ht p' hp' with h | h | h | h
      · linarith [hxI.1, hxI.2]
      · linarith [hxI.1, hxI.2]
      · rwa [← e', h, e]
      · linarith [hxI.1, hxI.2]
    · obtain ⟨q, hq, -, hqV, hqx⟩ := hK₂ x hK
      obtain ⟨t, ht, htq⟩ := exists_mem_slabs l 0 hq
      have e : t.2.2 = q.2 := congrArg Prod.snd htq
      have hgap := hR₀.gap t ht
      obtain ⟨b1, b2⟩ := abs_lt.1 hqx
      rcases hR₀.isSlabList.height_cases hR₀.gap t ht p hp with h | h | h | h
      · linarith [hxI.1, hxI.2]
      · linarith [hxI.1, hxI.2]
      · rwa [h, e]
      · linarith [hxI.1, hxI.2]

end SkeinSystem

end RibbonGraphB

end
