import Canon.Lyubashenko.Proofs.Bichrome.Value

/-!
# When two middles are related

Two middles between the same lines are related when their normal forms differ by an isotopy of
words without coupons, or when, for every recolouring of the red ends, they have recoloured
copies without red minima with one value.

## Main definitions

* `Lyubashenko.Bichrome.Alike`: a recoloured copy of a slice that is no red minimum.

## Main results

* `Lyubashenko.Bichrome.related_of_wordIsotopic`, `Lyubashenko.Bichrome.related_of_alike`.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Shapes

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

/-- A recoloured copy of a slice that is no red minimum. -/
inductive Alike (red : κ → Prop) : Slice κ Coupon → Slice κ Coupon → Prop
  /-- A lowered generator. -/
  | lowered {g : Generator κ Coupon} {l r l' r' : List (TangleEnd κ)} (h : keep red g = none)
      (hl : l.length = l'.length) (hr : r.length = r'.length) :
      Alike red ⟨l, g, r⟩ ⟨l', g, r'⟩
  /-- A crossing. -/
  | crossing {l r l' r' : List (TangleEnd κ)} (a b a' b' : TangleEnd κ) (o : Bool)
      (hl : l.length = l'.length) (hr : r.length = r'.length) :
      Alike red ⟨l, .crossing a b o, r⟩ ⟨l', .crossing a' b' o, r'⟩
  /-- A maximum. -/
  | cap {l r l' r' : List (TangleEnd κ)} (a a' : TangleEnd κ)
      (hl : l.length = l'.length) (hr : r.length = r'.length) :
      Alike red ⟨l, .cap a, r⟩ ⟨l', .cap a', r'⟩

theorem Alike.low {x y : Slice κ Coupon} (h : Alike red x y) :
    (low red y).ends = (low red x).ends ∧ (low red y).vec = (low red x).vec ∧
      evs (low red y).word = evs (low red x).word := by
  cases h with
  | @lowered g l r l' r' hk hl hr =>
    rw [low_of_keep_none (x := ⟨l, g, r⟩) hk, low_of_keep_none (x := ⟨l', g, r'⟩) hk]
    exact ⟨rfl, rfl, (evs_carryWord_congr hl rfl hr rfl).symm⟩
  | @crossing l r l' r' a b a' b' o hl hr =>
    rw [low_of_keep (x := ⟨l, .crossing a b o, r⟩) rfl,
      low_of_keep (x := ⟨l', .crossing a' b' o, r'⟩) rfl]
    exact ⟨rfl, rfl, by simp [evs, evOf, hl]⟩
  | @cap l r l' r' a a' hl hr =>
    rw [low_of_keep (x := ⟨l, .cap a, r⟩) rfl, low_of_keep (x := ⟨l', .cap a', r'⟩) rfl]
    exact ⟨rfl, rfl, by simp [evs, evOf, hl]⟩

/-- The normal form of recoloured copies. -/
theorem nf_of_alike : ∀ {W W' : List (Slice κ Coupon)}, List.Forall₂ (Alike red) W W' →
    (nf red W').ends = (nf red W).ends ∧ (nf red W').vec = (nf red W).vec ∧
      evs (nf red W').word = evs (nf red W).word
  | _, _, .nil => ⟨rfl, rfl, rfl⟩
  | _, _, .cons h t => by
    obtain ⟨e₁, e₂, e₃⟩ := h.low
    obtain ⟨f₁, f₂, f₃⟩ := nf_of_alike t
    simp only [nf, Normal.below, e₁, e₂, f₁, f₂, evs_append, evs_map_whisker_right, e₃, f₃,
      and_self]

theorem isSeparated_of_alike : ∀ {W W' : List (Slice κ Coupon)}, List.Forall₂ (Alike red) W W' →
    IsSeparated red W → IsSeparated red W' ∧ ∀ y ∈ W', ∀ a, keep red y.gen ≠ some (.cup a)
  | _, _, .nil, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | _, _, .cons (a := x) h t, hs => by
    obtain ⟨i₁, i₂⟩ := isSeparated_of_alike t fun y hy => hs y (List.mem_cons_of_mem x hy)
    have hx := hs x List.mem_cons_self
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · cases h with
        | lowered hk _ _ => exact hx
        | crossing => intro hk; simp [keep] at hk
        | cap => intro hk; simp [keep] at hk
      · exact i₁ y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · cases h with
        | lowered hk _ _ => simp [hk]
        | crossing => simp [keep]
        | cap => simp [keep]
      · exact i₂ y hy

/-- Without red minima nothing but crossings and maxima is left. -/
theorem cupFree_nf : ∀ {W : List (Slice κ Coupon)},
    (∀ x ∈ W, ∀ a, keep red x.gen ≠ some (.cup a)) → CupFree (nf red W).word
  | [], _ => by simp [nf, CupFree]
  | x :: W, h => by
    refine CupFree.append (CupFree.map_whisker ?_ _ _)
      (cupFree_nf fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases hk : keep red x.gen with _ | g
    · rw [low_of_keep_none hk]
      exact cupFree_carryWord _ _ _ _ _
    · rw [low_of_keep hk]
      intro y hy a ha
      obtain rfl := List.mem_singleton.1 hy
      exact h x List.mem_cons_self a (hk.trans (congrArg some ha))

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

theorem Related.symm {S R B₁ B₂ : List (TangleEnd C)} {Φ₁ Φ₂ : List (Sl C)}
    {G₁ G₂ : List (Slice C (NoCoupon C))} (h : Related j α red S R B₁ B₂ Φ₁ Φ₂ G₁ G₂) :
    Related j α red S R B₂ B₁ Φ₂ Φ₁ G₂ G₁ :=
  ⟨h.snd, h.fst, fun L hL => (h.fit L hL).symm,
    fun L hL hf => (h.value L hL ((h.fit L hL).2 hf)).symm⟩

/-- Upper parts with the same ends and isotopic words are related. -/
theorem related_of_wordIsotopic (hj : IsRightDualCoend F j) {S R B : List (TangleEnd C)}
    {Φ : List (Sl C)} {G₁ G₂ : List (Slice C (NoCoupon C))} (hΦ : IsPath R Φ B)
    (hB : ∀ a ∈ B, ¬ red a.1) (h : WordIsotopic (S ++ B) [] G₁ G₂) :
    Related j α red S R B B Φ Φ G₁ G₂ := by
  obtain ⟨p₁, p₂, e⟩ := h
  have s := sim_of_equivalent (j := j) (α := α) hj e
  have hd : ∀ L, Recoloured red S L → (L ++ B).map Prod.snd = (S ++ B).map Prod.snd :=
    fun L hL => by simp [hL.map_snd]
  refine ⟨⟨hΦ, p₁, hB⟩, ⟨hΦ, p₂, hB⟩, fun L hL => ?_, fun L hL hf => ?_⟩
  · have hlen : (L ++ B).length = ((S ++ B).map Prod.snd).length := by
      rw [← hd L hL, List.length_map]
    exact ⟨fun hf => hf.congr fun n hn => s.mate_eq n (hlen ▸ hn),
      fun hf => hf.congr fun n hn => (s.mate_eq n (hlen ▸ hn)).symm⟩
  · exact pullW_congr (by simpa using hΦ.whisker L []) (s.zv_eq _ (hd L hL) hf)

/-- Middles are related if all recolourings of the first line carry recoloured copies without
red minima that pull back alike. -/
theorem related_of_alike {S T : List (TangleEnd C)} {u₁ u₂ a : List (Sl C)}
    (hu₁ : IsPath S u₁ T) (hu₂ : IsPath S u₂ T) (ha : IsPath T a [])
    (su₁ : IsSeparated red u₁) (su₂ : IsSeparated red u₂) (sa : IsSeparated red a)
    (h : ∀ L, Recoloured red S L → ∃ (T' : List (TangleEnd C)) (w₁ w₂ : List (Sl C)),
      List.Forall₂ (Alike red) u₁ w₁ ∧ List.Forall₂ (Alike red) u₂ w₂ ∧
      IsPath L w₁ T' ∧ IsPath L w₂ T' ∧
      ∀ (R : List (TangleEnd C)) (K : Val C),
        pullW (w₁.map (Slice.whisker · [] R)) K (L ++ R) =
          pullW (w₂.map (Slice.whisker · [] R)) K (L ++ R)) :
    Related j α red S (nf red a).ends (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
      ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
      (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word := by
  have side : ∀ {u w : List (Sl C)} {L T' : List (TangleEnd C)}, IsSeparated red u →
      List.Forall₂ (Alike red) u w → IsPath L w T' →
      (Fit (mate (evs (nf red (u ++ a)).word)) (L ++ (nf red (u ++ a)).ends) ↔
        Fit (mate (evs (nf red a).word)) (T' ++ (nf red a).ends)) ∧
      pullW (((nf red u).vec.map (Slice.whisker · [] (nf red a).ends)).map (Slice.whisker · L []))
          (zv j α (evs (nf red (u ++ a)).word)) (L ++ (nf red a).ends) =
        pullW (w.map (Slice.whisker · [] (nf red a).ends)) (zv j α (evs (nf red a).word))
          (L ++ (nf red a).ends) := by
    intro u w L T' su hw hp
    obtain ⟨sw, cw⟩ := isSeparated_of_alike hw su
    obtain ⟨e₁, e₂, e₃⟩ := nf_of_alike hw
    have rw' := reads_nf hp sw
    set R := (nf red a).ends with hR
    have hev : evs (nf red (u ++ a)).word = evs (nf red w).word ++ evs (nf red a).word := by
      simp [nf_append, Normal.below, evs_append, e₃]
    have hends : (nf red (u ++ a)).ends = (nf red w).ends ++ R := by
      simp [nf_append, Normal.below, e₁, R]
    have hfree : CupFree (nf red w).word := cupFree_nf cw
    refine ⟨?_, ?_⟩
    · rw [hev, hends]
      have p : IsPath (L ++ ((nf red w).ends ++ R))
          ((nf red w).word.map (Slice.whisker · [] R)) (T' ++ R) := by
        simpa using rw'.word.whisker [] R
      have := fit_cupFree_iff (evs (nf red a).word) p (hfree.map_whisker _ _)
      rwa [evs_map_whisker_right] at this
    · have e := pullW_nf (j := j) (α := α) red (evs (nf red a).word) hp sw cw R
      rw [hev, ← e₂]
      simpa [Function.comp_def, Slice.whisker_whisker] using e
  refine ⟨isUpper_nf hu₁ ha su₁ sa, isUpper_nf hu₂ ha su₂ sa, fun L hL => ?_,
    fun L hL _ => ?_⟩
  · obtain ⟨T', w₁, w₂, a₁, a₂, p₁, p₂, -⟩ := h L hL
    exact (side su₁ a₁ p₁).1.trans (side su₂ a₂ p₂).1.symm
  · obtain ⟨T', w₁, w₂, a₁, a₂, p₁, p₂, e⟩ := h L hL
    exact ((side su₁ a₁ p₁).2.trans (e _ _)).trans (side su₂ a₂ p₂).2.symm

end Lyubashenko.Bichrome
