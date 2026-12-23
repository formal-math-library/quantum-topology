import Canon.Lyubashenko.Proofs.Bichrome.Middle

/-!
# Moves of kept generators

A move of crossings, maxima and red minima is a move of the words that are left, and a kept
generator that passes a lowered one passes its carrying word.

## Main results

* `Lyubashenko.Bichrome.related_kept_move`: a move of kept generators.
* `Lyubashenko.Bichrome.related_kept_left`, `Lyubashenko.Bichrome.related_kept_right`: a kept
  generator and a lowered one commute.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Words

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

theorem carryWord_eq_map (l s r b t : List (TangleEnd κ)) :
    carryWord (Coupon := Coupon) l s r b t =
      (carryWord [] s r b t).map (Slice.whisker · l []) := by
  simp [carryWord, Function.comp_def, Slice.whisker_whisker]

theorem keep_lift {y : Generator κ (NoCoupon κ)} (h : ∀ a, y = .cup a → red a.1) :
    keep red (y.liftNoCoupon : Generator κ Coupon) = some y := by
  cases y with
  | coupon box => exact nomatch box
  | cup a => simp [Generator.liftNoCoupon, keep, h a rfl]
  | _ => rfl

/-- A word of kept generators is its own normal form. -/
theorem nf_lift : ∀ {w : List (Slice κ (NoCoupon κ))}, (∀ x ∈ w, ∀ a, x.gen = .cup a → red a.1) →
    nf red (w.map (Slice.liftNoCoupon (Coupon := Coupon))) = ⟨[], [], w⟩
  | [], _ => rfl
  | x :: w, h => by
    rw [List.map_cons, nf, nf_lift fun y hy => h y (List.mem_cons_of_mem x hy),
      low_of_keep (g := x.gen) (keep_lift (h x List.mem_cons_self))]
    simp [Normal.below]

theorem src_tgt_lift (y : Generator κ (NoCoupon κ)) :
    (y.liftNoCoupon : Generator κ Coupon).src = y.src ∧
      (y.liftNoCoupon : Generator κ Coupon).tgt = y.tgt := by
  cases y with
  | coupon box => exact nomatch box
  | _ => exact ⟨rfl, rfl⟩

/-- A kept generator on the left passes a carrying word. -/
theorem wordIsotopic_kept_left (y : Generator κ (NoCoupon κ)) (g : Generator κ Coupon)
    (l m r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := NoCoupon κ) (l ++ (y.src ++ (m ++ (g.src ++ (r ++ block g)))))
      (l ++ (y.tgt ++ (m ++ (g.tgt ++ r))))
      (⟨l, y, m ++ (g.src ++ (r ++ block g))⟩ ::
        carryWord (l ++ (y.tgt ++ m)) g.src r (block g) g.tgt)
      (carryWord (l ++ (y.src ++ m)) g.src r (block g) g.tgt ++
        [⟨l, y, m ++ (g.tgt ++ r)⟩]) := by
  have hy : IsPath y.src [(⟨[], y, []⟩ : Slice κ (NoCoupon κ))] y.tgt := by
    simp [IsPath, Slice.src, Slice.tgt]
  have hX : IsPath (g.src ++ (r ++ block g))
      (carryWord (Coupon := NoCoupon κ) [] g.src r (block g) g.tgt) (g.tgt ++ r) := by
    simpa [block] using isPath_carryWord (Coupon := NoCoupon κ) [] g.src r g.tgt
  have e := (wordIsotopic_comm hy hX m).whisker l []
  rw [carryWord_eq_map (l ++ (y.tgt ++ m)), carryWord_eq_map (l ++ (y.src ++ m))]
  simpa [Function.comp_def, Slice.whisker, List.append_assoc] using e

/-- A kept generator on the right passes a carrying word. -/
theorem wordIsotopic_kept_right (g : Generator κ Coupon) (y : Generator κ (NoCoupon κ))
    (l m r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := NoCoupon κ) (l ++ (g.src ++ (m ++ (y.src ++ (r ++ block g)))))
      (l ++ (g.tgt ++ (m ++ (y.tgt ++ r))))
      (carryWord l g.src (m ++ (y.src ++ r)) (block g) g.tgt ++ [⟨l ++ (g.tgt ++ m), y, r⟩])
      (⟨l ++ (g.src ++ m), y, r ++ block g⟩ ::
        carryWord l g.src (m ++ (y.tgt ++ r)) (block g) g.tgt) := by
  have hY : IsPath (m ++ (y.src ++ r)) [(⟨m, y, r⟩ : Slice κ (NoCoupon κ))]
      (m ++ (y.tgt ++ r)) := by
    simp [IsPath, Slice.src, Slice.tgt]
  have hY' : IsPath (g.tgt ++ (m ++ (y.src ++ r)))
      [(⟨g.tgt ++ m, y, r⟩ : Slice κ (NoCoupon κ))] (g.tgt ++ (m ++ (y.tgt ++ r))) := by
    simp [IsPath, Slice.src, Slice.tgt]
  have hc : IsPath (g.src ++ dualEnds g.src) (capsWord (Coupon := NoCoupon κ) g.src) [] :=
    isPath_capsWord g.src
  have e₁ := wordIsotopic_comm hc hY' []
  have pb : IsPath (g.src ++ ((m ++ (y.src ++ r)) ++ block g))
      ((braidWord (Coupon := NoCoupon κ) true (m ++ (y.src ++ r)) (block g)).map
        (Slice.whisker · g.src [])) (g.src ++ (block g ++ (m ++ (y.src ++ r)))) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon κ) true (m ++ (y.src ++ r)) (block g)).whisker
      g.src []
  have e₂ := ((wordIsotopic_braidWord_natural_left true (block g) hY).symm.whisker g.src []).cast
    (s' := g.src ++ ((m ++ (y.src ++ r)) ++ block g))
    (t' := g.src ++ (block g ++ (m ++ (y.tgt ++ r)))) (by simp) (by simp)
  have pc : IsPath (g.src ++ (block g ++ (m ++ (y.tgt ++ r))))
      ((capsWord (Coupon := NoCoupon κ) g.src).map
        (Slice.whisker · [] (g.tgt ++ (m ++ (y.tgt ++ r))))) (g.tgt ++ (m ++ (y.tgt ++ r))) := by
    simpa [block] using hc.whisker [] (g.tgt ++ (m ++ (y.tgt ++ r)))
  have h₁ := (e₁.cast (s' := g.src ++ (block g ++ (m ++ (y.src ++ r))))
    (t' := g.tgt ++ (m ++ (y.tgt ++ r))) (by simp [block]) (by simp)).appendLeft pb
  have h₂ := e₂.appendRight pc
  simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append, List.append_assoc, block] at h₁ h₂
  have h := ((h₁.trans h₂).whisker l []).cast
    (s' := l ++ (g.src ++ (m ++ (y.src ++ (r ++ block g)))))
    (t' := l ++ (g.tgt ++ (m ++ (y.tgt ++ r)))) (by simp [block]) (by simp)
  simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.append_nil] at h
  simpa [carryWord, block, Function.comp_def, Slice.whisker, List.append_assoc] using h

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- Middles whose normal forms have the same ends and isotopic words are related. -/
theorem related_of_nf (hj : IsRightDualCoend F j) {S T : List (TangleEnd C)} {u₁ u₂ a : List (Sl C)}
    (hu₁ : IsPath S u₁ T) (ha : IsPath T a []) (su₁ : IsSeparated red u₁)
    (sa : IsSeparated red a) (he : (nf red u₂).ends = (nf red u₁).ends)
    (hv : (nf red u₂).vec = (nf red u₁).vec)
    (h : WordIsotopic (S ++ (nf red u₁).ends) T (nf red u₁).word (nf red u₂).word) :
    Related j α red S (nf red a).ends (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
      ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
      (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word := by
  have up := isUpper_nf hu₁ ha su₁ sa
  have e : (nf red (u₂ ++ a)).ends = (nf red (u₁ ++ a)).ends := by
    simp [nf_append, Normal.below, he]
  rw [e, hv]
  refine related_of_wordIsotopic hj up.create up.blue ?_
  have := (h.whisker [] (nf red a).ends).cast (s' := S ++ (nf red (u₁ ++ a)).ends)
    (t' := T ++ (nf red a).ends) (by simp [nf_append, Normal.below]) (by simp)
  simpa [nf_append, Normal.below] using this.appendRight (reads_nf ha sa).word

/-- A move of kept generators. -/
theorem related_kept_move (hj : IsRightDualCoend F j) {w w' : List (Slice C (NoCoupon C))}
    (hm : Move w w') {s t : List (TangleEnd C)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    (hc : ∀ x ∈ w, ∀ a, x.gen = .cup a → red a.1) (hc' : ∀ x ∈ w', ∀ a, x.gen = .cup a → red a.1)
    (l r : List (TangleEnd C)) {a : List (Sl C)} (ha : IsPath (l ++ (t ++ r)) a [])
    (sa : IsSeparated red a) :
    Related j α red (l ++ (s ++ r)) (nf red a).ends
      (nf red ((w.map Slice.liftNoCoupon).map (Slice.whisker · l r) ++ a)).ends
      (nf red ((w'.map Slice.liftNoCoupon).map (Slice.whisker · l r) ++ a)).ends
      ((nf red ((w.map Slice.liftNoCoupon).map (Slice.whisker · l r))).vec.map
        (Slice.whisker · [] (nf red a).ends))
      ((nf red ((w'.map Slice.liftNoCoupon).map (Slice.whisker · l r))).vec.map
        (Slice.whisker · [] (nf red a).ends))
      (nf red ((w.map Slice.liftNoCoupon).map (Slice.whisker · l r) ++ a)).word
      (nf red ((w'.map Slice.liftNoCoupon).map (Slice.whisker · l r) ++ a)).word := by
  have kept : ∀ {v : List (Slice C (NoCoupon C))}, (∀ x ∈ v, ∀ a, x.gen = .cup a → red a.1) →
      nf red ((v.map (Slice.liftNoCoupon (Coupon := Box C))).map (Slice.whisker · l r)) =
        ⟨[], [], v.map (Slice.whisker · l r)⟩ := by
    intro v hv
    rw [← map_liftNoCoupon_whisker]
    refine nf_lift fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hv y hy
  refine related_of_nf hj ?_ ha ?_ sa (by rw [kept hc, kept hc'])
    (by rw [kept hc, kept hc']) ?_
  · have h' : IsPath s (w.map (Slice.liftNoCoupon (Coupon := Box C))) t := by
      clear hm hw' hc hc' ha kept
      induction w generalizing s with
      | nil => exact hw
      | cons x w ih =>
        obtain ⟨e, hw⟩ := hw
        obtain ⟨h₁, h₂⟩ := src_tgt_lift (Coupon := Box C) x.gen
        refine ⟨by simpa [Slice.src, h₁] using e, ?_⟩
        simpa [Slice.tgt, h₂] using ih hw
    simpa using h'.whisker l r
  · intro x hx hk
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp [Slice.whisker, keep_lift (hc y hy)] at hk
  · rw [kept hc, kept hc']
    simpa using (WordIsotopic.of_move (Or.inl hm) hw hw').whisker l r

/-- A kept generator below a lowered one on its right commutes with it. -/
theorem related_kept_left (hj : IsRightDualCoend F j) {y : Generator C (NoCoupon C)}
    (hy : ∀ a, y = .cup a → red a.1) {g : Generator C (Box C)} (hg : keep red g = none)
    (hb : ∀ a ∈ block g, ¬ red a.1) (l m r : List (TangleEnd C)) {a : List (Sl C)}
    (ha : IsPath (l ++ (y.tgt ++ (m ++ (g.tgt ++ r)))) a []) (sa : IsSeparated red a)
    {u₁ u₂ : List (Sl C)}
    (h₁ : u₁ = [⟨l, y.liftNoCoupon, m ++ (g.src ++ r)⟩, ⟨l ++ (y.tgt ++ m), g, r⟩])
    (h₂ : u₂ = [⟨l ++ (y.src ++ m), g, r⟩, ⟨l, y.liftNoCoupon, m ++ (g.tgt ++ r)⟩]) :
    Related j α red (l ++ (y.src ++ (m ++ (g.src ++ r)))) (nf red a).ends
      (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
      ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
      (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word := by
  obtain ⟨hs, ht⟩ := src_tgt_lift (Coupon := Box C) y
  have hk : keep red (y.liftNoCoupon : Generator C (Box C)) = some y := keep_lift hy
  subst h₁ h₂
  refine related_of_nf hj (T := l ++ (y.tgt ++ (m ++ (g.tgt ++ r)))) ?_ ha ?_ sa ?_ ?_ ?_
  · simp [IsPath, Slice.src, Slice.tgt, hs, ht]
  · intro x hx hk'
    rcases List.mem_pair.1 hx with rfl | rfl
    · simp [hk] at hk'
    · exact hb
  · simp [nf, Normal.below, low, hk, hg]
  · simp [nf, Normal.below, low, hk, hg]
  · simpa [nf, Normal.below, low, hk, hg, Slice.whisker] using wordIsotopic_kept_left y g l m r

/-- A kept generator above a lowered one on its left commutes with it. -/
theorem related_kept_right (hj : IsRightDualCoend F j) {y : Generator C (NoCoupon C)}
    (hy : ∀ a, y = .cup a → red a.1) {g : Generator C (Box C)} (hg : keep red g = none)
    (hb : ∀ a ∈ block g, ¬ red a.1) (l m r : List (TangleEnd C)) {a : List (Sl C)}
    (ha : IsPath (l ++ (g.tgt ++ (m ++ (y.tgt ++ r)))) a []) (sa : IsSeparated red a)
    {u₁ u₂ : List (Sl C)}
    (h₁ : u₁ = [⟨l, g, m ++ (y.src ++ r)⟩, ⟨l ++ (g.tgt ++ m), y.liftNoCoupon, r⟩])
    (h₂ : u₂ = [⟨l ++ (g.src ++ m), y.liftNoCoupon, r⟩, ⟨l, g, m ++ (y.tgt ++ r)⟩]) :
    Related j α red (l ++ (g.src ++ (m ++ (y.src ++ r)))) (nf red a).ends
      (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
      ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
      (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word := by
  obtain ⟨hs, ht⟩ := src_tgt_lift (Coupon := Box C) y
  have hk : keep red (y.liftNoCoupon : Generator C (Box C)) = some y := keep_lift hy
  subst h₁ h₂
  refine related_of_nf hj (T := l ++ (g.tgt ++ (m ++ (y.tgt ++ r)))) ?_ ha ?_ sa ?_ ?_ ?_
  · simp [IsPath, Slice.src, Slice.tgt, hs, ht]
  · intro x hx hk'
    rcases List.mem_pair.1 hx with rfl | rfl
    · exact hb
    · simp [hk] at hk'
  · simp [nf, Normal.below, low, hk, hg]
  · simp [nf, Normal.below, low, hk, hg]
  · simpa [nf, Normal.below, low, hk, hg, Slice.whisker] using wordIsotopic_kept_right g y l m r

end Lyubashenko.Bichrome
