import Canon.Lyubashenko.Proofs.Bichrome.Lowering

/-!
# The normal form of a word with red and blue colours

Coupons and minima of blue colours are lowered to the bottom line, from the top of the word down;
crossings, maxima and red minima are kept.  What is left is a word without coupons on the first
line followed by the ends of the lowered generators.

## Main definitions

* `Lyubashenko.Bichrome.keep`: the generators that are kept.
* `Lyubashenko.Bichrome.Normal`: ends, their word and the word that is left.
* `Lyubashenko.Bichrome.nf`: the normal form.

## Main results

* `Lyubashenko.Bichrome.reads_nf`: the paths of the normal form and the colours on them.
* `Lyubashenko.Bichrome.exists_mem_ends`: a blue colour of the last line is on the first line or
  among the ends.
-/

open Canon Canon.SlicedTangle Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} (red : κ → Prop)

open Classical in
/-- A crossing, a maximum or a red minimum; the other generators are lowered. -/
def keep : Generator κ Coupon → Option (Generator κ (NoCoupon κ))
  | .crossing a b o => some (.crossing a b o)
  | .cap a => some (.cap a)
  | .cup a => if red a.1 then some (.cup a) else none
  | .coupon _ => none

variable {red}

theorem liftNoCoupon_of_keep {g : Generator κ Coupon} {g' : Generator κ (NoCoupon κ)}
    (h : keep red g = some g') : g'.liftNoCoupon = g := by
  cases g with
  | crossing a b o => cases h; rfl
  | cap a => cases h; rfl
  | cup a =>
    simp only [keep] at h
    split_ifs at h
    cases h; rfl
  | coupon box => simp [keep] at h

theorem src_tgt_of_keep {g : Generator κ Coupon} {g' : Generator κ (NoCoupon κ)}
    (h : keep red g = some g') : g'.src = g.src ∧ g'.tgt = g.tgt := by
  rw [← liftNoCoupon_of_keep h]
  cases g' with
  | coupon box => exact nomatch box
  | _ => exact ⟨rfl, rfl⟩

theorem red_of_keep_cup {g : Generator κ Coupon} {a : TangleEnd κ}
    (h : keep red g = some (.cup a)) : red a.1 := by
  cases g with
  | cup b =>
    simp only [keep] at h
    split_ifs at h with hb
    cases h
    exact hb
  | _ => simp [keep] at h

variable (red)

/-- The lowered ends, the word that creates them and the word that is left. -/
structure Normal (κ : Type w) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) where
  /-- The ends. -/
  ends : List (TangleEnd κ)
  /-- The word that creates them. -/
  vec : List (Slice κ Coupon)
  /-- The word that is left. -/
  word : List (Slice κ (NoCoupon κ))

/-- One normal form below another: the upper ends stay on the right. -/
def Normal.below (N M : Normal κ Coupon) : Normal κ Coupon :=
  ⟨N.ends ++ M.ends, M.vec ++ N.vec.map (Slice.whisker · [] M.ends),
    N.word.map (Slice.whisker · [] M.ends) ++ M.word⟩

/-- The normal form of one slice. -/
def low (x : Slice κ Coupon) : Normal κ Coupon :=
  match keep red x.gen with
  | some g => ⟨[], [], [⟨x.left, g, x.right⟩]⟩
  | none => ⟨block x.gen, blockWord x.gen,
      carryWord x.left x.gen.src x.right (block x.gen) x.gen.tgt⟩

/-- The normal form of a word. -/
def nf : List (Slice κ Coupon) → Normal κ Coupon
  | [] => ⟨[], [], []⟩
  | x :: W => (low red x).below (nf W)

/-- The lowered generators of a word have blue ends. -/
def IsSeparated (W : List (Slice κ Coupon)) : Prop :=
  ∀ x ∈ W, keep red x.gen = none → ∀ a ∈ block x.gen, ¬ red a.1

variable {red}

theorem Normal.below_assoc (N M P : Normal κ Coupon) :
    (N.below M).below P = N.below (M.below P) := by
  simp [Normal.below, Function.comp_def, Slice.whisker_whisker]

theorem nf_append : ∀ u W : List (Slice κ Coupon),
    nf red (u ++ W) = (nf red u).below (nf red W)
  | [], W => by simp [nf, Normal.below]
  | x :: u, W => by simp [nf, nf_append u W, Normal.below_assoc]

theorem low_of_keep {x : Slice κ Coupon} {g : Generator κ (NoCoupon κ)}
    (h : keep red x.gen = some g) : low red x = ⟨[], [], [⟨x.left, g, x.right⟩]⟩ := by
  simp [low, h]

theorem low_of_keep_none {x : Slice κ Coupon} (h : keep red x.gen = none) :
    low red x = ⟨block x.gen, blockWord x.gen,
      carryWord x.left x.gen.src x.right (block x.gen) x.gen.tgt⟩ := by
  simp [low, h]

theorem nf_singleton (x : Slice κ Coupon) : nf red [x] = low red x := by
  simp [nf, Normal.below]

/-- Crossings and maxima only. -/
def CupFree (u : List (Slice κ (NoCoupon κ))) : Prop := ∀ x ∈ u, ∀ a, x.gen ≠ .cup a

theorem CupFree.map_whisker {u : List (Slice κ (NoCoupon κ))} (h : CupFree u)
    (l r : List (TangleEnd κ)) : CupFree (u.map (Slice.whisker · l r)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy

theorem CupFree.append {u v : List (Slice κ (NoCoupon κ))} (hu : CupFree u) (hv : CupFree v) :
    CupFree (u ++ v) :=
  fun x hx => (List.mem_append.1 hx).elim (hu x) (hv x)

theorem cupFree_passRight (a : TangleEnd κ) (o : Bool) :
    ∀ s : List (TangleEnd κ), CupFree (passRight a o s)
  | [] => by simp [CupFree, passRight]
  | b :: s => by
    rw [passRight, ← List.singleton_append]
    exact CupFree.append (by simp [CupFree]) ((cupFree_passRight a o s).map_whisker _ _)

theorem cupFree_braidWord (o : Bool) :
    ∀ s t : List (TangleEnd κ), CupFree (braidWord o s t)
  | [], _ => by simp [CupFree, braidWord]
  | a :: s, t => by
    rw [braidWord]
    exact ((cupFree_braidWord o s t).map_whisker _ _).append
      ((cupFree_passRight a o t).map_whisker _ _)

theorem cupFree_capsWord : ∀ s : List (TangleEnd κ), CupFree (capsWord s)
  | [] => by simp [CupFree, capsWord]
  | a :: s => by
    rw [capsWord]
    exact ((cupFree_capsWord s).map_whisker _ _).append (by simp [CupFree])

theorem cupFree_carryWord (l s r b t : List (TangleEnd κ)) : CupFree (carryWord l s r b t) :=
  ((cupFree_braidWord _ _ _).map_whisker _ _).append ((cupFree_capsWord s).map_whisker _ _)

/-- What the parts of the normal form of a word between the lines `s` and `t` are. -/
structure Normal.Reads (red : κ → Prop) (N : Normal κ Coupon) (s t : List (TangleEnd κ)) :
    Prop where
  /-- The ends are created from no points. -/
  vec : IsPath [] N.vec N.ends
  /-- The word that is left leads from the line and the ends to the last line. -/
  word : IsPath (s ++ N.ends) N.word t
  /-- The ends are blue. -/
  blue : ∀ a ∈ N.ends, ¬ red a.1
  /-- The minima that are left are red. -/
  cups : ∀ x ∈ N.word, ∀ a, x.gen = .cup a → red a.1

theorem Normal.Reads.below {N M : Normal κ Coupon} {s t u : List (TangleEnd κ)}
    (hN : N.Reads red s t) (hM : M.Reads red t u) : (N.below M).Reads red s u where
  vec := hM.vec.append (by simpa [Normal.below] using hN.vec.whisker [] M.ends)
  word := IsPath.append (by simpa [Normal.below] using hN.word.whisker [] M.ends) hM.word
  blue a ha := (List.mem_append.1 ha).elim (hN.blue a) (hM.blue a)
  cups x hx a ha := by
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact hN.cups y hy a ha
    · exact hM.cups x h a ha

/-- The normal form of one slice. -/
theorem reads_low {x : Slice κ Coupon}
    (hx : keep red x.gen = none → ∀ a ∈ block x.gen, ¬ red a.1) :
    (low red x).Reads red x.src x.tgt := by
  rcases hk : keep red x.gen with _ | g
  · rw [low_of_keep_none hk]
    refine ⟨isPath_blockWord _, ?_, hx hk, fun y hy a ha =>
      absurd ha (cupFree_carryWord _ _ _ _ _ y hy a)⟩
    simpa [Slice.src, Slice.tgt, block] using
      isPath_carryWord (Coupon := NoCoupon κ) x.left x.gen.src x.right x.gen.tgt
  · obtain ⟨hs, ht⟩ := src_tgt_of_keep hk
    rw [low_of_keep hk]
    refine ⟨rfl, ?_, by simp, fun y hy a ha => ?_⟩
    · simp [IsPath, Slice.src, Slice.tgt, hs, ht]
    · obtain rfl := List.mem_singleton.1 hy
      exact red_of_keep_cup (hk.trans (congrArg some ha))

/-- The normal form of a word whose lowered generators have blue ends. -/
theorem reads_nf : ∀ {W : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPath s W t → IsSeparated red W → (nf red W).Reads red s t
  | [], _, _, h, _ => by
    obtain rfl := h
    exact ⟨rfl, by simp [nf, IsPath], by simp [nf], by simp [nf]⟩
  | x :: W, _, _, ⟨rfl, h⟩, hW =>
    (reads_low (hW x List.mem_cons_self)).below
      (reads_nf h fun y hy => hW y (List.mem_cons_of_mem x hy))

/-- A blue colour of the last line is on the first line or among the lowered ends. -/
theorem exists_mem_ends : ∀ {W : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPath s W t → ∀ {a : TangleEnd κ}, a ∈ t → ¬ red a.1 →
      (∃ b ∈ s, b.1 = a.1) ∨ ∃ b ∈ (nf red W).ends, b.1 = a.1
  | [], _, _, h, a, ha, _ => Or.inl ⟨a, h ▸ ha, rfl⟩
  | x :: W, _, _, ⟨rfl, h⟩, a, ha, hred => by
    simp only [nf, Normal.below, List.mem_append]
    rcases exists_mem_ends h ha hred with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
    · rcases hk : keep red x.gen with _ | g
      · simp only [Slice.tgt, List.mem_append] at hb
        rcases hb with hb | hb | hb
        · exact Or.inl ⟨b, by simp [Slice.src, hb], e⟩
        · exact Or.inr ⟨b, Or.inl (by simp [low_of_keep_none hk, block, hb]), e⟩
        · exact Or.inl ⟨b, by simp [Slice.src, hb], e⟩
      · obtain ⟨hs, ht⟩ := src_tgt_of_keep hk
        refine Or.inl ⟨b, ?_, e⟩
        simp only [Slice.src, Slice.tgt, ← hs, ← ht, List.mem_append] at hb ⊢
        cases g with
        | coupon box => exact nomatch box
        | crossing c d o => simpa [Generator.src, Generator.tgt, or_comm] using hb
        | cap c =>
          simp only [Generator.src, Generator.tgt, List.not_mem_nil, false_or] at hb ⊢
          exact hb.imp id Or.inr
        | cup c =>
          simp only [Generator.src, Generator.tgt, List.not_mem_nil, false_or,
            List.mem_cons, or_false] at hb ⊢
          rcases hb with hb | (rfl | rfl) | hb
          · exact Or.inl hb
          · exact absurd (red_of_keep_cup hk) (e ▸ hred)
          · exact absurd (red_of_keep_cup hk) (e ▸ hred)
          · exact Or.inr hb
    · exact Or.inr ⟨b, Or.inr hb, e⟩

end Lyubashenko.Bichrome
