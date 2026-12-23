import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Sorted

/-!
# Pairings of points on strands as diagrams on intervals

Labels with a fixed-point-free pairing, sent one-to-one to points of strands, give a diagram of
edges on intervals: on every interval the labels follow each other from the top. The class of the
diagram depends only on the order of the points. Moving one label past a neighbour changes the
class by STU, and the changes at the two ends of an edge cancel.

## Main definitions and results

* `SkeinStructure.LoopExpansion.strandTangle`: the diagram.
* `SkeinStructure.LoopExpansion.of_strandTangle_fourTerm`: the four-term relation.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi

variable {ι L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']

/-- The labels of a strand, from the top. -/
def strandList (pos : L → ι × ℕ) (hpos : Function.Injective pos) (i : ι) : List L := by
  classical
  exact (IsStrandList.exists_isStrandList hpos i).choose

omit [DecidableEq L] in
/-- The list of a strand lists its labels from the top. -/
theorem isStrandList_strandList (pos : L → ι × ℕ) (hpos : Function.Injective pos) (i : ι) :
    IsStrandList pos i (strandList pos hpos i) := by
  classical
  exact (IsStrandList.exists_isStrandList hpos i).choose_spec

omit [DecidableEq L] in
/-- The list of a strand has no repetition. -/
theorem nodup_strandList (pos : L → ι × ℕ) (hpos : Function.Injective pos) (i : ι) :
    (strandList pos hpos i).Nodup :=
  (isStrandList_strandList pos hpos i).nodup

omit [DecidableEq L] in
/-- The lists of two strands are disjoint. -/
theorem disjoint_strandList (pos : L → ι × ℕ) (hpos : Function.Injective pos) (i j : ι)
    (hij : i ≠ j) : (strandList pos hpos i).Disjoint (strandList pos hpos j) := fun a ha hb =>
  hij <| by
    rw [← ((isStrandList_strandList pos hpos i).mem_iff a).1 ha,
      ((isStrandList_strandList pos hpos j).mem_iff a).1 hb]

omit [DecidableEq L] in
/-- Every label is on the list of a strand. -/
theorem exists_mem_strandList (pos : L → ι × ℕ) (hpos : Function.Injective pos) (a : L) :
    ∃ i, a ∈ strandList pos hpos i :=
  ⟨(pos a).1, ((isStrandList_strandList pos hpos _).mem_iff a).2 rfl⟩

/-- The diagram of a pairing of labels placed on strands. -/
def strandTangle (τ : L → L) (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    (pos : L → ι × ℕ) (hpos : Function.Injective pos) : TangleDiagram ι :=
  pairingFamily τ hτ hτ' (strandList pos hpos) (nodup_strandList pos hpos)
    (disjoint_strandList pos hpos) (exists_mem_strandList pos hpos)

variable (k : Type*) [CommRing k] (κ : ι → SiteKind) {τ : L → L} {hτ : Function.Involutive τ}
  {hτ' : ∀ x, τ x ≠ x} {pos : L → ι × ℕ} {hpos : Function.Injective pos}

/-- The class depends only on the pairing and the order along the strands. -/
theorem of_strandTangle_congr {τ' : L' → L'} {hσ : Function.Involutive τ'}
    {hσ' : ∀ x, τ' x ≠ x} {pos' : L' → ι × ℕ} {hpos' : Function.Injective pos'} (g : L ≃ L')
    (hg : ∀ a, τ' (g a) = g (τ a)) (hfst : ∀ a, (pos' (g a)).1 = (pos a).1)
    (hmono : ∀ a b, (pos a).1 = (pos b).1 → (pos b).2 < (pos a).2 →
      (pos' (g b)).2 < (pos' (g a)).2) :
    TangleSpace.of k κ (strandTangle τ hτ hτ' pos hpos) =
      TangleSpace.of k κ (strandTangle τ' hσ hσ' pos' hpos') := by
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := strandTangle τ hτ hτ' pos hpos)
    (E := strandTangle τ' hσ hσ' pos' hpos') (Equiv.refl _)
    (show (strandTangle τ hτ hτ' pos hpos).L ≃ (strandTangle τ' hσ hσ' pos' hpos').L from g)
    (fun z => ?_) fun s => ?_)).symm
  · rcases z with ⟨v, -⟩ | l
    · exact v.elim0
    · exact congrArg Sum.inr (hg l)
  · exact SiteKind.SameLegs.of_eq _ ((isStrandList_strandList pos' hpos' s).unique
      ((isStrandList_strandList pos hpos s).map g hfst hmono))

variable {k κ}

/-- Two labels that are neighbours in two placements, in opposite orders: the difference of the
classes is the class with the two legs merged. -/
theorem of_strandTangle_sub_of_swap (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {pos₁ : L → ι × ℕ} {hpos₁ : Function.Injective pos₁} {m x : L} (hmx : m ≠ x)
    (hfst : (pos m).1 = (pos x).1) (hlt : (pos x).2 < (pos m).2)
    (hgap : ∀ a, (pos a).1 = (pos x).1 → a ≠ x → (pos a).2 < (pos m).2 → (pos a).2 < (pos x).2)
    (hfst₁ : ∀ a, (pos₁ (Equiv.swap m x a)).1 = (pos a).1)
    (hmono₁ : ∀ a b, (pos a).1 = (pos b).1 → (pos b).2 < (pos a).2 →
      (pos₁ (Equiv.swap m x b)).2 < (pos₁ (Equiv.swap m x a)).2) :
    TangleSpace.of k κ (strandTangle τ hτ hτ' pos hpos) -
        TangleSpace.of k κ (strandTangle τ hτ hτ' pos₁ hpos₁) =
      TangleSpace.of k κ ((strandTangle τ hτ hτ' pos hpos).fuse m x hmx) := by
  obtain ⟨l₁, l₂, hl⟩ := (isStrandList_strandList pos hpos (pos x).1).exists_eq_append hfst rfl
    hlt hgap
  exact of_pairingFamily_sub hτ hτ' k κ (hκ _) l₁ l₂ hmx hl
    (fun s => (isStrandList_strandList pos₁ hpos₁ s).unique
      ((isStrandList_strandList pos hpos s).map (Equiv.swap m x) hfst₁ hmono₁)) _ _ _ _ _ _

omit [Fintype L] in
/-- An old label and the moving one have different places. -/
theorem injective_update {base : L → ι × ℕ} {m : L}
    (hbase : ∀ a b, a ≠ m → b ≠ m → base a = base b → a = b)
    (heven : ∀ a, a ≠ m → (base a).2 % 2 = 0) {y : ι × ℕ} (hy : y.2 % 2 = 1) :
    Function.Injective (Function.update base m y) := by
  intro a b hab
  by_cases ha : a = m <;> by_cases hb : b = m
  · exact ha.trans hb.symm
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    have := heven b hb
    rw [← hab, hy] at this
    exact absurd this (by decide)
  · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
    have := heven a ha
    rw [hab, hy] at this
    exact absurd this (by decide)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hbase a b ha hb hab

variable {base : L → ι × ℕ} {m : L} {x₁ x₂ : L}

/-- Moving a label from just above another one to just below it. -/
theorem of_strandTangle_sub_update
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hbase : ∀ a b, a ≠ m → b ≠ m → base a = base b → a = b)
    (heven : ∀ a, a ≠ m → (base a).2 % 2 = 0) (hmx : m ≠ x₁) (hpos₁ : 1 ≤ (base x₁).2)
    {hp : Function.Injective (Function.update base m ((base x₁).1, (base x₁).2 + 1))}
    {hn : Function.Injective (Function.update base m ((base x₁).1, (base x₁).2 - 1))} :
    TangleSpace.of k κ (strandTangle τ hτ hτ' _ hp) -
        TangleSpace.of k κ (strandTangle τ hτ hτ' _ hn) =
      TangleSpace.of k κ ((strandTangle τ hτ hτ' _ hp).fuse m x₁ hmx) := by
  have hx : Function.update base m ((base x₁).1, (base x₁).2 + 1) x₁ = base x₁ :=
    Function.update_of_ne hmx.symm _ _
  have hne : ∀ a, a ≠ m → a ≠ x₁ → base a ≠ base x₁ := fun a ha ha' e =>
    ha' (hbase a x₁ ha hmx.symm e)
  refine of_strandTangle_sub_of_swap hκ hmx (by rw [hx, Function.update_self])
    (by rw [hx, Function.update_self]; exact Nat.lt_succ_self _) (fun a h1 h2 h3 => ?_)
    (fun a => ?_) fun a b => ?_
  · rw [hx] at h1 ⊢
    by_cases ha : a = m
    · rw [ha, Function.update_self] at h3
      exact absurd h3 (lt_irrefl _)
    · rw [Function.update_self, Function.update_of_ne ha] at h3
      rw [Function.update_of_ne ha] at h1 ⊢
      rcases (Nat.lt_succ_iff.1 h3).lt_or_eq with h | h
      · exact h
      · exact absurd (Prod.ext h1 h) (hne a ha h2)
  · by_cases ha : a = m
    · rw [ha, Equiv.swap_apply_left, Function.update_of_ne hmx.symm, Function.update_self]
    · by_cases ha' : a = x₁
      · rw [ha', Equiv.swap_apply_right, Function.update_self, hx]
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha', Function.update_of_ne ha, Function.update_of_ne ha]
  · intro h1 h2
    have key : ∀ c, (c = m ∧ (Function.update base m ((base x₁).1, (base x₁).2 + 1) c).2 =
          (base x₁).2 + 1 ∧ (Function.update base m ((base x₁).1, (base x₁).2 - 1)
            (Equiv.swap m x₁ c)).2 = (base x₁).2) ∨
        (c = x₁ ∧ (Function.update base m ((base x₁).1, (base x₁).2 + 1) c).2 = (base x₁).2 ∧
          (Function.update base m ((base x₁).1, (base x₁).2 - 1) (Equiv.swap m x₁ c)).2 =
            (base x₁).2 - 1) ∨
        ((Function.update base m ((base x₁).1, (base x₁).2 + 1) c).2 % 2 = 0 ∧
          ((Function.update base m ((base x₁).1, (base x₁).2 + 1) c).1 = (base x₁).1 →
            (Function.update base m ((base x₁).1, (base x₁).2 + 1) c).2 ≠ (base x₁).2) ∧
          Function.update base m ((base x₁).1, (base x₁).2 - 1) (Equiv.swap m x₁ c) =
            Function.update base m ((base x₁).1, (base x₁).2 + 1) c) := by
      intro c
      by_cases hc : c = m
      · refine Or.inl ⟨hc, ?_, ?_⟩
        · rw [hc, Function.update_self]
        · rw [hc, Equiv.swap_apply_left, Function.update_of_ne hmx.symm]
      · by_cases hc' : c = x₁
        · refine Or.inr (Or.inl ⟨hc', ?_, ?_⟩)
          · rw [hc', hx]
          · rw [hc', Equiv.swap_apply_right, Function.update_self]
        · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
          · rw [Function.update_of_ne hc]
            exact heven c hc
          · rw [Function.update_of_ne hc]
            exact fun e e' => hne c hc hc' (Prod.ext e e')
          · rw [Equiv.swap_apply_of_ne_of_ne hc hc', Function.update_of_ne hc,
              Function.update_of_ne hc]
    have hxe := heven x₁ hmx.symm
    have hfm : (Function.update base m ((base x₁).1, (base x₁).2 + 1) m).1 = (base x₁).1 := by
      rw [Function.update_self]
    have hfx : (Function.update base m ((base x₁).1, (base x₁).2 + 1) x₁).1 = (base x₁).1 := by
      rw [hx]
    rcases key a with ⟨rfl, u, v⟩ | ⟨rfl, u, v⟩ | ⟨u, u', v⟩ <;>
      rcases key b with ⟨rfl, u₂, v₂⟩ | ⟨rfl, u₂, v₂⟩ | ⟨u₂, u₂', v₂⟩
    all_goals first
      | omega
      | (have := u₂' (h1.symm.trans hfm); rw [v₂]; omega)
      | (have := u₂' (h1.symm.trans hfx); rw [v₂]; omega)
      | (have := u' (h1.trans hfm); rw [v]; omega)
      | (have := u' (h1.trans hfx); rw [v]; omega)
      | (rw [v, v₂]; exact h2)

/-- **The four-term relation.** A label `m` is moved from just below to just above each end of an
edge; the four classes add up to zero with alternating signs. -/
theorem of_strandTangle_fourTerm
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hbase : ∀ a b, a ≠ m → b ≠ m → base a = base b → a = b)
    (heven : ∀ a, a ≠ m → (base a).2 % 2 = 0) (h₁ : m ≠ x₁) (h₂ : m ≠ x₂)
    (hx : τ x₁ = x₂) (hpos₁ : 1 ≤ (base x₁).2) (hpos₂ : 1 ≤ (base x₂).2)
    {hp₁ : Function.Injective (Function.update base m ((base x₁).1, (base x₁).2 + 1))}
    {hn₁ : Function.Injective (Function.update base m ((base x₁).1, (base x₁).2 - 1))}
    {hp₂ : Function.Injective (Function.update base m ((base x₂).1, (base x₂).2 + 1))}
    {hn₂ : Function.Injective (Function.update base m ((base x₂).1, (base x₂).2 - 1))} :
    TangleSpace.of k κ (strandTangle τ hτ hτ' _ hn₁) +
        TangleSpace.of k κ (strandTangle τ hτ hτ' _ hn₂) =
      TangleSpace.of k κ (strandTangle τ hτ hτ' _ hp₁) +
        TangleSpace.of k κ (strandTangle τ hτ hτ' _ hp₂) := by
  have e1 := of_strandTangle_sub_update (k := k) (hτ := hτ) (hτ' := hτ') hκ hbase heven h₁ hpos₁
    (hp := hp₁) (hn := hn₁)
  have e2 := of_strandTangle_sub_update (k := k) (hτ := hτ) (hτ' := hτ') hκ hbase heven h₂ hpos₂
    (hp := hp₂) (hn := hn₂)
  have h12 : x₁ ≠ x₂ := fun e => hτ' x₁ (hx.trans e.symm)
  set σ : Equiv.Perm L := Equiv.swap x₁ m * Equiv.swap m x₂
  have hσm : σ m = x₂ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h12.symm h₂.symm]
  have hσ₁ : σ x₁ = m := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁.symm h12, Equiv.swap_apply_left]
  have hσ₂ : σ x₂ = x₁ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hσo : ∀ a, a ≠ m → a ≠ x₁ → a ≠ x₂ → σ a = a := fun a a1 a2 a3 => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a1 a3,
      Equiv.swap_apply_of_ne_of_ne a2 a1]
  set pp := Function.update base m ((base x₁).1, (base x₁).2 + 1)
  set pq := Function.update base m ((base x₂).1, (base x₂).2 + 1)
  have he1 := heven x₁ h₁.symm
  have he2 := heven x₂ h₂.symm
  have key : ∀ a, a ≠ x₂ → (pp (σ a)).1 = (pq a).1 ∧
      ((a = m ∧ (pq a).2 = (base x₂).2 + 1 ∧ (pp (σ a)).2 = (base x₂).2) ∨
        (a = x₁ ∧ (pq a).2 = (base x₁).2 ∧ (pp (σ a)).2 = (base x₁).2 + 1) ∨
        ((pq a).2 % 2 = 0 ∧ (pp (σ a)).2 = (pq a).2 ∧
          ((pq a).1 = (base x₂).1 → (pq a).2 ≠ (base x₂).2))) := by
    intro a ha
    by_cases h : a = m
    · subst h
      have u : pq a = ((base x₂).1, (base x₂).2 + 1) := Function.update_self _ _ _
      have v : pp (σ a) = base x₂ := by rw [hσm]; exact Function.update_of_ne h₂.symm _ _
      rw [u, v]
      exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases h' : a = x₁
      · subst h'
        have u : pq a = base a := Function.update_of_ne h₁.symm _ _
        have v : pp (σ a) = ((base a).1, (base a).2 + 1) := by
          rw [hσ₁]; exact Function.update_self _ _ _
        rw [u, v]
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · have u : pq a = base a := Function.update_of_ne h _ _
        have v : pp (σ a) = base a := by rw [hσo a h h' ha]; exact Function.update_of_ne h _ _
        rw [u, v]
        exact ⟨rfl, Or.inr (Or.inr ⟨heven a h, rfl,
          fun e e' => ha (hbase a x₂ h h₂.symm (Prod.ext e e'))⟩)⟩
  have hmono : ∀ a b, a ≠ x₂ → b ≠ x₂ → (pq a).1 = (pq b).1 → (pq b).2 < (pq a).2 →
      (pp (σ b)).2 < (pp (σ a)).2 := by
    intro a b ha hb h12' hlt
    have hpx : (pq x₁).1 = (base x₁).1 :=
      congrArg Prod.fst (Function.update_of_ne h₁.symm _ _)
    have hpm : (pq m).1 = (base x₂).1 := by
      rw [show pq m = ((base x₂).1, (base x₂).2 + 1) from Function.update_self _ _ _]
    rcases key a ha with ⟨-, ⟨ea, u, v⟩ | ⟨ea, u, v⟩ | ⟨u, v, w⟩⟩ <;>
      rcases key b hb with ⟨-, ⟨eb, u', v'⟩ | ⟨eb, u', v'⟩ | ⟨u', v', w'⟩⟩
    all_goals try omega
    · have : (base x₁).2 ≠ (base x₂).2 := fun e => h12 (hbase x₁ x₂ h₁.symm h₂.symm
        (Prod.ext (by rw [← hpx, ← hpm, ← ea, ← eb, h12']) e))
      omega
    · have := w' (by rw [← hpm, ← ea, h12'])
      omega
  have hlegs : ∀ s, (strandList pp hp₁ s).filter (· ≠ x₁) =
      ((strandList pq hp₂ s).filter (· ≠ x₂)).map σ := by
    intro s
    have hl := isStrandList_strandList pp hp₁ s
    have hl' := isStrandList_strandList pq hp₂ s
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm)
      (hl.sorted.sublist List.filter_sublist) ?_ ?_
    · rw [List.pairwise_map]
      refine (hl'.sorted.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_
      obtain ⟨ha, ha'⟩ := List.mem_filter.1 ha
      obtain ⟨hb, hb'⟩ := List.mem_filter.1 hb
      exact hmono a b (by simpa using ha') (by simpa using hb')
        (((hl'.mem_iff a).1 ha).trans ((hl'.mem_iff b).1 hb).symm) hab
    · refine (List.perm_ext_iff_of_nodup (hl.nodup.filter _)
        ((hl'.nodup.filter _).map σ.injective)).2 fun c => ?_
      obtain ⟨a, rfl⟩ := σ.surjective c
      rw [List.mem_map_of_injective σ.injective, List.mem_filter, List.mem_filter, hl.mem_iff,
        hl'.mem_iff]
      by_cases ha : a = x₂
      · simp [ha, hσ₂]
      · rw [(key a ha).1]
        have : σ a ≠ x₁ := fun e => ha (σ.injective (e.trans hσ₂.symm))
        simp [ha, this]
  have hF := pairingFamily_fuse_iso hτ hτ' κ (strandList pp hp₁) (strandList pq hp₂) m x₁ x₂ hx
    h₁ h₂ (nodup_strandList pp hp₁) (disjoint_strandList pp hp₁) (exists_mem_strandList pp hp₁)
    (nodup_strandList pq hp₂) (disjoint_strandList pq hp₂) (exists_mem_strandList pq hp₂) hlegs
  have hF' : TangleSpace.of k κ ((strandTangle τ hτ hτ' pq hp₂).fuse m x₂ h₂) =
      - TangleSpace.of k κ ((strandTangle τ hτ hτ' pp hp₁).fuse m x₁ h₁) := by
    refine Eq.trans ?_ (TangleSpace.of_swapSlots _ none (by decide : (0 : Fin 3) ≠ 1))
    exact (TangleSpace.of_iso hF).symm
  have aux : ∀ a b c d f g : TangleSpace k κ,
      a - b = f → c - d = g → g = -f → b + d = a + c := by
    rintro a b c d f g rfl rfl h
    linear_combination (norm := abel) -h
  exact aux _ _ _ _ _ _ e1 e2 hF'

end SkeinStructure.LoopExpansion
