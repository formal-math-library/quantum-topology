import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Reorder

/-!
# All unimodal heights have the value of a stack

If in each resolution one unimodal height has the expected value then all have it: two heights
are made to agree passage by passage from the bottom, by exchanges of neighbours within a circle
and by reordering the circles.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (IsSkeinFamilyOn)

variable {D : UnorientedDiagram} {R : Type*} [CommRing R] {a : Rˣ} {ε z δ : R}
  {π : Fin D.numCrossings → Fin 3}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}
  {W : Finset (Fin D.numCrossings × Fin 4)} {h g : Fin D.numCrossings × Fin 4 → ℕ}
  {p q : Fin D.numCrossings × Fin 4}

/-- Each level of a unimodal height is one passage. -/
theorem IsUnimodalOn.filter_eq (hh : D.IsUnimodalOn π univ h) (p : Fin D.numCrossings × Fin 4) :
    univ.filter (h · = h p) = {p, D.resolve π p} := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun e => hh.eq_or p (mem_univ _) y (mem_univ _) e.symm, ?_⟩
  rintro (rfl | rfl)
  exacts [rfl, hh.resolve p (mem_univ _)]

/-- Neighbouring passages may be exchanged when the new set between them has a small cut. -/
theorem IsUnimodalOn.exchange (hh : D.IsUnimodalOn π univ h) (hlt : h q < h p)
    (hadj : ∀ y, ¬ (h q < h y ∧ h y < h p))
    (hcut : D.cutCard (univ.filter (h · < h q) ∪ {p, D.resolve π p}) ≤ 2) :
    D.IsUnimodalOn π univ (D.exchange h q p) where
  resolve x hx := congrArg (Equiv.swap (h q) (h p)) (hh.resolve x hx)
  eq_or x hx y hy he := hh.eq_or x hx y hy ((Equiv.swap _ _).injective he)
  cut m := by
    by_cases hm : m ≤ h q ∨ h p < m
    · have : univ.filter (D.exchange h q p · < m) = univ.filter (h · < m) :=
          filter_congr fun y _ => by
        simp only [UnorientedDiagram.exchange, Equiv.swap_apply_def]
        split_ifs <;> omega
      rw [this]; exact hh.cut m
    · push Not at hm
      have : univ.filter (D.exchange h q p · < m) =
          univ.filter (h · < h q) ∪ univ.filter (h · = h p) := by
        ext y
        have := hadj y
        rw [mem_filter, mem_union, mem_filter, mem_filter]
        simp only [mem_univ, true_and, UnorientedDiagram.exchange, Equiv.swap_apply_def]
        split_ifs <;> omega
      rw [this, hh.filter_eq]; exact hcut

/-- Two continuations with the same first passage above `W` continue a larger set alike. -/
theorem IsContinuation.insert_first (hg : D.IsContinuation π W h g)
    (hh : D.IsUnimodalOn π univ h) (hlow : ∀ y ∈ W, ∀ w ∉ W, h y < h w)
    (hpW : p ∉ W) (hgp : ∀ y ∉ W, g p ≤ g y) (hhp : ∀ y ∉ W, h p ≤ h y) :
    D.IsContinuation π (W ∪ {p, D.resolve π p}) h g ∧
      ∀ y ∈ W ∪ {p, D.resolve π p}, ∀ w ∉ W ∪ {p, D.resolve π p}, h y < h w := by
  have low : ∀ k : Fin D.numCrossings × Fin 4 → ℕ, D.IsUnimodalOn π univ k →
      (∀ y ∈ W, ∀ w ∉ W, k y < k w) → (∀ y ∉ W, k p ≤ k y) →
      ∀ y ∈ W ∪ {p, D.resolve π p}, ∀ w ∉ W ∪ {p, D.resolve π p}, k y < k w :=
    fun k hk hkl hkp y hy w hw => by
      simp only [mem_union, mem_insert, mem_singleton, not_or] at hy hw
      have hne : k p ≠ k w := fun e => by
        rcases hk.eq_or p (mem_univ _) w (mem_univ _) e with e | e
        exacts [hw.2.1 e, hw.2.2 e]
      have hkr := hk.resolve p (mem_univ _)
      rcases hy with hy | rfl | rfl
      exacts [hkl y hy w hw.1, lt_of_le_of_ne (hkp w hw.1) hne,
        hkr ▸ lt_of_le_of_ne (hkp w hw.1) hne]
  refine ⟨⟨hg.1, low g hg.1 hg.2.1 hgp, fun y hy w hw => ?_⟩, low h hh hlow hhp⟩
  simp only [mem_union, mem_insert, mem_singleton] at hy hw
  have eg := hg.1.resolve p (mem_univ _)
  have eh := hh.resolve p (mem_univ _)
  have key : ∀ u, u ∉ W → (u = p ∨ u = D.resolve π p) → g u = g p ∧ h u = h p := fun u _ hu => by
    rcases hu with rfl | rfl
    exacts [⟨rfl, rfl⟩, ⟨eg, eh⟩]
  by_cases hyW : y ∈ W <;> by_cases hwW : w ∈ W
  · exact hg.2.2 y hyW w hwW
  · exact iff_of_true (hg.2.1 y hyW w hwW) (hlow y hyW w hwW)
  · exact iff_of_false (hg.2.1 w hwW y hyW).not_gt (hlow w hwW y hyW).not_gt
  · obtain ⟨e₁, e₂⟩ := key y hyW (hy.resolve_left hyW)
    obtain ⟨e₃, e₄⟩ := key w hwW (hw.resolve_left hwW)
    omega

/-- Every unimodal height has the expected value. -/
theorem hasStackValue_of_isUnimodalOn [IsDomain R] (hD : D.IsPlanar) (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) (hδ : δ ≠ 0) (hδε : δ + ε ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (hbase : ∀ π, ∃ h, D.IsUnimodalOn π univ h ∧ D.HasStackValue a δ F π h) :
    ∀ π h, D.IsUnimodalOn π univ h → D.HasStackValue a δ F π h := by
  classical
  intro π
  induction hn : (univ.filter (π · = 2)).card using Nat.strong_induction_on generalizing π with
  | _ n ih =>
  have ih' : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h :=
    fun π' h => ih _ (hn ▸ h) π' rfl
  suffices H : ∀ k, ∀ W : Finset (Fin D.numCrossings × Fin 4), Wᶜ.card = k → ∀ g h,
      D.IsContinuation π W h g → D.IsUnimodalOn π univ h → (∀ y ∈ W, ∀ w ∉ W, h y < h w) →
      D.HasStackValue a δ F π g → D.HasStackValue a δ F π h by
    obtain ⟨h₀, hh₀, hv⟩ := hbase π
    exact fun h hh => H _ ∅ rfl h₀ h ⟨hh₀, by simp, by simp⟩ hh (by simp) hv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro W hk g h hg hh hlow hv
  rcases Wᶜ.eq_empty_or_nonempty with he | hne
  · refine (HasStackValue.congr hF fun c _ => ?_).1 hv
    have hall : ∀ y, y ∈ W := fun y => by
      by_contra hy; simpa [he] using mem_compl.2 hy
    exact decide_eq_decide.2 (hg.2.2 _ (hall _) _ (hall _))
  -- two continuations with the same first passage
  have same : ∀ {g g' : Fin D.numCrossings × Fin 4 → ℕ} {x : Fin D.numCrossings × Fin 4},
      D.IsContinuation π W h g → D.IsContinuation π W h g' → x ∉ W →
      (∀ y ∉ W, g x ≤ g y) → (∀ y ∉ W, g' x ≤ g' y) →
      D.HasStackValue a δ F π g → D.HasStackValue a δ F π g' := fun {g g' x} h₁ h₂ hx f₁ f₂ hv => by
    have h₁' : D.IsContinuation π W g' g :=
      ⟨h₁.1, h₁.2.1, fun y hy w hw => (h₁.2.2 y hy w hw).trans (h₂.2.2 y hy w hw).symm⟩
    obtain ⟨c₁, c₂⟩ := h₁'.insert_first h₂.1 h₂.2.1 hx f₁ f₂
    refine ihk _ ?_ _ rfl g g' c₁ h₂.1 c₂ hv
    rw [← hk]
    refine card_lt_card ⟨compl_subset_compl.2 subset_union_left, fun hs => ?_⟩
    exact (mem_compl.1 (hs (mem_compl.2 hx))) (by simp)
  obtain ⟨p, hp, hpmin⟩ := exists_min_image Wᶜ h hne
  have hpW : p ∉ W := mem_compl.1 hp
  have hhp : ∀ y ∉ W, h p ≤ h y := fun y hy => hpmin y (mem_compl.2 hy)
  have hrW : ∀ y, D.resolve π y ∈ W → y ∈ W := fun y hy => by
    by_contra hyW
    have := hlow _ hy y hyW
    rw [hh.resolve y (mem_univ _)] at this
    omega
  have hrW' : ∀ y ∈ W, D.resolve π y ∈ W := fun y hy => hrW _ (by rwa [D.resolve_involutive π])
  have hWeq : W = univ.filter (h · < h p) := by
    ext y
    refine ⟨fun hy => mem_filter.2 ⟨mem_univ _, hlow y hy p hpW⟩, fun hy => ?_⟩
    by_contra hyW
    exact absurd (mem_filter.1 hy).2 (hhp y hyW).not_gt
  -- it is enough to begin with `p`
  suffices hstart : ∃ g', D.IsContinuation π W h g' ∧ (∀ y ∉ W, g' p ≤ g' y) ∧
      D.HasStackValue a δ F π g' by
    obtain ⟨g', hg', hfirst, hv'⟩ := hstart
    exact same hg' ⟨hh, hlow, fun _ _ _ _ => Iff.rfl⟩ hpW hfirst hhp hv'
  by_cases hcl : D.cutCard W = 0
  swap
  · -- `p` sinks to the bottom
    have hW2 : 2 ≤ D.cutCard W := by
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ W, D.edge y ∉ W := by
        by_contra hno; push Not at hno; exact hcl (cutCard_eq_zero.2 hno)
      exact two_le_cutCard (π := π) hrW' hy hy' (.rel _ _ (Or.inl rfl))
    clear same
    induction hm : (Wᶜ.filter (g · < g p)).card using Nat.strong_induction_on generalizing g with
    | _ m ihm =>
    rcases (Wᶜ.filter (g · < g p)).eq_empty_or_nonempty with he | hne'
    · refine ⟨g, hg, fun y hy => ?_, hv⟩
      by_contra hlt
      exact absurd (mem_filter.2 ⟨mem_compl.2 hy, by omega⟩ : y ∈ Wᶜ.filter (g · < g p))
        (by rw [he]; exact notMem_empty y)
    obtain ⟨q, hq, hqmax⟩ := exists_max_image _ g hne'
    obtain ⟨hqW, hqp⟩ := mem_filter.1 hq
    rw [mem_compl] at hqW
    have hbel : ∀ y ∈ W, g y < g q := fun y hy => hg.2.1 y hy q hqW
    have hadj : ∀ y, ¬ (g q < g y ∧ g y < g p) := fun y ⟨e, e'⟩ => by
      have hyW : y ∉ W := fun hy => absurd e (hbel y hy).not_gt
      exact absurd (hqmax y (mem_filter.2 ⟨mem_compl.2 hyW, e'⟩)) (not_le.2 e)
    have hcut : D.cutCard (univ.filter (g · < g q) ∪ {p, D.resolve π p}) ≤ 2 := by
      have hp' : h (D.resolve π p) = h p := hh.resolve p (mem_univ _)
      have e : univ.filter (h · < h p + 1) = W ∪ {p, D.resolve π p} := by
        rw [hWeq, ← hh.filter_eq]
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union]
        omega
      have h1 := cutCard_union_add_inter_le (univ.filter (g · < g q)) (W ∪ {p, D.resolve π p})
      have h2 : univ.filter (g · < g q) ∪ (W ∪ {p, D.resolve π p}) =
          univ.filter (g · < g q) ∪ {p, D.resolve π p} := by
        rw [← union_assoc, union_eq_left.2 fun y hy => mem_filter.2 ⟨mem_univ _, hbel y hy⟩]
      have h3 : univ.filter (g · < g q) ∩ (W ∪ {p, D.resolve π p}) = W := by
        ext y
        simp only [mem_inter, mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
        refine ⟨fun ⟨e, h'⟩ => h'.resolve_right ?_, fun hy => ⟨hbel y hy, Or.inl hy⟩⟩
        rintro (rfl | rfl)
        · omega
        · rw [hg.1.resolve p (mem_univ _)] at e; omega
      have h4 := hg.1.cut (g q)
      have h5 := hh.cut (h p + 1)
      rw [h2, h3] at h1
      rw [e] at h5
      omega
    have hu := hg.1.exchange hqp hadj hcut
    have hval := (HasStackValue.exchange_iff hD hε hrel hF ih' hg.1 hqp hadj hu).1 hv
    have hfix : ∀ y ∈ W, D.exchange g q p y = g y := fun y hy =>
      Equiv.swap_apply_of_ne_of_ne (hbel y hy).ne (by have := hbel y hy; omega)
    have hg' : D.IsContinuation π W h (D.exchange g q p) := by
      refine ⟨hu, fun y hy w hw => ?_, fun y hy w hw => by
        rw [hfix y hy, hfix w hw]; exact hg.2.2 y hy w hw⟩
      rw [hfix y hy]
      have := hg.2.1 y hy w hw
      have := hbel y hy
      simp only [exchange, Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ihm _ ?_ _ hg' hval rfl
    rw [← hm]
    refine card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
    · rw [mem_filter] at hy ⊢
      simp only [exchange, Equiv.swap_apply_def] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := hy.2
      split_ifs at this <;> omega
    · have := (mem_filter.1 (hs hq)).2
      simp [exchange] at this
      omega
  -- above a union of circles every first passage will do
  have hWc : D.IsCircleUnion π W := fun y hy => ⟨cutCard_eq_zero.1 hcl y hy, hrW' y hy⟩
  have hcompl : D.IsCircleUnion π Wᶜ := by
    simpa [compl_eq_univ_sdiff] using (IsCircleUnion.univ (D := D) π).sdiff hWc
  have hW' : D.IsUnimodalOn π W h := hh.mono hWc (subset_univ _)
  let Start : Fin D.numCrossings × Fin 4 → Prop := fun x => ∀ g, D.IsContinuation π W h g →
    (∀ y ∉ W, g x ≤ g y) → D.HasStackValue a δ F π g
  have exists_start : ∀ x ∉ W, ∃ g, D.IsContinuation π W h g ∧ (∀ y ∉ W, g x ≤ g y) ∧
      ∀ y ∉ W, y ≠ x → y ≠ D.resolve π x → g (D.edge (D.resolve π x)) ≤ g y := fun x hx => by
    obtain ⟨k, hk, hk₁, hk₂⟩ := exists_isUnimodalOn_start hcompl (mem_compl.2 hx)
    refine ⟨D.stack W h k, ⟨?_, fun y hy w hw => stack_lt hy hw,
      fun y hy w hw => by rw [stack_of_mem hy, stack_of_mem hw]⟩, fun y hy => ?_,
      fun y hy h1 h2 => ?_⟩
    · have := hW'.union hk hWc hcompl disjoint_compl_right
      rwa [union_compl] at this
    · rw [stack_of_notMem hx, stack_of_notMem hy]
      have := hk₁ y (mem_compl.2 hy)
      omega
    · have hq : D.edge (D.resolve π x) ∉ W := fun e => hx (hWc.resolve_mem.1 (hWc.edge_mem.1 e))
      rw [stack_of_notMem hq, stack_of_notMem hy]
      have := hk₂ y (mem_compl.2 hy) h1 h2
      omega
  have start_iff : ∀ {x g'}, x ∉ W → D.IsContinuation π W h g' → (∀ y ∉ W, g' x ≤ g' y) →
      (Start x ↔ D.HasStackValue a δ F π g') := fun {x g'} hx hg' hf =>
    ⟨fun H => H g' hg' hf, fun H g₁ h₁ f₁ => same hg' h₁ hx hf f₁ H⟩
  have start_resolve : ∀ x, Start x ↔ Start (D.resolve π x) := fun x => by
    refine forall₂_congr fun g₁ h₁ => ?_
    rw [h₁.1.resolve x (mem_univ _)]
  have start_step : ∀ x ∉ W, Start x ↔ Start (D.edge (D.resolve π x)) := by
    intro x hx
    set q := D.edge (D.resolve π x) with hq
    have hqW : q ∉ W := fun e => hx (hWc.resolve_mem.1 (hWc.edge_mem.1 e))
    by_cases hqx : q = x ∨ q = D.resolve π x
    · rcases hqx with e | e <;> rw [e]
      exact start_resolve x
    push Not at hqx
    obtain ⟨g₁, h₁, f₁, s₁⟩ := exists_start x hx
    have hlt : g₁ x < g₁ q := lt_of_le_of_ne (f₁ q hqW) fun e => by
      rcases h₁.1.eq_or x (mem_univ _) q (mem_univ _) e with e | e
      exacts [hqx.1 e, hqx.2 e]
    have hbel : ∀ y, g₁ y < g₁ x ↔ y ∈ W := fun y =>
      ⟨fun e => by_contra fun hy => absurd e (f₁ y hy).not_gt, fun hy => h₁.2.1 y hy x hx⟩
    have hadj : ∀ y, ¬ (g₁ x < g₁ y ∧ g₁ y < g₁ q) := fun y ⟨e, e'⟩ => by
      have hy : y ∉ W := fun hy => absurd ((hbel y).2 hy) e.not_gt
      refine absurd (s₁ y hy (fun h => ?_) fun h => ?_) (not_le.2 e')
      · subst h; exact lt_irrefl _ e
      · rw [h, h₁.1.resolve x (mem_univ _)] at e; exact lt_irrefl _ e
    have hu := h₁.1.exchange hlt hadj (by
      rw [show univ.filter (g₁ · < g₁ x) = W from by ext y; simp [hbel]]
      rw [cutCard_union_of_closed ?_ fun y hy => (hWc y hy).1]
      · exact D.cutCard_pair _ _
      · simp only [disjoint_insert_right, disjoint_singleton_right]
        exact ⟨hqW, fun e => hqW (hWc.resolve_mem.1 e)⟩)
    have hfix : ∀ y ∈ W, D.exchange g₁ x q y = g₁ y := fun y hy => by
      have := (hbel y).2 hy
      exact Equiv.swap_apply_of_ne_of_ne this.ne (by omega)
    rw [start_iff hx h₁ f₁, HasStackValue.exchange_iff hD hε hrel hF ih' h₁.1 hlt hadj hu]
    refine (start_iff hqW ⟨hu, fun y hy w hw => ?_, fun y hy w hw => by
      rw [hfix y hy, hfix w hw]; exact h₁.2.2 y hy w hw⟩ fun y hy => ?_).symm
    · rw [hfix y hy]
      have := (hbel y).2 hy
      have := h₁.2.1 y hy w hw
      simp only [exchange, Equiv.swap_apply_def]
      split_ifs <;> omega
    · have := f₁ y hy
      simp only [exchange, Equiv.swap_apply_right, Equiv.swap_apply_def]
      split_ifs <;> omega
  have start_rel : ∀ x y, D.resolveSetoid π x y → x ∉ W → (Start x ↔ Start y) := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      intro hx
      rcases e with rfl | rfl
      · rw [start_resolve x]
        have := start_step (D.resolve π x) fun e => hx (hWc.resolve_mem.1 e)
        rwa [D.resolve_involutive π] at this
      · exact start_resolve x
    | refl => exact fun _ => Iff.rfl
    | symm x y hxy ih => exact fun hy => (ih fun e => hy ((hWc.mem_iff_of_rel hxy).1 e)).symm
    | trans x y w hxy _ ih₁ ih₂ =>
      exact fun hx => (ih₁ hx).trans (ih₂ fun e => hx ((hWc.mem_iff_of_rel hxy).2 e))
  have start_any : ∀ x ∉ W, ∀ x' ∉ W, Start x' → Start x := by
    intro x hx x' hx' hs
    by_cases hxx : D.resolveSetoid π x x'
    · exact (start_rel x x' hxx hx).2 hs
    set P := univ.filter fun y => D.resolveSetoid π x y with hPdef
    have hmem : ∀ y, y ∈ P ↔ D.resolveSetoid π x y := fun y => by simp [hPdef]
    have hP : D.IsCircleUnion π P := fun y hy =>
      ⟨(hmem _).2 (.trans _ _ _ ((hmem y).1 hy) (.rel _ _ (Or.inl rfl))),
        (hmem _).2 (.trans _ _ _ ((hmem y).1 hy) (.rel _ _ (Or.inr rfl)))⟩
    have hconn : ∀ y ∈ P, ∀ w ∈ P, D.resolveSetoid π y w := fun y hy w hw =>
      .trans _ _ _ (.symm _ _ ((hmem y).1 hy)) ((hmem w).1 hw)
    have hWP : Disjoint W P := disjoint_right.2 fun y hy e =>
      hx ((hWc.mem_iff_of_rel ((hmem y).1 hy)).2 e)
    have hx'P : x' ∉ P := fun e => hxx ((hmem x').1 e)
    by_cases hsimple : ∀ d, π d = 2 → ¬ ((d, 0) ∈ P ∧ (d, 1) ∈ P)
    · obtain ⟨g₁, g₂, h₁, h₂, f₁, f₂, hiff⟩ := exists_continuation_iff_of_simple hD hε hrel hδε hF
        ih' hWc hW' hP hconn hsimple hWP ((hmem x).2 (.refl x)) hx' hx'P
      rw [start_iff hx h₁ f₁, hiff]
      exact (start_iff hx' h₂ f₂).1 hs
    · push Not at hsimple
      obtain ⟨c, hc, hc₀, hc₁⟩ := hsimple
      obtain ⟨g₁, g₂, y₀, h₁, h₂, hy₀, f₁, f₂, hiff⟩ := exists_continuation_iff_of_self hD hε hδ
        hF ih' hWc hW' hP hc hc₀ hc₁ (hconn _ hc₀ _ hc₁) hWP hx' hx'P
      rw [start_rel x y₀ ((hmem y₀).1 hy₀) hx, start_iff (disjoint_right.1 hWP hy₀) h₁ f₁, hiff]
      exact (start_iff hx' h₂ f₂).1 hs
  obtain ⟨x₀, hx₀, hx₀min⟩ := exists_min_image Wᶜ g hne
  obtain ⟨g₁, h₁, f₁, -⟩ := exists_start p hpW
  exact ⟨g₁, h₁, f₁, start_any p hpW x₀ (mem_compl.1 hx₀)
    ((start_iff (mem_compl.1 hx₀) hg fun y hy => hx₀min y (mem_compl.2 hy)).2 hv) g₁ h₁ f₁⟩

end UnorientedDiagram

end Canon
