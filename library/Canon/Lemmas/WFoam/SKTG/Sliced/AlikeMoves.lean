/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Alike
import Canon.Lemmas.WFoam.SKTG.Sliced.ChangesMoves

/-!
# The moves of sliced diagrams keep their Gauss diagrams

Every move of an isotopy of sliced diagrams keeps their Gauss diagrams, up to isotopy.

## Main result

* `WFoamB.SKTG.Sliced.alike_of_isotopyMove`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {T T' : SlicedTangle bot top s t} {B C M M' : List (SimpleTangle I ℕ)}
  {p q : List (TangleEnd I)}

/-- Marks that are exchanged twice. -/
theorem swapFun_swapFun (x y z : Mark) : swapFun x y (swapFun x y z) = z := by
  unfold swapFun
  split_ifs <;> simp_all

/-- Marks that are exchanged twice when a strand is moved across a crossing. -/
theorem triangleMap_triangleMap (o : Bool) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Mark) : triangleMap o (!o) i j k (triangleMap o (!o) i j k x) = x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := triangleMap_apply o (!o) hij hik hjk
  simp only [legMark_eq, Bool.not_not] at h1 h2 h3 h4
  by_cases hi : x.chord = some i
  · rcases eq_pieceMark o hi with rfl | rfl <;> simp [h2, h4, h5, h6]
  by_cases hj : x.chord = some j
  · rcases eq_pieceMark o hj with rfl | rfl <;> simp [h1, h3, h5, h6]
  by_cases hk : x.chord = some k
  · rcases eq_pieceMark o hk with rfl | rfl <;> simp [h1, h2, h3, h4]
  rw [h7 x hi hj hk, h7 x hi hj hk]

section Between

/-! Minima and crossings among some simple tangles between others. -/

variable {B C M : List (SimpleTangle I ℕ × ℕ)}

theorem mem_minima_between {j : ℕ} (h : j ∈ minima M) : j ∈ minima (B ++ (whisk p q M ++ C)) := by
  rw [minima_append, minima_append, minima_whisk]
  exact List.mem_append_right _ (List.mem_append_left _ h)

theorem notMem_minima_between (h : ((B ++ (whisk p q M ++ C)).map Prod.snd).Nodup) {a : ℕ × Bool}
    (ha : a ∈ signs M) : a.1 ∉ minima (B ++ (whisk p q M ++ C)) := by
  refine notMem_minima h ?_
  rw [signs_append, signs_append, signs_whisk]
  exact List.mem_append_right _ (List.mem_append_left _ ha)

theorem without_minima_between {M' : List (SimpleTangle I ℕ × ℕ)}
    (h : ∀ j, j ∈ minima M' ↔ j ∈ minima M) (D : Diagram Bool) :
    without (minima (B ++ (whisk p q M' ++ C))) D = without (minima (B ++ (whisk p q M ++ C))) D :=
  without_congr (fun k => by simp only [minima_append, minima_whisk, List.mem_append, h]) D

/-- A minimum is erased with the others or before them. -/
theorem without_erase_minimum {l l' : SimpleTangle I ℕ} {i j : ℕ} {D : Diagram Bool}
    (hn : ((B ++ (whisk p q [(l, i), (l', j)] ++ C)).map Prod.snd).Nodup)
    (hD : D.marks.Perm (((B ++ (whisk p q [(l, i), (l', j)] ++ C)).flatMap coloured).map Prod.fst))
    {x : TangleEnd I} (hl : l.2.1 = .inr (.inr (.inl x))) {y : TangleEnd I}
    (hl' : l'.2.1 = .inr (.inl y)) :
    without (minima (B ++ (whisk p q [] ++ C))) (erase [.over i] D) =
      without (minima (B ++ (whisk p q [(l, i), (l', j)] ++ C))) D := by
  rw [erase_eq_without (cs := [i]), without_without]
  · refine without_congr (fun k => ?_) D
    have : minima [(l, i), (l', j)] = [i] := by simp [minima, hl, hl']
    have h0 : minima ([] : List (SimpleTangle I ℕ × ℕ)) = [] := rfl
    simp only [minima_append, minima_whisk, List.mem_append, this, h0, List.not_mem_nil, false_or]
    tauto
  · intro y hy
    rw [List.mem_singleton]
    refine ⟨?_, fun ⟨k, hk, e⟩ => ?_⟩
    · rintro rfl
      exact ⟨i, List.mem_cons_self, rfl⟩
    · obtain rfl := List.mem_singleton.1 hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hD.subset hy)
      obtain ⟨m, hm, ha⟩ := List.mem_flatMap.1 ha
      have e' := (chord_of_mem_coloured ha).symm.trans e
      have h1 : Prod.map (Layer.whisker p q) id (l, k) ∈
          B ++ (whisk p q [(l, k), (l', j)] ++ C) :=
        List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
      obtain rfl := List.inj_on_of_nodup_map hn hm h1 (Option.some.inj e')
      obtain ⟨r, g, r'⟩ := l
      obtain rfl : g = _ := hl
      cases List.mem_singleton.1 ha
      rfl

end Between

/-- The moves of tangles without vertices. -/
theorem alike_of_move (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (hM : _root_.Diagram.Layered.Move TangleEnd.flip bot top M M')
    (hM' : ¬ IsCouponSlide bot top M M') (hT : T.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ M'.map (Layer.whisker p q) ++ C) : Alike vs s t T.1 T'.1 := by
  rcases hM with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | h
  · refine alike_of_changes (changes_far hbot htop g h m 0 1) (by simp [Layer.dom]) (fun _ => rfl)
      (by simp) (by simp) hbot htop hT hT' hv fun B C σ c D _ _ _ _ => ?_
    rw [mapMarks_id]
    exact Leads.refl _ _
  · refine alike_of_erases (M' := []) (xs := [.over 0]) (l := (([], .inr (.inr (.inl x)), [x]), 0))
      (M := [(([x], .inr (.inl x), []), 1)]) (List.nil_sublist _) rfl (by simp) (by simp) ?_
      (List.nil_subset _) (List.nil_subset _) hbot htop hT hT' hv (fun B C hp hn => ?_)
      fun B C σ c D hD hL hn _ hm _ => ?_
    · simp [coloured]
    · have e : B ++ (whisk p q [(([], .inr (.inr (.inl x)), [x]), 0),
          (([x], .inr (.inl x), []), 1)] ++ C) = B ++ ((p, .inr (.inr (.inl x)), x :: q), 0) ::
            ((p ++ [x], .inr (.inl x), q), 1) :: C := by
        simp [whisk, Layer.whisker]
      rw [e] at hp hn ⊢
      exact erases_zigzag_left hbot htop hp hn
    · rw [without_erase_minimum hn hm rfl rfl]
      exact Leads.refl _ _
  · refine alike_of_erases (M' := []) (xs := [.over 0])
      (l := (([x.flip], .inr (.inr (.inl x)), []), 0)) (M := [(([], .inr (.inl x), [x.flip]), 1)])
      (List.nil_sublist _) rfl (by simp) (by simp) ?_ (List.nil_subset _) (List.nil_subset _) hbot
      htop hT hT' hv (fun B C hp hn => ?_) fun B C σ c D hD hL hn _ hm _ => ?_
    · simp [coloured]
    · have e : B ++ (whisk p q [(([x.flip], .inr (.inr (.inl x)), []), 0),
          (([], .inr (.inl x), [x.flip]), 1)] ++ C) =
            B ++ ((p ++ [x.flip], .inr (.inr (.inl x)), q), 0) ::
              ((p, .inr (.inl x), x.flip :: q), 1) :: C := by
        simp [whisk, Layer.whisker]
      rw [e] at hp hn ⊢
      exact erases_zigzag_right hbot htop hp hn
    · rw [without_erase_minimum hn hm rfl rfl]
      exact Leads.refl _ _
  · refine alike_of_changes (changes_cap z x o 0 1) rfl (fun _ => rfl)
      (by simp) (by simp) hbot htop hT hT' hv fun B C σ c D _ _ _ _ => ?_
    rw [mapMarks_id]
    exact Leads.refl _ _
  · exact alike_of_changes (changes_cup z x o one_ne_zero) rfl (swapFun_swapFun _ _)
      (by simp) (by simp) hbot htop hT hT' hv fun B C σ c D hD hL _ hn =>
        hD.leads_cup hL (nodup_marks_of_places hn)
          (mem_minima_between List.mem_cons_self) one_ne_zero
  · refine alike_of_erases (M' := []) (xs := [pieceMark o 0, pieceMark (!o) 0, pieceMark (!o) 1,
      pieceMark (!(!o)) 1]) (l := (([], .inr (.inr (.inr (x, y, o))), []), 0))
      (M := [(([], .inr (.inr (.inr (y, x, !o))), []), 1)]) (List.nil_sublist _) rfl (by simp)
      (by simp) ?_ (List.nil_subset _) (List.nil_subset _) hbot htop hT hT' hv (fun B C hp hn => ?_)
      fun B C σ c D hD hL hn _ _ _ => ?_
    · simp [coloured]
    · have e : ∀ g g' : ElementaryTangle I ℕ,
          B ++ (whisk p q [(([], g, []), 0), (([], g', []), 1)] ++ C) =
            B ++ ((p, g, q), 0) :: ((p, g', q), 1) :: C := fun g g' => by
        simp [whisk, Layer.whisker]
      rw [e] at hp hn ⊢
      exact erases_pair hbot htop hp hn
    · have := hD.leads_pair hL (notMem_minima_between hn (a := (0, _)) List.mem_cons_self)
        (notMem_minima_between hn (a := (1, _)) (List.mem_cons_of_mem _ List.mem_cons_self))
      exact Eq.mp (congrArg _ (without_minima_between (by exact fun _ => Iff.rfl) _).symm) this
  · exact alike_of_changes (changes_triangle x y z o zero_ne_one (i := 0) (j := 1) (k := 2)
      (by simp) (by simp)) rfl (triangleMap_triangleMap o (by simp) (by simp) (by simp)) (by simp)
      (by simp) hbot htop hT hT' hv fun B C σ c D hD hL hn _ => hD.leads_triangle hL
        ⟨notMem_minima_between hn (a := (0, _)) List.mem_cons_self,
          notMem_minima_between hn (a := (1, _)) (List.mem_cons_of_mem _ List.mem_cons_self),
          notMem_minima_between hn (a := (2, _))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
        (by simp) (by simp) (by simp)
  · exact absurd h hM'

/-- A strand is moved across a vertex. -/
theorem alike_of_slide (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T'.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (hM : IsCouponSlide bot top M M') (hT : T.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ M'.map (Layer.whisker p q) ++ C) : Alike vs s t T'.1 T.1 := by
  obtain ⟨z, v, o, rfl, rfl⟩ := hM
  obtain ⟨x₀, x₁, x₂, hx⟩ := List.length_eq_three.1 (hbot v)
  rw [htop] at hT
  rw [hx] at hT'
  refine alike_of_erases (M' := [(([z], .inl v, []), 3)]) (xs := [pieceMark o 0, pieceMark (!o) 0,
      pieceMark o 1, pieceMark (!o) 1, pieceMark o 2, pieceMark (!o) 2])
    (l := (([], .inr (.inr (.inr (z, x₀, o))), [x₁, x₂]), 0))
    (M := [(([x₀], .inr (.inr (.inr (z, x₁, o))), [x₂]), 1),
      (([x₀, x₁], .inr (.inr (.inr (z, x₂, o))), []), 2), (([], .inl v, [z]), 3)]) ?_ rfl (by simp)
    (by simp) ?_ (List.nil_subset _) (List.nil_subset _) hbot htop hT' hT hv (fun B C hp hn => ?_)
    fun B C σ c D hD hL hn hn' _ hm => ?_
  · simp
  · simp [coloured]
  · have e : B ++ (whisk p q [(([], .inr (.inr (.inr (z, x₀, o))), [x₁, x₂]), 0),
        (([x₀], .inr (.inr (.inr (z, x₁, o))), [x₂]), 1),
        (([x₀, x₁], .inr (.inr (.inr (z, x₂, o))), []), 2), (([], .inl v, [z]), 3)] ++ C) = B ++
          ((p, .inr (.inr (.inr (z, x₀, o))), x₁ :: x₂ :: q), 0) ::
          ((p ++ [x₀], .inr (.inr (.inr (z, x₁, o))), x₂ :: q), 1) ::
          ((p ++ [x₀, x₁], .inr (.inr (.inr (z, x₂, o))), q), 2) ::
          ((p, .inl v, z :: q), 3) :: C := by
      simp [whisk, Layer.whisker]
    have e' : B ++ (whisk p q [(([z], .inl v, []), 3)] ++ C) =
        B ++ ((p ++ [z], .inl v, q), 3) :: C := by simp [whisk, Layer.whisker]
    rw [e] at hp hn ⊢
    rw [e']
    exact erases_slide hbot htop hp hn
  · have := hD.leads_slide hL hn' zero_ne_one (by simp) (by simp)
      (notMem_minima_between hn (a := (0, _)) List.mem_cons_self)
      (notMem_minima_between hn (a := (1, _)) (List.mem_cons_of_mem _ List.mem_cons_self))
      (notMem_minima_between hn (a := (2, _))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
    · exact Eq.mp (congrArg _ (without_minima_between (by exact fun _ => Iff.rfl) _).symm) this
    · refine List.mem_range.1 (hm.subset ?_)
      rw [nodes_eq]
      simp [whisk, Layer.whisker]

/-- A curl is moved to the other side of its strand. -/
theorem alike_of_curl (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (hM : IsCurlExchange M M') (hT : T.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ M'.map (Layer.whisker p q) ++ C) : Alike vs s t T.1 T'.1 := by
  obtain ⟨a, o, rfl, rfl⟩ := hM
  exact alike_of_changes (changes_curl a o 2 one_ne_zero) rfl (swapFun_swapFun _ _) (by simp)
    (by simp) hbot htop hT hT' hv fun B C σ c D hD hL hn hn' => hD.leads_curl hL hn'
      (mem_minima_between List.mem_cons_self)
      (notMem_minima_between hn (a := (1, _)) List.mem_cons_self)

/-- A vertex is turned by half a turn. -/
theorem alike_of_turn (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length)) (v : ℕ)
    (hT : T.1 = B ++ (couponTurnedLeft bot top v).map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ (couponTurnedRight bot top v).map (Layer.whisker p q) ++ C) :
    Alike vs s t T.1 T'.1 := by
  obtain ⟨x, y, z, hx⟩ := List.length_eq_three.1 (hbot v)
  refine alike_of_changes (B := B) (C := C) (p := p) (q := q) (changes_turn x y z v 0 1 2 3) rfl
    (fun _ => rfl) (by simp) (by simp) hbot htop (hT.trans ?_) (hT'.trans ?_) hv
    fun B C σ c D _ _ _ _ => ?_
  · simp [couponTurnedLeft, hx, htop, SlicedTangle.cupsWord, SlicedTangle.capsWord, dualEnds,
      Layer.whisker]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [couponTurnedRight, hx, htop, SlicedTangle.cupsWord, SlicedTangle.capsWord, dualEnds,
      Layer.whisker]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [mapMarks_id]
    exact Leads.refl _ _

/-- **Every move of sliced diagrams keeps their Gauss diagrams**, up to isotopy. -/
theorem alike_of_isotopyMove (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (hv' : (T'.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (h : LocalStep (IsotopyMove bot top) T.1 T'.1) :
    Alike vs s t T.1 T'.1 ∨ Alike vs s t T'.1 T.1 := by
  obtain ⟨B, C, M, M', p, q, h, hT, hT'⟩ := h
  rcases h with (⟨h, h'⟩ | h) | h | ⟨v, rfl, rfl⟩
  exacts [.inl (alike_of_move hbot htop hv h h' hT hT'), .inl (alike_of_curl hbot htop hv h hT hT'),
    .inr (alike_of_slide hbot htop hv' h hT hT'), .inl (alike_of_turn hbot htop hv v hT hT')]

end WFoamB.SKTG.Sliced
