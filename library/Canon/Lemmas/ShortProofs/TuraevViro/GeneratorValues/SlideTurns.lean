/-
The paths of a slide after forward moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideBand

/-!
# The paths of a slide on a spine

Let the union of the spines of two bands that differ by a slide be subdivided edges, known by
their orders among the spine darts: `tw` is the other spine dart at a point inside an edge.
When forward moves leave exactly the spine, the paths below have these orders outright.

## Main definitions

* `IsPathThrough`: the points inside one edge, from one of its ends.
* `IsSlideTurns`: the paths and the cell between them on a spine.

## Main results

* `IsSlideTurns.exists_isSlidePaths`: the paths after forward moves.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

variable {D V E F : Type t} [Finite D]

/-- From `x` the edges run through the points of the darts `l`, each left by `tw`, to `y`. -/
def IsPathThrough (M : CombinatorialMapB D V E F) (tw : D → D) : D → List D → D → Prop
  | x, [], y => M.flip x = y
  | x, v :: l, y => M.flip x = v ∧ IsPathThrough M tw (tw v) l y

namespace IsPathThrough

variable {M : CombinatorialMapB D V E F} {tw : D → D}

/-- Each point is reached from the end or from the point before it. -/
theorem order {x y : D} : ∀ {l : List D}, IsPathThrough M tw x l y → ∀ (a : List D) (v : D)
    (b : List D), l = a ++ v :: b → M.flip v = x ∨ ∃ u ∈ a, M.flip v = tw u := by
  intro l
  induction l generalizing x with
  | nil => exact fun _ a v b e => absurd e (by simp)
  | cons v₀ l ih =>
    rintro ⟨h₀, h⟩ a v b e
    rcases a with _ | ⟨u, a⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj e
      exact Or.inl (by rw [← h₀, M.flip_flip])
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact Or.inr ((ih h a v b e).elim (fun e' => ⟨v₀, List.mem_cons_self, e'⟩)
        fun ⟨u, hu, e'⟩ => ⟨u, List.mem_cons_of_mem _ hu, e'⟩)

/-- The neighbours of a point along the edge are points of it or its ends. -/
theorem neighbours {x y : D} : ∀ {l : List D}, IsPathThrough M tw x l y → ∀ v ∈ l,
    (M.flip v = x ∨ ∃ u ∈ l, M.flip v = tw u) ∧
      (M.flip (tw v) = y ∨ ∃ u ∈ l, M.flip (tw v) = u) := by
  intro l
  induction l generalizing x with
  | nil => exact fun _ v hv => absurd hv List.not_mem_nil
  | cons v₀ l ih =>
    rintro ⟨h₀, h⟩ v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · refine ⟨Or.inl (by rw [← h₀, M.flip_flip]), ?_⟩
      cases l with
      | nil => exact Or.inl h
      | cons v₁ l => exact Or.inr ⟨v₁, List.mem_cons_of_mem _ List.mem_cons_self, h.1⟩
    · obtain ⟨h₁, h₂⟩ := ih h v hv
      refine ⟨Or.inr (h₁.elim (fun e => ⟨v₀, List.mem_cons_self, e⟩)
        fun ⟨u, hu, e⟩ => ⟨u, List.mem_cons_of_mem _ hu, e⟩), h₂.imp id
        fun ⟨u, hu, e⟩ => ⟨u, List.mem_cons_of_mem _ hu, e⟩⟩

/-- The step `flip ∘ rot` runs along the edge. -/
theorem iterate {x y : D} : ∀ {l : List D}, IsPathThrough M tw x l y →
    (∀ v ∈ l, M.rot v = tw v) → ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧
      ∀ m < n, ∃ u ∈ l, (⇑(M.flip * M.rot))^[m] (M.flip x) = u := by
  intro l
  induction l generalizing x with
  | nil => exact fun h _ => ⟨0, h, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | cons v₀ l ih =>
    rintro ⟨h₀, h⟩ hr
    obtain ⟨n, hn, hm⟩ := ih h fun v hv => hr v (List.mem_cons_of_mem _ hv)
    have hs : (M.flip * M.rot) (M.flip x) = M.flip (tw v₀) := by
      rw [Equiv.Perm.mul_apply, h₀, hr v₀ List.mem_cons_self]
    refine ⟨n + 1, by rw [Function.iterate_succ_apply, hs, hn], fun m hm' => ?_⟩
    cases m with
    | zero => exact ⟨v₀, List.mem_cons_self, h₀⟩
    | succ m =>
      obtain ⟨u, hu, e⟩ := hm m (by omega)
      exact ⟨u, List.mem_cons_of_mem _ hu, by rw [Function.iterate_succ_apply, hs, e]⟩

/-- A point and the dart that leaves it are in the cells of the two ends. -/
theorem face_eq {x y : D} : ∀ {l : List D}, IsPathThrough M tw x l y →
    (∀ v ∈ l, M.rot v = tw v ∧ M.rot (tw v) = v) → ∀ v ∈ l,
      M.face v = M.face y ∧ M.face (tw v) = M.face x := by
  have step : ∀ z z', M.rot z = z' → M.face (M.flip z') = M.face z := fun z z' e => by
    rw [← e]
    exact (M.face_eq_iff _ _).2 ⟨1, by simp [Equiv.Perm.mul_apply, M.flip_flip]⟩
  intro l
  induction l generalizing x with
  | nil => exact fun _ _ v hv => absurd hv List.not_mem_nil
  | cons v₀ l ih =>
    rintro ⟨h₀, h⟩ hr v hv
    obtain ⟨h₁, h₂⟩ := hr v₀ List.mem_cons_self
    have hx : M.face (tw v₀) = M.face x := by
      rw [← step _ _ h₂, ← h₀, M.flip_flip]
    rcases List.mem_cons.1 hv with rfl | hv
    · refine ⟨?_, hx⟩
      rw [← step _ _ h₁]
      cases l with
      | nil => rw [show M.flip (tw v) = y from h]
      | cons v₁ l =>
        rw [h.1]
        exact (ih h (fun u hu => hr u (List.mem_cons_of_mem _ hu)) v₁ List.mem_cons_self).1
    · obtain ⟨e₁, e₂⟩ := ih h (fun u hu => hr u (List.mem_cons_of_mem _ hu)) v hv
      exact ⟨e₁, e₂.trans hx⟩

/-- An edge through points below darts. -/
theorem of_below {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} (hι : Function.Injective ι) (hflip : ∀ z, ι (M'.flip z) = M.flip (ι z))
    {tw' : D' → D'} {y' : D'} : ∀ (l' : List D') (x' : D'),
      (∀ v ∈ l', ι (tw' v) = tw (ι v)) → IsPathThrough M tw (ι x') (l'.map ι) (ι y') →
        IsPathThrough M' tw' x' l' y'
  | [], x', _, h => hι ((hflip x').trans h)
  | v :: l', x', hv, ⟨h₀, h⟩ => ⟨hι ((hflip x').trans h₀), of_below hι hflip l' (tw' v)
      (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (hv v List.mem_cons_self ▸ h)⟩

end IsPathThrough

open Classical in
/-- The orders of `IsSlidePaths` among the darts of the spine `Γ`: `tw` leaves the points of
`lL`, `lQ` and `lr`, which `p` runs through, and `L' :: Δ` is the cell between the two paths. -/
structure IsSlideTurns (M : CombinatorialMapB D V E F) (Γ : Set E) (p : Orientation M)
    (tw : D → D) (lL lQ lr : List D) (L L' : D) (Ps : List D) (Q Q' : D) (Δ : List D) : Prop where
  valency : ∀ v ∈ lL ++ lQ ++ lr,
    IsNextIn M Γ v (tw v) ∧ IsNextIn M Γ (tw v) v ∧ tw v ≠ v ∧ p.1 (tw v) = !p.1 v
  mem_spine : ∀ v ∈ lL ++ lQ ++ lr, M.edge v ∈ Γ ∧ M.edge (tw v) ∈ Γ
  ends_mem : ∀ x ∈ [L, L', Q, Q'] ++ Ps, M.edge x ∈ Γ
  nodup : ((lL ++ lQ ++ lr).map M.vert).Nodup
  ends_ne : ∀ x ∈ [L, L', Q, Q'], ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ tw v
  path_left : IsPathThrough M tw L' lL L ∨ IsPathThrough M tw L lL L'
  path_right : IsPathThrough M tw Q lQ Q' ∨ IsPathThrough M tw Q' lQ Q
  order : ∀ (a : List D) (v : D) (b : List D), lr = a ++ v :: b →
    (∀ u ∈ lL ++ lQ ++ lr, M.flip v ≠ u ∧ M.flip v ≠ tw u) ∨ ∃ u ∈ a, M.flip v = tw u
  vert_ne : M.vert L' ≠ M.vert L ∧ M.vert Q ≠ M.vert Q'
  outside : L ∉ L' :: (Ps ++ [Q]) ∧ Q' ∉ L' :: (Ps ++ [Q])
  spine_cell : ∀ x ∈ Δ, M.edge x ∈ Γ
  turn_cell : List.IsChain (fun x y => IsNextIn M Γ y (M.flip x)) (L' :: (Δ ++ [L']))
  nodup_cell : (L' :: Δ).Nodup
  cell : (L' :: Δ).filter (fun x =>
    decide (∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ tw v)) = L' :: (Ps ++ [Q])

attribute [local instance] Reduction.finite

variable {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E} {p : Orientation M} {tw : D → D}
  {lL lQ lr Ps : List D} {L L' Q Q' : D} {Δ : List D}

open Classical in
/-- **The paths after forward moves.** -/
theorem IsSlideTurns.exists_isSlidePaths (h : IsSlideTurns M Γ p tw lL lQ lr L L' Ps Q Q' Δ)
    (X : Reduction M A Γ) (hX : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) :
    ∃ (p' : Orientation X.map) (l₁ l₂ l₃ es : List X.Dart) (e₁ e₁' e₃ e₃' : X.Dart),
      (∀ x, p'.1 x = p.1 (X.dartBelow x)) ∧
      (l₁.map X.dartBelow = lL ∧ l₂.map X.dartBelow = lQ ∧ l₃.map X.dartBelow = lr) ∧
      (X.dartBelow e₁ = L ∧ X.dartBelow e₁' = L' ∧ es.map X.dartBelow = Ps ∧ X.dartBelow e₃ = Q ∧
        X.dartBelow e₃' = Q') ∧
      (∀ v ∈ l₁ ++ l₂ ++ l₃, X.dartBelow (X.map.rot v) = tw (X.dartBelow v)) ∧
      ((∀ e ∈ es, e ∈ walk X.map e₁') ∧ e₃ ∈ walk X.map e₁') ∧
      (∀ v ∈ l₁, ∀ z ∈ [v, X.map.rot v],
        X.map.face z = X.map.face e₁' ∨ X.map.face z = X.map.face e₁) ∧
      ∀ base : X.Cell → X.Dart,
        (∀ f, ∀ v ∈ l₁ ++ l₂ ++ l₃, base f ≠ v ∧ base f ≠ X.map.rot v) →
          IsSlidePaths X.map p' base l₁ l₂ l₃ e₁ e₁' es e₃ e₃' := by
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have lift : ∀ l : List D, (∀ v ∈ l, M.edge v ∈ Γ) →
      ∃ l' : List X.Dart, l'.map X.dartBelow = l := fun l hl => by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons v l ih =>
      obtain ⟨z, hz⟩ := (hX v).2 (hl v List.mem_cons_self)
      obtain ⟨l', hl'⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
      exact ⟨z :: l', by rw [List.map_cons, hz, hl']⟩
  obtain ⟨l₁, hl₁⟩ := lift lL fun v hv => (h.mem_spine v (by simp [hv])).1
  obtain ⟨l₂, hl₂⟩ := lift lQ fun v hv => (h.mem_spine v (by simp [hv])).1
  obtain ⟨l₃, hl₃⟩ := lift lr fun v hv => (h.mem_spine v (by simp [hv])).1
  obtain ⟨e₁, he₁⟩ := (hX L).2 (h.ends_mem L (by simp))
  obtain ⟨e₁', he₁'⟩ := (hX L').2 (h.ends_mem L' (by simp))
  obtain ⟨es, he₂⟩ := lift Ps fun v hv => h.ends_mem v (by simp [hv])
  obtain ⟨e₃, he₃⟩ := (hX Q).2 (h.ends_mem Q (by simp))
  obtain ⟨e₃', he₃'⟩ := (hX Q').2 (h.ends_mem Q' (by simp))
  have hall : (l₁ ++ l₂ ++ l₃).map X.dartBelow = lL ++ lQ ++ lr := by simp [hl₁, hl₂, hl₃]
  have hdown : ∀ v ∈ l₁ ++ l₂ ++ l₃, X.dartBelow v ∈ lL ++ lQ ++ lr := fun v hv =>
    hall ▸ List.mem_map_of_mem hv
  have hr : ∀ {x y : X.Dart} {d d' : D}, X.dartBelow x = d → X.dartBelow y = d' →
      IsNextIn M Γ d d' → X.map.rot x = y := by
    rintro x y d d' rfl rfl ⟨n, hn, hm⟩
    exact X.rot_eq_of_turn hX hn hm
  have hrot : ∀ v ∈ l₁ ++ l₂ ++ l₃, X.dartBelow (X.map.rot v) = tw (X.dartBelow v) ∧
      X.map.rot (X.map.rot v) = v ∧ X.map.rot v ≠ v := fun v hv => by
    obtain ⟨h₁, h₂, h₃, -⟩ := h.valency _ (hdown v hv)
    obtain ⟨z, hz⟩ := (hX (tw (X.dartBelow v))).2 (h.mem_spine _ (hdown v hv)).2
    rw [hr rfl hz h₁]
    exact ⟨hz, hr hz rfl h₂, fun e => h₃ (by rw [← hz, e])⟩
  have hflip := X.flip_apply
  have hpt : ∀ {x y : X.Dart} {l : List X.Dart}, (∀ v ∈ l, v ∈ l₁ ++ l₂ ++ l₃) →
      IsPathThrough M tw (X.dartBelow x) (l.map X.dartBelow) (X.dartBelow y) →
      IsPathThrough X.map (⇑X.map.rot) x l y := fun {x y l} hl hp =>
    IsPathThrough.of_below hinj hflip l x (fun v hv => (hrot v (hl v hv)).1) hp
  have hpL : IsPathThrough X.map (⇑X.map.rot) e₁' l₁ e₁ ∨
      IsPathThrough X.map (⇑X.map.rot) e₁ l₁ e₁' :=
    h.path_left.imp (fun hp => hpt (fun v hv => by simp [hv]) (by rwa [he₁', he₁, hl₁]))
      fun hp => hpt (fun v hv => by simp [hv]) (by rwa [he₁', he₁, hl₁])
  have hpQ : IsPathThrough X.map (⇑X.map.rot) e₃ l₂ e₃' ∨
      IsPathThrough X.map (⇑X.map.rot) e₃' l₂ e₃ :=
    h.path_right.imp (fun hp => hpt (fun v hv => by simp [hv]) (by rwa [he₃, he₃', hl₂]))
      fun hp => hpt (fun v hv => by simp [hv]) (by rwa [he₃, he₃', hl₂])
  have hkept : ∀ (x : X.Dart), (∀ v ∈ lL ++ lQ ++ lr, X.dartBelow x ≠ v ∧ X.dartBelow x ≠ tw v) ↔
      ∀ v ∈ l₁ ++ l₂ ++ l₃, x ≠ v ∧ x ≠ X.map.rot v := fun x => by
    rw [← hall]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    rw [← (hrot v hv).1, hinj.ne_iff, hinj.ne_iff]
  have hends : ∀ x ∈ [e₁, e₁', e₃, e₃'], ∀ v ∈ l₁ ++ l₂ ++ l₃, x ≠ v ∧ x ≠ X.map.rot v := by
    intro x hx
    refine (hkept x).1 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [he₁ ▸ h.ends_ne L (by simp), he₁' ▸ h.ends_ne L' (by simp),
      he₃ ▸ h.ends_ne Q (by simp), he₃' ▸ h.ends_ne Q' (by simp)]
  have hnd : ((l₁ ++ l₂ ++ l₃).map X.map.vert).Nodup := by
    have hnd' := h.nodup
    rw [← hall, List.map_map] at hnd'
    refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd')).2 fun u hu v hv e => ?_
    exact (List.inj_on_of_nodup_map hnd') hu hv ((X.reduces.vert_eq_iff u v).1 e)
  -- the cell between the paths
  obtain ⟨Δ', hΔ'⟩ := lift Δ h.spine_cell
  have hwalk : walk X.map e₁' = e₁' :: Δ' := by
    have hc : ((e₁' :: (Δ' ++ [e₁'])).map X.dartBelow).IsChain
        (fun x y => IsNextIn M Γ y (M.flip x)) := by
      simpa [he₁', hΔ'] using h.turn_cell
    set s := ⇑(X.map.rot⁻¹ * X.map.flip)
    have hit : ∀ (l : List X.Dart) (x : X.Dart), ((x :: l).map X.dartBelow).IsChain
        (fun x y => IsNextIn M Γ y (M.flip x)) → x :: l = List.iterate s x (l.length + 1) := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons y l ih =>
        intro x hx
        simp only [List.map_cons, List.isChain_cons_cons] at hx
        have e : s x = y := X.map.rot.injective (by
          show X.map.rot ((X.map.rot⁻¹ * X.map.flip) x) = _
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          exact (hr rfl (hflip x) hx.1).symm)
        rw [List.length_cons, List.iterate, e, ← ih y (by simpa using hx.2)]
    have hl := hit _ _ hc
    rw [List.length_append, List.length_singleton] at hl
    have hlast : s^[Δ'.length + 1] e₁' = e₁' := by
      have := List.getElem_of_eq hl (i := Δ'.length + 1) (by simp)
      simp only [List.getElem_iterate, List.getElem_cons_succ] at this
      rw [← this]
      simp
    have hΔl : e₁' :: Δ' = List.iterate s e₁' (Δ'.length + 1) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      have := List.getElem_of_eq hl (i := i) (by simp at hi₁ ⊢; omega)
      simp only [List.getElem_iterate] at this ⊢
      rw [← this]
      exact (List.getElem_append_left (as := e₁' :: Δ') (bs := [e₁']) hi₁).symm
    have hnd : (List.iterate s e₁' (Δ'.length + 1)).Nodup := by
      rw [← hΔl]
      exact List.Nodup.of_map X.dartBelow (by simpa [he₁', hΔ'] using h.nodup_cell)
    have hper : Function.minimalPeriod s e₁' = Δ'.length + 1 := by
      have hle := Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) hlast
      refine le_antisymm hle (Nat.le_of_not_lt fun hlt => ?_)
      have h0 := walk_period_pos (M := X.map) e₁'
      have := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨Function.minimalPeriod s e₁', by simpa using hlt⟩) (a₂ := ⟨0, by simp⟩)
        (by simp only [List.getElem_iterate, Function.iterate_minimalPeriod,
          Function.iterate_zero_apply])
      simp only [Fin.mk.injEq] at this
      exact h0.ne' this
    rw [StringNet.walk, hper, hΔl]
  have htri : ((walk X.map e₁').filter fun x =>
      decide (∀ v ∈ l₁ ++ l₂ ++ l₃, x ≠ v ∧ x ≠ X.map.rot v)) = e₁' :: (es ++ [e₃]) := by
    refine List.map_injective_iff.2 hinj ?_
    simp only [List.map_cons, List.map_append, List.map_nil, he₁', he₂, he₃, hwalk]
    rw [← h.cell, ← hΔ', ← he₁', ← List.map_cons, List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => decide_eq_decide.2 (hkept x).symm)
  have hmem : ∀ e ∈ es ++ [e₃], e ∈ walk X.map e₁' := fun e he => by
    refine List.mem_of_mem_filter (p := fun x =>
      decide (∀ v ∈ l₁ ++ l₂ ++ l₃, x ≠ v ∧ x ≠ X.map.rot v)) ?_
    rw [htri]
    exact List.mem_cons_of_mem _ he
  have hnotin : ∀ x, (∀ v ∈ l₁ ++ l₂ ++ l₃, x ≠ v ∧ x ≠ X.map.rot v) →
      X.map.face x = X.map.face e₁' → x ∈ e₁' :: (es ++ [e₃]) := fun x hk hf => by
    rw [← htri]
    exact List.mem_filter.2 ⟨(mem_walk_iff X.map _ _).2 hf, decide_eq_true hk⟩
  have hout : ∀ {x : X.Dart} {d : D}, X.dartBelow x = d → d ∉ L' :: (Ps ++ [Q]) →
      x ∉ e₁' :: (es ++ [e₃]) := fun {x d} hd hd' hx => hd' (by
    simpa [hd, he₁', ← he₂, he₃] using List.mem_map_of_mem (f := X.dartBelow) hx)
  refine ⟨⟨fun x => p.1 (X.dartBelow x), fun x => by simp only [hflip, p.2]⟩, l₁, l₂, l₃,
    es, e₁, e₁', e₃, e₃', fun _ => rfl, ⟨hl₁, hl₂, hl₃⟩, ⟨he₁, he₁', he₂, he₃, he₃'⟩,
    fun v hv => (hrot v hv).1, ⟨fun e he => hmem e (List.mem_append_left _ he), hmem e₃ (by simp)⟩,
    fun v hv z hz => ?_, fun base hbase => ?_⟩
  · have hrr : ∀ u ∈ l₁, X.map.rot u = X.map.rot u ∧ X.map.rot (X.map.rot u) = u := fun u hu =>
      ⟨rfl, (hrot u (by simp [hu])).2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hpL with hp | hp <;> obtain ⟨f₁, f₂⟩ := hp.face_eq hrr v hv <;>
      rcases hz with rfl | rfl
    exacts [Or.inr f₁, Or.inl f₂, Or.inl f₁, Or.inr f₂]
  have horder : ∀ {x y : X.Dart} {l : List X.Dart}, x ∈ [e₁, e₁', e₃, e₃'] →
      IsPathThrough X.map (⇑X.map.rot) x l y → ∀ (a : List X.Dart) (v : X.Dart) (b : List X.Dart),
        l = a ++ v :: b → (∀ u ∈ l₁ ++ l₂ ++ l₃,
          X.map.flip v ≠ u ∧ X.map.flip v ≠ X.map.rot u) ∨ ∃ u ∈ a, X.map.flip v = X.map.rot u :=
    fun {x y l} hx hp a v b e => (hp.order a v b e).imp_left fun e' u hu => by
      rw [e']; exact hends x hx u hu
  refine ⟨fun v hv => ⟨(hrot v hv).2.1, (hrot v hv).2.2, ?_⟩, hnd, ?_, ?_, hbase, hends, ?_, ?_,
    ⟨fun e => h.vert_ne.1 (by rw [← he₁', ← he₁]; exact (X.reduces.vert_eq_iff _ _).1 e),
      fun e => h.vert_ne.2 (by rw [← he₃, ← he₃']; exact (X.reduces.vert_eq_iff _ _).1 e)⟩,
    ⟨fun e => hout he₁ h.outside.1 (hnotin e₁ (hends e₁ (by simp)) e.symm),
      fun e => hout he₃' h.outside.2 (hnotin e₃' (hends e₃' (by simp))
        (e.symm.trans ((mem_walk_iff X.map _ _).1 (hmem e₃ (by simp)))))⟩, htri⟩
  · show p.1 (X.dartBelow (X.map.rot v)) = _
    rw [(hrot v hv).1]
    exact (h.valency _ (hdown v hv)).2.2.2
  · intro l hl a v b e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rcases hpL with hp | hp <;> exact horder (by simp) hp a v b e
    · rcases hpQ with hp | hp <;> exact horder (by simp) hp a v b e
    · have hv : v ∈ l₁ ++ l₂ ++ l := by simp [e]
      rcases h.order (a.map X.dartBelow) (X.dartBelow v) (b.map X.dartBelow)
          (by rw [← hl₃, e]; simp) with h' | ⟨u, hu, e'⟩
      · exact Or.inl ((hkept _).1 (by rw [hflip]; exact h'))
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        exact Or.inr ⟨w, hw, hinj (by rw [hflip, e', (hrot w (by simp [e, hw])).1])⟩
  · intro v hv w hw x hx
    have hne : X.map.vert v ≠ X.map.vert w := fun e => by
      rw [List.append_assoc, List.map_append, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hw) _
        (List.mem_append_left _ (List.mem_map_of_mem hv)) e.symm
    have hw' : w ∈ l₁ ++ l₂ ++ l₃ := by simp [hw]
    have hdis : ∀ u ∈ l₂, (u ≠ w ∧ u ≠ X.map.rot w) ∧
        (X.map.rot u ≠ w ∧ X.map.rot u ≠ X.map.rot w) := fun u hu => by
      have hne : X.map.vert u ≠ X.map.vert w := fun e => by
        rw [List.append_assoc, List.map_append, List.map_append, List.nodup_append] at hnd
        exact hnd.2.2 _ (List.mem_map_of_mem hw) _
          (List.mem_append_left _ (List.mem_map_of_mem hu)) e.symm
      refine ⟨⟨fun e => hne (congrArg X.map.vert e), fun e => hne ?_⟩,
        ⟨fun e => hne ?_, fun e => hne ?_⟩⟩ <;>
        have := congrArg X.map.vert e <;> simp only [X.map.vert_rot_eq] at this <;> exact this
    obtain ⟨n₁, n₂⟩ : (X.map.flip v = e₃ ∨ X.map.flip v = e₃' ∨
        ∃ u ∈ l₂, X.map.flip v = X.map.rot u) ∧ (X.map.flip (X.map.rot v) = e₃' ∨
          X.map.flip (X.map.rot v) = e₃ ∨ ∃ u ∈ l₂, X.map.flip (X.map.rot v) = u) := by
      rcases hpQ with hp | hp
      · exact ⟨(hp.neighbours v hv).1.imp_right Or.inr, (hp.neighbours v hv).2.imp_right Or.inr⟩
      · exact ⟨Or.inr (hp.neighbours v hv).1, Or.inr (hp.neighbours v hv).2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | rfl | rfl
    · rw [e]; exact (hdis v hv).1
    · rcases n₁ with e | e | ⟨u, hu, e⟩ <;> rw [e]
      exacts [hends e₃ (by simp) w hw', hends e₃' (by simp) w hw', (hdis u hu).2]
    · rcases n₂ with e | e | ⟨u, hu, e⟩ <;> rw [e]
      exacts [hends e₃' (by simp) w hw', hends e₃ (by simp) w hw', (hdis u hu).1]
  · rcases hpL with hp | hp <;> obtain ⟨n, hn, hm⟩ := hp.iterate fun v _ => rfl
    exacts [⟨e₁', e₁, Or.inl ⟨rfl, rfl⟩, n, hn, fun m h => (hm m h).imp fun u hu =>
        ⟨hu.1, Or.inl hu.2⟩⟩,
      ⟨e₁, e₁', Or.inr ⟨rfl, rfl⟩, n, hn, fun m h => (hm m h).imp fun u hu =>
        ⟨hu.1, Or.inl hu.2⟩⟩]
  · rcases hpQ with hp | hp <;> obtain ⟨n, hn, hm⟩ := hp.iterate fun v _ => rfl
    exacts [⟨e₃, e₃', Or.inl ⟨rfl, rfl⟩, n, hn, fun m h => (hm m h).imp fun u hu =>
        ⟨hu.1, Or.inl hu.2⟩⟩,
      ⟨e₃', e₃, Or.inr ⟨rfl, rfl⟩, n, hn, fun m h => (hm m h).imp fun u hu =>
        ⟨hu.1, Or.inl hu.2⟩⟩]

end ShortProofs.TuraevViroExtended
