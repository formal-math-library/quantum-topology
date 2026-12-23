import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.GlueInto

/-!
# Lifting the legs of Jacobi diagrams to other sites

For a map `f` from new sites to the old ones, partly defined, a diagram goes to the sum of all
ways to move every leg on a site `s` to a site over `s`, the orders along the intervals kept.
On strands this replaces every strand by parallel copies; a site with one copy is renamed.

## Main definitions and results

* `SkeinStructure.LoopExpansion.liftSites`: the linear map.
* `SkeinStructure.LoopExpansion.liftSites_of`: its value on a diagram.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S T : Type} [DecidableEq S] [Fintype T] [DecidableEq T]

/-- `g` sends every leg to a site over its own site. -/
def IsSiteLift (f : T → Option S) (D : TangleDiagram S) (g : D.L → T) : Prop :=
  ∀ s, ∀ l ∈ D.legs s, f (g l) = some s

/-- The legs at the new site `t` of a lift. -/
def liftedLegs (f : T → Option S) (D : TangleDiagram S) (g : D.L → T) (t : T) : List D.L :=
  ((f t).elim [] D.legs).filter fun l => g l = t

omit [Fintype T] [DecidableEq S] in
/-- A leg lies on the site to which the lift sends it. -/
theorem mem_liftedLegs {f : T → Option S} {D : TangleDiagram S} {g : D.L → T}
    (hg : IsSiteLift f D g) {t : T} {l : D.L} : l ∈ liftedLegs f D g t ↔ g l = t := by
  refine ⟨fun h => by simpa using (List.mem_filter.1 h).2, fun h => ?_⟩
  obtain ⟨s, hs⟩ := D.legs_cover l
  refine List.mem_filter.2 ⟨?_, by simpa using h⟩
  rw [← h, hg s l hs]
  exact hs

/-- The diagram with its legs lifted by `g`. -/
def liftDiagram (f : T → Option S) (D : TangleDiagram S) (g : D.L → T) (hg : IsSiteLift f D g) :
    TangleDiagram T where
  V := D.V
  L := D.L
  graph := D.graph
  legs := liftedLegs f D g
  legs_nodup t := by
    refine List.Nodup.filter _ ?_
    cases f t with
    | none => exact List.nodup_nil
    | some s => exact D.legs_nodup s
  legs_disjoint t t' htt' := fun l h h' =>
    htt' (((mem_liftedLegs hg).1 h).symm.trans ((mem_liftedLegs hg).1 h'))
  legs_cover l := ⟨g l, (mem_liftedLegs hg).2 rfl⟩
  linked_leg := D.linked_leg

variable (k : Type*) [CommRing k] (κ' : T → SiteKind) (f : T → Option S)

open Classical in
/-- The sum of the classes of all lifts of a diagram. -/
def liftSum (D : TangleDiagram S) : TangleSpace k κ' :=
  ∑ g : D.L → T, if h : IsSiteLift f D g then of k κ' (liftDiagram f D g h) else 0

variable {κ : S → SiteKind} {κ' f}

omit [DecidableEq S] in
/-- Identified diagrams have the same sum of lifts. -/
theorem liftSum_iso (hf : ∀ t s, f t = some s → κ' t = κ s) {D E : TangleDiagram S}
    (h : Iso κ D E) : liftSum k κ' f E = liftSum k κ' f D := by
  classical
  obtain ⟨fV, g, hgraph, hlegs⟩ := h
  unfold liftSum
  rw [← Equiv.sum_comp (Equiv.arrowCongr g (Equiv.refl T))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmem : ∀ s l, g l ∈ E.legs s ↔ l ∈ D.legs s := fun s l => by
    rw [(hlegs s).perm.mem_iff, List.mem_map_of_injective g.injective]
  have hiff : IsSiteLift f E (Equiv.arrowCongr g (Equiv.refl T) a) ↔ IsSiteLift f D a := by
    constructor
    · intro h' s l hl
      simpa [Equiv.arrowCongr] using h' s (g l) ((hmem s l).2 hl)
    · intro h' s l hl
      have := h' s (g.symm l) ((hmem s (g.symm l)).1 (by simpa using hl))
      simpa [Equiv.arrowCongr] using this
  by_cases ha : IsSiteLift f D a
  · rw [dif_pos ha, dif_pos (hiff.2 ha)]
    refine of_iso ⟨fV, g, hgraph, fun t => ?_⟩
    show (κ' t).SameLegs (liftedLegs f E _ t) ((liftedLegs f D a t).map g)
    unfold liftedLegs
    cases hft : f t with
    | none => exact SiteKind.SameLegs.of_eq _ (by simp)
    | some s =>
      have e : ((D.legs s).filter fun l => decide (a l = t)).map g =
          ((D.legs s).map g).filter
            fun l => decide (Equiv.arrowCongr g (Equiv.refl T) a l = t) := by
        rw [List.filter_map]
        exact congrArg (List.map g) (List.filter_congr fun x _ => by simp [Equiv.arrowCongr])
      show (κ' t).SameLegs ((E.legs s).filter _) (((D.legs s).filter _).map g)
      rw [e, hf t s hft, ← List.filterMap_eq_filter]
      exact (hlegs s).filterMap _
  · rw [dif_neg ha, dif_neg (mt hiff.1 ha)]

/-- The sums of lifts obey the STU relation on an interval. -/
theorem liftSum_stu (hf : ∀ t s, f t = some s → κ' t = κ s) (D : TangleDiagram S) (s : S)
    (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q) (hs : κ s = SiteKind.interval)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    liftSum k κ' f (D.fuse p q hpq) =
      liftSum k κ' f D - liftSum k κ' f (D.permLegs (Equiv.swap p q)) := by
  classical
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup s
  have hp : p ∈ D.legs s := by rw [hl]; simp
  have hq : q ∈ D.legs s := by rw [hl]; simp
  have hsame : ∀ s', p ∈ D.legs s' ∨ q ∈ D.legs s' → s' = s := fun s' h' => by
    by_contra hne
    rcases h' with h' | h'
    · exact D.legs_disjoint s' s hne h' hp
    · exact D.legs_disjoint s' s hne h' hq
  have hmem : ∀ s' l, l ∈ (D.legs s').map (Equiv.swap p q) ↔ l ∈ D.legs s' := by
    intro s' l
    rw [← Equiv.swap_apply_self p q l, List.mem_map_of_injective (Equiv.injective _),
      Equiv.swap_apply_self]
    by_cases e : s' = s
    · subst e
      by_cases h1 : l = p
      · subst h1; simp [hp, hq]
      · by_cases h2 : l = q
        · subst h2; simp [hp, hq]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases h1 : l = p
      · subst h1
        rw [Equiv.swap_apply_left]
        exact ⟨fun h' => absurd (hsame s' (Or.inr h')) e, fun h' => absurd (hsame s' (Or.inl h')) e⟩
      · by_cases h2 : l = q
        · subst h2
          rw [Equiv.swap_apply_right]
          exact ⟨fun h' => absurd (hsame s' (Or.inl h')) e,
            fun h' => absurd (hsame s' (Or.inr h')) e⟩
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hperm : ∀ g : D.L → T,
      IsSiteLift f (D.permLegs (Equiv.swap p q)) g ↔ IsSiteLift f D g := fun g =>
    ⟨fun h s' l hl' => h s' l ((hmem s' l).2 hl'), fun h s' l hl' => h s' l ((hmem s' l).1 hl')⟩
  have hres : ∀ g : D.L → T, IsSiteLift f D g →
      IsSiteLift f (D.fuse p q hpq) fun j => g j.1 := by
    intro g hg s' l hl'
    obtain ⟨x, hx, hxl⟩ := List.mem_filterMap.1 hl'
    by_cases hxq : x ≠ q
    · rw [dif_pos hxq] at hxl
      obtain rfl := Option.some.inj hxl
      exact hg s' x hx
    · rw [dif_neg hxq] at hxl
      cases hxl
  have key : ∀ g : D.L → T,
      (if h : IsSiteLift f D g then of k κ' (liftDiagram f D g h) else 0) -
        (if h : IsSiteLift f (D.permLegs (Equiv.swap p q)) g then
          of k κ' (liftDiagram f (D.permLegs (Equiv.swap p q)) g h) else 0) =
      if g q = g p then
        (if h : IsSiteLift f (D.fuse p q hpq) fun j => g j.1 then
          of k κ' (liftDiagram f (D.fuse p q hpq) _ h) else 0) else 0 := by
    intro g
    by_cases hg : IsSiteLift f D g
    swap
    · rw [dif_neg hg, dif_neg (mt (hperm g).1 hg), sub_zero]
      by_cases e : g q = g p
      · rw [if_pos e, dif_neg]
        intro h'
        refine hg fun s' l hl' => ?_
        by_cases hlq : l = q
        · subst hlq
          rw [hsame s' (Or.inr hl'), e]
          exact h' s ⟨p, hpq⟩ (List.mem_filterMap.2 ⟨p, hp, dif_pos hpq⟩)
        · exact h' s' ⟨l, hlq⟩ (List.mem_filterMap.2 ⟨l, hl', dif_pos hlq⟩)
      · rw [if_neg e]
    rw [dif_pos hg, dif_pos ((hperm g).2 hg)]
    by_cases e : g q = g p
    · have hσ : ∀ x, g (Equiv.swap p q x) = g x := by
        intro x
        by_cases h1 : x = p
        · rw [h1, Equiv.swap_apply_left, e]
        · by_cases h2 : x = q
          · rw [h2, Equiv.swap_apply_right, e]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have e1 : liftDiagram f (D.permLegs (Equiv.swap p q)) g ((hperm g).2 hg) =
          (liftDiagram f D g hg).permLegs (Equiv.swap p q) := by
        refine mk_legs_congr _ (funext fun t => ?_) ..
        show liftedLegs f (D.permLegs (Equiv.swap p q)) g t =
          (liftedLegs f D g t).map (Equiv.swap p q)
        unfold liftedLegs
        cases f t with
        | none => rfl
        | some s' =>
          show (((D.legs s').map (Equiv.swap p q)).filter fun l => decide (g l = t)) = _
          rw [List.filter_map]
          exact congrArg (List.map _) (List.filter_congr fun a _ => by simp [hσ a])
      have e2 : (liftDiagram f D g hg).fuse p q hpq =
          liftDiagram f (D.fuse p q hpq) (fun j => g j.1) (hres g hg) := by
        refine mk_legs_congr _ (funext fun t => ?_) ..
        show (liftedLegs f D g t).filterMap
            (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
          liftedLegs f (D.fuse p q hpq) (fun j => g j.1) t
        unfold liftedLegs
        cases f t with
        | none => rfl
        | some s' =>
          show (((D.legs s').filter fun l => decide (g l = t)).filterMap
              fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
            ((D.legs s').filterMap
              fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).filter
                fun l => decide (g l.1 = t)
          rw [List.filterMap_filter, List.filter_filterMap]
          refine List.filterMap_congr fun a _ => ?_
          by_cases ha : a = q
          · simp [ha]
          · by_cases hj : g a = t <;> simp [ha, hj, Option.filter]
      have hlegs : (liftDiagram f D g hg).legs (g p) =
          (l₁.filter fun l => g l = g p) ++ p :: q :: (l₂.filter fun l => g l = g p) := by
        show liftedLegs f D g (g p) = _
        rw [liftedLegs, hg s p hp]
        show ((D.legs s).filter fun l => decide (g l = g p)) = _
        rw [hl, List.filter_append, List.filter_cons_of_pos (by simp),
          List.filter_cons_of_pos (by simpa using e)]
      rw [if_pos e, dif_pos (hres g hg), e1, ← e2]
      exact (of_stu (liftDiagram f D g hg) hpq
        (Or.inl ((hf _ _ (hg s p hp)).trans hs)) hlegs).symm
    · rw [if_neg e, sub_eq_zero]
      refine congrArg (of k κ') (mk_legs_congr _ (funext fun t => ?_) ..)
      show liftedLegs f D g t = liftedLegs f (D.permLegs (Equiv.swap p q)) g t
      unfold liftedLegs
      cases f t with
      | none => rfl
      | some s' =>
        show ((D.legs s').filter fun l => decide (g l = t)) =
          (((D.legs s').map (Equiv.swap p q)).filter fun l => decide (g l = t))
        by_cases es : s' = s
        · subst es
          have hfix : ∀ x, x ∈ l₁ ∨ x ∈ l₂ → Equiv.swap p q x = x := by
            intro x hx
            obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
            rw [List.nodup_cons, List.nodup_cons] at h2
            rcases hx with hx | hx
            · exact Equiv.swap_apply_of_ne_of_ne (hdis x hx p (by simp)) (hdis x hx q (by simp))
            · exact Equiv.swap_apply_of_ne_of_ne
                (fun e' => h2.1 (List.mem_cons_of_mem _ (e' ▸ hx))) (fun e' => h2.2.1 (e' ▸ hx))
          have h1 : l₁.map (Equiv.swap p q) = l₁ :=
            (List.map_congr_left fun x hx => hfix x (Or.inl hx)).trans (List.map_id' l₁)
          have h2 : l₂.map (Equiv.swap p q) = l₂ :=
            (List.map_congr_left fun x hx => hfix x (Or.inr hx)).trans (List.map_id' l₂)
          rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
            Equiv.swap_apply_right, h1, h2, List.filter_append, List.filter_append]
          congr 1
          by_cases hpj : g p = t
          · have hqj : ¬ g q = t := fun hqj => e (hqj.trans hpj.symm)
            simp [hpj, hqj]
          · by_cases hqj : g q = t <;> simp [hpj, hqj]
        · refine congrArg (List.filter _) ((List.map_congr_left fun x hx => ?_).trans
            (List.map_id' _)).symm
          exact Equiv.swap_apply_of_ne_of_ne
            (fun e' => es (hsame s' (Or.inl (e' ▸ hx)))) fun e' => es (hsame s' (Or.inr (e' ▸ hx)))
  unfold liftSum
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun g _ => (key g).symm).trans
    (Finset.sum_sub_distrib _ _))
  refine Eq.symm ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => T : (D.L → T) ≃ T × ((D.fuse p q hpq).L → T)) _
    (fun x : T × ((D.fuse p q hpq).L → T) =>
      if x.1 = x.2 (⟨p, hpq⟩ : {l : D.L // l ≠ q}) then
        (if h : IsSiteLift f (D.fuse p q hpq) x.2 then
          of k κ' (liftDiagram f (D.fuse p q hpq) x.2 h) else 0)
      else 0) (fun g => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (g (⟨p, hpq⟩ : {l : D.L // l ≠ q})) fun _ => _,
    if_pos (Finset.mem_univ _)]

/-- The linear map that lifts the legs along `f`. The old sites are intervals or colours without
link relations, and every new site is of the kind of the site below it. -/
def liftSites (κ : S → SiteKind) (κ' : T → SiteKind) (f : T → Option S)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → κ' t = κ s) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  TangleSpace.lift (liftSum k κ' f) (fun _ _ h => liftSum_iso k hf h)
    (fun D v i j hij => by
      unfold liftSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : IsSiteLift f D g
      · rw [dif_pos h, dif_pos (show IsSiteLift f (D.swapSlots v i j) g from h)]
        exact of_swapSlots (liftDiagram f D g h) v hij
      · rw [dif_neg h, dif_neg (show ¬ IsSiteLift f (D.swapSlots v i j) g from h), neg_zero])
    (fun D v w hD hvw => by
      refine Eq.trans ?_ Finset.sum_add_distrib
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : IsSiteLift f D g
      · rw [dif_pos h, dif_pos (show IsSiteLift f (D.ihxSwap v w 1 hD (by decide)) g from h),
          dif_pos (show IsSiteLift f (D.ihxSwap v w 2 hD (by decide)) g from h)]
        exact of_ihx (liftDiagram f D g h) hD hvw
      · rw [dif_neg h, dif_neg (show ¬ IsSiteLift f (D.ihxSwap v w 1 hD (by decide)) g from h),
          dif_neg (show ¬ IsSiteLift f (D.ihxSwap v w 2 hD (by decide)) g from h), add_zero])
    (fun D s l₁ l₂ p q hpq hs hl => liftSum_stu k hf D s l₁ l₂ p q hpq
      (hs.elim id fun h => absurd h (by rcases hκ s with h' | h' <;> simp [h'])) hl)
    (fun _ s _ hs _ => absurd hs (by rcases hκ s with h | h <;> simp [h]))

/-- The value of the lifting map on a diagram. -/
theorem liftSites_of (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → κ' t = κ s) (D : TangleDiagram S) :
    liftSites k κ κ' f hκ hf (of k κ D) = liftSum k κ' f D :=
  lift_of _ _ _ _ _ _ D

/-- Lifting keeps the degree. -/
theorem liftSites_mem_degreePart (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → κ' t = κ s) {d : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ d) : liftSites k κ κ' f hκ hf x ∈ degreePart k κ' d := by
  refine (Submodule.span_le (p := (degreePart k κ' d).comap (liftSites k κ κ' f hκ hf))).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, liftSites_of, liftSum]
  refine Submodule.sum_mem _ fun g _ => ?_
  by_cases h : IsSiteLift f D g
  · rw [dif_pos h]
    exact Submodule.subset_span ⟨_, hD, rfl⟩
  · rw [dif_neg h]
    exact Submodule.zero_mem _

end SkeinStructure.LoopExpansion
