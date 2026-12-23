/-
Free cyclic actions on spaces without homology in degrees one and two.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover

/-!
# Free cyclic deck groups and cycles of degree three

Let `σ` generate the deck group, of finite order `p ≥ 2`, of a covering `π : X → Q` with `X` path
connected, and let the cycles of degrees one and two of `X` bound.  Then the singular chains of `X`
begin a periodic resolution of the integers over the group, so some cycle of degree three of `Q`
does not bound.

The case of an involution is `NormalSurfaces.Haken.exists_cycle_not_boundary_of_deckInvolution`.

## Main results

* `Geometrisation.IsCyclicDeck.exists_cycle_not_boundary`: the cycle that does not bound.
-/

noncomputable section

open Set Function Canon

namespace Geometrisation

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]

/-- The map `σ` generates the deck group, of order `p`, of the covering `π`. -/
structure IsCyclicDeck (π : C(X, Q)) (σ : C(X, X)) (p : ℕ) : Prop where
  isCoveringMap : IsCoveringMap π
  surjective : Surjective π
  apply_deck : ∀ a, π (σ a) = π a
  exists_iterate : ∀ a b, π a = π b → ∃ k < p, b = σ^[k] a
  iterate_period : ∀ a, σ^[p] a = a
  iterate_ne : ∀ k, 0 < k → k < p → ∀ a, σ^[k] a ≠ a

namespace IsCyclicDeck

variable {π : C(X, Q)} {σ : C(X, X)} {p : ℕ}

/-- An iterate of a map as a continuous map. -/
def iter (σ : C(X, X)) (k : ℕ) : C(X, X) := ⟨σ^[k], σ.continuous.iterate k⟩

theorem iter_succ (σ : C(X, X)) (k : ℕ) : iter σ (k + 1) = σ.comp (iter σ k) :=
  ContinuousMap.ext fun a => iterate_succ_apply' σ k a

theorem iter_add_apply (σ : C(X, X)) (j k : ℕ) {n : ℕ} (l : SingularSimplex X n) :
    (iter σ j).comp ((iter σ k).comp l) = (iter σ (j + k)).comp l :=
  ContinuousMap.ext fun t => (iterate_add_apply σ j k (l t)).symm

/-- The sum of the translates of a chain under the group. -/
def deckSum (σ : C(X, X)) (p n : ℕ) : singularChains X n →+ singularChains X n :=
  ∑ k ∈ Finset.range p, pushChain (iter σ k) n

theorem trace_apply (n : ℕ) (c : singularChains X n) :
    deckSum σ p n c = ∑ k ∈ Finset.range p, pushChain (iter σ k) n c :=
  AddMonoidHom.finsetSum_apply _ _ _

theorem singularBoundary_trace (n : ℕ) (c : singularChains X (n + 1)) :
    singularBoundary X n (deckSum σ p (n + 1) c) = deckSum σ p n (singularBoundary X n c) := by
  simp only [trace_apply, map_sum, pushChain_singularBoundary]

variable (h : IsCyclicDeck π σ p) {n : ℕ}

include h

theorem comp_deck : π.comp σ = π := ContinuousMap.ext h.apply_deck

theorem comp_iter (k : ℕ) : π.comp (iter σ k) = π := by
  induction k with
  | zero => exact ContinuousMap.ext fun _ => rfl
  | succ k ih => rw [iter_succ, ← ContinuousMap.comp_assoc, h.comp_deck, ih]

theorem pushChain_iter_period (c : singularChains X n) : pushChain (iter σ p) n c = c := by
  rw [show iter σ p = ContinuousMap.id X from ContinuousMap.ext h.iterate_period, pushChain_id]

theorem pushChain_deck (c : singularChains X n) :
    pushChain π n (pushChain σ n c) = pushChain π n c := by
  rw [← pushChain_comp, h.comp_deck]

/-- The trace does not change under the deck map. -/
theorem trace_deck (c : singularChains X n) : deckSum σ p n (pushChain σ n c) = deckSum σ p n c := by
  have hsucc : ∀ k, pushChain (iter σ k) n (pushChain σ n c) = pushChain (iter σ (k + 1)) n c :=
    fun k => by
      rw [← pushChain_comp, show (iter σ k).comp σ = iter σ (k + 1) from
        ContinuousMap.ext fun a => (iterate_succ_apply σ k a).symm]
  simp only [trace_apply, hsucc]
  have h1 := Finset.sum_range_succ' (fun k => pushChain (iter σ k) n c) p
  have h2 := Finset.sum_range_succ (fun k => pushChain (iter σ k) n c) p
  rw [h2, h.pushChain_iter_period, show iter σ 0 = ContinuousMap.id X from
    ContinuousMap.ext fun _ => rfl, pushChain_id] at h1
  exact (add_right_cancel h1).symm

theorem deck_trace (c : singularChains X n) : pushChain σ n (deckSum σ p n c) = deckSum σ p n c := by
  conv_rhs => rw [← h.trace_deck c]
  simp only [trace_apply, map_sum, ← pushChain_comp, ← iter_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1

theorem pushChain_trace (c : singularChains X n) :
    pushChain π n (deckSum σ p n c) = p • pushChain π n c := by
  simp only [trace_apply, map_sum, ← pushChain_comp, h.comp_iter, Finset.sum_const,
    Finset.card_range]

theorem exists_lift (ρ : SingularSimplex Q n) : ∃ l : SingularSimplex X n, π.comp l = ρ := by
  obtain ⟨a, ha⟩ := h.surjective (ρ (stdSimplex.vertex 0))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts ρ _ a ha
  exact ⟨l, ContinuousMap.ext (congrFun hl)⟩

/-- A chosen lift of a simplex. -/
def lift (ρ : SingularSimplex Q n) : SingularSimplex X n := (h.exists_lift ρ).choose

theorem comp_lift (ρ : SingularSimplex Q n) : π.comp (h.lift ρ) = ρ :=
  (h.exists_lift ρ).choose_spec

/-- Every simplex is a translate of the chosen lift of its image. -/
theorem exists_eq_iter_lift (l : SingularSimplex X n) :
    ∃ k < p, l = (iter σ k).comp (h.lift (π.comp l)) := by
  set v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  obtain ⟨k, hk, hkl⟩ := h.exists_iterate (h.lift (π.comp l) v) (l v)
    (DFunLike.congr_fun (h.comp_lift (π.comp l)) v)
  refine ⟨k, hk, ContinuousMap.ext (congrFun ?_)⟩
  refine h.isCoveringMap.eq_of_comp_eq l.continuous
    ((iter σ k).comp (h.lift (π.comp l))).continuous ?_ v hkl
  funext t
  exact (DFunLike.congr_fun (h.comp_lift (π.comp l)) t).symm.trans
    (DFunLike.congr_fun (h.comp_iter k) _).symm

theorem iter_comp_ne {k : ℕ} (hk : 0 < k) (hk' : k < p) (l : SingularSimplex X n) :
    (iter σ k).comp l ≠ l :=
  fun e => h.iterate_ne k hk hk' _ (DFunLike.congr_fun e (stdSimplex.vertex 0))

/-- The chain of chosen lifts. -/
def liftChain (n : ℕ) : singularChains Q n →+ singularChains X n :=
  evalChain fun ρ => (h.lift ρ).toChain

theorem pushChain_liftChain (c : singularChains Q n) : pushChain π n (h.liftChain n c) = c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (pushChain π n).comp (h.liftChain n))
    (g := AddMonoidHom.id _) fun ρ => by simp [liftChain, h.comp_lift ρ]) c

/-- A chain with image zero is a difference under the deck map. -/
theorem exists_eq_deck_sub {c : singularChains X n} (hc : pushChain π n c = 0) :
    ∃ d, c = pushChain σ n d - d := by
  let D : singularChains X n →+ singularChains X n := pushChain σ n - AddMonoidHom.id _
  suffices hall : ∀ c : singularChains X n, c - h.liftChain n (pushChain π n c) ∈ D.range by
    have := hall c
    rw [hc, map_zero, sub_zero] at this
    obtain ⟨d, hd⟩ := this
    exact ⟨d, hd.symm⟩
  intro c
  let F : singularChains X n →+ singularChains X n :=
    AddMonoidHom.id _ - (h.liftChain n).comp (pushChain π n)
  refine map_mem_of_mem_chainsOf (P := fun _ : SingularSimplex X n => True) F (H := D.range)
    (fun l _ => ?_) (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  obtain ⟨k, -, hk⟩ := h.exists_eq_iter_lift l
  have hF : F l.toChain = SingularSimplex.toChain ((iter σ k).comp (h.lift (π.comp l))) -
      (h.lift (π.comp l)).toChain := by
    simp only [F, liftChain, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
    rw [← hk]
  rw [hF]
  generalize h.lift (π.comp l) = l₀
  clear hk hF
  induction k with
  | zero => exact ⟨0, by rw [map_zero, show (iter σ 0).comp l₀ = l₀ from rfl, sub_self]⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨SingularSimplex.toChain ((iter σ k).comp l₀) + d, ?_⟩
    rw [map_add, hd, show SingularSimplex.toChain ((iter σ (k + 1)).comp l₀) =
        pushChain σ n (SingularSimplex.toChain ((iter σ k).comp l₀)) by
      rw [pushChain_toChain, iter_succ, ContinuousMap.comp_assoc]]
    simp only [D, AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
    abel

open scoped Classical in
/-- The chosen lifts among the simplices of a chain. -/
def chosenPart (n : ℕ) : singularChains X n →+ singularChains X n :=
  evalChain fun l => if l = h.lift (π.comp l) then l.toChain else 0

/-- A chain is the sum of the translates of the chosen parts of its translates. -/
theorem eq_sum_chosenPart (c : singularChains X n) :
    c = ∑ k ∈ Finset.range p,
      pushChain (iter σ k) n (h.chosenPart n (pushChain (iter σ (p - k)) n c)) := by
  classical
  refine (DFunLike.congr_fun (singularChains_addHom_ext
    (f := ∑ k ∈ Finset.range p, (pushChain (iter σ k) n).comp
      ((h.chosenPart n).comp (pushChain (iter σ (p - k)) n)))
    (g := AddMonoidHom.id (singularChains X n)) fun l => ?_) c).symm.trans ?_
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, pushChain_toChain,
      chosenPart, evalChain_toChain, AddMonoidHom.id_apply]
    obtain ⟨j, hj, hl⟩ := h.exists_eq_iter_lift l
    have hπ : ∀ k, π.comp ((iter σ k).comp l) = π.comp l := fun k => by
      rw [← ContinuousMap.comp_assoc, h.comp_iter]
    have hper : ∀ m, (iter σ (p + m)).comp (h.lift (π.comp l)) =
        (iter σ m).comp (h.lift (π.comp l)) := fun m =>
      ContinuousMap.ext fun t => (iterate_add_apply σ p m _).trans (h.iterate_period _)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun k hk hkj => ?_]
    · have hone : (iter σ (p - j)).comp l = h.lift (π.comp l) := by
        conv_lhs => rw [hl, iter_add_apply, Nat.sub_add_cancel hj.le]
        exact ContinuousMap.ext fun t => h.iterate_period _
      rw [hπ, hone, if_pos rfl, pushChain_toChain]
      exact congrArg _ hl.symm
    · rw [Finset.mem_range] at hk
      rw [hπ, if_neg, map_zero]
      intro e
      rw [hl, iter_add_apply, ← hl] at e
      rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
      · rw [show p - k + j = p + (j - k) by omega, hper] at e
        exact h.iter_comp_ne (by omega) (by omega) _ e
      · exact h.iter_comp_ne (by omega) (by omega) _ e
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]

/-- A chain fixed by the deck map is a trace. -/
theorem exists_eq_trace {c : singularChains X n} (hc : pushChain σ n c = c) :
    ∃ u, c = deckSum σ p n u := by
  have hit : ∀ k, pushChain (iter σ k) n c = c := fun k => by
    induction k with
    | zero => rw [show iter σ 0 = ContinuousMap.id X from ContinuousMap.ext fun _ => rfl,
        pushChain_id]
    | succ k ih => rw [iter_succ, pushChain_comp, ih, hc]
  refine ⟨h.chosenPart n c, (h.eq_sum_chosenPart c).trans ?_⟩
  simp only [hit, trace_apply]

/-- The base has a cycle of degree three that does not bound. -/
theorem exists_cycle_not_boundary (hp : 2 ≤ p) [PathConnectedSpace X]
    (h1 : ∀ z, singularBoundary X 0 z = 0 → ∃ w, singularBoundary X 1 w = z)
    (h2 : ∀ z, singularBoundary X 1 z = 0 → ∃ w, singularBoundary X 2 w = z) :
    ∃ z, singularBoundary Q 2 z = 0 ∧ ∀ c, singularBoundary Q 3 c ≠ z := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace X).nonempty
  set a := SingularSimplex.toChain (ContinuousMap.const _ x : SingularSimplex X 0) with ha
  obtain ⟨e, he⟩ := exists_boundary_eq_of_chainAugmentation_eq_zero
    (c := pushChain σ 0 a - a) (by rw [map_sub, chainAugmentation_pushChain, sub_self])
  obtain ⟨u, hu⟩ := h1 (deckSum σ p 1 e) (by
    rw [singularBoundary_trace, he, map_sub, h.trace_deck, sub_self])
  obtain ⟨b, hb⟩ := h2 (pushChain σ 2 u - u) (by
    rw [map_sub, ← pushChain_singularBoundary, hu, h.deck_trace, sub_self])
  refine ⟨pushChain π 3 b, by
    rw [← pushChain_singularBoundary, hb, map_sub, h.pushChain_deck, sub_self], fun c hc => ?_⟩
  -- down from degree three to a point
  obtain ⟨d, hd⟩ := h.exists_eq_deck_sub (c := b - singularBoundary X 3 (h.liftChain 4 c)) (by
    rw [map_sub, pushChain_singularBoundary, h.pushChain_liftChain, hc, sub_self])
  have hd' := congrArg (singularBoundary X 2) hd
  rw [map_sub, hb, singularBoundary_boundary, sub_zero, map_sub,
    ← pushChain_singularBoundary] at hd'
  obtain ⟨u', hu'⟩ := h.exists_eq_trace (c := u - singularBoundary X 2 d) (by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact hd')
  have hu'' := congrArg (singularBoundary X 1) hu'
  rw [map_sub, hu, singularBoundary_boundary, sub_zero, singularBoundary_trace] at hu''
  have hπe : pushChain π 1 (e - singularBoundary X 1 u') = 0 := by
    have := congrArg (pushChain π 1) (sub_eq_zero.2 hu'')
    rw [← map_sub, h.pushChain_trace, map_zero] at this
    have hp0 : NeZero p := ⟨by omega⟩
    exact eq_zero_of_nsmul_eq_zero (m := p) this
  obtain ⟨d', hd''⟩ := h.exists_eq_deck_sub hπe
  have hd''' := congrArg (singularBoundary X 0) hd''
  rw [map_sub, he, singularBoundary_boundary, sub_zero, map_sub,
    ← pushChain_singularBoundary] at hd'''
  obtain ⟨a', ha'⟩ := h.exists_eq_trace (c := a - singularBoundary X 0 d') (by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact hd''')
  have := congrArg (fun t => chainAugmentation Q (pushChain π 0 t)) ha'
  simp only [h.pushChain_trace, map_sub, map_nsmul, chainAugmentation_pushChain,
    chainAugmentation_boundary, ha, chainAugmentation_toChain, nsmul_eq_mul, sub_zero] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this.symm with h' | h' <;> omega

end IsCyclicDeck

end Geometrisation
