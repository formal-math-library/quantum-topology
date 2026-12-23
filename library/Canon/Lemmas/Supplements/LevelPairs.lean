/-
Families of embeddings and families of homeomorphisms that join the same two maps.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-!
# Pairs of points on levels

The space has two points on each level, and a point is near those of all higher levels.  A shift of
the levels upwards joins the identity to the exchange of the two points of each level.

* If the levels are the natural numbers, the shift is an embedding.  No family of homeomorphisms
  joins the two maps, as these keep the two lowest points.
* If the levels are the integers, the shift is a homeomorphism.  But no family of homeomorphisms
  joins the two maps if the inverses are to be continuous in the parameter and the point together.

## Main results

* `Supplements.LevelPairs.exists_embedding_family`,
  `Supplements.LevelPairs.not_exists_homeomorph_family`: the natural numbers.
* `Supplements.LevelPairs.exists_homeomorph_family`,
  `Supplements.LevelPairs.not_exists_inverse_family`: the integers.
-/

open Set Topology unitInterval

namespace Supplements

/-- Two points on each level. -/
@[ext]
structure LevelPairs (α : Type) where
  /-- The level of the point. -/
  level : α
  /-- Which of the two points of the level it is. -/
  side : Bool

namespace LevelPairs

variable {α : Type} [LinearOrder α]

/-- An open set contains with a point all points of higher levels. -/
instance : TopologicalSpace (LevelPairs α) where
  IsOpen U := ∀ x ∈ U, ∀ y : LevelPairs α, x.level < y.level → y ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ h h' x hx y hy => ⟨h x hx.1 y hy, h' x hx.2 y hy⟩
  isOpen_sUnion := fun _ h x ⟨U, hU, hx⟩ y hy => ⟨U, hU, h U hU x hx y hy⟩

/-- The point and all points of higher levels form an open set. -/
theorem isOpen_above (x : LevelPairs α) : IsOpen {y | y = x ∨ x.level < y.level} := by
  rintro y (rfl | hy) z hz
  exacts [.inr hz, .inr (hy.trans hz)]

/-- Maps that keep the order of the levels are continuous. -/
theorem continuous_of_level {f : LevelPairs α → LevelPairs α}
    (hf : ∀ x y, x.level < y.level → (f x).level < (f y).level) : Continuous f :=
  ⟨fun _ hU x hx y hy => hU _ hx _ (hf x y hy)⟩

/-- Continuous one-to-one maps keep the order of the levels. -/
theorem level_lt_of_continuous {f : LevelPairs α → LevelPairs α} (hf : Continuous f)
    (hi : Function.Injective f) {x y : LevelPairs α} (h : x.level < y.level) :
    (f x).level < (f y).level :=
  ((isOpen_above (f x)).preimage hf x (.inl rfl) y h).resolve_left fun e =>
    h.ne (congrArg level (hi e).symm)

/-- The exchange of the two points of each level. -/
def swap : LevelPairs α ≃ₜ LevelPairs α where
  toFun x := ⟨x.level, !x.side⟩
  invFun x := ⟨x.level, !x.side⟩
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_of_level fun _ _ h => h
  continuous_invFun := continuous_of_level fun _ _ h => h

theorem swap_ne (x : LevelPairs α) : swap x ≠ x := fun h => Bool.not_ne_self _ (congrArg side h)

/-- The map of the levels, on the pairs. -/
def shift (s : α → α) (x : LevelPairs α) : LevelPairs α := ⟨s x.level, x.side⟩

open Classical in
/-- **A shift of the levels upwards joins the identity to the exchange.** -/
theorem exists_family {s : α → α} (hs : StrictMono s) (hlt : ∀ a, a < s a) :
    ∃ F : C(I × LevelPairs α, LevelPairs α), (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = swap x) ∧
      ∀ t ≠ 0, t ≠ 1 → ∀ x, F (t, x) = shift s x := by
  let F : I × LevelPairs α → LevelPairs α := fun p =>
    if p.1 = 0 then p.2 else if p.1 = 1 then swap p.2 else shift s p.2
  have h0 (x) : F (0, x) = x := if_pos rfl
  have h1 (x) : F (1, x) = swap x := (if_neg one_ne_zero).trans (if_pos rfl)
  have h2 {t : I} (h : t ≠ 0) (h' : t ≠ 1) (x) : F (t, x) = shift s x :=
    (if_neg h).trans (if_neg h')
  have ho (p : Prop) (a : I) : IsOpen {s : I | p → s ≠ a} := by
    by_cases hp : p <;> simp [hp, isOpen_ne]
  refine ⟨⟨F, ⟨fun U hU => isOpen_prod_iff.2 fun t x hx => ⟨{s | t ≠ 0 → s ≠ 0} ∩
    {s | t ≠ 1 → s ≠ 1}, {y | y = x ∨ x.level < y.level}, (ho _ _).inter (ho _ _), isOpen_above x,
      ⟨id, id⟩, .inl rfl, ?_⟩⟩⟩, h0, h1, fun t h h' => h2 h h'⟩
  rintro ⟨r, y⟩ ⟨⟨hr, hr'⟩, hy : y = x ∨ x.level < y.level⟩
  have key : F (r, y) = F (t, x) ∨ (F (t, x)).level < (F (r, y)).level := by
    by_cases e : r = 0
    · subst e
      obtain rfl : t = 0 := by_contra fun h => hr h rfl
      rwa [h0, h0]
    · by_cases e' : r = 1
      · subst e'
        obtain rfl : t = 1 := by_contra fun h => hr' h rfl
        rw [h1, h1]
        exact hy.imp (congrArg _) id
      · rw [h2 e e']
        have hle : x.level < s y.level :=
          (hy.elim (fun h => h ▸ le_rfl) le_of_lt).trans_lt (hlt y.level)
        by_cases f : t = 0
        · rw [f, h0]
          exact .inr hle
        · by_cases f' : t = 1
          · rw [f', h1]
            exact .inr hle
          · rw [h2 f f']
            exact hy.imp (congrArg _) fun h => hs h
  exact key.elim (fun h => (h ▸ hx : F (r, y) ∈ U)) (hU _ hx _)

/-- **Embeddings** join the identity to the exchange if the levels are the natural numbers. -/
theorem exists_embedding_family : ∃ F : C(I × LevelPairs ℕ, LevelPairs ℕ), (∀ x, F (0, x) = x) ∧
    (∀ x, F (1, x) = swap x) ∧ ∀ t, IsEmbedding fun x => F (t, x) := by
  have hi : Function.Injective (shift Nat.succ) := fun _ _ h =>
    LevelPairs.ext (Nat.succ_injective (congrArg level h)) (congrArg side h :)
  have he : IsEmbedding (shift Nat.succ) := by
    refine ⟨⟨le_antisymm (continuous_of_level fun _ _ h => Nat.succ_lt_succ h).le_induced
      fun U hU => isOpen_induced_iff.2
        ⟨{y | ∃ x ∈ U, y = shift Nat.succ x ∨ x.level + 1 < y.level}, ?_, ?_⟩⟩, hi⟩
    · rintro y ⟨x, hx, h⟩ z hz
      exact ⟨x, hx, .inr (h.elim (fun h => (congrArg level h).symm.trans_lt hz) fun h =>
        h.trans hz)⟩
    · ext y
      constructor
      · rintro ⟨x, hx, h | h⟩
        · exact hi h ▸ hx
        · exact hU x hx y (Nat.lt_of_succ_lt_succ h)
      · exact fun h => ⟨y, h, .inl rfl⟩
  obtain ⟨F, h0, h1, h2⟩ := exists_family (s := Nat.succ) (fun _ _ => Nat.succ_lt_succ)
    Nat.lt_succ_self
  refine ⟨F, h0, h1, fun t => ?_⟩
  by_cases e : t = 0
  · exact (e ▸ funext h0 : (fun x => F (t, x)) = id) ▸ .id
  · by_cases e' : t = 1
    · exact (e' ▸ funext h1 : (fun x => F (t, x)) = swap) ▸ swap.isEmbedding
    · exact (funext (h2 t e e') : (fun x => F (t, x)) = _) ▸ he

/-- **No homeomorphisms** join them if the levels are the natural numbers. -/
theorem not_exists_homeomorph_family : ¬ ∃ F : C(I × LevelPairs ℕ, LevelPairs ℕ),
    (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = swap x) ∧ ∀ t, IsHomeomorph fun x => F (t, x) := by
  rintro ⟨F, h0, h1, hF⟩
  -- the closed points are those of the lowest level
  have hc {x : LevelPairs ℕ} : IsClosed {x} ↔ x.level = 0 := by
    constructor
    · intro h
      by_contra hx
      exact h.isOpen_compl ⟨0, x.side⟩ (fun e => hx (congrArg level e).symm) x
        (Nat.pos_of_ne_zero hx) rfl
    · intro h
      exact ⟨fun y hy z hz e => absurd (h ▸ congrArg level e ▸ hz) (Nat.not_lt_zero _)⟩
  let x : LevelPairs ℕ := ⟨0, false⟩
  have hx (t) : (F (t, x)).level = 0 := by
    have := (hF t).isClosedMap _ (hc.2 (rfl : x.level = 0))
    rwa [image_singleton, hc] at this
  have hl : IsLocallyConstant fun t => F (t, x) := by
    refine (IsLocallyConstant.iff_isOpen_fiber).2 fun y => ?_
    refine Eq.subst (motive := IsOpen) (Set.ext fun t => ?_)
      ((isOpen_above y).preimage (F.continuous.comp (by fun_prop : Continuous fun t : I => (t, x))))
    exact ⟨fun h => h.resolve_right fun h => Nat.not_lt_zero _ (hx t ▸ h), .inl⟩
  have h := hl.apply_eq_of_preconnectedSpace 0 1
  rw [h0, h1] at h
  exact swap_ne x h.symm

/-- **Homeomorphisms** join the identity to the exchange if the levels are the integers. -/
theorem exists_homeomorph_family : ∃ F : C(I × LevelPairs ℤ, LevelPairs ℤ), (∀ x, F (0, x) = x) ∧
    (∀ x, F (1, x) = swap x) ∧ ∀ t, IsHomeomorph fun x => F (t, x) := by
  let e : LevelPairs ℤ ≃ₜ LevelPairs ℤ :=
    { toFun := shift (· + 1)
      invFun := shift (· - 1)
      left_inv := fun x => LevelPairs.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun x => LevelPairs.ext (sub_add_cancel _ _) rfl
      continuous_toFun := continuous_of_level fun _ _ h => add_lt_add_left h 1
      continuous_invFun := continuous_of_level fun _ _ h => sub_lt_sub_right h 1 }
  obtain ⟨F, h0, h1, h2⟩ := exists_family (s := fun a : ℤ => a + 1)
    (fun _ _ h => add_lt_add_left h 1) fun a => lt_add_one a
  refine ⟨F, h0, h1, fun t => ?_⟩
  by_cases e0 : t = 0
  · exact (e0 ▸ funext h0 : (fun x => F (t, x)) = id) ▸ .id
  · by_cases e1 : t = 1
    · exact (e1 ▸ funext h1 : (fun x => F (t, x)) = swap) ▸ swap.isHomeomorph
    · exact (funext (h2 t e0 e1) : (fun x => F (t, x)) = e) ▸ e.isHomeomorph

/-- **Not with inverses that are continuous together**: no such family has inverses that are
continuous in the parameter and the point, whatever the levels are. -/
theorem not_exists_inverse_family [Nonempty α] : ¬ ∃ F G : C(I × LevelPairs α, LevelPairs α),
    (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = swap x) ∧
      ∀ t x, G (t, F (t, x)) = x ∧ F (t, G (t, x)) = x := by
  rintro ⟨F, G, h0, h1, hFG⟩
  have hi (t) : Function.Injective fun x => F (t, x) := fun x y h =>
    (hFG t x).1.symm.trans ((congrArg (fun z => G (t, z)) h).trans (hFG t y).1)
  let x : LevelPairs α := ⟨Classical.arbitrary α, false⟩
  have hl : IsLocallyConstant fun t => F (t, x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hc (K : C(I × LevelPairs α, LevelPairs α)) (y) :
        ∀ᶠ s in 𝓝 t, K (s, y) = K (t, y) ∨ (K (t, y)).level < (K (s, y)).level :=
      (K.continuous.comp (by fun_prop : Continuous fun s : I => (s, y))).continuousAt.eventually
        ((isOpen_above _).mem_nhds (.inl rfl))
    have hF := hc F x
    have hG := hc G (F (t, x))
    rw [(hFG t x).1] at hG
    filter_upwards [hF, hG] with s hF hG
    refine hF.resolve_right fun h => ?_
    rcases hG with hG | hG
    · exact h.ne (congrArg level ((hFG s (F (t, x))).2.symm.trans (by rw [hG])))
    · have := level_lt_of_continuous (F.continuous.comp (by fun_prop :
        Continuous fun y : LevelPairs α => (s, y))) (hi s) hG
      exact h.not_gt ((hFG s (F (t, x))).2 ▸ this)
  have h := hl.apply_eq_of_preconnectedSpace 0 1
  rw [h0, h1] at h
  exact swap_ne x h.symm

end LevelPairs

end Supplements
