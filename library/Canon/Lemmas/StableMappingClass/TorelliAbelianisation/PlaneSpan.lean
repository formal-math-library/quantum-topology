/-
The span of an additive function of symplectic planes.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneQuadratic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Push

/-!
# The span of an additive function of symplectic planes

For a symplectic family with three or more pairs, `SpansPlanes` says that a subgroup holds the
combinations of values that belong to the Boolean monomials of degree at most two in the family.
This property is kept by a quarter turn or shear of one pair and by mixing two pairs.

## Main results

* `StableMappingClass.TorelliAbelianisation.PlaneLaw.spansPlanes_turn`
* `StableMappingClass.TorelliAbelianisation.PlaneLaw.spansPlanes_shear`
* `StableMappingClass.TorelliAbelianisation.PlaneLaw.spansPlanes_mix`
-/

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {ι H V : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup V]
  {ω : LinearMap.BilinForm ℤ H} {X : H → H → V}

/-- The laws of `PlaneLaw` with the dependence on the plane given by the two shears. -/
theorem PlaneLaw.of_shears (hω : ω.IsAlt) (h2 : ∀ v : V, v + v = 0)
    (hr : ∀ a b, ω a b = 1 → X a (b + a) = X a b) (hl : ∀ a b, ω a b = 1 → X (a + b) b = X a b)
    (hs : ∀ a b c d, ω a b = 1 → ω c d = 1 → ω a c = 0 → ω a d = 0 → ω b c = 0 → ω b d = 0 →
      X a b + X c d = X a (b + c) + X c (d + a)) : PlaneLaw ω X where
  isAlt := hω
  add_self := h2
  shear := hr
  split := hs
  rotate a b h := by
    have hba : ω b a = -1 := by rw [← hω.neg_eq a b, h]
    have h1 : ω (a + b) b = 1 := by simp [h, hω.self_eq_zero]
    have h2' : ω (a + b) (-a) = 1 := by simp [hba, hω.self_eq_zero]
    have h3 : X (a + b) (-a + (a + b)) = X (a + b) (-a) := hr _ _ h2'
    have h4 : X (a + b + -a) (-a) = X (a + b) (-a) := hl _ _ h2'
    rw [show -a + (a + b) = b by abel, hl a b h] at h3
    rw [show a + b + -a = b by abel, ← h3] at h4
    exact h4

/-- A symplectic family which pairs every nonzero vector nontrivially. -/
structure IsSymplecticFamily (ω : LinearMap.BilinForm ℤ H) (e f : ι → H) : Prop where
  left_left : ∀ i j, ω (e i) (e j) = 0
  right_right : ∀ i j, ω (f i) (f j) = 0
  self : ∀ i, ω (e i) (f i) = 1
  left_right : ∀ i j, i ≠ j → ω (e i) (f j) = 0
  complete : ∀ x, (∀ i, ω x (e i) = 0 ∧ ω x (f i) = 0) → x = 0

/-- The subgroup `M` holds the combinations of values that belong to the monomials of the
family `e`, `f`. -/
structure SpansPlanes (M : AddSubgroup V) (ω : LinearMap.BilinForm ℤ H) (X : H → H → V)
    (e f : ι → H) : Prop where
  plane : ∀ i, X (e i) (f i) ∈ M
  left_left : ∀ i j, i ≠ j → pairValue ω X (e i) (e j) ∈ M
  left_right : ∀ i j, i ≠ j → pairValue ω X (e i) (f j) ∈ M
  right_right : ∀ i j, i ≠ j → pairValue ω X (f i) (f j) ∈ M
  linear : ∀ i j, i ≠ j →
    linearValue ω X (e i) (e j) (f j) ∈ M ∧ linearValue ω X (f i) (e j) (f j) ∈ M
  const : ∀ i j, i ≠ j → constValue ω X (e i) (f i) (e j) (f j) ∈ M

namespace IsSymplecticFamily

variable {e f : ι → H} {i j k : ι}

/-- Three members of a symplectic family form a frame. -/
theorem sixFrame (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : SixFrame ω (e i) (f i) (e j) (f j) (e k) (f k) := by
  constructor <;> first
    | exact h.self _
    | exact h.left_left _ _
    | exact h.right_right _ _
    | exact h.left_right _ _ ‹_›
    | (rw [← hω.neg_eq, h.left_right _ _ (Ne.symm ‹_›), neg_zero])

/-- A member of the `i`-th pair completes to a frame with any two other pairs. -/
theorem exists_sixFrame (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) {x : H}
    (hx : x = e i ∨ x = f i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ x', SixFrame ω x x' (e j) (f j) (e k) (f k) := by
  rcases hx with rfl | rfl
  · exact ⟨_, h.sixFrame hω hij hik hjk⟩
  · exact ⟨_, (h.sixFrame hω hij hik hjk).turn hω⟩

/-- Members of two pairs complete to a frame with a third pair. -/
theorem exists_sixFrame₂ (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) {x y : H}
    (hx : x = e i ∨ x = f i) (hy : y = e j ∨ y = f j) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : ∃ x' y', SixFrame ω x x' y y' (e k) (f k) := by
  obtain ⟨x', F⟩ := h.exists_sixFrame hω hx hij hik hjk
  rcases hy with rfl | rfl
  · exact ⟨x', _, F⟩
  · exact ⟨x', _, ((F.swap hω).turn hω).swap hω⟩

end IsSymplecticFamily

namespace IsSymplecticFamily

variable {e f : ι → H}

/-- In a symplectic family the second members pair to zero with other first members, and to
`-1` with their own. -/
theorem right_left (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) :
    (∀ k, ω (f k) (e k) = -1) ∧ ∀ k l, k ≠ l → ω (f k) (e l) = 0 := by
  refine ⟨fun k => by rw [← hω.neg_eq, h.self], fun k l hkl => ?_⟩
  rw [← hω.neg_eq, h.left_right _ _ hkl.symm, neg_zero]

/-- A pair of a symplectic family may be replaced by another basis of its plane. -/
theorem change_pair [DecidableEq ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) {i : ι}
    {u v : H} (huv : ω u v = 1)
    (ho : ∀ k, k ≠ i → ω u (e k) = 0 ∧ ω u (f k) = 0 ∧ ω v (e k) = 0 ∧ ω v (f k) = 0)
    (hc : ∀ x, ω x u = 0 → ω x v = 0 → ω x (e i) = 0 ∧ ω x (f i) = 0) :
    IsSymplecticFamily ω (Function.update e i u) (Function.update f i v) := by
  have ho' : ∀ k, k ≠ i → ω (e k) u = 0 ∧ ω (f k) u = 0 ∧ ω (e k) v = 0 ∧ ω (f k) v = 0 := by
    intro k hk
    simp [← hω.neg_eq u, ← hω.neg_eq v, ho k hk]
  refine ⟨fun k l => ?_, fun k l => ?_, fun k => ?_, fun k l hkl => ?_, fun x hx => h.complete x ?_⟩
  · rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
    · simp [hω.self_eq_zero]
    · simp [hl, ho l hl]
    · simp [hω.self_eq_zero]
    · rcases eq_or_ne l i with rfl | hl'
      · simp [hk, ho' k hk]
      · simp [hk, hl', h.left_left]
  · rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
    · simp [hω.self_eq_zero]
    · simp [hl, ho l hl]
    · simp [hω.self_eq_zero]
    · rcases eq_or_ne l i with rfl | hl'
      · simp [hk, ho' k hk]
      · simp [hk, hl', h.right_right]
  · rcases eq_or_ne k i with rfl | hk
    · simp [huv]
    · simp [hk, h.self]
  · rcases eq_or_ne k i with rfl | hk
    · simp [hkl.symm, ho l hkl.symm]
    · rcases eq_or_ne l i with rfl | hl
      · simp [hk, ho' k hk]
      · simp [hk, hl, h.left_right k l hkl]
  · intro k
    rcases eq_or_ne k i with rfl | hk
    · simpa using hc x (by simpa using (hx k).1) (by simpa using (hx k).2)
    · simpa [hk] using hx k

/-- A quarter turn of one pair of a symplectic family. -/
theorem turn [DecidableEq ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) (i : ι) :
    IsSymplecticFamily ω (Function.update e i (f i)) (Function.update f i (-e i)) := by
  obtain ⟨hs, hfe⟩ := h.right_left hω
  refine h.change_pair hω (by simp [hs]) (fun k hk => ?_) (fun x hu hv => ⟨by simpa using hv, hu⟩)
  simp [h.left_left, h.right_right, h.left_right i k hk.symm, hfe i k hk.symm]

/-- A shear of one pair of a symplectic family. -/
theorem shear [DecidableEq ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) (i : ι) (s : ℤ) :
    IsSymplecticFamily ω e (Function.update f i (f i + s • e i)) := by
  obtain ⟨hs, hfe⟩ := h.right_left hω
  suffices hh : IsSymplecticFamily ω (Function.update e i (e i))
      (Function.update f i (f i + s • e i)) by rwa [Function.update_eq_self] at hh
  refine h.change_pair hω (by simp [h.self, hω.self_eq_zero]) (fun k hk => ?_)
    (fun x hu hv => ⟨hu, by simpa [hu] using hv⟩)
  simp [h.left_left, h.right_right, h.left_right i k hk.symm, hfe i k hk.symm]

/-- Two pairs of a symplectic family may be mixed. -/
theorem mix [DecidableEq ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt) {i j : ι}
    (hij : i ≠ j) : IsSymplecticFamily ω e
      (Function.update (Function.update f i (f i + -e j)) j (f j + -e i)) := by
  obtain ⟨hself, hfe⟩ := h.right_left hω
  refine ⟨h.left_left, fun k l => ?_, fun k => ?_, fun k l hkl => ?_, fun x hx => h.complete x ?_⟩
  · rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne l k with rfl | hlk
    · exact hω.self_eq_zero _
    · rcases eq_or_ne l i with rfl | hli
      · simp [hlk, h.right_right, h.left_left, h.self, hself]
      · simp [hlk, hli, h.right_right, h.left_right i l (Ne.symm hli)]
    · exact hω.self_eq_zero _
    · rcases eq_or_ne k i with rfl | hki
      · rcases eq_or_ne l j with rfl | hlj
        · simp [hkj, h.right_right, h.left_left, h.self, hself]
        · simp [hkj, hlk, hlj, h.right_right, h.left_right j l (Ne.symm hlj)]
      · rcases eq_or_ne l j with rfl | hlj
        · simp [hkj, hki, h.right_right, hfe k i hki]
        · rcases eq_or_ne l i with rfl | hli
          · simp [hkj, hki, hlj, h.right_right, hfe k j hkj]
          · simp [hkj, hki, hlj, hli, h.right_right]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [h.self, h.left_left]
    · rcases eq_or_ne k i with rfl | hki
      · simp [hkj, h.self, h.left_left]
      · simp [hkj, hki, h.self]
  · rcases eq_or_ne l j with rfl | hlj
    · simp [h.left_right k l hkl, h.left_left]
    · rcases eq_or_ne l i with rfl | hli
      · simp [hlj, h.left_right k l hkl, h.left_left]
      · simp [hlj, hli, h.left_right k l hkl]
  · intro k
    have hk := hx k
    rcases eq_or_ne k j with rfl | hkj
    · simpa [(hx i).1] using hk
    · rcases eq_or_ne k i with rfl | hki
      · simpa [hkj, (hx j).1] using hk
      · simpa [hkj, hki] using hk

end IsSymplecticFamily

namespace PlaneLaw

variable (hX : PlaneLaw ω X) {e f : ι → H} {M : AddSubgroup V}
  (hth : ∀ i j : ι, ∃ k, i ≠ k ∧ j ≠ k)

include hX

/-- Two repeated summands cancel. -/
theorem add_pairs_cancel (u v w : V) : u + v + w + v + w = u := by
  calc u + v + w + v + w = u + (v + v) + (w + w) := by abel
    _ = u := by simp [hX.add_self]

include hth

/-- `pairValue` of members of two pairs lies in the span. -/
theorem pairValue_mem (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f) {i j : ι}
    {x y : H} (hij : i ≠ j) (hx : x = e i ∨ x = f i) (hy : y = e j ∨ y = f j) :
    pairValue ω X x y ∈ M := by
  obtain ⟨k, hik, hjk⟩ := hth i j
  obtain ⟨x', y', F⟩ := hf.exists_sixFrame₂ hX.isAlt hx hy hij hik hjk
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hM.left_left i j hij
  · exact hM.left_right i j hij
  · rw [hX.pairValue_comm F.framePair]
    exact hM.left_right j i hij.symm
  · exact hM.right_right i j hij

omit hth in
/-- `linearValue` at a member of a pair does not depend on the other pair of the family. -/
theorem linearValue_eq_of_family (hf : IsSymplecticFamily ω e f) {i j j' : ι} {x : H}
    (hx : x = e i ∨ x = f i) (hij : i ≠ j) (hij' : i ≠ j') :
    linearValue ω X x (e j) (f j) = linearValue ω X x (e j') (f j') := by
  by_cases hjj' : j = j'
  · rw [hjj']
  · obtain ⟨x', F⟩ := hf.exists_sixFrame hX.isAlt hx hij hij' hjj'
    exact hX.linearValue_eq F

/-- `constValue` does not depend on the two pairs of the family. -/
theorem constValue_eq_of_family (hf : IsSymplecticFamily ω e f) {i j k l : ι} (hij : i ≠ j)
    (hkl : k ≠ l) :
    constValue ω X (e i) (f i) (e j) (f j) = constValue ω X (e k) (f k) (e l) (f l) := by
  have hl : ∀ {i j l : ι}, i ≠ j → i ≠ l →
      constValue ω X (e i) (f i) (e j) (f j) = constValue ω X (e i) (f i) (e l) (f l) := by
    intro i j l hij hil
    by_cases hjl : j = l
    · rw [hjl]
    · exact hX.constValue_eq_right (hf.sixFrame hX.isAlt hij hil hjl)
  have hc : ∀ {i j : ι}, i ≠ j →
      constValue ω X (e i) (f i) (e j) (f j) = constValue ω X (e j) (f j) (e i) (f i) := by
    intro i j hij
    obtain ⟨m, him, hjm⟩ := hth i j
    exact hX.constValue_comm (hf.sixFrame hX.isAlt hij him hjm)
  by_cases hil : i = l
  · subst hil
    rw [hl hij (l := k) (Ne.symm hkl), hc (Ne.symm hkl)]
  · rw [hl hij hil, hc hil, hl (Ne.symm hil) hkl.symm, ← hc hkl]

omit hX hth in
/-- `linearValue` at a member of a pair lies in the span. -/
theorem linearValue_mem (hM : SpansPlanes M ω X e f) {i j : ι} {x : H} (hij : i ≠ j)
    (hx : x = e i ∨ x = f i) : linearValue ω X x (e j) (f j) ∈ M := by
  rcases hx with rfl | rfl
  exacts [(hM.linear i j hij).1, (hM.linear i j hij).2]

/-- It is enough to have one value for each `linearValue` and one `constValue`. -/
theorem spansPlanes_of_core (hf : IsSymplecticFamily ω e f) (hp : ∀ i, X (e i) (f i) ∈ M)
    (hg : ∀ i j, i ≠ j → ∀ x y, (x = e i ∨ x = f i) → (y = e j ∨ y = f j) →
      pairValue ω X x y ∈ M)
    (hl : ∀ i x, (x = e i ∨ x = f i) → ∃ j, i ≠ j ∧ linearValue ω X x (e j) (f j) ∈ M)
    (hc : ∃ i j, i ≠ j ∧ constValue ω X (e i) (f i) (e j) (f j) ∈ M) :
    SpansPlanes M ω X e f where
  plane := hp
  left_left i j hij := hg i j hij _ _ (.inl rfl) (.inl rfl)
  left_right i j hij := hg i j hij _ _ (.inl rfl) (.inr rfl)
  right_right i j hij := hg i j hij _ _ (.inr rfl) (.inr rfl)
  linear i j hij := by
    obtain ⟨k, hik, hk⟩ := hl i (e i) (.inl rfl)
    obtain ⟨l, hil, hl⟩ := hl i (f i) (.inr rfl)
    exact ⟨hX.linearValue_eq_of_family hf (.inl rfl) hij hik ▸ hk,
      hX.linearValue_eq_of_family hf (.inr rfl) hij hil ▸ hl⟩
  const i j hij := by
    obtain ⟨k, l, hkl, h⟩ := hc
    exact hX.constValue_eq_of_family hth hf hij hkl ▸ h

/-- A change of one pair keeps the span as soon as the new members have their values there. -/
theorem spansPlanes_of_change (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f)
    {e' f' : ι → H} (hf' : IsSymplecticFamily ω e' f') {i : ι}
    (hoff : ∀ k, k ≠ i → e' k = e k ∧ f' k = f k) (hp : X (e' i) (f' i) ∈ M)
    (hg : ∀ x, (x = e' i ∨ x = f' i) → ∀ k y, i ≠ k → (y = e k ∨ y = f k) →
      pairValue ω X x y ∈ M)
    (hl : ∀ x, (x = e' i ∨ x = f' i) → ∀ k, i ≠ k → linearValue ω X x (e k) (f k) ∈ M) :
    SpansPlanes M ω X e' f' := by
  refine hX.spansPlanes_of_core hth hf' (fun k => ?_) (fun k l hkl x y hx hy => ?_)
    (fun k x hx => ?_) ?_
  · rcases eq_or_ne k i with rfl | hk
    · exact hp
    · rw [(hoff k hk).1, (hoff k hk).2]
      exact hM.plane k
  · rcases eq_or_ne k i with rfl | hk
    · rw [(hoff l hkl.symm).1, (hoff l hkl.symm).2] at hy
      exact hg x hx l y hkl hy
    · rw [(hoff k hk).1, (hoff k hk).2] at hx
      rcases eq_or_ne l i with rfl | hl'
      · obtain ⟨m, hkm, hlm⟩ := hth k l
        have hx' : x = e' k ∨ x = f' k := by rwa [(hoff k hk).1, (hoff k hk).2]
        obtain ⟨x', y', F⟩ := hf'.exists_sixFrame₂ hX.isAlt hx' hy hkl hkm hlm
        rw [hX.pairValue_comm F.framePair]
        exact hg y hy k x hkl.symm hx
      · rw [(hoff l hl').1, (hoff l hl').2] at hy
        exact hX.pairValue_mem hth hf hM hkl hx hy
  · rcases eq_or_ne k i with rfl | hk
    · obtain ⟨m, hkm, -⟩ := hth k k
      refine ⟨m, hkm, ?_⟩
      rw [(hoff m hkm.symm).1, (hoff m hkm.symm).2]
      exact hl x hx m hkm
    · obtain ⟨m, hkm, him⟩ := hth k i
      refine ⟨m, hkm, ?_⟩
      rw [(hoff m him.symm).1, (hoff m him.symm).2]
      rw [(hoff k hk).1, (hoff k hk).2] at hx
      exact linearValue_mem hM hkm hx
  · obtain ⟨k, hik, -⟩ := hth i i
    obtain ⟨m, hkm, him⟩ := hth k i
    refine ⟨k, m, hkm, ?_⟩
    rw [(hoff k hik.symm).1, (hoff k hik.symm).2, (hoff m him.symm).1, (hoff m him.symm).2]
    exact hM.const k m hkm

/-- A quarter turn of one pair keeps the span. -/
theorem spansPlanes_turn [DecidableEq ι] (hf : IsSymplecticFamily ω e f)
    (hM : SpansPlanes M ω X e f) (i : ι)
    (hf' : IsSymplecticFamily ω (Function.update e i (f i)) (Function.update f i (-e i))) :
    SpansPlanes M ω X (Function.update e i (f i)) (Function.update f i (-e i)) := by
  refine hX.spansPlanes_of_change hth hf hM hf' (i := i) (fun k hk => by simp [hk])
    ?_ ?_ ?_ <;> simp only [Function.update_self]
  · rw [hX.rotate _ _ (hf.self i)]
    exact hM.plane i
  · rintro x (rfl | rfl) k y hik hy
    · exact hX.pairValue_mem hth hf hM hik (.inr rfl) hy
    · obtain ⟨m, him, hkm⟩ := hth i k
      obtain ⟨x', y', F⟩ := hf.exists_sixFrame₂ hX.isAlt (.inl rfl) hy hik him hkm
      rw [hX.pairValue_neg_left F.framePair]
      exact hX.pairValue_mem hth hf hM hik (.inl rfl) hy
  · rintro x (rfl | rfl) k hik
    · exact linearValue_mem hM hik (.inr rfl)
    · obtain ⟨m, him, hkm⟩ := hth i k
      rw [hX.linearValue_neg_left (hf.sixFrame hX.isAlt hik him hkm)]
      exact linearValue_mem hM hik (.inl rfl)

/-- A shear of one pair, in either direction, keeps the span. -/
theorem spansPlanes_shear [DecidableEq ι] (hf : IsSymplecticFamily ω e f)
    (hM : SpansPlanes M ω X e f) (i : ι) {u : H} (hu : u = f i + e i ∨ u = f i + -e i)
    (hf' : IsSymplecticFamily ω e (Function.update f i u)) :
    SpansPlanes M ω X e (Function.update f i u) := by
  refine hX.spansPlanes_of_change hth hf hM hf' (i := i) (fun k hk => by simp [hk])
    ?_ ?_ ?_ <;> simp only [Function.update_self]
  · rcases hu with rfl | rfl
    · rw [hX.shear _ _ (hf.self i)]
      exact hM.plane i
    · have h : ω (e i) (f i + -e i) = 1 := by simp [hf.self, hX.isAlt.self_eq_zero]
      rw [← hX.shear _ _ h, neg_add_cancel_right]
      exact hM.plane i
  · rintro x hx k y hik hy
    rcases hx with rfl | rfl
    · exact hX.pairValue_mem hth hf hM hik (.inl rfl) hy
    · obtain ⟨m, him, hkm⟩ := hth i k
      obtain ⟨y', F⟩ := hf.exists_sixFrame hX.isAlt hy hik.symm hkm him
      have v := F.values hX.isAlt
      have G : SixFrame ω (e i) (f i) y y' (e m) (f m) := F.swap hX.isAlt
      have hy' := linearValue_mem hM hik.symm hy
      rcases hu with rfl | rfl
      · rw [add_comm (f i), hX.pairValue_pair_left G]
        exact M.add_mem (M.add_mem hy' (hX.pairValue_mem hth hf hM hik (.inl rfl) hy))
          (hX.pairValue_mem hth hf hM hik (.inr rfl) hy)
      · rw [hX.pairValue_pair_left (G.turn hX.isAlt), hX.pairValue_neg_left G.framePair,
          hX.linearValue_eq ((G.turn hX.isAlt).swap hX.isAlt)]
        exact M.add_mem (M.add_mem (linearValue_mem hM hkm hy)
          (hX.pairValue_mem hth hf hM hik (.inr rfl) hy))
          (hX.pairValue_mem hth hf hM hik (.inl rfl) hy)
  · rintro x hx k hik
    rcases hx with rfl | rfl
    · exact linearValue_mem hM hik (.inl rfl)
    · obtain ⟨m, him, hkm⟩ := hth i k
      have F := hf.sixFrame hX.isAlt hik him hkm
      have h1 := linearValue_mem hM hik (x := e i) (.inl rfl)
      have h2 := linearValue_mem hM hik (x := f i) (.inr rfl)
      rcases hu with rfl | rfl
      · have h : linearValue ω X (f i + e i) (e k) (f k) = constValue ω X (e i) (f i) (e k) (f k) +
            linearValue ω X (e i) (e k) (f k) + linearValue ω X (f i) (e k) (f k) := by
          rw [constValue, add_comm (f i) (e i), hX.add_pairs_cancel]
        rw [h]
        exact M.add_mem (M.add_mem (hM.const i k hik) h1) h2
      · have h : linearValue ω X (f i + -e i) (e k) (f k) =
            constValue ω X (f i) (-e i) (e k) (f k) + linearValue ω X (f i) (e k) (f k) +
              linearValue ω X (-e i) (e k) (f k) := by
          rw [constValue, hX.add_pairs_cancel]
        have hc : constValue ω X (f i) (-e i) (e k) (f k) =
            constValue ω X (e i) (f i) (e k) (f k) := by
          rw [hX.constValue_eq_left (F.turn hX.isAlt), ← hX.constValue_eq_left F]
        rw [h, hc, hX.linearValue_neg_left F]
        exact M.add_mem (M.add_mem (hM.const i k hik) h2) h1

/-- The values at the new member `f i - e j` of a pair mixed with another one. -/
theorem mixed_member_mem (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f) {i j : ι}
    (hij : i ≠ j) :
    X (e i) (f i + -e j) ∈ M ∧ pairValue ω X (e j) (f i + -e j) ∈ M ∧
      pairValue ω X (f i + -e j) (f j + -e i) ∈ M ∧
      ∀ k, i ≠ k → j ≠ k → linearValue ω X (f i + -e j) (e k) (f k) ∈ M ∧
        constValue ω X (e i) (f i + -e j) (e k) (f k) ∈ M ∧
        ∀ y, y = e k ∨ y = f k → pairValue ω X (f i + -e j) y ∈ M ∧
          linearValue ω X y (e i) (f i + -e j) ∈ M := by
  obtain ⟨m, him, hjm⟩ := hth i j
  have hω := hX.isAlt
  have F := hf.sixFrame hω hij him hjm
  have v := F.values hω
  refine ⟨?_, ?_, ?_, fun k hik hjk => ?_⟩
  · have G : SixFrame ω (e i) (f i) (-e j) (-f j) (e m) (f m) := by constructor <;> simp [v]
    rw [hX.plane_add G, hX.pairValue_neg_right F.framePair]
    exact M.add_mem (hX.pairValue_mem hth hf hM hij (.inl rfl) (.inl rfl)) (hM.plane i)
  · have G : SixFrame ω (e j) (f j) (-f i) (e i) (e m) (f m) := by constructor <;> simp [v]
    have g : IsFramePair ω (e j) (-f i + e j) :=
      (show SixFrame ω (e j) (f j - e i) (-f i + e j) (e i) (e m) (f m) by
        constructor <;> simp [v]).framePair
    have h : pairValue ω X (e j) (f i + -e j) =
        linearValue ω X (e j) (e m) (f m) + pairValue ω X (e j) (-f i) := by
      rw [show f i + -e j = -(-f i + e j) by abel, hX.pairValue_neg_right g,
        ← hX.linearValue_eq G, hX.linearValue_eq_shift_left G, add_assoc, hX.add_self, add_zero]
    have gf : IsFramePair ω (e j) (f i) :=
      (show SixFrame ω (e j) (f j) (f i) (-e i) (e m) (f m) by
        constructor <;> simp [v]).framePair
    rw [h, hX.pairValue_neg_right gf]
    exact M.add_mem (linearValue_mem hM hjm (.inl rfl))
      (hX.pairValue_mem hth hf hM hij.symm (.inl rfl) (.inr rfl))
  · have G := F.turn hω
    have h := hX.pairValue_cross G
    rw [sub_eq_add_neg, add_comm (-e i) (f j)] at h
    have g1 : IsFramePair ω (e i) (e j) := F.framePair
    rw [h, hX.rotate _ _ (hf.self i), hX.pairValue_neg_left g1]
    exact M.add_mem
      (M.add_mem (hM.plane i) (hX.pairValue_mem hth hf hM hij (.inl rfl) (.inl rfl)))
      (M.add_mem (hM.plane j) (hX.pairValue_mem hth hf hM hij.symm (.inr rfl) (.inr rfl)))
  · have Fk := hf.sixFrame hω hij hik hjk
    have w := Fk.values hω
    have hLe : linearValue ω X (-e j) (e k) (f k) = linearValue ω X (e j) (e k) (f k) :=
      hX.linearValue_neg_left (Fk.cycle hω)
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · have G : SixFrame ω (f i) (-e i) (-e j) (-f j) (e k) (f k) := by constructor <;> simp [w]
      rw [hX.linearValue_add G, hLe]
      exact M.add_mem (linearValue_mem hM hik (.inr rfl)) (linearValue_mem hM hjk (.inl rfl))
    · have G : SixFrame ω (f i) (-e i) (-e j) (-f j) (e k) (f k) := by constructor <;> simp [w]
      have G' : SixFrame ω (e i + f i) (f i) (-e j) (-f j) (e k) (f k) := by
        constructor <;> simp [w]
      have h : constValue ω X (e i) (f i + -e j) (e k) (f k) =
          constValue ω X (e i) (f i) (e k) (f k) := by
        rw [constValue, constValue, ← add_assoc (e i), hX.linearValue_add G', hX.linearValue_add G]
        calc _ = linearValue ω X (e i + f i) (e k) (f k) + linearValue ω X (e i) (e k) (f k) +
              linearValue ω X (f i) (e k) (f k) + (linearValue ω X (-e j) (e k) (f k) +
                linearValue ω X (-e j) (e k) (f k)) := by abel
          _ = _ := by simp [hX.add_self]
      rw [h]
      exact hM.const i k hik
    · obtain ⟨y', Fy⟩ := hf.exists_sixFrame hω hy hik.symm hjk.symm hij
      have u := Fy.values hω
      have G : SixFrame ω (f i) (-e i) (-e j) (-f j) y y' := by constructor <;> simp [u]
      have G' : SixFrame ω (f j) (-e j) (e i) (f i) y y' := by constructor <;> simp [u]
      have g : IsFramePair ω (e j) y :=
        (show SixFrame ω (e j) (f j) y y' (e i) (f i) by constructor <;> simp [u]).framePair
      constructor
      · rw [hX.pairValue_add_left G, hX.pairValue_neg_left g]
        exact M.add_mem (hX.pairValue_mem hth hf hM hik (.inr rfl) hy)
          (hX.pairValue_mem hth hf hM hjk (.inl rfl) hy)
      · rw [hX.linearValue_shear G']
        exact linearValue_mem hM hik.symm hy

/-- Mixing two pairs keeps the span. -/
theorem spansPlanes_mix (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f) {f' : ι → H}
    (hf' : IsSymplecticFamily ω e f') {i j : ι} (hij : i ≠ j) (hi : f' i = f i + -e j)
    (hj : f' j = f j + -e i) (hoff : ∀ k, k ≠ i → k ≠ j → f' k = f k) :
    SpansPlanes M ω X e f' := by
  obtain ⟨ci, gi, bi, hi'⟩ := hX.mixed_member_mem hth hf hM hij
  obtain ⟨cj, gj, bj, hj'⟩ := hX.mixed_member_mem hth hf hM hij.symm
  obtain ⟨m, him, hjm⟩ := hth i j
  have hmm : f' m = f m := hoff m him.symm hjm.symm
  have hcomm : ∀ {k l : ι} {x y : H}, k ≠ l → (x = e k ∨ x = f' k) → (y = e l ∨ y = f' l) →
      pairValue ω X x y ∈ M → pairValue ω X y x ∈ M := by
    intro k l x y hkl hx hy h
    obtain ⟨n, hkn, hln⟩ := hth k l
    obtain ⟨x', y', F⟩ := hf'.exists_sixFrame₂ hX.isAlt hx hy hkl hkn hln
    rwa [← hX.pairValue_comm F.framePair]
  have hij_mem : ∀ x y, (x = e i ∨ x = f' i) → (y = e j ∨ y = f' j) →
      pairValue ω X x y ∈ M := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact hX.pairValue_mem hth hf hM hij (.inl rfl) (.inl rfl)
    · rw [hj]
      exact gj
    · exact hcomm hij.symm (.inl rfl) (.inr rfl) (hi ▸ gi)
    · rw [hi, hj]
      exact bi
  refine hX.spansPlanes_of_core hth hf' (fun k => ?_) (fun k l hkl x y hx hy => ?_)
    (fun k x hx => ?_) ⟨i, m, him, ?_⟩
  · by_cases hki : k = i
    · rw [hki, hi]
      exact ci
    by_cases hkj : k = j
    · rw [hkj, hj]
      exact cj
    rw [hoff k hki hkj]
    exact hM.plane k
  · have hmov : ∀ {k l : ι} {x y : H}, k ≠ l → (k = i ∨ k = j) → l ≠ i → l ≠ j →
        (x = e k ∨ x = f' k) → (y = e l ∨ y = f l) → pairValue ω X x y ∈ M := by
      rintro k l x y hkl hk hli hlj (rfl | rfl) hy
      · exact hX.pairValue_mem hth hf hM hkl (.inl rfl) hy
      · rcases hk with rfl | rfl
        · rw [hi]
          exact ((hi' l hkl (Ne.symm hlj)).2.2 y hy).1
        · rw [hj]
          exact ((hj' l hkl (Ne.symm hli)).2.2 y hy).1
    by_cases hk : k = i ∨ k = j <;> by_cases hl : l = i ∨ l = j
    · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · exact absurd rfl hkl
      · exact hij_mem x y hx hy
      · exact hcomm hij hy hx (hij_mem y x hy hx)
      · exact absurd rfl hkl
    · push Not at hl
      exact hmov hkl hk hl.1 hl.2 hx (by rwa [← hoff l hl.1 hl.2])
    · push Not at hk
      exact hcomm hkl.symm hy hx
        (hmov hkl.symm hl hk.1 hk.2 hy (by rwa [← hoff k hk.1 hk.2]))
    · push Not at hk hl
      rw [hoff k hk.1 hk.2] at hx
      rw [hoff l hl.1 hl.2] at hy
      exact hX.pairValue_mem hth hf hM hkl hx hy
  · by_cases hki : k = i
    · subst hki
      refine ⟨m, him, hmm.symm ▸ ?_⟩
      rcases hx with rfl | rfl
      · exact linearValue_mem hM him (.inl rfl)
      · rw [hi]
        exact (hi' m him hjm).1
    by_cases hkj : k = j
    · subst hkj
      refine ⟨m, hjm, hmm.symm ▸ ?_⟩
      rcases hx with rfl | rfl
      · exact linearValue_mem hM hjm (.inl rfl)
      · rw [hj]
        exact (hj' m hjm him).1
    rw [hoff k hki hkj] at hx
    exact ⟨i, hki, hi.symm ▸ ((hi' k (Ne.symm hki) (Ne.symm hkj)).2.2 x hx).2⟩
  · rw [hi, hmm]
    exact (hi' m him hjm).2.1

end PlaneLaw

end StableMappingClass.TorelliAbelianisation
