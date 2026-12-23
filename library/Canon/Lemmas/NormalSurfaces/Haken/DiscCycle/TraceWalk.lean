/-
The sides that a line of traces crosses.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceKinds

/-!
# The walk along a line of traces

A trace with two neighbours crosses exactly the two sides toward them.  So along a line that a
translation shifts by `n` the flags make a walk from one to its translate, and modulo the
translation this walk crosses a side at a flag as often as the `n` traces cross that side there.

## Main results

* `NormalSurfaces.Haken.Naming.crossesKind_iff_of_two`: exactly two crossed sides.
* `NormalSurfaces.Haken.Naming.exists_lineWalk`: the walk along a translated line.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- **With two crossed sides the third is not crossed.** -/
theorem crossesKind_iff_of_two {a b : Fin 3} {p : CellFlag x × ℕ} (hab : a ≠ b)
    (ha : N.CrossesKind a p) (hb : N.CrossesKind b p) (k : Fin 3) :
    N.CrossesKind k p ↔ k = a ∨ k = b := by
  refine ⟨fun hk => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨c, hc⟩ := N.not_crossesKind_all p
  have key : ∀ a b k c : Fin 3, a ≠ b → k ≠ a → k ≠ b → c = a ∨ c = b ∨ c = k := by decide
  rcases key a b k c hab hne.1 hne.2 with rfl | rfl | rfl <;> contradiction

/-- **The steps along a line** are across one side each, two different ones at every trace. -/
theorem exists_stepSides {f : ℤ → CellFlag x × ℕ} (hf : Function.Injective f)
    (hstep : ∀ i, N.TraceStep (f i) (f (i + 1))) :
    ∃ s : ℤ → Fin 3, (∀ i, N.CrossesKind (s i) (f i) ∧ f (i + 1) = N.kindFlip (s i) (f i)) ∧
      (∀ i k, N.CrossesKind k (f i) ↔ k = s (i - 1) ∨ k = s i) ∧ (∀ i, s (i - 1) ≠ s i) ∧
      ∀ i k, N.CrossesKind k (f i) → f (i + 1) = N.kindFlip k (f i) → k = s i := by
  choose s hs hnext' using fun i => exists_kind_of_traceStep (hstep i)
  have hnext : ∀ i, f (i + 1) = N.kindFlip (s i) (f i) := fun i => (hnext' i).symm
  have hback : ∀ i, N.CrossesKind (s (i - 1)) (f i) ∧
      N.kindFlip (s (i - 1)) (f i) = f (i - 1) := fun i => by
    have e := hnext (i - 1)
    rw [sub_add_cancel] at e
    rw [e]
    exact (hs (i - 1)).kindFlip
  have hne : ∀ i, s (i - 1) ≠ s i := fun i e => by
    have h := (hback i).2
    rw [e, ← hnext i] at h
    have := hf h
    omega
  have htwo := fun i k => crossesKind_iff_of_two (hne i) (hback i).1 (hs i) k
  refine ⟨s, fun i => ⟨hs i, hnext i⟩, htwo, hne, fun i k hk e => ?_⟩
  rcases (htwo i k).1 hk with rfl | rfl
  · rw [(hback i).2] at e
    have := hf e
    omega
  · rfl

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

open scoped Classical in
/-- **The walk along a translated line**, and how often it crosses each side below. -/
theorem exists_lineWalk {Y : Type} {M : Fin 3 → Perm Y}
    {π : CellFlag (liftCoordinates G x) → Y}
    (hπ : ∀ k ψ, π (![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)] k ψ) = M k (π ψ))
    {a : G} (hπa : ∀ ψ, π (translate a ψ) = π ψ)
    {f : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hf : Function.Injective f)
    (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1))) {n : ℕ}
    (hshift : ∀ i, translateRegion a (f i) = f (i + n)) :
    ∃ l : List (Fin 3),
      flipEnd ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
        (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)] (f 0).1 l = (f n).1 ∧
      ∀ k o, walkChain M (π (f 0).1) l (k, o) =
        ∑ i ∈ Finset.range n,
          if π (f i).1 = o ∧ (N.lift hκ).CrossesKind k (f i) then (1 : ZMod 2) else 0 := by
  obtain ⟨s, hs, htwo, hne, huniq⟩ := exists_stepSides hf hstep
  set L := ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
    (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)]
  have hL : ∀ i, (f (i + 1)).1 = L (s i) (f i).1 := fun i => by
    rw [(hs i).2, (N.lift hκ).kindFlip_fst]
    rfl
  -- the sides repeat
  have hper : s (((n : ℤ) - 1)) = s (0 - 1) := by
    rw [show (n : ℤ) - 1 = 0 - 1 + n by ring]
    refine (huniq (0 - 1 + n) (s (0 - 1)) ?_ ?_).symm
    · rw [← hshift, crossesKind_translate hκ]
      exact (hs _).1
    · rw [← hshift, kindFlip_translate hκ, ← (hs _).2, hshift]
      congr 1
      ring
  let walk : ℤ → ℕ → List (Fin 3) := fun i m => (List.range m).map fun j : ℕ => s (i + j)
  have hsucc : ∀ i m, walk i (m + 1) = s i :: walk (i + 1) m := fun i m => by
    simp only [walk, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.cast_zero, add_zero]
    congr 1
    refine List.map_congr_left fun j _ => congrArg s ?_
    push_cast
    ring
  have hwalk : ∀ m i, flipEnd L (f i).1 (walk i m) = (f (i + m)).1 ∧
      walkChain M (π (f i).1) (walk i m) = ∑ j ∈ Finset.range m,
        (Finsupp.single (s (i + j), π (f (i + j)).1) (1 : ZMod 2) +
          Finsupp.single (s (i + j), π (f (i + j + 1)).1) 1) := by
    intro m
    induction m with
    | zero => exact fun i => ⟨by simp [walk], by simp [walk, walkChain]⟩
    | succ m ih =>
      intro i
      rw [hsucc, flipEnd_cons, walkChain, stepChain, ← hπ, ← hL, (ih (i + 1)).1, (ih (i + 1)).2,
        Finset.sum_range_succ', add_comm (∑ j ∈ Finset.range m, _)]
      refine ⟨by congr 2; push_cast; ring, ?_⟩
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc,
        add_comm (1 : ℤ)]
  refine ⟨walk 0 n, by simpa using (hwalk n 0).1, fun k o => ?_⟩
  rw [(hwalk n 0).2]
  simp only [zero_add, Finset.sum_add_distrib]
  have hreindex : ∑ j ∈ Finset.range n, Finsupp.single (s j, π (f ((j : ℤ) + 1)).1) (1 : ZMod 2) =
      ∑ j ∈ Finset.range n, Finsupp.single (s ((j : ℤ) - 1), π (f j).1) (1 : ZMod 2) := by
    let F : ℕ → Fin 3 × Y →₀ ZMod 2 := fun j => Finsupp.single (s ((j : ℤ) - 1), π (f j).1) 1
    have hF : F n = F 0 := by
      simp only [F, Nat.cast_zero, hper]
      rw [show f (n : ℤ) = translateRegion a (f 0) by rw [hshift, zero_add]]
      exact congrArg (fun o => Finsupp.single (_, o) _) (hπa _)
    have h := (Finset.sum_range_succ' F n).symm.trans (Finset.sum_range_succ F n)
    rw [hF, add_left_inj] at h
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h
    simp [F]
  rw [hreindex, ← Finset.sum_add_distrib, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Prod.mk.injEq, htwo]
  have := hne j
  by_cases hk : s (j : ℤ) = k <;> by_cases hk' : s ((j : ℤ) - 1) = k <;>
    by_cases ho : π (f j).1 = o <;>
      simp_all [Ne.symm]

end NormalSurfaces.Haken.Naming
