/-
Sums of weights along the loops formed by two involutions, and their behaviour under contraction.
-/
import Canon.Diagram.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Weights along loops

A state of a link diagram is given by two involutions of a finite type of strand sides, the arcs
`α` and the splices `δ`, and every splice carries a weight, which changes its sign with the
direction.  Following an arc and then a splice runs along the loops, once in each direction.  This
file records the absolute values of the sums of the weights along these cycles and shows that they
are kept, up to zeros, when an arc or a weightless splice is contracted.

## Main results

* `Virtual.Arrow.cycleSums_removePoint`: a point is removed from a cycle, its weight being given
  to the point before it.
* `Virtual.Arrow.cycleSums_of_embedding`: an equivariant embedding with fixed weightless
  complement only adds zeros.
* `Virtual.Arrow.loopSums_contract`: contraction of an arc.
* `Virtual.Arrow.loopSums_smoothNode`: removal of a weightless splice.
* `Virtual.Arrow.loopProduct`: the product of the values of the loops.
-/

open Equiv Finset

namespace Virtual.Arrow

variable {G H : Type*} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]

/-- The cycle of `φ` through `x`, fixed points being cycles too. -/
def cycleSet (φ : Perm H) (x : H) : Finset H := univ.filter (φ.SameCycle x)

/-- The absolute values of the sums of `g` along all the cycles of `φ`. -/
def cycleSums (φ : Perm H) (g : H → ℤ) : Multiset ℕ :=
  (univ.image (cycleSet φ)).val.map fun S => (∑ x ∈ S, g x).natAbs

/-- The cycle set of `x` consists of the points in the same cycle. -/
theorem mem_cycleSet {φ : Perm H} {x y : H} : y ∈ cycleSet φ x ↔ φ.SameCycle x y := by
  simp [cycleSet]

/-- A point lies in its own cycle set. -/
theorem self_mem_cycleSet (φ : Perm H) (x : H) : x ∈ cycleSet φ x :=
  mem_cycleSet.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Points of one cycle have the same cycle set. -/
theorem cycleSet_eq_of_mem {φ : Perm H} {x y : H} (h : y ∈ cycleSet φ x) :
    cycleSet φ y = cycleSet φ x := by
  ext z
  simp only [mem_cycleSet] at h ⊢
  exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

/-- The cycle set of a fixed point is that point alone. -/
theorem cycleSet_eq_singleton {φ : Perm H} {x : H} (h : φ x = x) : cycleSet φ x = {x} := by
  ext y
  rw [mem_cycleSet, mem_singleton]
  refine ⟨?_, fun hy => hy ▸ Equiv.Perm.SameCycle.refl _ _⟩
  rintro ⟨k, rfl⟩
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h k

/-- The number of sums is the number of cycles. -/
theorem card_cycleSums (φ : Perm H) (g : H → ℤ) :
    Multiset.card (cycleSums φ g) = Diagram.numCycles φ := by
  classical
  rw [cycleSums, Multiset.card_map, ← Finset.card_def, Diagram.numCycles]
  let s := Equiv.Perm.SameCycle.setoid φ
  let _ : DecidableRel s.r := fun a b => inferInstanceAs (Decidable (φ.SameCycle a b))
  rw [← Finset.card_univ (α := Quotient s)]
  refine (Finset.card_bij (fun (q : Quotient s) _ => cycleSet φ q.out) ?_ ?_ ?_).symm
  · intro q _
    exact mem_image_of_mem _ (mem_univ _)
  · intro q _ q' _ h
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound (mem_cycleSet.1 (h ▸ self_mem_cycleSet φ q'.out :))
  · intro S hS
    obtain ⟨x, -, rfl⟩ := mem_image.1 hS
    exact ⟨Quotient.mk s x, mem_univ _,
      cycleSet_eq_of_mem (mem_cycleSet.2
        (Quotient.exact (Quotient.out_eq (Quotient.mk s x))).symm)⟩

/-- The sums are kept when the weights are equal. -/
theorem cycleSums_congr {φ ψ : Perm H} {g g' : H → ℤ} (h : φ = ψ) (h' : ∀ x, g x = g' x) :
    cycleSums φ g = cycleSums ψ g' := by
  rw [h, funext h']

/-! ### Removal of a point -/

section RemovePoint

variable {φ : Perm H} {p x : H}

/-- Taking `x` out of its cycle does not change which other points share a cycle. -/
theorem sameCycle_removePoint_iff (hp : φ p = x) (hx : φ x ≠ x) {a b : H} (ha : a ≠ x)
    (hb : b ≠ x) : (φ * swap p x).SameCycle a b ↔ φ.SameCycle a b := by
  have hpx : p ≠ x := fun h => hx (by rw [← h, hp, h])
  have h1 : ∀ z, φ.SameCycle z ((φ * swap p x) z) := by
    intro z
    rw [Perm.mul_apply]
    by_cases hz : z = p
    · rw [hz, swap_apply_left]
      exact Equiv.Perm.sameCycle_apply_right.2 ⟨1, by simp [hp]⟩
    · by_cases hz' : z = x
      · rw [hz', swap_apply_right, hp]
      · rw [swap_apply_of_ne_of_ne hz hz']
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear hb h
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (h1 _)
  · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    have key : ∀ m : ℕ, ((φ ^ m) a = x → (φ * swap p x).SameCycle a p) ∧
        ((φ ^ m) a ≠ x → (φ * swap p x).SameCycle a ((φ ^ m) a)) := by
      intro m
      induction m with
      | zero => exact ⟨fun h => absurd h ha, fun _ => Equiv.Perm.SameCycle.refl _ _⟩
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        by_cases hm : (φ ^ m) a = x
        · rw [hm]
          refine ⟨fun h => absurd h hx, fun _ => ?_⟩
          have := Equiv.Perm.sameCycle_apply_right.2 (ih.1 hm)
          rwa [Perm.mul_apply, swap_apply_left] at this
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · have hmp : (φ ^ m) a = p := φ.injective (h.trans hp.symm)
            exact hmp ▸ ih.2 hm
          · have := Equiv.Perm.sameCycle_apply_right.2 (ih.2 hm)
            have hmp : (φ ^ m) a ≠ p := fun hmp => h (by rw [hmp, hp])
            rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hmp hm] at this
    exact (key k).2 hb

/-- Taking `x` out of its cycle removes it from the cycle sets of the other points. -/
theorem cycleSet_removePoint (hp : φ p = x) (hx : φ x ≠ x) {a : H} (ha : a ≠ x) :
    cycleSet (φ * swap p x) a = (cycleSet φ a).erase x := by
  ext b
  rw [mem_erase, mem_cycleSet, mem_cycleSet]
  by_cases hb : b = x
  · subst b
    refine iff_of_false (fun h => ha ?_) fun h => h.1 rfl
    have h0 : (φ * swap p x) x = x := by rw [Perm.mul_apply, swap_apply_right, hp]
    have := cycleSet_eq_singleton h0
    exact mem_singleton.1 (this ▸ mem_cycleSet.2 h.symm :)
  · exact ⟨fun h => ⟨hb, (sameCycle_removePoint_iff hp hx ha hb).1 h⟩,
      fun h => (sameCycle_removePoint_iff hp hx ha hb).2 h.2⟩

/-- A point `x` that is not fixed is removed from its cycle and its weight is given to the point
`p` before it: the cycles keep their sums and one cycle of sum zero is added. -/
theorem cycleSums_removePoint (hp : φ p = x) (hx : φ x ≠ x) {g g' : H → ℤ} (hgp : g' p = g p + g x)
    (hgx : g' x = 0) (hg : ∀ z, z ≠ p → z ≠ x → g' z = g z) :
    cycleSums (φ * swap p x) g' = 0 ::ₘ cycleSums φ g := by
  have hpx : p ≠ x := fun h => hx (by rw [← h, hp, h])
  have h0 : (φ * swap p x) x = x := by rw [Perm.mul_apply, swap_apply_right, hp]
  have himage : univ.image (cycleSet (φ * swap p x)) =
      insert {x} ((univ.image (cycleSet φ)).image fun S => S.erase x) := by
    ext S
    simp only [mem_image, mem_insert, mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = x
      · exact Or.inl (by rw [ha]; exact cycleSet_eq_singleton h0)
      · exact Or.inr ⟨a, (cycleSet_removePoint hp hx ha).symm⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨x, cycleSet_eq_singleton h0⟩
      · by_cases ha : a = x
        · refine ⟨p, ?_⟩
          rw [cycleSet_removePoint hp hx hpx, ha]
          congr 1
          exact (cycleSet_eq_of_mem (mem_cycleSet.2 ⟨1, by simp [hp]⟩)).symm
        · exact ⟨a, cycleSet_removePoint hp hx ha⟩
  have hnotin : ({x} : Finset H) ∉ (univ.image (cycleSet φ)).image fun S => S.erase x := by
    intro h
    obtain ⟨S, -, hS⟩ := mem_image.1 h
    exact notMem_erase x S (hS ▸ mem_singleton_self x)
  have hinj : Set.InjOn (fun S : Finset H => S.erase x) (univ.image (cycleSet φ) : Finset _) := by
    intro S hS T hT hST
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hS)
    obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hT)
    obtain ⟨z, hz⟩ : ((cycleSet φ a).erase x).Nonempty := by
      by_cases ha : a = x
      · exact ⟨p, mem_erase.2 ⟨hpx,
          mem_cycleSet.2 (ha ▸ Equiv.Perm.SameCycle.symm ⟨1, by simp [hp]⟩)⟩⟩
      · exact ⟨a, mem_erase.2 ⟨ha, self_mem_cycleSet φ a⟩⟩
    have hz' : z ∈ (cycleSet φ b).erase x := by
      simp only at hST
      rwa [← hST]
    rw [← cycleSet_eq_of_mem (mem_of_mem_erase hz), ← cycleSet_eq_of_mem (mem_of_mem_erase hz')]
  have hsum : ∀ S ∈ univ.image (cycleSet φ), ∑ z ∈ S.erase x, g' z = ∑ z ∈ S, g z := by
    intro S hS
    obtain ⟨a, -, rfl⟩ := mem_image.1 hS
    rw [sum_erase _ hgx]
    by_cases hxa : x ∈ cycleSet φ a
    · have hpa : p ∈ cycleSet φ a :=
        mem_cycleSet.2 ((mem_cycleSet.1 hxa).trans (Equiv.Perm.SameCycle.symm ⟨1, by simp [hp]⟩))
      rw [← add_sum_erase _ g' hxa, ← add_sum_erase _ g hxa,
        ← add_sum_erase _ g' (mem_erase.2 ⟨hpx, hpa⟩),
        ← add_sum_erase _ g (mem_erase.2 ⟨hpx, hpa⟩), hgp, hgx]
      have : ∀ z ∈ ((cycleSet φ a).erase x).erase p, g' z = g z := fun z hz =>
        hg z (mem_erase.1 hz).1 (mem_erase.1 (mem_erase.1 hz).2).1
      rw [sum_congr rfl this]
      ring
    · have hpa : p ∉ cycleSet φ a := fun hpa =>
        hxa (mem_cycleSet.2 ((mem_cycleSet.1 hpa).trans ⟨1, by simp [hp]⟩))
      exact sum_congr rfl fun z hz => hg z (fun h => hpa (h ▸ hz)) fun h => hxa (h ▸ hz)
  rw [cycleSums, cycleSums, himage, insert_val_of_notMem hnotin, Multiset.map_cons,
    sum_singleton, hgx, Int.natAbs_zero, image_val_of_injOn hinj, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun S hS => congrArg Int.natAbs (hsum S hS)

end RemovePoint

/-- The sums along the cycles are carried through an embedding that commutes with the
permutations, if the points outside its image are fixed and weightless: each of them adds a
zero. -/
theorem cycleSums_of_embedding (ι : G ↪ H) {φ : Perm H} {ψ : Perm G} {g : H → ℤ}
    (hι : ∀ z, φ (ι z) = ι (ψ z)) (hfix : ∀ x, x ∉ Set.range ι → φ x = x)
    (hzero : ∀ x, x ∉ Set.range ι → g x = 0) :
    cycleSums φ g = cycleSums ψ (g ∘ ι) +
      Multiset.replicate (Fintype.card H - Fintype.card G) 0 := by
  have hpow : ∀ (k : ℤ) (z : G), (φ ^ k) (ι z) = ι ((ψ ^ k) z) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, hι, ih]
    | pred k ih =>
      intro z
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
      have : φ⁻¹ (ι z) = ι (ψ⁻¹ z) := by
        rw [Perm.inv_eq_iff_eq, hι, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [this, ih]
  have hset : ∀ z, cycleSet φ (ι z) = (cycleSet ψ z).map ι := by
    intro z
    ext y
    simp only [mem_cycleSet, mem_map]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(ψ ^ k) z, ⟨k, rfl⟩, (hpow k z).symm⟩
    · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hpow k z⟩
  have hsplit : univ.image (cycleSet φ) =
      (univ.image (cycleSet ψ)).image (Finset.map ι) ∪
        (univ.map ι)ᶜ.image fun x => {x} := by
    ext S
    simp only [mem_image, mem_union, mem_univ, true_and, exists_exists_eq_and, mem_compl, mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a ∈ Set.range ι
      · obtain ⟨z, rfl⟩ := ha
        exact Or.inl ⟨z, (hset z).symm⟩
      · exact Or.inr ⟨a, ha, (cycleSet_eq_singleton (hfix a ha)).symm⟩
    · rintro (⟨z, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨ι z, hset z⟩
      · exact ⟨x, cycleSet_eq_singleton (hfix x hx)⟩
  have hdisj : _root_.Disjoint ((univ.image (cycleSet ψ)).image (Finset.map ι))
      ((univ.map ι)ᶜ.image fun x => ({x} : Finset H)) := by
    rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨z, -, rfl⟩ := mem_image.1 hT
    obtain ⟨x, hx, hS'⟩ := mem_image.1 hS'
    refine mem_compl.1 hx (mem_map.2 ?_)
    have h := mem_map_of_mem ι (self_mem_cycleSet ψ z)
    rw [← hS', mem_singleton] at h
    exact ⟨z, mem_univ _, h⟩
  rw [cycleSums, cycleSums, hsplit, ← disjUnion_eq_union _ _ hdisj, disjUnion_val,
    Multiset.map_add, image_val_of_injOn ((Finset.map_injective ι).injOn),
    image_val_of_injOn fun a _ b _ h => singleton_injective h, Multiset.map_map, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun S _ => ?_
    simp [Function.comp]
  · rw [Multiset.map_congr rfl (g := fun _ => 0), Multiset.map_const', ← Finset.card_def,
      card_compl, card_map, card_univ]
    intro x hx
    have hx' : x ∈ (univ.map ι)ᶜ := hx
    have : x ∉ Set.range ι := fun ⟨z, hz⟩ => mem_compl.1 hx' (mem_map.2 ⟨z, mem_univ _, hz⟩)
    simp [hzero x this]

/-- The sums along the cycles are carried along a bijection. -/
theorem cycleSums_of_equiv (e : G ≃ H) {φ : Perm H} {ψ : Perm G} {g : H → ℤ}
    (he : ∀ z, φ (e z) = e (ψ z)) : cycleSums φ g = cycleSums ψ (g ∘ e) := by
  have h := cycleSums_of_embedding e.toEmbedding (φ := φ) (ψ := ψ) (g := g) he
    (fun x hx => (hx ⟨e.symm x, e.apply_symm_apply x⟩).elim)
    (fun x hx => (hx ⟨e.symm x, e.apply_symm_apply x⟩).elim)
  rw [h, Fintype.card_congr e, Nat.sub_self, Multiset.replicate_zero, add_zero]
  rfl

/-! ### Loops of two involutions -/

/-- The absolute sums of the weights `w` of the splices `δ` along the cycles of `δ * α` (an arc,
then a splice): two for every loop, one in each direction. -/
def loopSums (α δ : Perm H) (w : H → ℤ) : Multiset ℕ := cycleSums (δ * α) fun z => w (α z)

/-- The loops may also be followed by a splice and then an arc. -/
theorem loopSums_eq_swapped (α δ : Perm H) (w : H → ℤ) :
    loopSums α δ w = cycleSums (α * δ) w :=
  (cycleSums_of_equiv (φ := α * δ) (ψ := δ * α) (g := w) α (fun _ => rfl)).symm

/-- The sums are carried along a bijection that commutes with arcs and splices. -/
theorem loopSums_of_equiv (e : G ≃ H) {α δ : Perm H} {α' δ' : Perm G} {w : H → ℤ}
    (hα : ∀ z, α (e z) = e (α' z)) (hδ : ∀ z, δ (e z) = e (δ' z)) :
    loopSums α δ w = loopSums α' δ' (w ∘ e) := by
  refine (cycleSums_of_equiv (φ := δ * α) (ψ := δ' * α') e fun z => ?_).trans ?_
  · rw [Perm.mul_apply, hα, hδ, Perm.mul_apply]
  · exact cycleSums_congr rfl fun z => by simp [hα z]

/-- The splices after the arc at `x` is contracted: `x` is spliced to its partner, and the two
points which were spliced to them to each other. -/
def contractPerm (α δ : Perm H) (x : H) : Perm H :=
  swap (δ x) (α x) * δ * swap (δ x) (α x)

/-- The weights after the arc at `x` is contracted. -/
def contractWeight (α δ : Perm H) (w : H → ℤ) (x : H) (z : H) : ℤ :=
  if z = x ∨ z = α x then 0
  else if z = δ x then w z + w (α x)
  else if z = δ (α x) then w z + w x
  else w z

/-- Contraction of the arc at `x` keeps the loops and their sums, and splits off a circle of sum
zero. -/
theorem loopSums_contract {α δ : Perm H} (hα : Function.Involutive α)
    (hδ : Function.Involutive δ) (hδ' : ∀ z, δ z ≠ z) (w : H → ℤ) {x : H} (hx : α x ≠ x)
    (hne : δ x ≠ α x) :
    loopSums α (contractPerm α δ x) (contractWeight α δ w x) = 0 ::ₘ 0 ::ₘ loopSums α δ w := by
  have hyx : α (α x) = x := hα x
  generalize hy : α x = y at hx hne hyx ⊢
  generalize hu : δ x = u at hne ⊢
  have hux : δ u = x := hu ▸ hδ x
  have huy : u ≠ y := hne
  have huX : u ≠ x := hu ▸ hδ' x
  have hvy : δ y ≠ y := hδ' y
  have hvx : δ y ≠ x := fun h => huy (by rw [← hu, ← h, hδ y])
  have hau : α u ≠ y := fun h => huX (hα.injective (h.trans hy.symm))
  have haux : α u ≠ x := fun h => huy (by rw [← hα u, h, hy])
  have havy : α (δ y) ≠ y := fun h => hvx (hα.injective (h.trans hy.symm))
  have havx : α (δ y) ≠ x := fun h => hvy (by rw [← hα (δ y), h, hy])
  have huv : u ≠ δ y := fun h => hx (hδ.injective (by rw [← h, hu]))
  have hauv : α u ≠ α (δ y) := fun h => huv (hα.injective h)
  set φ := δ * α with hφ
  have hp₁ : φ (α u) = x := by rw [hφ, Perm.mul_apply, hα u, hux]
  have hfx : φ x = δ y := by rw [hφ, Perm.mul_apply, hy]
  have hfy : φ y = u := by rw [hφ, Perm.mul_apply, hyx, hu]
  have hp₂ : (φ * swap (α u) x) (α (δ y)) = y := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hauv.symm havx, hφ, Perm.mul_apply, hα (δ y),
      hδ y]
  have hy₂ : (φ * swap (α u) x) y ≠ y := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hau.symm hx, hfy]
    exact huy
  set g₁ : H → ℤ := fun z => if z = α u then w u + w y else if z = x then 0 else w (α z) with hg₁
  have h₁ : cycleSums (φ * swap (α u) x) g₁ = 0 ::ₘ cycleSums φ fun z => w (α z) := by
    refine cycleSums_removePoint hp₁ (by rw [hfx]; exact hvx) ?_ ?_ fun z hz hz' => ?_
    · simp only [hg₁, if_pos, hα u, hy]
    · simp only [hg₁, if_neg haux.symm, if_pos]
    · simp only [hg₁, if_neg hz, if_neg hz']
  have h₂ : cycleSums (φ * swap (α u) x * swap (α (δ y)) y)
      (fun z => contractWeight α δ w x (α z)) = 0 ::ₘ cycleSums (φ * swap (α u) x) g₁ := by
    refine cycleSums_removePoint hp₂ hy₂ ?_ ?_ fun z hz hz' => ?_
    · simp only [hg₁, hα (δ y), if_neg hauv.symm, if_neg havx, if_neg hau.symm, if_neg hx, hyx]
      simp only [contractWeight, hy, hu]
      rw [if_neg (by rintro (h | h); exacts [hvx h, hvy h]), if_neg huv.symm]
      simp
    · simp only [contractWeight, hyx, true_or, if_true]
    · by_cases hzu : z = α u
      · subst hzu
        simp only [hg₁, contractWeight, hy, hu, hα u, if_pos]
        rw [if_neg (by rintro (h | h); exacts [huX h, huy h])]
      · by_cases hzx : z = x
        · subst hzx
          simp only [hg₁, contractWeight, hy, if_neg hzu, if_pos, or_true]
        · simp only [hg₁, contractWeight, hy, hu, if_neg hzu, if_neg hzx]
          rw [if_neg (by
              rintro (h | h)
              · exact hz' (by rw [← hα z, h, hy])
              · exact hzx (by rw [← hα z, h, hyx])),
            if_neg fun h => hzu (by rw [← h, hα z]), if_neg fun h => hz (by rw [← h, hα z])]
  rw [loopSums, loopSums, ← h₁, ← h₂]
  refine cycleSums_congr (Equiv.ext fun z => ?_) fun _ => rfl
  simp only [contractPerm, Perm.mul_apply, hy, hu, hφ]
  by_cases h₄ : z = α (δ y)
  · rw [h₄, swap_apply_left, swap_apply_of_ne_of_ne hau.symm hx, hα (δ y), hyx, hu,
      swap_apply_of_ne_of_ne huv.symm hvy, hδ y, swap_apply_right]
  by_cases h₂' : z = y
  · rw [h₂', swap_apply_right, swap_apply_of_ne_of_ne hauv.symm havx, hα (δ y), hδ y, hyx,
      swap_apply_of_ne_of_ne huX.symm hx.symm, hu, swap_apply_left]
  by_cases h₁' : z = x
  · rw [h₁', swap_apply_of_ne_of_ne havx.symm hx.symm, swap_apply_right, hα u, hy,
      swap_apply_right, hux, swap_apply_of_ne_of_ne huX.symm hx.symm]
  by_cases h₃ : z = α u
  · rw [h₃, swap_apply_of_ne_of_ne hauv hau, swap_apply_left, hy, hα u, swap_apply_left,
      swap_apply_of_ne_of_ne huv.symm hvy]
  have e₁ : α z ≠ u := fun h => h₃ (by rw [← h, hα z])
  have e₂ : α z ≠ y := fun h => h₁' (by rw [← hα z, h, hyx])
  have e₃ : δ (α z) ≠ u := fun h => h₂' (by rw [← hα z, hδ.injective (h.trans hu.symm), hy])
  have e₄ : δ (α z) ≠ y := fun h => h₄ (by rw [← h, hδ (α z), hα z])
  rw [swap_apply_of_ne_of_ne h₄ h₂', swap_apply_of_ne_of_ne h₃ h₁',
    swap_apply_of_ne_of_ne e₁ e₂, swap_apply_of_ne_of_ne e₃ e₄]

/-- The arcs after the weightless splice at `x` is removed. -/
def smoothNode (α δ : Perm H) (x : H) : Perm H :=
  swap (α x) (δ x) * α * swap (α x) (δ x)

/-- Removal of a weightless splice keeps the loops and their sums, and splits off a circle of
sum zero, unless the arc at it closes a circle. -/
theorem loopSums_smoothNode {α δ : Perm H} (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z)
    (hδ : Function.Involutive δ) {w : H → ℤ} {x : H} (hx : δ x ≠ x) (hwx : w x = 0)
    (hwy : w (δ x) = 0) (hne : α x ≠ δ x) :
    loopSums (smoothNode α δ x) δ w = 0 ::ₘ 0 ::ₘ loopSums α δ w := by
  rw [loopSums_eq_swapped, loopSums_eq_swapped]
  have hyx : δ (δ x) = x := hδ x
  generalize hy : δ x = y at hx hne hyx hwy ⊢
  generalize hu : α x = u at hne ⊢
  have hux : α u = x := hu ▸ hα x
  have huX : u ≠ x := hu ▸ hα' x
  have hvy : α y ≠ y := hα' y
  have hvx : α y ≠ x := fun h => hne (by rw [← hu, ← h, hα y])
  have hduy : δ u ≠ y := fun h => huX (hδ.injective (h.trans hy.symm))
  have hdux : δ u ≠ x := fun h => hne (by rw [← hδ u, h, hy])
  have hdvx : δ (α y) ≠ x := fun h => hvy (by rw [← hδ (α y), h, hy])
  have hdvy : δ (α y) ≠ y := fun h => hvx (hδ.injective (h.trans hy.symm))
  have huv : u ≠ α y := fun h => hx (hα.injective (by rw [← h, hu]))
  have hduv : δ u ≠ δ (α y) := fun h => huv (hδ.injective h)
  set φ := α * δ with hφ
  have hp₁ : φ (δ u) = x := by rw [hφ, Perm.mul_apply, hδ u, hux]
  have hfx : φ x = α y := by rw [hφ, Perm.mul_apply, hy]
  have hp₂ : (φ * swap (δ u) x) (δ (α y)) = y := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hduv.symm hdvx, hφ, Perm.mul_apply, hδ (α y),
      hα y]
  have hy₂ : (φ * swap (δ u) x) y ≠ y := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hduy.symm hx, hφ, Perm.mul_apply, hyx, hu]
    exact hne
  have h₁ : cycleSums (φ * swap (δ u) x) w = 0 ::ₘ cycleSums φ w :=
    cycleSums_removePoint hp₁ (by rw [hfx]; exact hvx) (by rw [hwx, add_zero]) hwx
      fun _ _ _ => rfl
  have h₂ : cycleSums (φ * swap (δ u) x * swap (δ (α y)) y) w =
      0 ::ₘ cycleSums (φ * swap (δ u) x) w :=
    cycleSums_removePoint hp₂ hy₂ (by rw [hwy, add_zero]) hwy fun _ _ _ => rfl
  rw [← h₁, ← h₂]
  refine cycleSums_congr (Equiv.ext fun z => ?_) fun _ => rfl
  simp only [smoothNode, Perm.mul_apply, hy, hu, hφ]
  by_cases h₄ : z = δ (α y)
  · rw [h₄, hδ (α y), swap_apply_left, swap_apply_of_ne_of_ne hduy.symm hx, hyx, hu,
      swap_apply_of_ne_of_ne huv.symm hvy, hα y, swap_apply_right]
  by_cases h₂' : z = y
  · rw [h₂', hyx, swap_apply_right, swap_apply_of_ne_of_ne hduv.symm hdvx, hδ (α y), hα y,
      swap_apply_of_ne_of_ne huX.symm hx.symm, hu, swap_apply_left]
  by_cases h₁' : z = x
  · rw [h₁', hy, swap_apply_right, hux, swap_apply_of_ne_of_ne huX.symm hx.symm,
      swap_apply_of_ne_of_ne hdvx.symm hx.symm, swap_apply_right, hδ u, hux]
  by_cases h₃ : z = δ u
  · rw [h₃, hδ u, swap_apply_left, swap_apply_of_ne_of_ne huv.symm hvy,
      swap_apply_of_ne_of_ne hduv hduy, swap_apply_left, hy]
  have e₁ : δ z ≠ u := fun h => h₃ (by rw [← h, hδ z])
  have e₂ : δ z ≠ y := fun h => h₁' (by rw [← hδ z, h, hyx])
  have e₃ : α (δ z) ≠ u := fun h => h₂' (by rw [← hδ z, hα.injective (h.trans hu.symm), hy])
  have e₄ : α (δ z) ≠ y := fun h => h₄ (by rw [← h, hα (δ z), hδ z])
  rw [swap_apply_of_ne_of_ne h₄ h₂', swap_apply_of_ne_of_ne h₃ h₁',
    swap_apply_of_ne_of_ne e₁ e₂, swap_apply_of_ne_of_ne e₃ e₄]

/-! ### The product of the values of the loops -/

/-- The product of `f` over the loops, from the sums of their two directions: each value with
half its multiplicity. -/
def loopProduct {R : Type*} [CommMonoid R] (f : ℕ → R) (m : Multiset ℕ) : R :=
  ∏ n ∈ m.toFinset, f n ^ (m.count n / 2)

/-- Two more sums zero give one more loop of weight zero. -/
theorem loopProduct_zero_zero_cons {R : Type*} [CommMonoid R] (f : ℕ → R) (m : Multiset ℕ) :
    loopProduct f (0 ::ₘ 0 ::ₘ m) = f 0 * loopProduct f m := by
  have hext : loopProduct f m = ∏ n ∈ insert 0 m.toFinset, f n ^ (m.count n / 2) := by
    refine prod_subset (subset_insert _ _) fun n _ hn => ?_
    rw [Multiset.count_eq_zero.2 fun h => hn (Multiset.mem_toFinset.2 h), Nat.zero_div, pow_zero]
  rw [loopProduct, hext, Multiset.toFinset_cons, Multiset.toFinset_cons, insert_idem,
    ← mul_prod_erase _ _ (mem_insert_self 0 m.toFinset),
    ← mul_prod_erase _ _ (mem_insert_self 0 m.toFinset), ← mul_assoc]
  congr 1
  · rw [Multiset.count_cons_self, Multiset.count_cons_self,
      show (m.count 0 + 1 + 1) / 2 = m.count 0 / 2 + 1 by omega, pow_succ']
  · refine prod_congr rfl fun n hn => ?_
    rw [Multiset.count_cons_of_ne (ne_of_mem_erase hn), Multiset.count_cons_of_ne
      (ne_of_mem_erase hn)]

/-- An even number of zeros gives half as many loops of weight zero. -/
theorem loopProduct_add_replicate {R : Type*} [CommMonoid R] (f : ℕ → R) (m : Multiset ℕ) (k : ℕ) :
    loopProduct f (m + Multiset.replicate (2 * k) 0) = f 0 ^ k * loopProduct f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Multiset.replicate_succ,
      Multiset.replicate_succ, Multiset.add_cons, Multiset.add_cons, loopProduct_zero_zero_cons,
      ih, pow_succ', mul_assoc]

end Virtual.Arrow
