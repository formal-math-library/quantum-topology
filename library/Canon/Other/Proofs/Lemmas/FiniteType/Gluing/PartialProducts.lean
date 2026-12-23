import Canon.Other.Proofs.Lemmas.FiniteType.Associator.TwistInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Partial
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Basic

/-!
# Products inside joinings

A product is a joining of the product of its factors on separate pieces, the pieces of the lower
factor first. So a factor that lives on the last pieces of some joined strands leaves a joining
upwards, and one on the first pieces leaves it downwards.

## Main definitions

* `Canon.FiniteType.Gluing.singlePieces`: the pieces of an injection.
* `Canon.FiniteType.Gluing.stackPieces`: the pieces of a stack.

## Main results

* `Canon.FiniteType.ChordSeries.join_mul_join_stackPieces`: products of joinings.
* `Canon.FiniteType.ChordSeries.join_extendStrands_mul`, `join_mul_extendStrands`: factors leave
  joinings.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {k l l' m m₁ m₂ : ℕ}

namespace Gluing

/-- Every strand in the image of an injection consists of the one piece going to it, all others
of nothing. -/
def singlePieces (ι : Fin k ↪ Fin m) (c : Fin m) : List (Fin k × Bool) :=
  ((List.finRange k).filter fun s => ι s = c).map fun s => (s, true)

/-- The pieces of a stack: on each strand those of the lower part first. -/
def stackPieces (q₁ : Fin l → List (Fin m₁ × Bool)) (q₂ : Fin l → List (Fin m₂ × Bool))
    (c : Fin l) : List (Fin (m₁ + m₂) × Bool) :=
  (q₂ c).map (Prod.map (Fin.natAdd m₁) id) ++ (q₁ c).map (Prod.map (Fin.castAdd m₂) id)

theorem singlePieces_apply (ι : Fin k ↪ Fin m) (s : Fin k) :
    singlePieces ι (ι s) = [(s, true)] := by
  rw [singlePieces, filter_finRange_eq_singleton fun t => ι.injective.eq_iff]
  rfl

theorem singlePieces_eq_nil (ι : Fin k ↪ Fin m) {c : Fin m} (hc : ∀ s, ι s ≠ c) :
    singlePieces ι c = [] := by
  simp [singlePieces, hc]

/-- An injection runs through every piece once. -/
theorem isGluing_singlePieces (ι : Fin k ↪ Fin m) : IsGluing (singlePieces ι) := fun s => by
  rw [Finset.sum_eq_single (ι s)]
  · simp [singlePieces_apply]
  · intro c _ hc
    refine List.count_eq_zero.2 fun h => hc ?_
    simp only [singlePieces, List.map_map, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at h
    obtain ⟨t, ⟨-, ht⟩, rfl⟩ := h
    exact ht.symm
  · simp

/-- A stack runs through every piece once. -/
theorem IsGluing.stackPieces {q₁ : Fin l → List (Fin m₁ × Bool)}
    {q₂ : Fin l → List (Fin m₂ × Bool)} (hq₁ : IsGluing q₁) (hq₂ : IsGluing q₂) :
    IsGluing (stackPieces q₁ q₂) := fun s => by
  simp only [Gluing.stackPieces, List.map_append, List.map_map, List.count_append,
    Finset.sum_add_distrib]
  have e : ∀ {j j' : ℕ} (g : Fin j → Fin j'),
      (Prod.fst ∘ Prod.map g (id : Bool → Bool)) = g ∘ Prod.fst := fun g => rfl
  have ne : ∀ (a : Fin m₁) (b : Fin m₂), Fin.natAdd m₁ b ≠ Fin.castAdd m₂ a := fun a b h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp only [e, ← List.map_map]
  induction s using Fin.addCases with
  | left a =>
    rw [Finset.sum_eq_zero fun c _ => List.count_eq_zero.2 fun h => ?_, zero_add]
    · simp only [List.count_map_of_injective _ _ (Fin.castAdd_injective m₁ m₂)]
      exact hq₁ a
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact ne a x hx
  | right b =>
    rw [Finset.sum_eq_zero (f := fun c => List.count _ (((q₁ c).map Prod.fst).map (Fin.castAdd m₂)))
      fun c _ => List.count_eq_zero.2 fun h => ?_, add_zero]
    · simp only [List.count_map_of_injective _ _ (Fin.natAdd_injective m₂ m₁)]
      exact hq₂ b
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact ne x b hx.symm

/-- A piece lies on one strand only. -/
theorem IsGluing.eq_of_mem {q : Fin l → List (Fin m × Bool)} (hq : IsGluing q) {c c' : Fin l}
    {t : Fin m} {b b' : Bool} (h : (t, b) ∈ q c) (h' : (t, b') ∈ q c') : c = c' := by
  by_contra hne
  have := Finset.sum_le_sum_of_subset (f := fun e => ((q e).map Prod.fst).count t)
    (Finset.subset_univ {c, c'})
  rw [Finset.sum_pair hne, hq] at this
  have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) h)
  have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) h')
  dsimp only at h1 h2
  omega

variable {ι : Fin k ↪ Fin m} {ι' : Fin k ↪ Fin l} {q : Fin l → List (Fin m × Bool)}

/-- If the pieces of an injection are the last on their strands, replacing them by stacks is
stacking. -/
theorem comp_stackPieces_singlePieces (hq : IsGluing q)
    (h : ∀ s, ∃ L, q (ι' s) = L ++ [(ι s, true)]) :
    comp q (stackPieces (singlePieces ι) (singlePieces (Function.Embedding.refl _))) =
      stackPieces (singlePieces ι') q := by
  set r := stackPieces (singlePieces ι) (singlePieces (Function.Embedding.refl (Fin m))) with hr
  have hone : ∀ t : Fin m, singlePieces (Function.Embedding.refl (Fin m)) t = [(t, true)] :=
    singlePieces_apply (Function.Embedding.refl (Fin m))
  have hr₀ : ∀ t, (∀ s, ι s ≠ t) → r t = [(Fin.natAdd k t, true)] := fun t ht => by
    simp [hr, stackPieces, singlePieces_eq_nil ι ht, hone]
  have hr₁ : ∀ s, r (ι s) = [(Fin.natAdd k (ι s), true), (Fin.castAdd m s, true)] := fun s => by
    simp [hr, stackPieces, singlePieces_apply, hone]
  have pure : ∀ L : List (Fin m × Bool), (∀ y ∈ L, ∀ s, ι s ≠ y.1) →
      L.flatMap (substPieces r) = L.map (Prod.map (Fin.natAdd k) id) := fun L hL => by
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨t, _ | _⟩ := y <;> simp [substPieces, hr₀ t (hL _ hy)]
  funext c
  by_cases hc : ∃ s, ι' s = c
  · obtain ⟨s, rfl⟩ := hc
    obtain ⟨L, hL⟩ := h s
    simp only [comp, stackPieces, hL, List.flatMap_append, singlePieces_apply]
    rw [pure L fun y hy s' e => ?_]
    · simp [substPieces, hr₁]
    · obtain ⟨L', hL'⟩ := h s'
      obtain rfl : s = s' := ι'.injective (hq.eq_of_mem (t := y.1) (b := y.2) (b' := true)
        (by rw [hL]; exact List.mem_append_left _ hy) (by rw [hL', e]; simp))
      have := hq.nodup (ι' s)
      rw [hL, List.map_append, List.nodup_append] at this
      exact this.2.2 _ (List.mem_map_of_mem hy) y.1 (by simp [e]) rfl
  · push Not at hc
    simp only [comp, stackPieces, singlePieces_eq_nil ι' hc, List.map_nil, List.append_nil]
    refine pure _ fun y hy s e => hc s ?_
    obtain ⟨L', hL'⟩ := h s
    exact (hq.eq_of_mem (t := y.1) (b := y.2) (b' := true) hy (by rw [hL', e]; simp)).symm

/-- If the pieces of an injection are the first on their strands, replacing them by stacks is
stacking. -/
theorem comp_stackPieces_singlePieces' (hq : IsGluing q)
    (h : ∀ s, ∃ L, q (ι' s) = (ι s, true) :: L) :
    comp q (stackPieces (singlePieces (Function.Embedding.refl _)) (singlePieces ι)) =
      stackPieces q (singlePieces ι') := by
  set r := stackPieces (singlePieces (Function.Embedding.refl (Fin m))) (singlePieces ι) with hr
  have hone : ∀ t : Fin m, singlePieces (Function.Embedding.refl (Fin m)) t = [(t, true)] :=
    singlePieces_apply (Function.Embedding.refl (Fin m))
  have hr₀ : ∀ t, (∀ s, ι s ≠ t) → r t = [(Fin.castAdd k t, true)] := fun t ht => by
    simp [hr, stackPieces, singlePieces_eq_nil ι ht, hone]
  have hr₁ : ∀ s, r (ι s) = [(Fin.natAdd m s, true), (Fin.castAdd k (ι s), true)] := fun s => by
    simp [hr, stackPieces, singlePieces_apply, hone]
  have pure : ∀ L : List (Fin m × Bool), (∀ y ∈ L, ∀ s, ι s ≠ y.1) →
      L.flatMap (substPieces r) = L.map (Prod.map (Fin.castAdd k) id) := fun L hL => by
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨t, _ | _⟩ := y <;> simp [substPieces, hr₀ t (hL _ hy)]
  funext c
  by_cases hc : ∃ s, ι' s = c
  · obtain ⟨s, rfl⟩ := hc
    obtain ⟨L, hL⟩ := h s
    simp only [comp, stackPieces, hL, List.flatMap_cons, singlePieces_apply]
    rw [pure L fun y hy s' e => ?_]
    · simp [substPieces, hr₁]
    · obtain ⟨L', hL'⟩ := h s'
      obtain rfl : s = s' := ι'.injective (hq.eq_of_mem (t := y.1) (b := y.2) (b' := true)
        (by rw [hL]; exact List.mem_cons_of_mem _ hy) (by rw [hL', e]; simp))
      have := hq.nodup (ι' s)
      rw [hL, List.map_cons, List.nodup_cons] at this
      exact this.1 (List.mem_map.2 ⟨y, hy, e.symm⟩)
  · push Not at hc
    simp only [comp, stackPieces, singlePieces_eq_nil ι' hc, List.map_nil, List.nil_append]
    refine pure _ fun y hy s e => hc s ?_
    obtain ⟨L', hL'⟩ := h s
    exact (hq.eq_of_mem (t := y.1) (b := y.2) (b' := true) hy (by rw [hL', e]; simp)).symm

end Gluing

namespace ChordSeries

open Gluing

variable {q : Fin l → List (Fin m × Bool)}

/-- Joining depends only on the lists of pieces. -/
theorem join_congr {q' : Fin l → List (Fin m × Bool)} (hq : IsGluing q) (hq' : IsGluing q')
    (h : q = q') (x : ChordSeries R m) : join hq x = join hq' x := by
  subst h
  rfl

/-- The pieces of an injection move strands along it. -/
theorem join_singlePieces (ι : Fin k ↪ Fin m) (x : ChordSeries R k) :
    join (isGluing_singlePieces ι) x = extendStrands ι x :=
  join_eq_extendStrands _ ι (singlePieces_apply ι) (fun _ => singlePieces_eq_nil ι) x

/-- A product of two joinings is the joining of the product on separate pieces. -/
theorem join_mul_join_stackPieces {q₁ : Fin l → List (Fin m₁ × Bool)}
    {q₂ : Fin l → List (Fin m₂ × Bool)} (hq₁ : IsGluing q₁) (hq₂ : IsGluing q₂)
    (x : ChordSeries R m₁) (y : ChordSeries R m₂) :
    join hq₁ x * join hq₂ y = join (hq₁.stackPieces hq₂)
      (extendStrands (Fin.castAddEmb m₂) x * extendStrands (Fin.natAddEmb m₁) y) :=
  join_mul_join (q := stackPieces q₁ q₂) hq₁ hq₂ (hq₁.stackPieces hq₂) (Fin.castAddEmb m₂)
    (Fin.natAddEmb m₁) (fun a b h => by
      have := congrArg Fin.val h
      simp at this
      omega) (fun _ => rfl) x y

/-- A product is the joining of the product of its factors on separate pieces. -/
theorem mul_eq_join_stackPieces (x y : ChordSeries R m) :
    x * y = join ((isGluing_singlePieces (Function.Embedding.refl (Fin m))).stackPieces
      (isGluing_singlePieces (Function.Embedding.refl (Fin m))))
      (extendStrands (Fin.castAddEmb m) x * extendStrands (Fin.natAddEmb m) y) := by
  rw [← join_mul_join_stackPieces (isGluing_singlePieces _) (isGluing_singlePieces _),
    join_singlePieces, extendStrands_refl, join_singlePieces, extendStrands_refl]

/-- Moved strands are joined along the composed lists. -/
theorem join_extendStrands_eq {q₀ : Fin l' → List (Fin k × Bool)} (hq : IsGluing q)
    (hq₀ : IsGluing q₀) (ι : Fin k ↪ Fin m) (ι' : Fin l' ↪ Fin l)
    (h : comp q (singlePieces ι) = comp (singlePieces ι') q₀) (x : ChordSeries R k) :
    join hq (extendStrands ι x) = extendStrands ι' (join hq₀ x) := by
  rw [← join_singlePieces, join_join, ← join_singlePieces ι', join_join]
  exact join_congr _ _ h x

/-- A factor on last pieces leaves a joining upwards. -/
theorem join_extendStrands_mul (hq : IsGluing q) (ι : Fin k ↪ Fin m) (ι' : Fin k ↪ Fin l)
    (h : ∀ s, ∃ L, q (ι' s) = L ++ [(ι s, true)]) (x : ChordSeries R k) (y : ChordSeries R m) :
    join hq (extendStrands ι x * y) = extendStrands ι' x * join hq y := by
  conv_lhs => rw [← join_singlePieces, ← extendStrands_refl y, ← join_singlePieces,
    join_mul_join_stackPieces, join_join]
  rw [← join_singlePieces ι', join_mul_join_stackPieces]
  exact join_congr _ _ (comp_stackPieces_singlePieces hq h) _

/-- A factor on first pieces leaves a joining downwards. -/
theorem join_mul_extendStrands (hq : IsGluing q) (ι : Fin k ↪ Fin m) (ι' : Fin k ↪ Fin l)
    (h : ∀ s, ∃ L, q (ι' s) = (ι s, true) :: L) (x : ChordSeries R k) (y : ChordSeries R m) :
    join hq (y * extendStrands ι x) = join hq y * extendStrands ι' x := by
  conv_lhs => rw [← join_singlePieces, ← extendStrands_refl y, ← join_singlePieces,
    join_mul_join_stackPieces, join_join]
  rw [← join_singlePieces ι', join_mul_join_stackPieces]
  exact join_congr _ _ (comp_stackPieces_singlePieces' hq h) _

end ChordSeries

end Canon.FiniteType

end
