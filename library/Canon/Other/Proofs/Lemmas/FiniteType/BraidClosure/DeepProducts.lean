import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Group
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.AugmentationPower

/-!
# Products of deep factors in the group algebra of pure braids

A product of factors `x - 1` with `x` deep in the lower central series of the pure braids has a
length and a weight, the depths of its factors added up. Modulo shorter products of the same weight
and products of larger weight the factors commute with one another and with pure braids.

## Main definitions

* `Canon.BraidGroup.deepProducts`: the span of the products of given length and least weight.
-/

noncomputable section

namespace Canon.BraidGroup

open MonoidAlgebra (single)
open scoped commutatorElement

variable {n m : ℕ}

/-- A list of pure braids with depths, the first term of the lower central series having
depth zero. -/
def IsDeepList (l : List (BraidGroup n × ℕ)) : Prop :=
  ∀ q ∈ l, q.1 ∈ (pureBraidGroup n).lowerCentralSeries q.2

/-- The weight of a list with depths, each depth counted with one more. -/
def weight (l : List (BraidGroup n × ℕ)) : ℕ := (l.map fun q => q.2 + 1).sum

/-- The product of the `x - 1` over a list. -/
def deltaProd (l : List (BraidGroup n × ℕ)) : MonoidAlgebra ℤ (BraidGroup n) :=
  (l.map fun q => groupDelta q.1).prod

/-- The span of the products of `s` factors of weight at least `D`, each after a pure braid. -/
def deepProducts (n s D : ℕ) : Submodule ℤ (MonoidAlgebra ℤ (BraidGroup n)) :=
  Submodule.span ℤ {y | ∃ b ∈ pureBraidGroup n, ∃ l : List (BraidGroup n × ℕ),
    IsDeepList l ∧ l.length = s ∧ D ≤ weight l ∧ y = single b 1 * deltaProd l}

variable {s D : ℕ} {y : MonoidAlgebra ℤ (BraidGroup n)}

theorem mem_deepProducts {b : BraidGroup n} (hb : b ∈ pureBraidGroup n)
    {l : List (BraidGroup n × ℕ)} (hl : IsDeepList l) (hs : l.length = s) (hD : D ≤ weight l) :
    single b 1 * deltaProd l ∈ deepProducts n s D :=
  Submodule.subset_span ⟨b, hb, l, hl, hs, hD, rfl⟩

theorem deltaProd_mem {l : List (BraidGroup n × ℕ)} (hl : IsDeepList l) (hs : l.length = s)
    (hD : D ≤ weight l) : deltaProd l ∈ deepProducts n s D := by
  simpa [← MonoidAlgebra.one_def] using mem_deepProducts (one_mem _) hl hs hD

@[simp] theorem weight_cons (q : BraidGroup n × ℕ) (l : List (BraidGroup n × ℕ)) :
    weight (q :: l) = q.2 + 1 + weight l := by simp [weight]

@[simp] theorem deltaProd_cons (q : BraidGroup n × ℕ) (l : List (BraidGroup n × ℕ)) :
    deltaProd (q :: l) = groupDelta q.1 * deltaProd l := by simp [deltaProd]

theorem IsDeepList.cons {q : BraidGroup n × ℕ} {l : List (BraidGroup n × ℕ)}
    (hq : q.1 ∈ (pureBraidGroup n).lowerCentralSeries q.2) (hl : IsDeepList l) :
    IsDeepList (q :: l) :=
  List.forall_mem_cons.2 ⟨hq, hl⟩

theorem groupDelta_mul_single (x g : BraidGroup n) :
    (groupDelta x * single g 1 : MonoidAlgebra ℤ (BraidGroup n)) =
      single g 1 * groupDelta (g⁻¹ * x * g) := by
  simp [groupDelta, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, ← mul_assoc]

theorem deltaProd_mul_single (g : BraidGroup n) : ∀ l : List (BraidGroup n × ℕ),
    deltaProd l * single g 1 =
      single g 1 * deltaProd (l.map fun q => (g⁻¹ * q.1 * g, q.2))
  | [] => by simp [deltaProd]
  | q :: l => by
    rw [deltaProd_cons, List.map_cons, deltaProd_cons, mul_assoc, deltaProd_mul_single g l,
      ← mul_assoc, groupDelta_mul_single, mul_assoc]

theorem single_mul_mem_deepProducts {g : BraidGroup n} (hg : g ∈ pureBraidGroup n)
    (hy : y ∈ deepProducts n s D) : single g 1 * y ∈ deepProducts n s D := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, l, hl, hs, hD, rfl⟩ := hy
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    exact mem_deepProducts (mul_mem hg hb) hl hs hD
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

theorem mul_single_mem_deepProducts {g : BraidGroup n} (hg : g ∈ pureBraidGroup n)
    (hy : y ∈ deepProducts n s D) : y * single g 1 ∈ deepProducts n s D := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, l, hl, hs, hD, rfl⟩ := hy
    rw [mul_assoc, deltaProd_mul_single, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    refine mem_deepProducts (mul_mem hb hg) (fun q hq => ?_) (by simpa) ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      simpa using conj_mem_lowerCentralSeries (hl p hp) g⁻¹
    · simpa [weight, Function.comp_def] using hD
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

theorem groupDelta_mul_mem_deepProducts {x : BraidGroup n} {i : ℕ}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries i) (hy : y ∈ deepProducts n s D) :
    groupDelta x * y ∈ deepProducts n (s + 1) (i + 1 + D) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, l, hl, hs, hD, rfl⟩ := hy
    rw [← mul_assoc, groupDelta_mul_single, mul_assoc, ← deltaProd_cons (b⁻¹ * x * b, i)]
    refine mem_deepProducts hb (IsDeepList.cons ?_ hl) (by simp [hs]) (by simp; omega)
    simpa using conj_mem_lowerCentralSeries hx b⁻¹
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- A factor passes a pure braid up to products of larger weight. -/
theorem groupDelta_comm_single_mem {x b : BraidGroup n} {i : ℕ}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries i) (hb : b ∈ pureBraidGroup n)
    {l : List (BraidGroup n × ℕ)} (hl : IsDeepList l) :
    (groupDelta x * single b 1 - single b 1 * groupDelta x) * deltaProd l ∈
      deepProducts n (l.length + 1) (i + 2 + weight l) := by
  have e : (groupDelta x * single b 1 - single b 1 * groupDelta x :
      MonoidAlgebra ℤ (BraidGroup n)) = single (b * x) 1 * groupDelta ⁅x⁻¹, b⁻¹⁆ := by
    simp only [commutatorElement_def, groupDelta, sub_mul, mul_sub, mul_one, one_mul,
      MonoidAlgebra.single_mul_single, inv_inv]
    rw [show b * x * (x⁻¹ * b⁻¹ * x * b) = x * b by group]
    abel
  rw [e, mul_assoc, ← deltaProd_cons (⁅x⁻¹, b⁻¹⁆, i + 1)]
  refine mem_deepProducts (mul_mem hb (lowerCentralSeries_le_pure _ _ hx))
    (IsDeepList.cons ?_ hl) (by simp) (by simp)
  simpa using commutator_mem_lowerCentralSeries_pure (j := 0) (inv_mem hx) (inv_mem hb)

/-- A factor passes a product up to shorter products of the same weight. -/
theorem groupDelta_comm_deltaProd_mem {x : BraidGroup n} {i : ℕ}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries i) : ∀ {l : List (BraidGroup n × ℕ)},
    IsDeepList l → groupDelta x * deltaProd l - deltaProd l * groupDelta x ∈
      deepProducts n l.length (i + 1 + weight l)
  | [], _ => by simp [deltaProd]
  | (z, j) :: l, hl => by
    obtain ⟨hz, hl'⟩ := List.forall_mem_cons.1 hl
    have hc := commutator_mem_lowerCentralSeries_pure hx hz
    have hzx := mul_mem (lowerCentralSeries_le_pure _ _ hz) (lowerCentralSeries_le_pure _ _ hx)
    have h₁ := groupDelta_mul_mem_deepProducts hc
      (single_mul_mem_deepProducts hzx (deltaProd_mem hl' rfl le_rfl))
    have h₂ := groupDelta_mul_mem_deepProducts hz (groupDelta_comm_deltaProd_mem hx hl')
    have e : (groupDelta x * groupDelta z - groupDelta z * groupDelta x :
        MonoidAlgebra ℤ (BraidGroup n)) = groupDelta ⁅x, z⁆ * single (z * x) 1 := by
      simp only [commutatorElement_def, groupDelta, sub_mul, mul_sub, mul_one, one_mul,
        MonoidAlgebra.single_mul_single]
      rw [show x * z * x⁻¹ * z⁻¹ * (z * x) = x * z by group]
      abel
    rw [List.length_cons, deltaProd_cons, weight_cons]
    have he : groupDelta x * (groupDelta z * deltaProd l) -
        groupDelta z * deltaProd l * groupDelta x =
          groupDelta ⁅x, z⁆ * (single (z * x) 1 * deltaProd l) +
            groupDelta z * (groupDelta x * deltaProd l - deltaProd l * groupDelta x) := by
      rw [← mul_assoc (groupDelta ⁅x, z⁆), ← e]
      noncomm_ring
    simp only [he]
    refine add_mem ?_ ?_
    · rwa [show i + 1 + (j + 1 + weight l) = i + j + 1 + 1 + weight l by omega]
    · rwa [show i + 1 + (j + 1 + weight l) = j + 1 + (i + 1 + weight l) by omega]

/-- A product with a factor of depth `k` is a combination of single factors of that depth. -/
theorem deltaProd_mem_of_depth {k : ℕ} : ∀ {l : List (BraidGroup n × ℕ)}, IsDeepList l →
    (∃ q ∈ l, k ≤ q.2) → deltaProd l ∈ deepProducts n 1 (k + 1)
  | [], _, h => by simp at h
  | q :: l, hl, h => by
    obtain ⟨hq, hl'⟩ := List.forall_mem_cons.1 hl
    have key : ∀ (g : BraidGroup n) {y : MonoidAlgebra ℤ (BraidGroup n)},
        g ∈ pureBraidGroup n → y ∈ deepProducts n 1 (k + 1) →
          groupDelta g * y ∈ deepProducts n 1 (k + 1) ∧
            y * groupDelta g ∈ deepProducts n 1 (k + 1) := fun g y hg hy => by
      constructor
      · rw [groupDelta, sub_mul, one_mul]
        exact sub_mem (single_mul_mem_deepProducts hg hy) hy
      · rw [groupDelta, mul_sub, mul_one]
        exact sub_mem (mul_single_mem_deepProducts hg hy) hy
    rw [deltaProd_cons]
    by_cases hk : k ≤ q.2
    · have h₁ : groupDelta q.1 ∈ deepProducts n 1 (k + 1) := by
        simpa [deltaProd] using deltaProd_mem (IsDeepList.cons hq (l := []) (by simp [IsDeepList]))
          rfl (show k + 1 ≤ weight [q] by simp [weight]; omega)
      clear h hl
      induction l using List.reverseRecOn with
      | nil => simpa [deltaProd] using h₁
      | append_singleton l p ih =>
        have hp := lowerCentralSeries_le_pure _ _ (hl' p (by simp))
        have := (key p.1 hp (ih fun r hr => hl' r (List.mem_append_left _ hr))).2
        simpa [deltaProd, mul_assoc] using this
    · exact (key q.1 (lowerCentralSeries_le_pure _ _ hq) (deltaProd_mem_of_depth hl' (by
        obtain ⟨p, hp, hpk⟩ := h
        rcases List.mem_cons.1 hp with rfl | hp
        · exact absurd hpk hk
        · exact ⟨p, hp, hpk⟩))).1

/-- The powers of the augmentation ideal of pure braids are products of as many factors. -/
theorem pureAlgHom_mem_deepProducts : ∀ (s : ℕ) {y : MonoidAlgebra ℤ (pureBraidGroup n)},
    y ∈ augmentationPower ℤ (pureBraidGroup n) s →
      SingularWord.pureAlgHom n ℤ y ∈ deepProducts n s s
  | 0, y, hy => by
    clear hy
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single g r =>
      have h := mem_deepProducts (s := 0) (D := 0) g.2 (l := []) (by simp [IsDeepList]) rfl le_rfl
      convert Submodule.smul_mem _ r h using 1
      simp [SingularWord.pureAlgHom, deltaProd, MonoidAlgebra.smul_single]
  | s + 1, y, hy => by
    rw [augmentationPower] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul]
      rw [augmentationIdeal_eq_span] at hb
      have hz := pureAlgHom_mem_deepProducts s ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨g, rfl⟩ := hb
        rw [show SingularWord.pureAlgHom n ℤ (groupDelta g) =
          groupDelta ((pureBraidGroup n).subtype g) from mapDomain_groupDelta _ _]
        generalize SingularWord.pureAlgHom n ℤ a = z at hz ⊢
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨c, hc, l, hl, hls, hD, hz⟩ := hz
          rw [hz, mul_assoc]
          have e : deltaProd l * groupDelta ((pureBraidGroup n).subtype g) =
              deltaProd (l ++ [((g : BraidGroup n), 0)]) := by simp [deltaProd]
          rw [e]
          refine mem_deepProducts hc ?_ (by simp [hls]) ?_
          · intro q hq
            rcases List.mem_append.1 hq with hq | hq
            · exact hl q hq
            · rw [List.mem_singleton] at hq; subst hq; simp
          · simp [weight] at hD ⊢; omega
        | zero => simp
        | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
        | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_zsmul, mul_smul_comm]; exact Submodule.smul_mem _ r ha
    · rw [map_add]; exact add_mem ha hb

end Canon.BraidGroup

end
