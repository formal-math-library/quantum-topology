import Canon.Quantum.TopologicalOrder
import Canon.Lemmas.Quantum.LocalOpOnApply
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# The axioms of topological quantum order for codes of cosets

Let `C ⊇ B` be subgroups of bit strings on a finite set of sites. The code of the pair is the
subspace of the vectors whose coefficients vanish outside `C` and are constant on the cosets of
`B`: the space of the common fixed vectors of the `z`-strings that cut out `C` and of the
`x`-strings that span `B`.

* Error correction on a set `A` of sites holds when every member of `C` carried by `A` is in `B`
  and every member of `C` agrees on `A` with one of `B`.
* Homogeneity on `A` with a larger code, for subgroups `C' ⊇ C` and `B' ⊆ B`, holds when every
  member of `C'` carried by `A` is in `B'` and every member of `C'` agrees on `A` with one of `B`.
-/

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `G` is the code of the pair of subgroups `C`, `B` of bit strings: the vectors that vanish
outside `C` and are invariant under translation by `B`. -/
abbrev IsCosetCode (G : Submodule ℂ (EuclideanSpace ℂ (X → ZMod 2))) (C B : Set (X → ZMod 2)) :
    Prop :=
  ∀ ψ, ψ ∈ G ↔ (∀ x ∉ C, ψ.ofLp x = 0) ∧ ∀ b ∈ B, ∀ x, ψ.ofLp (x + b) = ψ.ofLp x

/-- A code of cosets satisfies the error correction axiom on `A` when a member of `C` carried by
`A` lies in `B` and every member of `C` agrees on `A` with a member of `B`. -/
theorem isTQO1_of_isCosetCode {G : Submodule ℂ (EuclideanSpace ℂ (X → ZMod 2))}
    (C B : AddSubgroup (X → ZMod 2)) (hG : IsCosetCode G C B) (A : Finset X)
    (h1 : ∀ d ∈ C, (∀ i, i ∉ A → d i = 0) → d ∈ B)
    (h2 : ∀ c ∈ C, ∃ b ∈ B, ∀ i ∈ A, b i = c i) :
    IsTQO1 (L := fun _ : X => ZMod 2) G A := by
  classical
  intro M
  set D : Finset (X → ZMod 2) := Finset.univ.filter fun d => d ∈ C ∧ ∀ i, i ∉ A → d i = 0
  let F : (A → ZMod 2) → ℂ := fun a => ∑ d ∈ D, M a (fun i => a i + d i)
  set Bf : Finset (X → ZMod 2) := Finset.univ.filter fun b => b ∈ B
  have hBf : (Bf.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, by simp [Bf, zero_mem]⟩).ne'
  refine ⟨(∑ b ∈ Bf, F fun i => b i) / Bf.card, fun ψ hψ φ hφ => ?_⟩
  obtain ⟨hψC, hψB⟩ := (hG ψ).mp hψ
  obtain ⟨hφC, hφB⟩ := (hG φ).mp hφ
  -- the operator acts on the code as a diagonal one
  have hM : ∀ x ∈ C, (localOpOn (L := fun _ : X => ZMod 2) A M φ).ofLp x =
      F (fun i => x i) * φ.ofLp x := by
    intro x hx
    rw [localOpOn_apply]
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ (D.map (addLeftEmbedding x)))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [addLeftEmbedding_apply, if_pos fun i hi => by simp [hd.2 i hi],
        hφB d (h1 d hd.1 hd.2)]
      rfl
    · intro y _ hy
      by_cases hyC : y ∈ C
      · rw [if_neg, zero_mul]
        intro hoff
        refine hy (Finset.mem_map.mpr ⟨y - x, ?_, by simp⟩)
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨sub_mem hyC hx, fun i hi => by simp [hoff i hi]⟩
      · rw [hφC y hyC, mul_zero]
  set P : (X → ZMod 2) → ℂ := fun x => starRingEnd ℂ (ψ.ofLp x) * φ.ofLp x
  have hP : ∀ x ∉ C, P x = 0 := fun x hx => by simp [P, hψC x hx]
  have hinner : ∀ χ : EuclideanSpace ℂ (X → ZMod 2),
      inner ℂ ψ χ = ∑ x, starRingEnd ℂ (ψ.ofLp x) * χ.ofLp x := fun χ => by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have key : (Bf.card : ℂ) * inner ℂ ψ (localOpOn (L := fun _ : X => ZMod 2) A M φ) =
      (∑ b ∈ Bf, F fun i => b i) * inner ℂ ψ φ := by
    rw [hinner, hinner, Finset.mul_sum _ _ (∑ b ∈ Bf, F fun i => b i), Finset.mul_sum]
    calc ∑ x, (Bf.card : ℂ) *
          (starRingEnd ℂ (ψ.ofLp x) * (localOpOn (L := fun _ : X => ZMod 2) A M φ).ofLp x)
        = ∑ x, ∑ _b ∈ Bf, P x * F fun i => x i := Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_const, nsmul_eq_mul]
          by_cases hx : x ∈ C
          · rw [hM x hx]
            ring
          · simp [hP x hx, hψC x hx]
      _ = ∑ b ∈ Bf, ∑ x, P x * F fun i => x i := Finset.sum_comm
      _ = ∑ b ∈ Bf, ∑ x, P x * F fun i => x i + b i := Finset.sum_congr rfl fun b hb => by
          simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine (Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => ?_).symm
          simp only [Equiv.coe_addRight, P, hψB b hb, hφB b hb]
          rfl
      _ = ∑ x, P x * ∑ b ∈ Bf, F fun i => x i + b i := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun x _ => by
          by_cases hx : x ∈ C
          · obtain ⟨b₀, hb₀, hb₀A⟩ := h2 x hx
            rw [show (∑ b ∈ Bf, F fun i => b i) * (starRingEnd ℂ (ψ.ofLp x) * φ.ofLp x) =
              P x * ∑ b ∈ Bf, F fun i => b i from mul_comm _ _]
            congr 1
            refine Finset.sum_bij' (fun b _ => b₀ + b) (fun b _ => b - b₀) ?_ ?_ ?_ ?_ ?_
            · intro b hb
              simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact add_mem hb₀ hb
            · intro b hb
              simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact sub_mem hb hb₀
            · intros; simp
            · intros; simp
            · intro b _
              exact congrArg F (funext fun i => by rw [Pi.add_apply, hb₀A i i.2])
          · rw [hP x hx, zero_mul]
            simp [hψC x hx]
  rw [div_mul_eq_mul_div, eq_div_iff hBf, mul_comm]
  exact key

/-- Two codes of cosets, for `C ⊆ C'` and `B' ⊆ B`, are homogeneous on `A` when a member of `C'`
carried by `A` lies in `B'` and every member of `C'` agrees on `A` with a member of `B`. -/
theorem isTQO2_of_isCosetCode {G G' : Submodule ℂ (EuclideanSpace ℂ (X → ZMod 2))}
    (C B : AddSubgroup (X → ZMod 2)) (C' B' : AddSubgroup (X → ZMod 2)) (hBC : B ≤ C)
    (hC : C ≤ C') (hB : B' ≤ B) (hG : IsCosetCode G C B) (hG' : IsCosetCode G' C' B')
    (A : Finset X) (h1 : ∀ d ∈ C', (∀ i, i ∉ A → d i = 0) → d ∈ B')
    (h2 : ∀ c ∈ C', ∃ b ∈ B, ∀ i ∈ A, b i = c i) :
    IsTQO2 (L := fun _ : X => ZMod 2) G G' A := by
  classical
  intro M
  refine ⟨fun h ψ hψ => ?_, fun h ψ hψ => h ψ ((hG' ψ).mpr ?_)⟩
  · obtain ⟨hψC, hψB⟩ := (hG' ψ).mp hψ
    ext x
    rw [localOpOn_apply]
    set S : Finset (X → ZMod 2) := Finset.univ.filter fun y => y ∈ C' ∧ ∀ i, i ∉ A → x i = y i
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hy
      by_cases hyC : y ∈ C'
      · rw [if_neg (hy hyC), zero_mul]
      · rw [hψC y hyC, mul_zero])]
    rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
    · simp [hS]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
    obtain ⟨b, hb, hbA⟩ := h2 y₀ hy₀.1
    -- the indicator of `B` is in the code
    set φ : EuclideanSpace ℂ (X → ZMod 2) :=
      WithLp.toLp 2 fun z => if z ∈ B then (1 : ℂ) else 0
    have hφ : φ ∈ G := (hG φ).mpr ⟨fun z hz => if_neg fun hzB => hz (hBC hzB), fun b' hb' z => by
      simp only [φ, B.add_mem_cancel_right hb']⟩
    set x₀ : X → ZMod 2 := fun i => if i ∈ A then x i else b i
    have h0 := congrArg (fun χ : EuclideanSpace ℂ (X → ZMod 2) => χ.ofLp x₀) (h φ hφ)
    simp only [localOpOn_apply] at h0
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z => z ∈ B ∧
      ∀ i, i ∉ A → x₀ i = z i)) (fun z _ hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hz
        by_cases hzB : z ∈ B
        · rw [if_neg (hz hzB), zero_mul]
        · simp [φ, hzB])] at h0
    calc ∑ y ∈ S, (if ∀ i, i ∉ A → x i = y i then M (fun i => x i) (fun i => y i) else 0) *
          ψ.ofLp y
        = ψ.ofLp y₀ * ∑ y ∈ S, M (fun i => x i) (fun i => y i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hd := h1 (y - y₀) (sub_mem hy.1 hy₀.1)
            fun i hi => by simp [← hy.2 i hi, ← hy₀.2 i hi]
          have he := hψB _ hd y₀
          rw [add_sub_cancel] at he
          rw [if_pos hy.2, mul_comm, he]
      _ = 0 := by
          refine mul_eq_zero_of_right _ ((Eq.trans ?_ h0))
          refine Finset.sum_bij' (fun y _ => b + (y - y₀)) (fun z _ => y₀ + (z - b)) ?_ ?_ ?_ ?_ ?_
          · intro y hy
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            refine ⟨add_mem hb (hB (h1 _ (sub_mem hy.1 hy₀.1)
              fun i hi => by simp [← hy.2 i hi, ← hy₀.2 i hi])), fun i hi => ?_⟩
            simp [x₀, hi, ← hy.2 i hi, ← hy₀.2 i hi]
          · intro z hz
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            refine ⟨add_mem hy₀.1 (hC (hBC (sub_mem hz.1 hb))), fun i hi => ?_⟩
            have := hz.2 i hi
            simp only [x₀, if_neg hi] at this
            simp [← this, hy₀.2 i hi]
          · intros; abel
          · intros; abel
          · intro y hy
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hyB : b + (y - y₀) ∈ B := add_mem hb (hB (h1 _ (sub_mem hy.1 hy₀.1)
              fun i hi => by simp [← hy.2 i hi, ← hy₀.2 i hi]))
            have hoff : ∀ i, i ∉ A → x₀ i = (b + (y - y₀)) i := fun i hi => by
              simp [x₀, hi, ← hy.2 i hi, ← hy₀.2 i hi]
            simp only [φ, if_pos hoff, if_pos hyB, mul_one]
            congr 1 <;> funext i
            · simp [x₀, i.2]
            · simp [hbA i i.2]
  · obtain ⟨hC0, hB0⟩ := (hG ψ).mp hψ
    exact ⟨fun x hx => hC0 x fun hxC => hx (hC hxC), fun b hb => hB0 b (hB hb)⟩

end Quantum
