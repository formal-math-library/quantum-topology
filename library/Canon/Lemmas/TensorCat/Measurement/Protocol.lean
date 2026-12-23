import Canon.TensorCat.Unitary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Adaptive measurement protocols as morphisms

An adaptive protocol chooses, from the list of the outcomes recorded so far, the next measurement
or halts. On an object `Y` of a dagger category each measurement gives an endomorphism for each
outcome. A protocol carries a morphism `E : X ⟶ Y` to a morphism `F : X ⟶ Y` when every halted
history multiplies `E` into a multiple of `F` and the operators of not having halted after `k`
measurements compress along `E` to scalars with bounded sum. As these are identities of
morphisms, the scalars cannot depend on any state that is put in front of `E`.

* `TensorCat.Measurement.history`: the operator of a history of outcomes.
* `TensorCat.Measurement.Halted`: the protocol halts exactly at the end of this history.
* `TensorCat.Measurement.alive`: the operator of not having halted after `k` measurements.
* `TensorCat.Measurement.Carries`: a protocol carries `E` to a multiple of `F`.
* `TensorCat.Measurement.Carries.trans`: protocols run one after the other.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {Γ Z : Type*} {X Y : C}

/-- The remainder of a protocol after the outcome `z`. -/
def after (next : List Z → Option Γ) (z : Z) : List Z → Option Γ := fun h => next (z :: h)

/-- The operator of a history of outcomes under a protocol; it is zero when the protocol halts
before the end of the history. -/
def history (meas : Γ → Z → (Y ⟶ Y)) : (List Z → Option Γ) → List Z → (Y ⟶ Y)
  | _, [] => 𝟙 Y
  | next, z :: h =>
    match next [] with
    | none => 0
    | some g => meas g z ≫ history meas (after next z) h

/-- The protocol halts at the end of this history and not before. -/
def Halted : (List Z → Option Γ) → List Z → Prop
  | next, [] => next [] = none
  | next, z :: h => next [] ≠ none ∧ Halted (after next z) h

variable [Fintype Z]

/-- The sum, over the histories of length `k` at whose end the protocol has not halted, of the
operator of the history followed by its adjoint, the probability operator of not halting. -/
noncomputable def alive (meas : Γ → Z → (Y ⟶ Y)) : (List Z → Option Γ) → ℕ → (Y ⟶ Y)
  | next, 0 =>
    match next [] with
    | none => 0
    | some _ => 𝟙 Y
  | next, k + 1 =>
    match next [] with
    | none => 0
    | some g => ∑ z, meas g z ≫ alive meas (after next z) k ≫ dagger (meas g z)

/-- The sum, over the histories of length `j` at whose end the protocol halts, of the history
applied on both sides of `m`. -/
noncomputable def finish (meas : Γ → Z → (Y ⟶ Y)) :
    (List Z → Option Γ) → ℕ → (Y ⟶ Y) → (Y ⟶ Y)
  | next, 0, m =>
    match next [] with
    | none => m
    | some _ => 0
  | next, j + 1, m =>
    match next [] with
    | none => 0
    | some g => ∑ z, meas g z ≫ finish meas (after next z) j m ≫ dagger (meas g z)

/-- Run `p` until it halts, then run `q`. -/
def seq : (List Z → Option Γ) → (List Z → Option Γ) → List Z → Option Γ
  | p, q, [] => (p []).or (q [])
  | p, q, z :: h =>
    match p [] with
    | none => q (z :: h)
    | some _ => seq (after p z) q h

omit [Fintype Z] in
/-- A protocol that has halted at the start runs the second one. -/
theorem seq_of_eq_none {p q : List Z → Option Γ} (hp : p [] = none) : seq p q = q := by
  funext h
  cases h <;> simp [seq, hp]

omit [Fintype Z] in
/-- The remainder of two protocols in a row. -/
theorem after_seq {p q : List Z → Option Γ} {g : Γ} (hp : p [] = some g) (z : Z) :
    after (seq p q) z = seq (after p z) q := by
  funext h
  simp [after, seq, hp]

/-- Complete families of orthogonal projections: each measurement has self-adjoint idempotent
operators adding up to the identity. -/
structure IsMeasurement (meas : Γ → Z → (Y ⟶ Y)) : Prop where
  /-- Each operator is self-adjoint. -/
  dagger_eq : ∀ g z, dagger (meas g z) = meas g z
  /-- Each operator is idempotent. -/
  comp_self : ∀ g z, meas g z ≫ meas g z = meas g z
  /-- The operators of one measurement add up to the identity. -/
  sum_eq : ∀ g, ∑ z, meas g z = 𝟙 Y

/-- The protocol `next` carries `E` to a multiple of `F`: every halted history sends `E` to a
multiple of `F`, and the probability operators of not halting compress along `E` to
nonnegative scalars with bounded partial sums. -/
def Carries (meas : Γ → Z → (Y ⟶ Y)) (next : List Z → Option Γ) (E F : X ⟶ Y) : Prop :=
  (∀ h, Halted next h → ∃ c : ℂ, E ≫ history meas next h = c • F) ∧
    ∃ (α : ℕ → ℝ) (B : ℝ), (∀ k, 0 ≤ α k) ∧ (∀ N, ∑ k ∈ Finset.range N, α k ≤ B) ∧
      ∀ k, E ≫ alive meas next k ≫ dagger E = (α k : ℂ) • 𝟙 X

/-- Doing nothing carries a morphism to each of its multiples. -/
theorem carries_halt (meas : Γ → Z → (Y ⟶ Y)) {E F : X ⟶ Y} (c : ℂ) (hEF : E = c • F) :
    Carries meas (fun _ => none) E F := by
  refine ⟨fun h hh => ?_, fun _ => 0, 0, fun _ => le_rfl, by simp, fun k => ?_⟩
  · cases h with
    | nil => exact ⟨c, by simp [history, hEF]⟩
    | cons z h => exact absurd rfl hh.1
  · cases k <;> simp [alive]

/-- The target may be changed by a non-zero scalar. -/
theorem Carries.smul_target {meas : Γ → Z → (Y ⟶ Y)} {next : List Z → Option Γ} {E F F' : X ⟶ Y}
    (hp : Carries meas next E F) {c : ℂ} (hc : F = c • F') : Carries meas next E F' :=
  ⟨fun h hh => by
    obtain ⟨d, hd⟩ := hp.1 h hh
    exact ⟨d * c, by rw [hd, hc, smul_smul]⟩, hp.2⟩

/-- The source may be changed by a scalar. -/
theorem Carries.smul_source {meas : Γ → Z → (Y ⟶ Y)} {next : List Z → Option Γ} {E F : X ⟶ Y}
    (hp : Carries meas next E F) (c : ℂ) : Carries meas next (c • E) F := by
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  refine ⟨fun h hd => ?_, fun k => Complex.normSq c * α k, Complex.normSq c * B,
    fun k => mul_nonneg (Complex.normSq_nonneg c) (hα k), fun N => ?_, fun k => ?_⟩
  · obtain ⟨d, hd'⟩ := hh h hd
    exact ⟨c * d, by rw [Linear.smul_comp, hd', smul_smul]⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB N) (Complex.normSq_nonneg c)
  · rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hal, smul_smul,
      smul_smul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    congr 1
    ring

/-- The protocol also carries what is put in front of it by an isometry. -/
theorem Carries.precomp {meas : Γ → Z → (Y ⟶ Y)} {next : List Z → Option Γ} {E F : X ⟶ Y}
    {W : C} (hp : Carries meas next E F) (L : W ⟶ X) (hL : L ≫ dagger L = 𝟙 W) :
    Carries meas next (L ≫ E) (L ≫ F) := by
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  refine ⟨fun h hd => ?_, α, B, hα, hB, fun k => ?_⟩
  · obtain ⟨d, hd'⟩ := hh h hd
    exact ⟨d, by rw [Category.assoc, hd', Linear.comp_smul]⟩
  · calc (L ≫ E) ≫ alive meas next k ≫ dagger (L ≫ E)
        = L ≫ (E ≫ alive meas next k ≫ dagger E) ≫ dagger L := by
          rw [dagger_comp]; simp only [Category.assoc]
      _ = (α k : ℂ) • 𝟙 W := by rw [hal, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hL]

section Trans

omit [Linear ℂ C] [DaggerCategory C] in
/-- Sandwiching sums and scalar multiples. -/
private theorem sandwich_sum {ι : Type*} (s : Finset ι) (L : X ⟶ Y) (m : ι → (Y ⟶ Y))
    (R : Y ⟶ X) : L ≫ (∑ i ∈ s, m i) ≫ R = ∑ i ∈ s, L ≫ m i ≫ R := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]

/-- One step of two protocols in a row: the histories of length `k` that have not halted either
have not halted in the first protocol or halted in it after `j ≤ k` steps. -/
theorem alive_seq (meas : Γ → Z → (Y ⟶ Y)) (q : List Z → Option Γ) :
    ∀ (k : ℕ) (p : List Z → Option Γ), alive meas (seq p q) k =
      alive meas p k + ∑ j ∈ Finset.range (k + 1), finish meas p j (alive meas q (k - j))
  | 0, p => by
    cases hp : p [] with
    | none => simp [seq_of_eq_none hp, alive, finish, hp]
    | some g => simp [alive, finish, seq, hp]
  | k + 1, p => by
    cases hp : p [] with
    | none =>
      rw [seq_of_eq_none hp, Finset.sum_range_succ']
      simp [finish, hp, alive]
    | some g =>
      rw [Finset.sum_range_succ']
      have h1 : alive meas (seq p q) (k + 1) =
          ∑ z, meas g z ≫ alive meas (seq (after p z) q) k ≫ dagger (meas g z) := by
        simp [alive, seq, hp, ← after_seq hp]
      rw [h1]
      simp only [alive_seq meas q k, alive, finish, hp, add_zero, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp [Nat.add_sub_add_right]

/-- The halted part of a protocol compresses along a morphism whose halted histories are
multiples of `F` to a nonnegative multiple of what the middle operator gives along `F`. -/
theorem exists_finish_eq (meas : Γ → Z → (Y ⟶ Y)) {F : X ⟶ Y} :
    ∀ (j : ℕ) (p : List Z → Option Γ) (E : X ⟶ Y),
      (∀ h, Halted p h → ∃ c : ℂ, E ≫ history meas p h = c • F) →
        ∃ r : ℝ, 0 ≤ r ∧ ∀ m : Y ⟶ Y,
          E ≫ finish meas p j m ≫ dagger E = (r : ℂ) • (F ≫ m ≫ dagger F)
  | 0, p, E, hE => by
    cases hp : p [] with
    | none =>
      obtain ⟨c, hc⟩ := hE [] hp
      have hc : E = c • F := by simpa [history] using hc
      refine ⟨Complex.normSq c, Complex.normSq_nonneg c, fun m => ?_⟩
      simp only [finish, hp, hc, map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Complex.normSq_eq_conj_mul_self]
    | some g => exact ⟨0, le_rfl, fun m => by simp [finish, hp]⟩
  | j + 1, p, E, hE => by
    cases hp : p [] with
    | none => exact ⟨0, le_rfl, fun m => by simp [finish, hp]⟩
    | some g =>
      have hz : ∀ z, ∃ r : ℝ, 0 ≤ r ∧ ∀ m : Y ⟶ Y, (E ≫ meas g z) ≫
          finish meas (after p z) j m ≫ dagger (E ≫ meas g z) =
            (r : ℂ) • (F ≫ m ≫ dagger F) := by
        intro z
        refine exists_finish_eq meas j (after p z) (E ≫ meas g z) fun h hh => ?_
        obtain ⟨c, hc⟩ := hE (z :: h) ⟨by simp [hp], hh⟩
        exact ⟨c, by simpa [history, hp] using hc⟩
      choose r hr0 hr using hz
      refine ⟨∑ z, r z, Finset.sum_nonneg fun z _ => hr0 z, fun m => ?_⟩
      simp only [finish, hp, sandwich_sum, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hr z m, dagger_comp]
      simp only [Category.assoc]

/-- Completeness: what has halted within `n` steps and what has not halted add up to the whole. -/
theorem sum_finish_add_alive {meas : Γ → Z → (Y ⟶ Y)} (hm : IsMeasurement meas) :
    ∀ (n : ℕ) (p : List Z → Option Γ),
      ∑ j ∈ Finset.range (n + 1), finish meas p j (𝟙 Y) + alive meas p n = 𝟙 Y
  | 0, p => by cases hp : p [] <;> simp [finish, alive, hp]
  | n + 1, p => by
    rw [Finset.sum_range_succ']
    cases hp : p [] with
    | none => simp [finish, alive, hp]
    | some g =>
      simp only [finish, alive, hp, add_zero]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      have : ∀ z, ∑ j ∈ Finset.range (n + 1), meas g z ≫ finish meas (after p z) j (𝟙 Y) ≫
          dagger (meas g z) + meas g z ≫ alive meas (after p z) n ≫ dagger (meas g z) =
            meas g z := by
        intro z
        rw [← sandwich_sum, ← Preadditive.comp_add, ← Preadditive.add_comp,
          sum_finish_add_alive hm n (after p z), Category.id_comp, hm.dagger_eq, hm.comp_self]
      simp only [this, hm.sum_eq]

omit [Fintype Z] [Linear ℂ C] [DaggerCategory C] in
/-- A halted history of two protocols in a row is a halted history of the first followed by one
of the second. -/
theorem exists_history_seq (meas : Γ → Z → (Y ⟶ Y)) (q : List Z → Option Γ) :
    ∀ (h : List Z) (p : List Z → Option Γ), Halted (seq p q) h →
      ∃ h₁ h₂, Halted p h₁ ∧ Halted q h₂ ∧
        history meas (seq p q) h = history meas p h₁ ≫ history meas q h₂
  | [], p, hh => by
    cases hp : p [] with
    | none =>
      rw [seq_of_eq_none hp] at hh ⊢
      exact ⟨[], [], hp, hh, by simp [history]⟩
    | some g => simp [Halted, seq, hp] at hh
  | z :: h, p, hh => by
    cases hp : p [] with
    | none =>
      rw [seq_of_eq_none hp] at hh ⊢
      exact ⟨[], z :: h, hp, hh, by simp [history]⟩
    | some g =>
      obtain ⟨-, hh⟩ := hh
      rw [after_seq hp] at hh
      obtain ⟨h₁, h₂, hh₁, hh₂, he⟩ := exists_history_seq meas q h (after p z) hh
      refine ⟨z :: h₁, h₂, ⟨by simp [hp], hh₁⟩, hh₂, ?_⟩
      simp [history, seq, hp, after_seq hp, he]

/-- Protocols in a row: if `p` carries the isometry `E` to a multiple of `F`, and `q` the
isometry `F` to a multiple of `G`, then `p` followed by `q` carries `E` to a multiple of `G`. -/
theorem Carries.trans {meas : Γ → Z → (Y ⟶ Y)} (hm : IsMeasurement meas)
    {p q : List Z → Option Γ} {E F G : X ⟶ Y} (hp : Carries meas p E F)
    (hq : Carries meas q F G) (hE : E ≫ dagger E = 𝟙 X) (hF : F ≫ dagger F = 𝟙 X)
    (hX : 𝟙 X ≠ 0) : Carries meas (seq p q) E G := by
  obtain ⟨hph, α, B, hα, hB, hpal⟩ := hp
  obtain ⟨hqh, β, B', hβ, hB', hqal⟩ := hq
  choose r hr0 hr using fun j => exists_finish_eq meas j p E hph
  have hinj : ∀ {s t : ℂ}, s • 𝟙 X = t • 𝟙 X → s = t := fun {s t} h => by
    by_contra hne
    exact hX ((smul_eq_zero.1 (show (s - t) • 𝟙 X = 0 by rw [sub_smul, h, sub_self])).resolve_left
      (sub_ne_zero.2 hne))
  have hsum : ∀ n, ∑ j ∈ Finset.range n, r j ≤ 1 := by
    intro n
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ)
      fun j _ _ => hr0 j).trans ?_
    have h := congrArg (fun m => E ≫ m ≫ dagger E) (sum_finish_add_alive hm n p)
    simp only [Preadditive.comp_add, Preadditive.add_comp, sandwich_sum, hr, hpal,
      Category.id_comp, hF, hE, ← Finset.sum_smul, ← add_smul] at h
    have h1 := hinj (h.trans (one_smul ℂ (𝟙 X)).symm)
    have h2 : ∑ j ∈ Finset.range (n + 1), r j + α n = 1 := by exact_mod_cast h1
    linarith [hα n]
  refine ⟨fun h hh => ?_,
    fun k => α k + ∑ j ∈ Finset.range (k + 1), r j * β (k - j), B + B',
    fun k => add_nonneg (hα k) (Finset.sum_nonneg fun j _ => mul_nonneg (hr0 j) (hβ _)),
    fun N => ?_, fun k => ?_⟩
  · obtain ⟨h₁, h₂, hh₁, hh₂, he⟩ := exists_history_seq meas q h p hh
    obtain ⟨c, hc⟩ := hph h₁ hh₁
    obtain ⟨d, hd⟩ := hqh h₂ hh₂
    exact ⟨c * d, by rw [he, ← Category.assoc, hc, Linear.smul_comp, hd, smul_smul]⟩
  · rw [Finset.sum_add_distrib]
    refine add_le_add (hB N) ?_
    have hB'0 : 0 ≤ B' := by simpa using hB' 0
    calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), r j * β (k - j)
        = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (N - j), r j * β i := by
          clear hB
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N) (fun j => ∑ i ∈
              Finset.range (N + 1 - j), r j * β i), Finset.sum_range_succ _ N]
            have hstep : ∀ j ∈ Finset.range N, ∑ i ∈ Finset.range (N + 1 - j), r j * β i =
                ∑ i ∈ Finset.range (N - j), r j * β i + r j * β (N - j) := fun j hj => by
              rw [Nat.succ_sub (Finset.mem_range.1 hj).le, Finset.sum_range_succ]
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_assoc]
            simp
      _ ≤ ∑ j ∈ Finset.range N, r j * B' := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hB' _) (hr0 j)
      _ ≤ 1 * B' := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsum N) hB'0
      _ = B' := one_mul B'
  · rw [alive_seq, Preadditive.add_comp, Preadditive.comp_add, hpal, sandwich_sum]
    simp only [hr, hqal, smul_smul, ← Finset.sum_smul, ← add_smul]
    push_cast
    rfl

end Trans

section Transport

variable {Γ' : Type*}

omit [Fintype Z] [Linear ℂ C] [DaggerCategory C] in
/-- A history of a protocol whose curves are renamed. -/
theorem history_map (meas : Γ → Z → (Y ⟶ Y)) {Y' : C} (meas' : Γ' → Z → (Y' ⟶ Y')) (φ : Γ → Γ')
    (J : Y ⟶ Y') (hJ : ∀ g z, J ≫ meas' (φ g) z = meas g z ≫ J) :
    ∀ (h : List Z) (next : List Z → Option Γ),
      J ≫ history meas' (fun l => (next l).map φ) h = history meas next h ≫ J
  | [], next => by simp [history]
  | z :: h, next => by
    cases hn : next [] with
    | none => simp [history, hn]
    | some g =>
      simp only [history, hn, Option.map_some, Category.assoc]
      rw [← history_map meas meas' φ J hJ h (after next z), ← Category.assoc, hJ, Category.assoc]
      rfl

/-- The probability operators of a protocol whose curves are renamed, seen through an isometry
that intertwines the measurements. -/
theorem alive_map (meas : Γ → Z → (Y ⟶ Y)) {Y' : C} (meas' : Γ' → Z → (Y' ⟶ Y')) (φ : Γ → Γ')
    (J : Y ⟶ Y') (hJJ : J ≫ dagger J = 𝟙 Y) (hJ : ∀ g z, J ≫ meas' (φ g) z = meas g z ≫ J) :
    ∀ (k : ℕ) (next : List Z → Option Γ),
      J ≫ alive meas' (fun l => (next l).map φ) k ≫ dagger J = alive meas next k
  | 0, next => by cases hn : next [] <;> simp [alive, hn, hJJ]
  | k + 1, next => by
    cases hn : next [] with
    | none => simp [alive, hn]
    | some g =>
      simp only [alive, hn, Option.map_some, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hd : dagger (meas' (φ g) z) ≫ dagger J = dagger J ≫ dagger (meas g z) := by
        rw [← dagger_comp, hJ, dagger_comp]
      simp only [Category.assoc, hd]
      rw [← Category.assoc J, hJ, Category.assoc, ← alive_map meas meas' φ J hJJ hJ k (after next z)]
      simp only [Category.assoc]
      rfl

omit [Fintype Z] in
/-- The halted histories of a protocol do not change when its curves are renamed. -/
theorem halted_map_iff (φ : Γ → Γ') : ∀ (h : List Z) (next : List Z → Option Γ),
    Halted (fun l => (next l).map φ) h ↔ Halted next h
  | [], next => by simp [Halted]
  | z :: h, next => by
    have := halted_map_iff φ h (after next z)
    simp only [Halted]
    refine and_congr ?_ this
    simp

/-- An isometry that intertwines the measurements carries a protocol along. -/
theorem Carries.map {meas : Γ → Z → (Y ⟶ Y)} {Y' : C} {meas' : Γ' → Z → (Y' ⟶ Y')}
    {next : List Z → Option Γ} {E F : X ⟶ Y} (hp : Carries meas next E F) (φ : Γ → Γ')
    (J : Y ⟶ Y') (hJJ : J ≫ dagger J = 𝟙 Y) (hJ : ∀ g z, J ≫ meas' (φ g) z = meas g z ≫ J) :
    Carries meas' (fun l => (next l).map φ) (E ≫ J) (F ≫ J) := by
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  refine ⟨fun h hd => ?_, α, B, hα, hB, fun k => ?_⟩
  · obtain ⟨c, hc⟩ := hh h ((halted_map_iff φ h next).1 hd)
    refine ⟨c, ?_⟩
    rw [Category.assoc, history_map meas meas' φ J hJ h next, ← Category.assoc, hc,
      Linear.smul_comp]
  · rw [← hal k, ← alive_map meas meas' φ J hJJ hJ k next, dagger_comp]
    simp only [Category.assoc]

omit [Fintype Z] [Linear ℂ C] [DaggerCategory C] in
/-- An additive functor carries the histories of a protocol along. -/
theorem history_functor (G : C ⥤ C) [G.Additive] (meas : Γ → Z → (Y ⟶ Y)) :
    ∀ (h : List Z) (next : List Z → Option Γ),
      history (fun g z => G.map (meas g z)) next h = G.map (history meas next h)
  | [], next => by simp [history]
  | z :: h, next => by
    cases hn : next [] <;> simp [history, hn, history_functor G meas h]

/-- A linear functor that commutes with the dagger carries the probability operators of a
protocol along. -/
theorem alive_functor (G : C ⥤ C) [G.Additive]
    (hG : ∀ {A B : C} (f : A ⟶ B), G.map (dagger f) = dagger (G.map f))
    (meas : Γ → Z → (Y ⟶ Y)) : ∀ (k : ℕ) (next : List Z → Option Γ),
      alive (fun g z => G.map (meas g z)) next k = G.map (alive meas next k)
  | 0, next => by cases hn : next [] <;> simp [alive, hn]
  | k + 1, next => by
    cases hn : next [] <;>
      simp [alive, hn, alive_functor G hG meas k, G.map_sum, ← hG]

/-- A linear functor that commutes with the dagger carries protocols along; for the functor
`a ⊗ -` this puts a strand in front. -/
theorem Carries.functor (G : C ⥤ C) [G.Additive] [G.Linear ℂ]
    (hG : ∀ {A B : C} (f : A ⟶ B), G.map (dagger f) = dagger (G.map f))
    {meas : Γ → Z → (Y ⟶ Y)} {next : List Z → Option Γ} {E F : X ⟶ Y}
    (hp : Carries meas next E F) :
    Carries (fun g z => G.map (meas g z)) next (G.map E) (G.map F) := by
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  refine ⟨fun h hd => ?_, α, B, hα, hB, fun k => ?_⟩
  · obtain ⟨c, hc⟩ := hh h hd
    exact ⟨c, by rw [history_functor, ← G.map_comp, hc, G.map_smul]⟩
  · rw [alive_functor G hG, ← hG, ← G.map_comp, ← G.map_comp, hal, G.map_smul, G.map_id]

end Transport

end TensorCat.Measurement
