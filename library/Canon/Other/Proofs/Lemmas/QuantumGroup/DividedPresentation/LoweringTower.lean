import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Sl2Maps
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Raising
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Towers of representations bound the enveloping algebra from below

A lowering tower is a sequence of weighted rational vector spaces, every one but the first with an
action of the `sl₂` of one colour and with the raising operators of all colours, with surjections
downwards that commute with the raising operators, and such that a weight vector killed by both the
lowering operator and the surjection vanishes. If every colour recurs, the lowering operators act
on the limit and satisfy the Serre relations, so no weight space of the tower is larger than that
of the positive enveloping algebra.

## Main definitions

* `Canon.LoweringTower`: the data.

## Main statements

* `Canon.LoweringTower.serre_limitF`: the Serre relations on the limit.
* `Canon.LoweringTower.finrank_piece_le`: the bound.
-/

noncomputable section

open Finset

namespace Canon

open SerreAlgebra

variable {I : Type*}

namespace ExpAdjoint

/-- `ad 0` and all its positive powers vanish. -/
lemma adjoint_zero_pow_apply {A : Type*} [Ring A] [Algebra ℚ A] (n : ℕ) (y : A) :
    (adjoint ℚ (0 : A) ^ (n + 1)) y = 0 := by
  simp [pow_succ]

/-- `ad` sends commutators to commutators. -/
lemma adjoint_mul_sub {A : Type*} [Ring A] [Algebra ℚ A] (a b : A) :
    adjoint ℚ a * adjoint ℚ b - adjoint ℚ b * adjoint ℚ a = adjoint ℚ (a * b - b * a) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, adjoint_apply]
  noncomm_ring

end ExpAdjoint

namespace SerreAlgebra

open ExpAdjoint in
/-- If `g` commutes with `e` and has weight `a`, then `(ad f)^(a + 1) g` kills the vectors of
integral weight. -/
theorem adjoint_pow_f_apply_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    {e f h g : Module.End ℚ M} (t : IsIntegrableTriple e f h) {a : ℕ} (heg : e * g = g * e)
    (hg : adjoint ℚ h g = (a : ℚ) • g) {v : M} {μ : ℤ} (hv : h v = (μ : ℚ) • v) :
    (adjoint ℚ f ^ (a + 1)) g v = 0 := by
  have adhf : adjoint ℚ h * adjoint ℚ f - adjoint ℚ f * adjoint ℚ h =
      -(2 : ℚ) • adjoint ℚ f := by
    rw [adjoint_mul_sub, t.lie_h_f]
    ext; simp [smul_sub]
  have adef : adjoint ℚ e * adjoint ℚ f - adjoint ℚ f * adjoint ℚ e = adjoint ℚ h := by
    rw [adjoint_mul_sub, t.lie_e_f]
  set X : Module.End ℚ M := (adjoint ℚ f ^ (a + 1)) g with hX
  have hXe : adjoint ℚ e X = 0 := by
    rw [hX, e_apply_f_pow adhf adef hg a, show adjoint ℚ e g = 0 by
      rw [adjoint_apply, sub_eq_zero]; exact heg]
    simp
  have hXh : adjoint ℚ h X = ((a : ℚ) - 2 * (a + 1 : ℕ)) • X := h_apply_f_pow adhf hg (a + 1)
  refine eq_zero_of_comm_e_of_weight_lt t t X (a + 2) (by omega) (fun w => ?_)
    (fun μ w hw => ?_) hv
  · have := LinearMap.congr_fun hXe w
    simp only [adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply,
      sub_eq_zero] at this
    exact this.symm
  · have := LinearMap.congr_fun hXh w
    simp only [adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hw,
      map_smul, sub_eq_iff_eq_add] at this
    rw [this, ← add_smul]
    congr 1
    push_cast
    ring

end SerreAlgebra

universe u

/-- A tower of rational spaces graded by the height above the lowest weight `-l`: stage `k + 1`
carries the lowering operator `f k` of the colour `letter k`, every stage the raising operators,
and `res k` projects stage `k + 1` onto stage `k`. -/
structure LoweringTower (C : GeneralizedCartanMatrix I) (l : I → ℤ) where
  /-- The colour of the lowering operator of each stage. -/
  letter : ℕ → I
  /-- The stages. -/
  Stage : ℕ → Type u
  /-- The stages are groups. -/
  [addCommGroup : ∀ k, AddCommGroup (Stage k)]
  /-- The stages are rational vector spaces. -/
  [module : ∀ k, Module ℚ (Stage k)]
  /-- The weight spaces. -/
  piece : ∀ k, (I →₀ ℕ) → Submodule ℚ (Stage k)
  /-- The projections. -/
  res : ∀ k, Stage (k + 1) →ₗ[ℚ] Stage k
  /-- The raising operators. -/
  e : ∀ k, I → Module.End ℚ (Stage k)
  /-- The lowering operator of a stage. -/
  f : ∀ k, Module.End ℚ (Stage (k + 1))
  iSup_piece : ∀ k, ⨆ ν, piece k ν = ⊤
  res_mem : ∀ {k ν v}, v ∈ piece (k + 1) ν → res k v ∈ piece k ν
  res_surjective : ∀ {k ν v}, v ∈ piece k ν → ∃ w ∈ piece (k + 1) ν, res k w = v
  e_mem : ∀ {k j ν v}, v ∈ piece k ν → e k j v ∈ piece k (ν + Finsupp.single j 1)
  res_e : ∀ k j v, res k (e (k + 1) j v) = e k j (res k v)
  f_mem : ∀ {k ν v}, v ∈ piece (k + 1) (ν + Finsupp.single (letter k) 1) →
    f k v ∈ piece (k + 1) ν
  f_eq_zero : ∀ {k ν v}, ν (letter k) = 0 → v ∈ piece (k + 1) ν → f k v = 0
  e_f_ne : ∀ {k j}, j ≠ letter k → ∀ v, e (k + 1) j (f k v) = f k (e (k + 1) j v)
  e_f_self : ∀ {k ν v}, v ∈ piece (k + 1) ν →
    e (k + 1) (letter k) (f k v) - f k (e (k + 1) (letter k) v) =
      ((-DividedPresentation.stringWeight C l (letter k) ν : ℤ) : ℚ) • v
  e_nilpotent : ∀ {k ν v}, v ∈ piece (k + 1) ν → ∃ n, (e (k + 1) (letter k) ^ n) v = 0
  eq_zero : ∀ {k ν v}, v ∈ piece (k + 1) ν → f k v = 0 → res k v = 0 → v = 0
  piece_zero_eq_bot : ∀ {ν}, ν ≠ 0 → piece 0 ν = ⊥
  piece_zero_le : ∃ v₀, piece 0 0 ≤ Submodule.span ℚ {v₀}
  recurring : ∀ k N, ∃ n, N ≤ n ∧ letter n = letter k

namespace LoweringTower

variable {C : GeneralizedCartanMatrix I} {l : I → ℤ} (T : LoweringTower C l)

instance instAddCommGroupStage (k : ℕ) : AddCommGroup (T.Stage k) := T.addCommGroup k

instance instModuleStage (k : ℕ) : Module ℚ (T.Stage k) := T.module k

lemma wt_add (i j : I) (ν : I →₀ ℕ) (n : ℕ) :
    -DividedPresentation.stringWeight C l i (ν + Finsupp.single j n) =
      -DividedPresentation.stringWeight C l i ν + n * C.a i j := by
  unfold DividedPresentation.stringWeight
  rw [Finsupp.sum_add_index' (by simp) (fun a b c => by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  ring

/-- An element of a stage has a property closed under sums that all weight vectors have. -/
lemma piece_induction {k : ℕ} {p : T.Stage k → Prop} (mem : ∀ ν, ∀ v ∈ T.piece k ν, p v)
    (add : ∀ a b, p a → p b → p (a + b)) (v : T.Stage k) : p v :=
  Submodule.iSup_induction _ (motive := p) ((T.iSup_piece k).ge Submodule.mem_top) mem
    (mem 0 0 (zero_mem _)) add

/-- The coroot operator of stage `k + 1`. -/
def coroot (k : ℕ) : Module.End ℚ (T.Stage (k + 1)) :=
  T.e (k + 1) (T.letter k) * T.f k - T.f k * T.e (k + 1) (T.letter k)

lemma coroot_of_mem {k : ℕ} {ν : I →₀ ℕ} {v : T.Stage (k + 1)} (hv : v ∈ T.piece (k + 1) ν) :
    T.coroot k v = ((-DividedPresentation.stringWeight C l (T.letter k) ν : ℤ) : ℚ) • v :=
  T.e_f_self hv

lemma f_mem' {k : ℕ} {ν : I →₀ ℕ} {v : T.Stage (k + 1)} (hv : v ∈ T.piece (k + 1) ν) :
    T.f k v ∈ T.piece (k + 1) (ν - Finsupp.single (T.letter k) 1) := by
  by_cases h : ν (T.letter k) = 0
  · rw [T.f_eq_zero h hv]; exact zero_mem _
  · refine T.f_mem ?_
    rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))]

lemma f_pow_eq_zero {k n : ℕ} {ν : I →₀ ℕ} {v : T.Stage (k + 1)}
    (hn : ν (T.letter k) < n) (hv : v ∈ T.piece (k + 1) ν) : (T.f k ^ n) v = 0 := by
  induction n generalizing ν v with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    by_cases h : ν (T.letter k) = 0
    · rw [T.f_eq_zero h hv, map_zero]
    · refine ih ?_ (T.f_mem' hv)
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega

theorem isIntegrableTriple_stage (k : ℕ) :
    IsIntegrableTriple (T.e (k + 1) (T.letter k)) (T.f k) (T.coroot k) where
  lie_h_e := LinearMap.ext fun v => by
    induction v using T.piece_induction with
    | mem ν v hv =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        T.coroot_of_mem (T.e_mem hv), T.coroot_of_mem hv, map_smul, wt_add, C.a_self, ← sub_smul]
      congr 1
      push_cast
      ring
    | add a b ha hb => simp only [map_add, ha, hb]
  lie_h_f := LinearMap.ext fun v => by
    induction v using T.piece_induction with
    | mem ν v hv =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
      by_cases h : ν (T.letter k) = 0
      · simp [T.f_eq_zero h hv, T.coroot_of_mem hv]
      obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single (T.letter k) 1 :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩
      simp only [T.coroot_of_mem (T.f_mem hv), T.coroot_of_mem hv, map_smul, wt_add, C.a_self,
        ← sub_smul]
      congr 1
      push_cast
      ring
    | add a b ha hb => simp only [map_add, ha, hb]
  lie_e_f := rfl
  e_nilpotent v := by
    induction v using T.piece_induction with
    | mem ν v hv => exact T.e_nilpotent hv
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right m n) hm,
        Module.End.pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩
  f_nilpotent v := by
    induction v using T.piece_induction with
    | mem ν v hv => exact ⟨ν (T.letter k) + 1, T.f_pow_eq_zero (by omega) hv⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right m n) hm,
        Module.End.pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩

/-- The projection from a higher stage. -/
def trans {k n : ℕ} (h : k ≤ n) : T.Stage n →ₗ[ℚ] T.Stage k :=
  Nat.leRec (motive := fun n _ => T.Stage n →ₗ[ℚ] T.Stage k) LinearMap.id
    (fun n _ g => g ∘ₗ T.res n) h

@[simp] lemma trans_refl (k : ℕ) (v : T.Stage k) : T.trans (le_refl k) v = v := by
  rw [trans, Nat.leRec_self]; rfl

lemma trans_succ {k n : ℕ} (h : k ≤ n) (v : T.Stage (n + 1)) :
    T.trans (h.trans (Nat.le_succ n)) v = T.trans h (T.res n v) := by
  simp only [trans]
  rw [Nat.leRec_succ _ _ h]
  rfl

lemma trans_trans {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) (v : T.Stage n) :
    T.trans h (T.trans h' v) = T.trans (h.trans h') v := by
  induction h' with
  | refl => rw [trans_refl]
  | step h'' ih => rw [T.trans_succ h'', ih, ← T.trans_succ (h.trans h'')]

lemma trans_mem {k n : ℕ} (h : k ≤ n) {ν : I →₀ ℕ} {v : T.Stage n} (hv : v ∈ T.piece n ν) :
    T.trans h v ∈ T.piece k ν := by
  induction h with
  | refl => rwa [trans_refl]
  | step h' ih => rw [T.trans_succ h']; exact ih (T.res_mem hv)

lemma trans_e {k n : ℕ} (h : k ≤ n) (j : I) (v : T.Stage n) :
    T.trans h (T.e n j v) = T.e k j (T.trans h v) := by
  induction h with
  | refl => rw [trans_refl, trans_refl]
  | step h' ih => rw [T.trans_succ h', T.trans_succ h', T.res_e, ih]

/-- Projections between stages of one colour commute with their lowering operators. -/
theorem trans_f {a b : ℕ} (hab : a ≤ b) (hc : T.letter a = T.letter b) (v : T.Stage (b + 1)) :
    T.trans (Nat.succ_le_succ hab) (T.f b v) = T.f a (T.trans (Nat.succ_le_succ hab) v) := by
  set φ := T.trans (Nat.succ_le_succ hab)
  induction v using T.piece_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | mem ν v hv =>
    refine f_comm_of_comm_e (T.isIntegrableTriple_stage b) (T.isIntegrableTriple_stage a) φ
      (fun w => by rw [hc]; exact T.trans_e _ _ w) (fun w => ?_) (T.coroot_of_mem hv)
    induction w using T.piece_induction with
    | mem μ w hw => rw [T.coroot_of_mem hw, T.coroot_of_mem (T.trans_mem _ hw), map_smul, hc]
    | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The limit -/

/-- The compatible sequences of height `ν`. -/
def limitPiece (ν : I →₀ ℕ) : Submodule ℚ (∀ k, T.Stage k) where
  carrier := {P | ∀ k, T.res k (P (k + 1)) = P k ∧ P k ∈ T.piece k ν}
  add_mem' hP hQ k := ⟨by simp [(hP k).1, (hQ k).1], add_mem (hP k).2 (hQ k).2⟩
  zero_mem' k := ⟨by simp, zero_mem _⟩
  smul_mem' c P hP k := ⟨by simp [(hP k).1], Submodule.smul_mem _ c (hP k).2⟩

/-- The span of the compatible weight sequences. -/
def limit : Submodule ℚ (∀ k, T.Stage k) := ⨆ ν, T.limitPiece ν

variable {T}

lemma apply_mem {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) (k : ℕ) :
    P k ∈ T.piece k ν :=
  (hP k).2

lemma trans_apply {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) {k n : ℕ}
    (h : k ≤ n) : T.trans h (P n) = P k := by
  induction h with
  | refl => rw [trans_refl]
  | step h' ih => rw [T.trans_succ h', (hP _).1, ih]

lemma mem_limit {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) : P ∈ T.limit :=
  Submodule.mem_iSup_of_mem ν hP

/-- A property of the limit closed under sums that all weight sequences have. -/
lemma limit_induction {p : T.limit → Prop}
    (mem : ∀ ν (P) (hP : P ∈ T.limitPiece ν), p ⟨P, mem_limit hP⟩)
    (add : ∀ a b, p a → p b → p (a + b)) (x : T.limit) : p x := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.iSup_induction' with
  | mem ν P hP => exact mem ν P hP
  | zero => exact mem 0 0 (zero_mem _)
  | add a b _ _ ha hb => exact add _ _ ha hb

variable (T)

/-- The raising operators on sequences. -/
def raise (j : I) : Module.End ℚ (∀ k, T.Stage k) :=
  LinearMap.pi fun k => T.e k j ∘ₗ LinearMap.proj k

open scoped Classical in
/-- The lowering operators on sequences, computed at a later stage of their colour. -/
def lower (j : I) : Module.End ℚ (∀ k, T.Stage k) :=
  LinearMap.pi fun k =>
    if h : ∃ n, k ≤ n ∧ T.letter n = j then
      T.trans ((Nat.find_spec h).1.trans (Nat.le_succ _)) ∘ₗ T.f (Nat.find h) ∘ₗ
        LinearMap.proj (Nat.find h + 1)
    else 0

variable {T}

@[simp] lemma raise_apply (j : I) (P : ∀ k, T.Stage k) (k : ℕ) :
    T.raise j P k = T.e k j (P k) := rfl

lemma lower_eq_zero {j : I} (hj : ∀ n, T.letter n ≠ j) : T.lower j = 0 :=
  LinearMap.ext fun P => funext fun k => by
    simp [lower, show ¬∃ n, k ≤ n ∧ T.letter n = j from fun ⟨n, _, h⟩ => hj n h]

/-- The lowering operator may be computed at any later stage of its colour. -/
lemma lower_apply {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) {j : I} {k n : ℕ}
    (hk : k ≤ n + 1) (hn : T.letter n = j) :
    T.lower j P k = T.trans hk (T.f n (P (n + 1))) := by
  classical
  obtain ⟨m, hm, hmj⟩ := T.recurring n k
  have h : ∃ n, k ≤ n ∧ T.letter n = j := ⟨m, hm, hmj.trans hn⟩
  set n₀ := Nat.find h
  have h₀ := Nat.find_spec h
  have e : T.lower j P k =
      T.trans (h₀.1.trans (Nat.le_succ _)) (T.f n₀ (P (n₀ + 1))) := by
    simp [lower, dif_pos h, n₀]
  rw [e]
  rcases le_total n₀ n with hle | hle
  · rw [← trans_apply hP (Nat.succ_le_succ hle), ← T.trans_f hle (h₀.2.trans hn.symm),
      T.trans_trans]
  · rw [← trans_apply hP (Nat.succ_le_succ hle), ← T.trans_f hle (hn.trans h₀.2.symm),
      T.trans_trans]

lemma raise_mem {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) (j : I) :
    T.raise j P ∈ T.limitPiece (ν + Finsupp.single j 1) := fun k =>
  ⟨by rw [raise_apply, T.res_e, (hP k).1, raise_apply], T.e_mem (hP k).2⟩

lemma lower_mem {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) (j : I) :
    T.lower j P ∈ T.limitPiece (ν - Finsupp.single j 1) := fun k => by
  by_cases hj : ∀ n, T.letter n ≠ j
  · simp [lower_eq_zero hj]
  push Not at hj
  obtain ⟨n₀, rfl⟩ := hj
  obtain ⟨n, hn, hnj⟩ := T.recurring n₀ (k + 1)
  rw [lower_apply hP (hn.trans (Nat.le_succ n)) hnj,
    lower_apply hP ((Nat.le_succ k).trans (hn.trans (Nat.le_succ n))) hnj]
  refine ⟨?_, T.trans_mem _ (hnj ▸ T.f_mem' (apply_mem hP _))⟩
  have := T.trans_trans (Nat.le_succ k) (hn.trans (Nat.le_succ n)) (T.f n (P (n + 1)))
  rwa [T.trans_succ le_rfl, trans_refl] at this

lemma lower_of_eq_zero {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) {j : I}
    (h : ν j = 0) : T.lower j P = 0 := funext fun k => by
  by_cases hj : ∀ n, T.letter n ≠ j
  · simp [lower_eq_zero hj]
  push Not at hj
  obtain ⟨n₀, rfl⟩ := hj
  obtain ⟨n, hn, hnj⟩ := T.recurring n₀ k
  rw [lower_apply hP (hn.trans (Nat.le_succ n)) hnj, T.f_eq_zero (hnj.symm ▸ h) (apply_mem hP _),
    map_zero]
  rfl

/-- A map of sequences that moves weight sequences into the limit preserves the limit. -/
lemma mapsTo_limit {φ : Module.End ℚ (∀ k, T.Stage k)}
    (h : ∀ ν, ∀ P ∈ T.limitPiece ν, φ P ∈ T.limit) : ∀ P ∈ T.limit, φ P ∈ T.limit := fun P hP => by
  induction hP using Submodule.iSup_induction' with
  | mem ν Q hQ => exact h ν Q hQ
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

variable (T)

/-- The raising operators on the limit. -/
def limitE (j : I) : Module.End ℚ T.limit :=
  (T.raise j).restrict (mapsTo_limit fun _ _ hP => mem_limit (raise_mem hP j))

/-- The lowering operators on the limit. -/
def limitF (j : I) : Module.End ℚ T.limit :=
  (T.lower j).restrict (mapsTo_limit fun _ _ hP => mem_limit (lower_mem hP j))

/-- The coroot operators on the limit. -/
def limitH (j : I) : Module.End ℚ T.limit := T.limitE j * T.limitF j - T.limitF j * T.limitE j

variable {T}

lemma limitE_limitF_of_ne {i j : I} (h : i ≠ j) :
    T.limitE i * T.limitF j = T.limitF j * T.limitE i := LinearMap.ext fun x => by
  induction x using limit_induction with
  | add a b ha hb => simp only [map_add, ha, hb]
  | mem ν P hP =>
    refine Subtype.ext (funext fun k => ?_)
    change T.raise i (T.lower j P) k = T.lower j (T.raise i P) k
    by_cases hj : ∀ n, T.letter n ≠ j
    · simp [lower_eq_zero hj]
    push Not at hj
    obtain ⟨n₀, rfl⟩ := hj
    obtain ⟨n, hn, hnj⟩ := T.recurring n₀ k
    rw [raise_apply, lower_apply hP (hn.trans (Nat.le_succ n)) hnj,
      lower_apply (raise_mem hP i) (hn.trans (Nat.le_succ n)) hnj, raise_apply, ← T.trans_e,
      T.e_f_ne (hnj ▸ h)]

lemma limitH_of_mem {j : I} (hj : ∃ n, T.letter n = j) {ν : I →₀ ℕ} {P : ∀ k, T.Stage k}
    (hP : P ∈ T.limitPiece ν) :
    T.limitH j ⟨P, mem_limit hP⟩ =
      ((-DividedPresentation.stringWeight C l j ν : ℤ) : ℚ) • ⟨P, mem_limit hP⟩ := by
  obtain ⟨n₀, rfl⟩ := hj
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨n, hn, hnj⟩ := T.recurring n₀ k
  have hk := hn.trans (Nat.le_succ n)
  change T.raise (T.letter n₀) (T.lower (T.letter n₀) P) k -
    T.lower (T.letter n₀) (T.raise (T.letter n₀) P) k =
      ((-DividedPresentation.stringWeight C l (T.letter n₀) ν : ℤ) : ℚ) • P k
  rw [raise_apply, lower_apply hP hk hnj, lower_apply (raise_mem hP _) hk hnj, raise_apply,
    ← T.trans_e, ← map_sub, ← hnj, T.e_f_self (apply_mem hP _), map_smul, trans_apply hP]

lemma limitF_pow_eq_zero {j : I} {n : ℕ} {ν : I →₀ ℕ} (hn : ν j < n) :
    ∀ (P : ∀ k, T.Stage k) (hP : P ∈ T.limitPiece ν),
      (T.limitF j ^ n) ⟨P, mem_limit hP⟩ = 0 := by
  induction n generalizing ν with
  | zero => omega
  | succ n ih =>
    intro P hP
    rw [pow_succ, Module.End.mul_apply]
    by_cases h : ν j = 0
    · rw [show T.limitF j ⟨P, mem_limit hP⟩ = 0 from Subtype.ext (lower_of_eq_zero hP h), map_zero]
    · exact ih (by simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega) _ (lower_mem hP j)

/-- The operators of a colour of the tower act on the limit by an integrable triple. -/
theorem isIntegrableTriple_limit {i : I} (hi : ∃ n, T.letter n = i) :
    IsIntegrableTriple (T.limitE i) (T.limitF i) (T.limitH i) where
  lie_h_e := LinearMap.ext fun x => by
    induction x using limit_induction with
    | add a b ha hb => simp only [map_add, ha, hb]
    | mem ν P hP =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        limitH_of_mem hi hP, map_smul]
      rw [show T.limitE i ⟨P, mem_limit hP⟩ = ⟨_, mem_limit (raise_mem hP i)⟩ from rfl,
        limitH_of_mem hi (raise_mem hP i), wt_add, C.a_self]
      refine (sub_smul _ _ _).symm.trans ?_
      congr 1
      push_cast
      ring
  lie_h_f := LinearMap.ext fun x => by
    induction x using limit_induction with
    | add a b ha hb => simp only [map_add, ha, hb]
    | mem ν P hP =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        limitH_of_mem hi hP, map_smul]
      by_cases h : ν i = 0
      · rw [show T.limitF i ⟨P, mem_limit hP⟩ = 0 from Subtype.ext (lower_of_eq_zero hP h)]
        simp
      have hν : ν - Finsupp.single i 1 + Finsupp.single i 1 = ν :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))
      rw [show T.limitF i ⟨P, mem_limit hP⟩ = ⟨_, mem_limit (lower_mem hP i)⟩ from rfl,
        limitH_of_mem hi (lower_mem hP i)]
      refine (sub_smul _ _ _).symm.trans ?_
      conv_lhs => enter [1, 2]; rw [← hν, wt_add, C.a_self]
      congr 1
      push_cast
      ring
  lie_e_f := rfl
  e_nilpotent x := by
    induction x using limit_induction with
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right m n) hm,
        Module.End.pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩
    | mem ν P hP =>
      set d := -DividedPresentation.stringWeight C l i ν
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (ν i : ℤ) - d < n :=
        ⟨((ν i : ℤ) - d).toNat + 1, by omega⟩
      refine ⟨n, Subtype.ext (funext fun k => ?_)⟩
      obtain ⟨n₀, rfl⟩ := hi
      obtain ⟨m, hm, hmj⟩ := T.recurring n₀ k
      have hpow : ∀ (r : ℕ) (Q : ∀ k, T.Stage k) (hQ : Q ∈ T.limit),
          ((T.limitE (T.letter n₀) ^ r) ⟨Q, hQ⟩).1 k = (T.e k (T.letter n₀) ^ r) (Q k) := by
        intro r
        induction r with
        | zero => intros; simp
        | succ r ihr =>
          intro Q hQ
          rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
          exact ihr _ _
      have hcomm : ∀ (r : ℕ) (v : T.Stage (m + 1)),
          T.trans (hm.trans (Nat.le_succ m)) ((T.e (m + 1) (T.letter n₀) ^ r) v) =
            (T.e k (T.letter n₀) ^ r) (T.trans (hm.trans (Nat.le_succ m)) v) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr => intro v; simp [pow_succ, ihr, T.trans_e]
      have hmem : ∀ r : ℕ, (T.e (m + 1) (T.letter n₀) ^ r) (P (m + 1)) ∈
          T.piece (m + 1) (ν + Finsupp.single (T.letter n₀) r) := by
        intro r
        induction r with
        | zero => simpa using apply_mem hP _
        | succ r ihr =>
          rw [pow_succ', Module.End.mul_apply, Finsupp.single_add, ← add_assoc]
          exact T.e_mem ihr
      have hw : -DividedPresentation.stringWeight C l (T.letter n₀)
          (ν + Finsupp.single (T.letter n₀) n) = d + n * 2 := by rw [wt_add, C.a_self]
      have key : (T.e (m + 1) (T.letter n₀) ^ n) (P (m + 1)) = 0 := by
        rw [← hmj] at hmem hw hn ⊢
        refine (T.isIntegrableTriple_stage m).eq_zero_of_f_pow (d + n * 2).toNat ?_
          (T.f_pow_eq_zero ?_ (hmem n))
        · rw [T.coroot_of_mem (hmem n), hw]
          congr 1
          clear_value d
          exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ d + (n : ℤ) * 2 by omega)).symm
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
      rw [hpow n P, ← trans_apply hP (hm.trans (Nat.le_succ m)), ← hcomm, key, map_zero]
      rfl
  f_nilpotent x := by
    induction x using limit_induction with
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right m n) hm,
        Module.End.pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩
    | mem ν P hP => exact ⟨ν i + 1, limitF_pow_eq_zero (Nat.lt_succ_self _) P hP⟩

/-- The lowering operators of the limit satisfy the Serre relations. -/
theorem serre_limitF {i j : I} (h : i ≠ j) : C.serre T.limitF i j = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (1 - C.a i j).toNat = a + 1 :=
    ⟨(-C.a i j).toNat, by have := C.a_nonpos h; omega⟩
  by_cases hi : ∀ n, T.letter n ≠ i
  · rw [C.serre_eq_adjoint_pow, ha, show T.limitF i = 0 from LinearMap.ext fun x => Subtype.ext
      (by simp [limitF, lower_eq_zero hi])]
    exact ExpAdjoint.adjoint_zero_pow_apply _ _
  push Not at hi
  have t := isIntegrableTriple_limit (T := T) hi
  set e := T.limitE i
  set f := T.limitF i
  set hh := T.limitH i
  set g := T.limitF j
  have ha' : (a : ℤ) = -C.a i j := by have := C.a_nonpos h; omega
  have hg : ExpAdjoint.adjoint ℚ hh g = (a : ℚ) • g := by
    refine LinearMap.ext fun x => ?_
    induction x using limit_induction with
    | add p q hp hq => simp only [map_add, hp, hq]
    | mem ν P hP =>
      simp only [ExpAdjoint.adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, hh, limitH_of_mem hi hP, map_smul]
      by_cases hν : ν j = 0
      · rw [show g ⟨P, mem_limit hP⟩ = 0 from Subtype.ext (lower_of_eq_zero hP hν)]
        simp
      have hν' : ν - Finsupp.single j 1 + Finsupp.single j 1 = ν :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hν))
      rw [show g ⟨P, mem_limit hP⟩ = ⟨_, mem_limit (lower_mem hP j)⟩ from rfl,
        limitH_of_mem hi (lower_mem hP j)]
      refine (sub_smul _ _ _).symm.trans ?_
      conv_lhs => enter [1, 2]; rw [← hν', wt_add]
      congr 1
      rw [← Int.cast_natCast a, ha']
      push_cast
      ring
  rw [C.serre_eq_adjoint_pow, ha]
  refine LinearMap.ext fun x => ?_
  induction x using limit_induction with
  | add p q hp hq => simp only [map_add, hp, hq]
  | mem ν P hP =>
    exact adjoint_pow_f_apply_eq_zero t (limitE_limitF_of_ne h) hg (limitH_of_mem hi hP)

variable (T)

/-- The action of the positive enveloping algebra on the limit by lowering operators. -/
def action : PositiveEnvelopingAlgebra C →ₐ[ℚ] Module.End ℚ T.limit :=
  PositiveEnvelopingAlgebra.lift T.limitF fun _ _ h => serre_limitF h

variable {T}

lemma word_mem (w : List I) {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν) :
    (T.action (w.map PositiveEnvelopingAlgebra.e).prod ⟨P, mem_limit hP⟩).1 ∈
      T.limitPiece (ν - (w.map (Finsupp.single · 1)).sum) := by
  induction w with
  | nil => simpa using hP
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Module.End.mul_apply]
    rw [add_comm, ← tsub_tsub]
    have := lower_mem ih i
    simpa [action, limitF] using this

/-- A weight sequence is zero once every word of its content sends it to zero at the bottom. -/
lemma eq_zero_of_forall_word {ν : I →₀ ℕ} {P : ∀ k, T.Stage k} (hP : P ∈ T.limitPiece ν)
    (h : ∀ w : List I, (w.map (Finsupp.single · 1)).sum = ν →
      (T.action (w.map PositiveEnvelopingAlgebra.e).prod ⟨P, mem_limit hP⟩).1 0 = 0) : P = 0 := by
  induction hd : ν.sum (fun _ n => n) using Nat.strong_induction_on generalizing ν P with
  | _ d ih =>
    have h0 : P 0 = 0 := by
      rcases eq_or_ne ν 0 with rfl | hν
      · simpa using h [] rfl
      · simpa [T.piece_zero_eq_bot hν] using apply_mem hP 0
    have hF : ∀ j, T.lower j P = 0 := fun j => by
      by_cases hj : ν j = 0
      · exact lower_of_eq_zero hP hj
      have hν : ν - Finsupp.single j 1 + Finsupp.single j 1 = ν :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
      refine ih _ ?_ (lower_mem hP j) (fun w hw => ?_) rfl
      · rw [← hd]
        conv_rhs => rw [← hν]
        rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
          Finsupp.sum_single_index rfl]
        omega
      · have := h (w ++ [j]) (by simp [hw, hν])
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_singleton, map_mul, Module.End.mul_apply, action,
          PositiveEnvelopingAlgebra.lift_e] at this
        exact this
    refine funext fun k => ?_
    induction k with
    | zero => exact h0
    | succ k ihk =>
      refine T.eq_zero (apply_mem hP _) ?_ ((hP k).1.trans ihk)
      rw [← T.trans_refl (k + 1) (T.f k (P (k + 1))), ← lower_apply hP le_rfl rfl, hF]
      rfl

variable (T)

/-- A weight sequence, seen through the words of its content. -/
def pairing (ν : I →₀ ℕ) :
    T.limitPiece ν →ₗ[ℚ] PositiveEnvelopingAlgebra.weightPiece C ν →ₗ[ℚ] T.piece 0 0 :=
  LinearMap.mk₂ ℚ
    (fun P u => ⟨(T.action u.1 ⟨P.1, mem_limit P.2⟩).1 0, by
      refine Submodule.span_induction (p := fun u _ =>
        (T.action u ⟨P.1, mem_limit P.2⟩).1 0 ∈ T.piece 0 0) ?_ (by simp)
        (fun a b _ _ ha hb => by simpa using add_mem ha hb)
        (fun c a _ ha => by simpa using Submodule.smul_mem _ c ha) u.2
      rintro _ ⟨w, hw, rfl⟩
      have := apply_mem (word_mem w P.2) 0
      rwa [show (w.map (Finsupp.single · 1)).sum = ν from hw, tsub_self] at this⟩)
    (fun P Q u => Subtype.ext (by
      change (T.action u.1 (⟨P.1, mem_limit P.2⟩ + ⟨Q.1, mem_limit Q.2⟩)).1 0 = _
      rw [map_add]; rfl))
    (fun c P u => Subtype.ext (by
      change (T.action u.1 (c • ⟨P.1, mem_limit P.2⟩)).1 0 = _
      rw [map_smul]; rfl))
    (fun P u v => Subtype.ext (by simp))
    (fun c P u => Subtype.ext (by simp))

lemma pairing_injective (ν : I →₀ ℕ) : Function.Injective (T.pairing ν) :=
  (injective_iff_map_eq_zero _).2 fun P hP => Subtype.ext <| eq_zero_of_forall_word P.2 fun w hw =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩⟩)

/-- Every weight vector of a stage extends to a compatible sequence. -/
lemma exists_limitPiece_apply_eq {k : ℕ} {ν : I →₀ ℕ} {v : T.Stage k} (hv : v ∈ T.piece k ν) :
    ∃ P ∈ T.limitPiece ν, P k = v := by
  choose g hg hres using @T.res_surjective
  let Q : ∀ n, k ≤ n → {w : T.Stage n // w ∈ T.piece n ν} := fun n h =>
    Nat.leRec (motive := fun n _ => {w : T.Stage n // w ∈ T.piece n ν}) ⟨v, hv⟩
      (fun n _ w => ⟨g w.2, hg w.2⟩) h
  have hsucc : ∀ n (h : k ≤ n), T.res n (Q (n + 1) (h.trans (Nat.le_succ n))).1 = (Q n h).1 :=
    fun n h => by simp only [Q]; rw [Nat.leRec_succ _ _ h]; exact hres _
  have htrans : ∀ m n (hm : k ≤ m) (h : m ≤ n),
      T.trans h (Q n (hm.trans h)).1 = (Q m hm).1 := fun m n hm h => by
    induction h with
    | refl => exact T.trans_refl _ _
    | step h' ih => rw [T.trans_succ h', hsucc _ (hm.trans h'), ih]
  refine ⟨fun n => T.trans (le_max_left n k) (Q (max n k) (le_max_right n k)).1, fun n => ⟨?_, ?_⟩,
    ?_⟩
  · have hle : max n k ≤ max (n + 1) k := max_le_max (Nat.le_succ n) le_rfl
    have h1 := T.trans_trans (Nat.le_succ n) (le_max_left (n + 1) k)
      (Q _ (le_max_right (n + 1) k)).1
    rw [T.trans_succ le_rfl, trans_refl] at h1
    beta_reduce
    rw [h1, ← htrans _ _ (le_max_right n k) hle, T.trans_trans]
  · exact T.trans_mem _ (Q _ _).2
  · have h1 := htrans k (max k k) le_rfl (le_max_left k k)
    simp only [Q] at h1 ⊢
    rw [h1, Nat.leRec_self]

instance finite_piece_zero : Module.Finite ℚ (T.piece 0 0) := by
  obtain ⟨v₀, hv₀⟩ := T.piece_zero_le
  exact Submodule.finiteDimensional_of_le hv₀

/-- A weight space of the tower is finite-dimensional and no larger than that of the positive
enveloping algebra. -/
theorem finrank_piece_le (k : ℕ) (ν : I →₀ ℕ) :
    Module.Finite ℚ (T.piece k ν) ∧ Module.finrank ℚ (T.piece k ν) ≤
      Module.finrank ℚ (PositiveEnvelopingAlgebra.weightPiece C ν) := by
  have hfin : Module.Finite ℚ (T.limitPiece ν) :=
    Module.Finite.of_injective _ (T.pairing_injective ν)
  let p : T.limitPiece ν →ₗ[ℚ] T.piece k ν :=
    LinearMap.codRestrict _ (LinearMap.proj k ∘ₗ (T.limitPiece ν).subtype) fun P =>
      apply_mem P.2 k
  have hp : Function.Surjective p := fun v => by
    obtain ⟨P, hP, e⟩ := T.exists_limitPiece_apply_eq v.2
    exact ⟨⟨P, hP⟩, Subtype.ext e⟩
  refine ⟨Module.Finite.of_surjective p hp, ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective (T.pairing_injective ν)).trans' ?_ |>.trans ?_
  · exact (LinearMap.range_eq_top.2 hp ▸ p.finrank_range_le).trans_eq' (by rw [finrank_top])
  · rw [Module.finrank_linearMap]
    obtain ⟨v₀, hv₀⟩ := T.piece_zero_le
    have h1 : Module.finrank ℚ (T.piece 0 0) ≤ 1 :=
      (Submodule.finrank_mono hv₀).trans ((finrank_span_le_card _).trans (by simp))
    exact (Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)

end LoweringTower

end Canon

end
