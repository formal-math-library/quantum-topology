/-
The ℓ-th power of an entry of a reflection matrix up to heavier terms.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.PowerModel
import Canon.Lemmas.ShortProofs.QuiverFinite.ArrowExchange

/-!
# `ℓ`-th powers of the entries of a reflection matrix

`C_ij` is a power of `q` times `A_ij ^ ℓ` up to words of length `ℓ` heavier than it.  So when
`C_ij` is a scalar, `A_ij ^ ℓ` is a combination of shorter and heavier words.

* `ShortProofs.QuiverFinite.pow_mem_higher_reflection`: that statement.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

namespace ShortProofs.QuiverFinite

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ}

variable (q) in
/-- The product of the plane generators along a word. -/
def planeWord (l : List (Fin N)) : PlaneAlgebra q N := (l.map fun a => planeGen q N 0 a).prod

theorem planeWord_mem_planeDeg (l : List (Fin N)) : planeWord q l ∈ planeDeg q l.length := by
  induction l with
  | nil => exact one_mem_planeDeg q
  | cons a l ih =>
    rw [planeWord, List.map_cons, List.prod_cons]
    exact gen_mul_mem_planeDeg q a ih

/-- The coordinates of a word live on its multiplicities. -/
theorem planeCoord_planeWord (l : List (Fin N)) :
    ∃ r : k, planeCoord q (planeWord q l) = Finsupp.single (fun a => l.count a) r := by
  induction l with
  | nil => exact ⟨1, by simp [planeWord, planeCoord_one, Pi.zero_def]⟩
  | cons a l ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * (q : k) ^ degAbove (fun b => l.count b) a, ?_⟩
    rw [planeWord, List.map_cons, List.prod_cons, planeCoord_gen_mul]
    show planeOp q a (planeCoord q (planeWord q l)) = _
    rw [hr, planeOp_single]
    congr 1
    funext b
    rcases eq_or_ne b a with rfl | h <;> simp [*, Ne.symm]

/-- `Ψ'_ej (z_l p)`. -/
theorem planePsiInv_gen_mul (e j l : Fin N) (p : PlaneAlgebra q N) :
    planePsiInv q N true e j (planeGen q N 0 l * p) =
      glRDiag q j l • (planeGen q N 0 l * planePsiInv q N true e j p) +
        glROff q l j • (planeGen q N 0 j * planePsiInv q N true e l p) := by
  have h := congrFun (congrFun (planePsiInv_cross (q := q) (N := N)) (e, (0 : Fin 1))) (j, l)
  rw [legOne_mul_legTwo_apply, mul_rMat_apply, legTwo_mul_legOne_apply, legTwo_mul_legOne_apply]
    at h
  exact LinearMap.congr_fun h p

/-- `Ψ'_ej` of a word is a combination of the words `l'` with `l' + e = l + j`, and `j ≤ e`. -/
theorem planePsiInv_planeWord (l : List (Fin N)) (e j : Fin N) :
    planePsiInv q N true e j (planeWord q l) ∈ Submodule.span k
      {p | ∃ l' : List (Fin N), j ≤ e ∧ (e :: l').Perm (j :: l) ∧ planeWord q l' = p} := by
  induction l generalizing e j with
  | nil =>
    simp only [planeWord, List.map_nil, List.prod_nil, planePsiInv_one, Matrix.one_apply]
    split_ifs with h
    · subst h
      exact Submodule.subset_span ⟨[], le_rfl, List.Perm.refl _, rfl⟩
    · exact zero_mem _
  | cons a l ih =>
    rw [planeWord, List.map_cons, List.prod_cons]
    show planePsiInv q N true e j (planeGen q N 0 a * planeWord q l) ∈ _
    rw [planePsiInv_gen_mul]
    refine add_mem (Submodule.smul_mem _ _ ?_) ?_
    · refine (show (Submodule.span k _).map (LinearMap.mulLeft k (planeGen q N 0 a)) ≤ _ from ?_)
        ⟨_, ih e j, rfl⟩
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l', hje, hp, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a :: l', hje,
        (List.Perm.swap a e l').trans ((hp.cons a).trans (List.Perm.swap j a l)), rfl⟩
    · by_cases hja : j < a
      · refine Submodule.smul_mem _ _ ?_
        refine (show (Submodule.span k _).map (LinearMap.mulLeft k (planeGen q N 0 j)) ≤ _ from ?_)
          ⟨_, ih e a, rfl⟩
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨l', hae, hp, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨j :: l', hja.le.trans hae,
          (List.Perm.swap j e l').trans (hp.cons j), rfl⟩
      · rw [glROff, if_neg hja, zero_smul]
        exact zero_mem _

/-- `Ψ'_jj` of a pure power. -/
theorem planePsiInv_pow (i j : Fin N) (n : ℕ) :
    planePsiInv q N true j j (planeGen q N 0 i ^ n) =
      glRDiag q j i ^ n • planeGen q N 0 i ^ n := by
  induction n with
  | zero => simp [planePsiInv_one]
  | succ n ih =>
    rw [pow_succ' (planeGen q N 0 i), planePsiInv_gen_mul, ih, mul_smul_comm, smul_smul,
      ← pow_succ', ← pow_succ']
    by_cases hji : j < i
    · have h := planePsiInv_planeWord (q := q) (List.replicate n i) j i
      rw [planeWord, List.map_replicate, List.prod_replicate] at h
      have h0 : planePsiInv q N true j i (planeGen q N 0 i ^ n) = 0 := by
        refine (Submodule.mem_bot k).1 (Submodule.span_le.2 ?_ h)
        rintro _ ⟨_, hle, -⟩
        exact absurd hle hji.not_ge
      rw [h0, mul_zero, smul_zero, add_zero]
    · rw [glROff, if_neg hji, zero_smul, add_zero]

theorem loopWeight_le {b j e : Fin N} (h : j ≤ e) : loopWeight (b, j) ≤ loopWeight (b, e) := by
  simp only [loopWeight]
  have h' : (j : ℕ) ≤ e := h
  gcongr

theorem loopWeight_lt {j e : Fin N} (h : j < e) : loopWeight (j, j) < loopWeight (e, j) := by
  simp only [loopWeight]
  have h' : (j : ℕ) + 1 ≤ e := h
  have hN : 1 ≤ N * N := Nat.mul_pos (Fin.pos j) (Fin.pos j)
  nlinarith [Nat.mul_le_mul hN h', Nat.mul_le_mul_right (j : ℕ) h']

variable {B : Type*} [Ring B] [Algebra k B] (A : Matrix (Fin N) (Fin N) B)

variable (q) in
/-- The tensors of words whose second factor is heavier than the first read in column `j`, or as
heavy while the first has a letter other than `i`. -/
def heavierTensors (i j : Fin N) (n : ℕ) : Submodule k (PlaneAlgebra q N ⊗[k] B) :=
  Submodule.span k {t | ∃ (lz : List (Fin N)) (lw : List (Fin N × Fin N)),
    lz.length = n ∧ lw.length = n ∧
      ((lz.map fun a => loopWeight (a, j)).sum < (lw.map loopWeight).sum ∨
        ((lz.map fun a => loopWeight (a, j)).sum = (lw.map loopWeight).sum ∧ ∃ a ∈ lz, a ≠ i)) ∧
      planeWord q lz ⊗ₜ[k] (lw.map fun u => A u.1 u.2).prod = t}

/-- One term of the row applied to the tensor of two words. -/
theorem term_mem_heavierTensors (i j e b : Fin N) {lz : List (Fin N)}
    {lw : List (Fin N × Fin N)} (hlen : lz.length = lw.length)
    (hle : (lz.map fun a => loopWeight (a, j)).sum ≤ (lw.map loopWeight).sum)
    (h : j < e ∨ (lz.map fun a => loopWeight (a, j)).sum < (lw.map loopWeight).sum ∨
      (∃ a ∈ lz, a ≠ i) ∨ b ≠ i) :
    (planePsiInv q N true e j (planeWord q lz) * planeGen q N 0 b) ⊗ₜ[k]
        (A b e * (lw.map fun u => A u.1 u.2).prod) ∈ heavierTensors q A i j (lw.length + 1) := by
  generalize hx : A b e * (lw.map fun u => A u.1 u.2).prod = x
  let f : PlaneAlgebra q N →ₗ[k] PlaneAlgebra q N ⊗[k] B :=
    ((TensorProduct.mk k _ B).flip x).comp (LinearMap.mulRight k (planeGen q N 0 b))
  refine (show (Submodule.span k _).map f ≤ _ from ?_) ⟨_, planePsiInv_planeWord lz e j, rfl⟩
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l', hje, hp, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨l' ++ [b], (b, e) :: lw, ?_, rfl, ?_, ?_⟩
  · have := hp.length_eq
    simp at this ⊢
    omega
  · have hsum := (hp.map fun a => loopWeight (a, j)).sum_eq
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_nil,
      List.sum_nil, add_zero] at hsum ⊢
    have h₁ := loopWeight_le (b := b) hje
    rcases hje.lt_or_eq with hlt | rfl
    · have := loopWeight_lt hlt
      left
      omega
    · rcases h with hlt | hlt | ⟨a, ha, hne⟩ | hb
      · exact absurd hlt (lt_irrefl _)
      · left; omega
      · rcases hle.lt_or_eq with hlt | heq
        · left; omega
        · exact .inr ⟨by omega, a, List.mem_append_left _ (hp.cons_inv.mem_iff.2 ha), hne⟩
      · rcases hle.lt_or_eq with hlt | heq
        · left; omega
        · exact .inr ⟨by omega, b, List.mem_append_right _ (List.mem_singleton_self b), hb⟩
  · simp [f, planeWord, List.map_append, List.prod_append, ← hx]

/-- `w_j ^ n` at `1 ⊗ 1` is `z_i ^ n ⊗ A_ij ^ n` up to a non-zero scalar and heavier tensors. -/
theorem exists_modelRow_pow_sub_mem (i j : Fin N) (n : ℕ) :
    ∃ r : k, r ≠ 0 ∧ (modelRow (q := q) false A 0 j ^ n) (1 ⊗ₜ 1) -
      r • ((planeGen q N 0 i ^ n) ⊗ₜ[k] (A i j ^ n)) ∈ heavierTensors q A i j n := by
  induction n with
  | zero =>
    exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := ih
    have hd : glRDiag q j i ≠ 0 := by unfold glRDiag; split_ifs <;> simp
    refine ⟨(q : k) ^ n * glRDiag q j i ^ n * r,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ q.ne_zero) (pow_ne_zero _ hd)) hr, ?_⟩
    have hW : ∀ t ∈ heavierTensors q A i j n,
        modelRow (q := q) false A 0 j t ∈ heavierTensors q A i j (n + 1) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨lz, lw, hz, hw, hc, rfl⟩ := ht
        rw [modelRow_tmul false A j (hz ▸ planeWord_mem_planeDeg lz)]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _
          fun b _ => hw ▸ term_mem_heavierTensors A i j e b (hz.trans hw.symm) ?_ ?_)
        · rcases hc with h | ⟨h, -⟩ <;> omega
        · rcases hc with h | ⟨-, h⟩
          exacts [.inr (.inl h), .inr (.inr (.inl h))]
      | zero => simp
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul c t _ ht => rw [map_smul]; exact Submodule.smul_mem _ c ht
    have hword : planeWord q (List.replicate n i) = planeGen q N 0 i ^ n := by
      simp [planeWord]
    have hmain : modelRow (q := q) false A 0 j ((planeGen q N 0 i ^ n) ⊗ₜ[k] (A i j ^ n)) -
        ((q : k) ^ n * glRDiag q j i ^ n) • ((planeGen q N 0 i ^ (n + 1)) ⊗ₜ[k] (A i j ^ (n + 1))) ∈
        heavierTensors q A i j (n + 1) := by
      have hdeg : planeGen q N 0 i ^ n ∈ planeDeg q n := by
        simpa [hword] using planeWord_mem_planeDeg (q := q) (List.replicate n i)
      rw [modelRow_tmul false A j hdeg, if_neg Bool.false_ne_true, mul_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have hterm : ∀ e b, (j < e ∨ b ≠ i) →
          (planePsiInv q N true e j (planeGen q N 0 i ^ n) * planeGen q N 0 b) ⊗ₜ[k]
            (A b e * A i j ^ n) ∈ heavierTensors q A i j (n + 1) := fun e b hb => by
        have := term_mem_heavierTensors (q := q) A i j e b (lz := List.replicate n i)
          (lw := List.replicate n (i, j)) (by simp) (by simp)
          (hb.elim .inl fun h => .inr (.inr (.inr h)))
        simpa [hword] using this
      have hzero : ∀ e, e < j →
          planePsiInv q N true e j (planeGen q N 0 i ^ n) = 0 := fun e he => by
        have hmem := planePsiInv_planeWord (q := q) (List.replicate n i) e j
        rw [hword] at hmem
        refine (Submodule.mem_bot k).1 (Submodule.span_le.2 ?_ hmem)
        rintro _ ⟨_, hle, -⟩
        exact absurd hle he.not_ge
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), planePsiInv_pow, smul_mul_assoc,
        ← pow_succ, ← pow_succ', ← TensorProduct.smul_tmul', add_assoc, add_sub_cancel_left]
      refine add_mem (Submodule.sum_mem _ fun b hb => ?_) (Submodule.sum_mem _ fun e he =>
        Submodule.sum_mem _ fun b _ => ?_)
      · have := hterm j b (.inr (Finset.ne_of_mem_erase hb))
        rwa [planePsiInv_pow] at this
      · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase he) with hlt | hgt
        · rw [hzero e hlt, zero_mul, zero_tmul]
          exact zero_mem _
        · exact hterm e b (.inl hgt)
    have e : (modelRow (q := q) false A 0 j ^ (n + 1)) (1 ⊗ₜ 1) -
        ((q : k) ^ n * glRDiag q j i ^ n * r) •
          ((planeGen q N 0 i ^ (n + 1)) ⊗ₜ[k] (A i j ^ (n + 1))) =
        modelRow (q := q) false A 0 j ((modelRow (q := q) false A 0 j ^ n) (1 ⊗ₜ 1) -
          r • ((planeGen q N 0 i ^ n) ⊗ₜ[k] (A i j ^ n))) +
        r • (modelRow (q := q) false A 0 j ((planeGen q N 0 i ^ n) ⊗ₜ[k] (A i j ^ n)) -
          ((q : k) ^ n * glRDiag q j i ^ n) •
            ((planeGen q N 0 i ^ (n + 1)) ⊗ₜ[k] (A i j ^ (n + 1)))) := by
      rw [map_sub, map_smul, pow_succ' (modelRow (q := q) false A 0 j), Module.End.mul_apply,
        smul_sub, smul_smul, mul_comm r]
      abel
    rw [e]
    exact add_mem (hW _ h) (Submodule.smul_mem _ r hmain)

variable {C : Type*} [CommRing C] [Algebra C B] [Algebra k C] [IsScalarTower k C B]

/-- **The `ℓ`-th power of an entry** is shorter or heavier where `C` takes scalar values. -/
theorem pow_mem_higher_reflection (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B) (hf : (reflGen q N).map f = A) (i j : Fin N) {c : C}
    (hc : f (reflectionCoeff q N ℓ i j) = algebraMap C B c) :
    A i j ^ ℓ ∈ higher C (fun u => A u.1 u.2) loopWeight ℓ (ℓ * loopWeight (i, j)) := by
  obtain ⟨r, hr, h⟩ := exists_modelRow_pow_sub_mem (q := q) A i j ℓ
  let ev : PlaneAlgebra q N ⊗[k] B →ₗ[k] B :=
    (Finsupp.lapply (Pi.single i ℓ)).comp (planeTensorEquiv q N B).toLinearMap
  set H := higher C (fun u => A u.1 u.2) loopWeight ℓ (ℓ * loopWeight (i, j))
  have hH : ∀ t ∈ heavierTensors q A i j ℓ, ev t ∈ H := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨lz, lw, hlz, hlw, hc, rfl⟩ := ht
      obtain ⟨s, hs⟩ := planeCoord_planeWord (q := q) lz
      simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        planeTensorEquiv_tmul, hs, Finsupp.single_apply]
      split_ifs with hcount
      · refine smul_mem_higher s (prod_mem_higher (.inr ⟨hlw, ?_⟩))
        have hall : ∀ a ∈ lz, a = i := fun a ha => by
          by_contra hne
          have := congrFun hcount a
          rw [Pi.single_eq_of_ne hne] at this
          exact List.not_mem_of_count_eq_zero this ha
        have hΦ : (lz.map fun a => loopWeight (a, j)).sum = ℓ * loopWeight (i, j) := by
          rw [List.eq_replicate_iff.2 ⟨hlz, hall⟩]
          simp
        rcases hc with h | ⟨-, a, ha, hne⟩
        · omega
        · exact absurd (hall a ha) hne
      · simp
    | zero => simp
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul a t _ ht => rw [map_smul]; exact smul_mem_higher a ht
  have hcoeff : ev ((modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1)) = algebraMap C B c := by
    rw [← hf, modelRow_pow_one hq hℓ hℓ1 f j, ← hc, map_sum, Finset.sum_eq_single i]
    · simp [ev, planeTensorEquiv_gen_pow]
    · intro m _ hm
      simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_coe, planeTensorEquiv_gen_pow,
        Finsupp.lapply_apply]
      refine Finsupp.single_eq_of_ne fun h => hm ?_
      by_contra hne
      have := congrFun h m
      simp [Pi.single_eq_of_ne hne] at this
      omega
    · simp
  have hmem := hH _ h
  rw [map_sub, map_smul, hcoeff] at hmem
  have hval : ev ((planeGen q N 0 i ^ ℓ) ⊗ₜ[k] (A i j ^ ℓ)) = A i j ^ ℓ := by
    simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      planeTensorEquiv_gen_pow, Finsupp.single_eq_same]
  rw [hval] at hmem
  have := smul_mem_higher r⁻¹ (sub_mem
    (algebraMap_mem_higher (x := fun u : Fin N × Fin N => A u.1 u.2) (g := loopWeight)
      (W := ℓ * loopWeight (i, j)) hℓ.pos c) hmem)
  rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hr, one_smul] at this

end ShortProofs.QuiverFinite

end
