import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Growth
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Purity
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Top
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AlgebraTower

/-!
# Algebras over a threaded commutative domain

Let a commutative domain `C` and an algebra `A` have bases indexed by the standard elements of a
shape of dimension `d` (pure, as `C` is a domain), with monomial leading products. Let `C` act on
`A` on the left through a homomorphism, whose image need not be central, that sends the member at
`s` to a non-zero multiple of the member at `N • s`, up to lower weight.
Non-zero elements of `C` are negligible on no face of full rank, by counting. Members of
`A` at the residues modulo `N` of a face are independent over `C` modulo negligible elements, and
no family of more than `N ^ d` elements is independent, as standard elements grow with exponent
`d`. So nothing non-zero is negligible: `A` is a domain of rank `N ^ d` over `C`.

## Main results

* `Canon.StandardFaces.Data.noZeroDivisors_of_threading`
* `Canon.StandardFaces.Data.rank_of_threading`
-/

noncomputable section

open Finset

namespace Canon.StandardFaces

/-- A geometric sequence bounded by a polynomial times another has no larger ratio. -/
theorem le_of_pow_le_mul_pow {r P K d : ℕ} (hP : 0 < P)
    (h : ∀ n, r ^ n ≤ K * (n + 1) ^ d * P ^ n) : r ≤ P := by
  by_contra! hlt
  have hbern : ∀ m, (P + m) * P ^ m ≤ P * (P + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (P + (m + 1)) * P ^ (m + 1) = (P + m + 1) * P * P ^ m := by ring
        _ ≤ (P + m) * (P + 1) * P ^ m := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (P + 1) * ((P + m) * P ^ m) := by ring
        _ ≤ (P + 1) * (P * (P + 1) ^ m) := Nat.mul_le_mul_left _ ih
        _ = P * (P + 1) ^ (m + 1) := by ring
  set M := K * P ^ (d + 1) * (d + 1) ^ d with hM
  have h1 : (P + M) ^ (d + 1) * P ^ ((d + 1) * M) ≤
      P ^ (d + 1) * (K * ((d + 1) * M + 1) ^ d) * P ^ ((d + 1) * M) := by
    calc (P + M) ^ (d + 1) * P ^ ((d + 1) * M) = ((P + M) * P ^ M) ^ (d + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm M]
      _ ≤ (P * (P + 1) ^ M) ^ (d + 1) := Nat.pow_le_pow_left (hbern M) _
      _ ≤ (P * r ^ M) ^ (d + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt _)) _
      _ = P ^ (d + 1) * r ^ ((d + 1) * M) := by rw [mul_pow, ← pow_mul, mul_comm M]
      _ ≤ P ^ (d + 1) * (K * ((d + 1) * M + 1) ^ d * P ^ ((d + 1) * M)) :=
          Nat.mul_le_mul_left _ (h _)
      _ = P ^ (d + 1) * (K * ((d + 1) * M + 1) ^ d) * P ^ ((d + 1) * M) := by ring
  have h2 : (M + 1) * (M + 1) ^ d ≤ M * (M + 1) ^ d :=
    calc (M + 1) * (M + 1) ^ d = (M + 1) ^ (d + 1) := by ring
      _ ≤ (P + M) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ P ^ (d + 1) * (K * ((d + 1) * M + 1) ^ d) :=
          Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hP)
      _ ≤ P ^ (d + 1) * (K * ((d + 1) ^ d * (M + 1) ^ d)) := by
          rw [← mul_pow]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by nlinarith) _))
      _ = M * (M + 1) ^ d := by rw [hM]; ring
  exact absurd (Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (Nat.succ_pos M)))
    (Nat.not_succ_le_self M)

variable {ι : Type*} {S : Shape ι} {k : Type*} [Field k]

namespace Data

/-- Independent elements of bounded degree are at most as many as standard elements of bounded
weight. -/
theorem card_le_of_linearIndependent {A : Type*} [Ring A] [Algebra k A] (D : Data S k A)
    {T : Finset S.L} {W : ℕ} (hT : ∀ s : S.L, S.weight s ≤ W → s ∈ T) {σ : Type*} [Fintype σ]
    {v : σ → A} (hv : LinearIndependent k v) (hW : ∀ i, D.deg (v i) ≤ W) :
    Fintype.card σ ≤ T.card := by
  classical
  have hmem : Set.range v ≤ Submodule.span k ((T.image D.basis : Finset A) : Set A) := by
    rintro _ ⟨i, rfl⟩
    rw [coe_image, SetLike.mem_coe, D.basis.mem_span_image]
    intro s hs
    exact hT s (by exact_mod_cast (D.le_deg (Finsupp.mem_support_iff.1 hs)).trans (hW i))
  have h := linearIndependent_le_span' v hv _ hmem
  simp only [Cardinal.mk_fintype, Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] at h
  exact h.trans card_image_le

variable [Finite ι] {C : Type*} [CommRing C] [IsDomain C] [Algebra k C] (DC : Data S k C)
  {F : Finset (ι → ℕ)} (hF : S.IsFace F) (hd : Shape.rank F = S.dim)

include hd in
/-- In a commutative domain only zero is negligible on a face of full rank. -/
theorem not_negligible_of_isDomain {a : C} (ha : a ≠ 0) : ¬ DC.Negligible hF a := by
  classical
  intro hneg
  obtain ⟨K, hK⟩ := S.exists_card_le_pow_dim
  obtain ⟨za, -, hza⟩ := DC.exists_weight_eq_deg ha
  set w := S.weight (∑ g ∈ F, g) with hw
  set m := K * (w + S.weight za + 1) ^ S.dim + 1 with hm
  obtain ⟨T, hTc, hT⟩ := hF.1.exists_finset_weight_le m
  -- polynomials in `a` with coefficients supported on the face vanish only trivially
  have hpoly : ∀ n, ∀ p : Fin n → C, (∀ j, ∀ s, DC.basis.repr (p j) s ≠ 0 → s ∈ T) →
      ∑ j : Fin n, a ^ (j : ℕ) * p j = 0 → p = 0 := by
    intro n
    induction n with
    | zero => exact fun p _ _ => funext fun j => j.elim0
    | succ n ih =>
      intro p hp h0
      rw [Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        ← mul_sum] at h0
      have hp0 : p 0 = 0 := by
        by_contra hne
        obtain ⟨z, hz, hzd⟩ := DC.exists_weight_eq_deg hne
        refine InFace.not_negligible (hF := hF) ⟨z, (hT z (hp 0 z hz)).1, hz, hzd⟩ ?_
        rw [eq_neg_of_add_eq_zero_left h0, ← mul_neg]
        exact Negligible.mul_right hF hd hneg _
      rw [hp0, zero_add] at h0
      have h := ih (fun j => p j.succ) (fun j => hp j.succ)
        ((mul_eq_zero.1 h0).resolve_left ha)
      funext j
      exact Fin.cases hp0 (fun j => congrFun h j) j
  have hind : LinearIndependent k fun x : Fin m × T => a ^ (x.1 : ℕ) * DC.basis x.2 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨j, s⟩
    have hp := hpoly m (fun j => ∑ s : T, g (j, s) • DC.basis s) (fun j z hz => ?_) ?_
    · have h : ∑ s : T, g (j, s) • DC.basis s = 0 := congrFun hp j
      exact Fintype.linearIndependent_iff.1
        (DC.basis.linearIndependent.comp _ Subtype.val_injective) (fun s => g (j, s)) h s
    · by_contra hzT
      refine hz ?_
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, DC.basis.repr_self,
        Finsupp.smul_apply, smul_eq_mul]
      exact sum_eq_zero fun s _ => by
        rw [Finsupp.single_apply, if_neg fun e : (s : S.L) = z => hzT (e.symm ▸ s.2 :), mul_zero]
    · rw [← hg, Fintype.sum_prod_type]
      simp only [mul_sum, mul_smul_comm]
  obtain ⟨U, hUc, hU⟩ := hK (m * w + m * S.weight za)
  have h1 := DC.card_le_of_linearIndependent hU hind fun x => by
    refine (DC.deg_mul_le _ _).trans ?_
    have hpow : ∀ n : ℕ, DC.deg (a ^ n) ≤ ((n * S.weight za : ℕ) : WithBot ℕ) := by
      intro n
      induction n with
      | zero => simp [DC.deg_one]
      | succ n ih =>
        rw [pow_succ, Nat.succ_mul, Nat.cast_add]
        exact (DC.deg_mul_le _ _).trans (add_le_add ih hza.le)
    refine (add_le_add (hpow x.1) (DC.deg_basis x.2).le).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, add_comm (m * w)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ x.1.isLt.le) (hT x.2 x.2.2).2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hTc, hd] at h1
  have h2 : (m * w + m * S.weight za + 1) ^ S.dim ≤
      (w + S.weight za + 1) ^ S.dim * (m + 1) ^ S.dim := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h3 := (h1.trans hUc).trans (Nat.mul_le_mul_left K h2)
  rw [← mul_assoc] at h3
  have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (Nat.succ_pos m))
  omega

variable {A : Type*} [Ring A] [Algebra k A] [Module C A] [IsScalarTower k C A]
  [IsScalarTower C A A]
  (DA : Data S k A) (N : ℕ) [NeZero N]

/-- The structure map `c ↦ c • 1`, whose image need not be central, sends a basis member to a
non-zero multiple of the member at `N` times its exponent, up to lower weight. -/
def IsThreading : Prop :=
  ∀ s : S.L, ∃ u : k, u ≠ 0 ∧
    DA.deg ((RingHom.smulOneHom : C →+* A) (DC.basis s) -
        u • DA.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2⟩) <
      ((N * S.weight s : ℕ) : WithBot ℕ)

variable {DC DA N} (hthr : IsThreading DC DA N)

include hthr

omit [Finite ι] [IsDomain C] [NeZero N] in
/-- The expansion of a threaded element at weights from `N` times its own on. -/
theorem exists_repr_algebraMap : ∃ u : S.L → k, (∀ s, u s ≠ 0) ∧ ∀ (c : C) (z : S.L),
    (∀ t, DC.basis.repr c t ≠ 0 → N * S.weight t ≤ S.weight z) →
    DA.basis.repr ((RingHom.smulOneHom : C →+* A) c) z = ∑ t ∈ (DC.basis.repr c).support,
      open scoped Classical in if (z : ι → ℕ) = N • (t : ι → ℕ) then DC.basis.repr c t * u t
        else 0 := by
  classical
  choose u hu hdeg using hthr
  refine ⟨u, hu, fun c z hz => ?_⟩
  conv_lhs => rw [← DC.basis.linearCombination_repr c]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, RingHom.smulOneHom_apply,
    smul_assoc, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun t ht => ?_
  have h0 : DA.basis.repr ((RingHom.smulOneHom : C →+* A) (DC.basis t) -
      u t • DA.basis ⟨N • (t : ι → ℕ), S.nsmul_std N t t.2⟩) z = 0 := by
    by_contra h
    have hlt := (DA.le_deg h).trans_lt (hdeg t)
    exact absurd (hz t (Finsupp.mem_support_iff.1 ht)) (not_le.2 (by exact_mod_cast hlt))
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, sub_eq_zero,
    RingHom.smulOneHom_apply] at h0
  rw [h0, DA.basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases e : (z : ι → ℕ) = N • (t : ι → ℕ)
  · rw [if_pos (Subtype.ext e.symm), if_pos e, mul_one]
  · rw [if_neg fun e' => e (congrArg Subtype.val e').symm, if_neg e, mul_zero, mul_zero]

omit [Finite ι] [IsDomain C] [NeZero N] in
/-- The top of a threaded element consists of multiples of the top of the element. -/
theorem eq_nsmul_of_repr_algebraMap {c : C} {z : S.L}
    (hz : ∀ t, DC.basis.repr c t ≠ 0 → N * S.weight t ≤ S.weight z)
    (h : DA.basis.repr ((RingHom.smulOneHom : C →+* A) c) z ≠ 0) :
    ∃ t : S.L, DC.basis.repr c t ≠ 0 ∧ (z : ι → ℕ) = N • (t : ι → ℕ) := by
  classical
  obtain ⟨u, -, hu⟩ := exists_repr_algebraMap hthr
  rw [hu c z hz] at h
  obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, Finsupp.mem_support_iff.1 ht, (ite_ne_right_iff.1 h).1⟩

omit [Finite ι] [IsDomain C] [NeZero N] in
/-- Threading multiplies degree bounds by `N`. -/
theorem deg_algebraMap_le {c : C} {m : ℕ} (hc : DC.deg c ≤ m) :
    DA.deg ((RingHom.smulOneHom : C →+* A) c) ≤ ((N * m : ℕ) : WithBot ℕ) := by
  rw [DA.deg_le_iff]
  intro z hz
  by_contra! hlt
  rw [Nat.cast_lt] at hlt
  have hle : ∀ t, DC.basis.repr c t ≠ 0 → S.weight t ≤ m := fun t ht => by
    exact_mod_cast (DC.le_deg ht).trans hc
  obtain ⟨t, ht, e⟩ := eq_nsmul_of_repr_algebraMap hthr
    (fun t ht => (Nat.mul_le_mul_left N (hle t ht)).trans hlt.le) hz
  rw [e, map_nsmul, smul_eq_mul] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left N (hle t ht))

omit [Finite ι] [IsDomain C] in
/-- Threading multiplies degrees by `N` and sends a top member to a top member. -/
theorem repr_algebraMap_nsmul {c : C} {z : S.L} (hz : DC.basis.repr c z ≠ 0)
    (hzd : DC.deg c = (S.weight z : WithBot ℕ)) :
    DA.basis.repr ((RingHom.smulOneHom : C →+* A) c) ⟨N • (z : ι → ℕ), S.nsmul_std N z z.2⟩ ≠ 0 ∧
      DA.deg ((RingHom.smulOneHom : C →+* A) c) = ((N * S.weight z : ℕ) : WithBot ℕ) := by
  classical
  obtain ⟨u, hu0, hu⟩ := exists_repr_algebraMap hthr
  let y : S.L := ⟨N • (z : ι → ℕ), S.nsmul_std N z z.2⟩
  have hy0 : S.weight y = N * S.weight z := by simp only [y, map_nsmul, smul_eq_mul]
  have hle : ∀ t, DC.basis.repr c t ≠ 0 → N * S.weight t ≤ S.weight y := fun t ht => by
    have h : S.weight t ≤ S.weight z := by exact_mod_cast (DC.le_deg ht).trans hzd.le
    exact hy0 ▸ Nat.mul_le_mul_left N h
  have hy : DA.basis.repr ((RingHom.smulOneHom : C →+* A) c) y ≠ 0 := by
    rw [hu c y hle, sum_eq_single_of_mem z (Finsupp.mem_support_iff.2 hz) fun t _ hne =>
      if_neg fun e => hne (Subtype.ext (funext fun i => ?_)), if_pos rfl]
    · exact mul_ne_zero hz (hu0 z)
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero N) (congrFun e i).symm
  exact ⟨hy, le_antisymm (deg_algebraMap_le hthr hzd.le) (hy0 ▸ DA.le_deg hy)⟩

omit [Finite ι] [IsDomain C] in
/-- Threading preserves leading on a face. -/
theorem InFace.map_algebraMap {c : C} (h : DC.InFace F c) :
    DA.InFace F ((RingHom.smulOneHom : C →+* A) c) := by
  obtain ⟨z, hzF, hz, hzd⟩ := h
  have h := repr_algebraMap_nsmul hthr hz hzd
  exact ⟨⟨N • (z : ι → ℕ), S.nsmul_std N z z.2⟩, nsmul_mem hzF N, h.1, h.2.trans
    (by simp only [map_nsmul, smul_eq_mul])⟩

include hd in
/-- Threaded non-zero elements are negligible on no face of full rank. -/
theorem not_negligible_algebraMap {c : C} (hc : c ≠ 0) :
    ¬ DA.Negligible hF ((RingHom.smulOneHom : C →+* A) c) := fun hneg => by
  obtain ⟨n, hn⟩ := not_forall_not.1 (DC.not_negligible_of_isDomain hF hd hc)
  refine (InFace.map_algebraMap hthr hn).not_negligible (hF := hF) ?_
  rw [map_mul]
  exact Negligible.mul_left hF hd hneg _

/-- Over the threaded domain the algebra has no torsion. -/
theorem eq_zero_of_algebraMap_mul_eq_zero
    {c : C} {x : A} (hc : c ≠ 0) (h : (RingHom.smulOneHom : C →+* A) c * x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨z, hz, hzd⟩ := DA.exists_weight_eq_deg hx
  obtain ⟨G, hG, hGd, hzG⟩ := DC.exists_isFace_rank_eq_dim_mem z.2
  have hxn : ¬ DA.Negligible hG x := InFace.not_negligible ⟨z, hzG, hz, hzd⟩
  exact not_negligible_mul hG hGd (not_negligible_algebraMap hG hGd hthr hc) hxn
    (h ▸ negligible_zero)

omit [IsDomain C] in
/-- No more than `N ^ dim` elements are independent over the threaded domain. -/
theorem card_le_pow_dim_of_threading {σ : Type*} [Fintype σ] {v : σ → A}
    (hv : LinearIndependent C v) : Fintype.card σ ≤ N ^ S.dim := by
  classical
  obtain ⟨K, hK⟩ := S.exists_card_le_pow_dim
  choose T hTc hT using hK
  let B : ℕ → Finset S.L := fun W => (T W).filter fun s => S.weight s ≤ W
  have hB : ∀ W (s : S.L), S.weight s ≤ W → s ∈ B W := fun W s hs =>
    mem_filter.2 ⟨hT W s hs, hs⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ i, DA.deg (v i) ≤ D := by
    refine ⟨univ.sup fun i => (DA.basis.repr (v i)).support.sup fun s : S.L => S.weight s,
      fun i => DA.deg_le_iff.2 fun s hs => Nat.cast_le.2 ?_⟩
    exact (Finset.le_sup (f := fun s : S.L => S.weight s) (Finsupp.mem_support_iff.2 hs)).trans
      (Finset.le_sup (f := fun i => (DA.basis.repr (v i)).support.sup fun s : S.L => S.weight s)
        (mem_univ i))
  have hstep : ∀ W, Fintype.card σ * (B W).card ≤ (B (N * W + D)).card := by
    intro W
    have hind := linearIndependent_smul (DC.basis.linearIndependent.comp _
      (Subtype.val_injective (p := fun s => s ∈ B W))) hv
    have h := DA.card_le_of_linearIndependent (hB (N * W + D)) hind fun x => by
      show DA.deg (DC.basis x.1 • v x.2) ≤ _
      rw [← smul_one_mul (DC.basis x.1) (v x.2), Nat.cast_add]
      refine (DA.deg_mul_le _ _).trans (add_le_add (deg_algebraMap_le hthr ?_) (hD _))
      rw [DC.deg_basis, Nat.cast_le]
      exact (mem_filter.1 x.1.2).2
    rwa [Fintype.card_prod, Fintype.card_coe, mul_comm] at h
  have hiter : ∀ n, ∃ W, W + 1 ≤ (n * D + 1) * N ^ n ∧ Fintype.card σ ^ n ≤ (B W).card := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, by simp, card_pos.2 ⟨⟨0, S.zero_std⟩, hB 0 _ (le_of_eq (map_zero _))⟩⟩
    | succ n ih =>
      obtain ⟨W, hW, hWc⟩ := ih
      refine ⟨N * W + D, ?_, ?_⟩
      · have hN : 0 < N := Nat.pos_of_neZero N
        have h1 : D ≤ D * N ^ (n + 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
        calc N * W + D + 1 ≤ N * (W + 1) + D := by nlinarith
          _ ≤ N * ((n * D + 1) * N ^ n) + D * N ^ (n + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hW) h1
          _ = ((n + 1) * D + 1) * N ^ (n + 1) := by ring
      · rw [pow_succ']
        exact (Nat.mul_le_mul_left _ hWc).trans (hstep W)
  refine le_of_pow_le_mul_pow (K := K * (D + 1) ^ S.dim) (d := S.dim)
    (Nat.pow_pos (Nat.pos_of_neZero N)) fun n => ?_
  obtain ⟨W, hW, hWc⟩ := hiter n
  refine hWc.trans ((card_filter_le _ _).trans ((hTc W).trans ?_))
  calc K * (W + 1) ^ S.dim ≤ K * (((D + 1) * (n + 1)) * N ^ n) ^ S.dim :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (hW.trans (Nat.mul_le_mul_right _ (by nlinarith))) _)
    _ = K * (D + 1) ^ S.dim * (n + 1) ^ S.dim * (N ^ S.dim) ^ n := by
        rw [mul_pow, mul_pow, pow_right_comm, mul_assoc K, mul_assoc K, mul_assoc]

include hF hd in
omit [IsDomain C] in
/-- The product of a threaded element and a basis member of the face has its top members on the
face among the sums of the exponent and `N` times members of the monoid of the face. -/
theorem exists_eq_nsmul_add {c : C} {m : ℕ} (hc : DC.deg c ≤ m) {r z : S.L}
    (hzF : (z : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hle : N * m + S.weight r ≤ S.weight z)
    (h : DA.basis.repr ((RingHom.smulOneHom : C →+* A) c * DA.basis r) z ≠ 0) :
    ∃ t ∈ AddSubmonoid.closure (F : Set (ι → ℕ)), (z : ι → ℕ) = N • t + r := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, S.weight z = p + S.weight r := ⟨S.weight z - S.weight r, by omega⟩
  rw [DA.repr_mul_eq_top ((deg_algebraMap_le hthr hc).trans
    (Nat.cast_le.2 (show N * m ≤ p by omega))) (DA.deg_basis r).le z hp] at h
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r', hr', h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hs, hsw⟩ := mem_filter.1 hs
  have hr : r' = r := by
    have h' := Finsupp.mem_support_iff.1 (mem_filter.1 hr').1
    rw [DA.basis.repr_self, Finsupp.single_apply_ne_zero] at h'
    exact h'.1
  have he := (ite_ne_right_iff.1 h).1
  rw [hr] at he
  obtain ⟨t, -, hst⟩ := eq_nsmul_of_repr_algebraMap hthr (z := s) (c := c) (fun t ht => by
    have : S.weight t ≤ m := by exact_mod_cast (DC.le_deg ht).trans hc
    have := Nat.mul_le_mul_left N this
    omega) (Finsupp.mem_support_iff.1 hs)
  refine ⟨t, ?_, by rw [← hst, he]⟩
  have hN : N • (t : ι → ℕ) = (t : ι → ℕ) + (N - 1) • (t : ι → ℕ) := by
    rw [← succ_nsmul', Nat.sub_add_cancel (Nat.pos_of_neZero N)]
  refine hF.mem_of_add_mem_closure hd t.2 (S.nsmul_std (N - 1) t t.2) ?_
  rw [← hN, ← hst]
  exact hF.mem_of_add_mem_closure hd s.2 r.2 (he ▸ hzF)

include hd in
/-- Members at residues modulo `N` of a face are independent over the threaded domain modulo
elements negligible on the face. -/
theorem eq_zero_of_negligible_sum {r : (Fin (Shape.rank F) → Fin N) → S.L}
    (hr : ∀ a, (r a : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hinj : ∀ a b, ∀ s ∈ AddSubmonoid.closure (F : Set (ι → ℕ)),
      ∀ t ∈ AddSubmonoid.closure (F : Set (ι → ℕ)),
        N • s + (r a : ι → ℕ) = N • t + r b → a = b)
    {c : (Fin (Shape.rank F) → Fin N) → C}
    (h : DA.Negligible hF (∑ a, (RingHom.smulOneHom : C →+* A) (c a) * DA.basis (r a))) :
    c = 0 := by
  classical
  by_contra hne
  obtain ⟨a₁, ha₁⟩ := Function.ne_iff.1 hne
  -- a common power of the face element makes every non-zero coefficient lead on the face
  have hlead : ∀ a, ∃ n, c a ≠ 0 → DC.InFace F (DC.faceElem hF ^ n * c a) := fun a => by
    by_cases ha : c a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨n, hn⟩ := not_forall_not.1 (DC.not_negligible_of_isDomain hF hd ha)
      exact ⟨n, fun _ => hn⟩
  choose n hn using hlead
  set M := univ.sup n with hM
  set e : (Fin (Shape.rank F) → Fin N) → C := fun a => DC.faceElem hF ^ M * c a
  have he : ∀ a, c a ≠ 0 → DC.InFace F (e a) := fun a ha => by
    simp only [e]
    rw [← Nat.sub_add_cancel (show n a ≤ M from le_sup (mem_univ a)), pow_add, mul_assoc]
    exact (InFace.mul hF hd (inFace_faceElem_pow hF hd _).1 (hn a ha)).1
  have hs : DA.Negligible hF (∑ a, (RingHom.smulOneHom : C →+* A) (e a) * DA.basis (r a)) := by
    simp only [e, map_mul, mul_assoc, ← mul_sum]
    exact Negligible.mul_left hF hd h _
  choose y hyF hy hyd using he
  obtain ⟨a₀, ha₀, hmax⟩ := (univ : Finset {a // c a ≠ 0}).exists_max_image
    (fun a => N * S.weight (y a a.2) + S.weight (r a)) ⟨⟨a₁, ha₁⟩, mem_univ _⟩
  have hterm : ∀ a (ha : c a ≠ 0), DA.deg ((RingHom.smulOneHom : C →+* A) (e a) * DA.basis (r a)) ≤
      ((N * S.weight (y a ha) + S.weight (r a) : ℕ) : WithBot ℕ) := fun a ha => by
    rw [Nat.cast_add]
    exact (DA.deg_mul_le _ _).trans (add_le_add (deg_algebraMap_le hthr (hyd a ha).le)
      (DA.deg_basis _).le)
  obtain ⟨⟨z, hzF, hz, hzd⟩, hdeg⟩ := InFace.mul hF hd
    (InFace.map_algebraMap (DA := DA) hthr ⟨_, hyF a₀ a₀.2, hy a₀ a₀.2, hyd a₀ a₀.2⟩)
    (inFace_basis (D := DA) (hr a₀))
  have hzw : S.weight z = N * S.weight (y a₀ a₀.2) + S.weight (r a₀) := by
    rwa [hzd, (repr_algebraMap_nsmul hthr (hy a₀ a₀.2) (hyd a₀ a₀.2)).2, DA.deg_basis,
      ← Nat.cast_add, Nat.cast_inj] at hdeg
  have hsum : DA.basis.repr (∑ a, (RingHom.smulOneHom : C →+* A) (e a) * DA.basis (r a)) z =
      DA.basis.repr ((RingHom.smulOneHom : C →+* A) (e a₀) * DA.basis (r a₀)) z := by
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Fintype.sum_eq_single (a₀ : Fin (Shape.rank F) → Fin N) fun a hne => ?_
    by_cases ha : c a = 0
    · simp [e, ha]
    by_contra h0
    have hb : N * S.weight (y a ha) + S.weight (r a) ≤
        N * S.weight (y a₀ a₀.2) + S.weight (r a₀) := hmax ⟨a, ha⟩ (mem_univ _)
    obtain ⟨t, htF, ht⟩ := exists_eq_nsmul_add hF hd hthr (hyd a ha).le hzF (by omega) h0
    obtain ⟨t', htF', ht'⟩ := exists_eq_nsmul_add hF hd hthr (hyd a₀ a₀.2).le hzF (by omega) hz
    exact hne (hinj a a₀ t htF t' htF' (ht.symm.trans ht'))
  refine InFace.not_negligible (hF := hF) ⟨z, hzF, hsum ▸ hz, le_antisymm ?_ ?_⟩ hs
  · refine DA.deg_le_iff.2 fun s hs' => ?_
    by_contra! hlt
    refine hs' ?_
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine sum_eq_zero fun a _ => ?_
    by_contra h0
    by_cases ha : c a = 0
    · simp [e, ha] at h0
    have h1 := (DA.le_deg h0).trans (hterm a ha)
    have h2 := hmax ⟨a, ha⟩ (mem_univ _)
    rw [Nat.cast_le] at h1
    rw [Nat.cast_lt] at hlt
    simp only at h2
    omega
  · exact DA.le_deg (hsum ▸ hz)

include hd in
/-- No non-zero element is negligible on a face of full rank. -/
theorem eq_zero_of_negligible
    {x : A} (hx : DA.Negligible hF x) : x = 0 := by
  classical
  by_contra hne
  obtain ⟨r, hr, hinj⟩ := Shape.exists_residues F N
  let v : Option (Fin (Shape.rank F) → Fin N) → A :=
    fun a => a.elim x fun a => DA.basis ⟨r a, hF.1.mem (hr a).1⟩
  have hv : LinearIndependent C v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fintype.sum_option, v, Option.elim] at hg
    have hsmul : ∀ (c : C) (y : A), c • y = (RingHom.smulOneHom : C →+* A) c * y := fun c y =>
      (smul_one_mul c y).symm
    simp only [hsmul] at hg
    have h0 : (fun a => g (some a)) = 0 :=
      eq_zero_of_negligible_sum hF hd hthr (r := fun a => ⟨r a, hF.1.mem (hr a).1⟩)
        (fun a => (hr a).1) hinj (by
          rw [eq_neg_of_add_eq_zero_right hg, ← neg_mul]
          exact Negligible.mul_left hF hd hx _)
    have hnone : g none = 0 := by
      by_contra hg0
      refine hne (eq_zero_of_algebraMap_mul_eq_zero hthr hg0 ?_)
      simpa [funext_iff.1 h0] using hg
    intro a
    cases a with
    | none => exact hnone
    | some a => exact congrFun h0 a
  have h := card_le_pow_dim_of_threading hthr hv
  rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hd] at h
  omega

/-- **Domain over a threaded commutative domain.** An algebra with data of a shape, threaded
over a commutative domain with such data, has no zero divisors. -/
theorem noZeroDivisors_of_threading : NoZeroDivisors A := by
  obtain ⟨G, hG, hGd⟩ := Shape.exists_isFace_rank_eq_dim (S := S)
  refine ⟨fun {x y} h => or_iff_not_and_not.2 fun hxy => ?_⟩
  exact not_negligible_mul hG hGd (fun hn => hxy.1 (eq_zero_of_negligible hG hGd hthr hn))
    (fun hn => hxy.2 (eq_zero_of_negligible hG hGd hthr hn)) (h ▸ negligible_zero)

/-- **Rank over the threaded domain.** The rank is `N` to the dimension of the shape. -/
theorem rank_of_threading : Module.rank C A = ((N ^ S.dim : ℕ) : Cardinal) := by
  classical
  refine le_antisymm (rank_le fun v hv => ?_) ?_
  · simpa using card_le_pow_dim_of_threading hthr hv
  obtain ⟨G, hG, hGd⟩ := Shape.exists_isFace_rank_eq_dim (S := S)
  obtain ⟨r, hr, hinj⟩ := Shape.exists_residues G N
  have hv : LinearIndependent C fun a => DA.basis ⟨r a, hG.1.mem (hr a).1⟩ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsmul : ∀ (c : C) (y : A), c • y = (RingHom.smulOneHom : C →+* A) c * y := fun c y =>
      (smul_one_mul c y).symm
    simp only [hsmul] at hg
    exact congrFun (eq_zero_of_negligible_sum hG hGd hthr
      (r := fun a => ⟨r a, hG.1.mem (hr a).1⟩) (fun a => (hr a).1) hinj
      (hg ▸ negligible_zero))
  have h := hv.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, hGd] at h
  simpa using h

end Data

end Canon.StandardFaces
