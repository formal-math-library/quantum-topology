import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Twists of a bundle with connection on a curve of genus one

On a curve of genus one let `L` be a vector bundle with a connection and with an invertible
horizontal endomorphism `J`.  A function `h` on the overlap of two open sets whose class in the
first cohomology of the curve is not zero gives the glueing `exp (t h J)` of a family of bundles
with parameter `t`.  No section of `L` extends to all orders in `t`.

## Main results

* `CurveField.IsLatticeFamily.eq_zero_of_twist`
-/

open Module AlgebraicSet
open KaehlerDifferential (D)

namespace CurveField

variable {k K V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {η : Ω[K⁄k]} {δ : Derivation k K K} {nabla : V →+ V}

/-- In genus one an eigenvector of a connection has no zeros. -/
theorem IsLatticeFamily.mem_ring_of_smul_mem (hL : IsLatticeFamily L) {x : Place k K}
    (hη : ∀ h : K, h • η ∈ regularForms x ↔ h ∈ x.ring) (hδ : ∀ g, δ g • η = D k K g)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ v ∈ L x, nabla v ∈ L x) {e : V} (he0 : e ≠ 0) {l : k} (he : nabla e = l • e)
    {f : K} (hf : f • e ∈ L x) : f ∈ x.ring := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  by_contra hf'
  have hf0 : f ≠ 0 := fun h ↦ hf' (h ▸ zero_mem _)
  have hlt : ord x f < 0 := by rwa [mem_ring_iff x hf0, not_le] at hf'
  have hδπ : (δ π)⁻¹ ∈ x.ring := by
    rw [← smul_D_mem_regularForms_iff x hπ, ← hδ, smul_smul, hη]
    rcases eq_or_ne (δ π) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
      exact one_mem _
  have hδπ0 : δ π ≠ 0 := fun h ↦ D_ne_zero_of_ord_eq_one x hπ (by rw [← hδ, h, zero_smul])
  have hall (n : ℕ) : π ^ (ord x f - n) • e ∈ L x := by
    induction n with
    | zero =>
      have h := hL.smul_mem (f := π ^ (ord x f) * f⁻¹) (mem_ring_of_ord_nonneg x (by
        rw [ord_mul x (zpow_ne_zero _ hπ0) (inv_ne_zero hf0), ord_zpow, hπ, ord_inv]
        omega)) hf
      rwa [smul_smul, inv_mul_cancel_right₀ hf0, ← sub_zero (ord x f)] at h
    | succ n ih =>
      have h := sub_mem (hreg _ ih) ((L x).smul_mem l ih)
      have hm : (((ord x f - n : ℤ) : K) * δ π) ≠ 0 := by
        have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
        exact mul_ne_zero (Int.cast_ne_zero.2 (by omega)) hδπ0
      have hm' : (((ord x f - n : ℤ) : K) * δ π)⁻¹ ∈ x.ring := by
        rw [mul_inv, ← map_intCast (algebraMap k K), ← map_inv₀]
        exact mul_mem (x.algebraMap_mem _) hδπ
      have h2 := hL.smul_mem hm' h
      rw [hnabla, he, smul_comm _ l, add_sub_cancel_right, Derivation.leibniz_zpow,
        ← Int.cast_smul_eq_zsmul K, smul_smul, smul_eq_mul, smul_eq_mul,
        mul_comm (π ^ _) (δ π), ← mul_assoc _ (δ π), inv_mul_cancel_left₀ hm, sub_sub] at h2
      exact_mod_cast h2
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨i, hi⟩ : ∃ i, b.repr e i ≠ 0 := by
    by_contra! h
    exact he0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have h := hall (ord x (b.repr e i)).toNat
  rw [hb, mem_basisLattice] at h
  have h2 := h i
  rw [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul,
    mem_ring_iff x (mul_ne_zero (zpow_ne_zero _ hπ0) hi), ord_mul x (zpow_ne_zero _ hπ0) hi,
    ord_zpow, hπ] at h2
  omega

omit [CharZero k] in
/-- The sections of a bundle with connection contain a common eigenvector of the connection and of a
horizontal endomorphism. -/
theorem IsLatticeFamily.exists_eigenvector (hL : IsLatticeFamily L)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, nabla v ∈ L x) {J : Module.End K V} (hJL : ∀ x, ∀ v ∈ L x, J v ∈ L x)
    (hJn : ∀ v, nabla (J v) = J (nabla v)) {v : V} (hv : v ∈ H0 L) (hv0 : v ≠ 0) :
    ∃ e ≠ 0, ∃ l m : k, nabla e = l • e ∧ J e = m • e := by
  have := hL.isFiniteFamily.1
  have : Nontrivial (H0 L) := ⟨⟨v, hv⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩
  let J₀ : Module.End k (H0 L) := (J.restrictScalars k).restrict fun w hw ↦
    mem_H0.2 fun x ↦ hJL x _ (mem_H0.1 hw x)
  let N₀ : Module.End k (H0 L) :=
    { toFun w := ⟨nabla w, mem_H0.2 fun x ↦ hreg x _ (mem_H0.1 w.2 x)⟩
      map_add' w w' := Subtype.ext (map_add nabla _ _)
      map_smul' c w := Subtype.ext (by
        have h := hnabla (algebraMap k K c) w
        rwa [algebraMap_smul, algebraMap_smul, δ.map_algebraMap, zero_smul, zero_add] at h) }
  obtain ⟨m, hm⟩ := Module.End.exists_eigenvalue J₀
  have hmaps : ∀ w ∈ Module.End.eigenspace J₀ m, N₀ w ∈ Module.End.eigenspace J₀ m := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have h : J₀ (N₀ w) = N₀ (J₀ w) := Subtype.ext (hJn w).symm
    rw [h, hw, _root_.map_smul]
  have : Nontrivial (Module.End.eigenspace J₀ m) := Submodule.nontrivial_iff_ne_bot.2 hm
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (N₀.restrict hmaps)
  obtain ⟨w, hw, hw0⟩ := hl.exists_hasEigenvector
  refine ⟨w.1, fun h ↦ hw0 (Subtype.ext (Subtype.ext h)), l, m, ?_, ?_⟩
  · exact congrArg (fun z ↦ z.1.1) (Module.End.mem_eigenspace_iff.1 hw)
  · exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 w.2)

/-- **A bundle with connection on a curve of genus one has no sections after a twist** by the formal
line `exp (t h)` along an invertible horizontal endomorphism `J`. -/
theorem IsLatticeFamily.eq_zero_of_twist (hL : IsLatticeFamily L)
    (hη : ∀ x h, h • η ∈ regularForms x ↔ h ∈ x.ring) (hδ : ∀ g, δ g • η = D k K g)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, nabla v ∈ L x) {J : Module.End K V} (hJ : Function.Injective J)
    (hJL : ∀ x, ∀ v ∈ L x, J v ∈ L x) (hJn : ∀ v, nabla (J v) = J (nabla v))
    {P₀ P₁ : Set (Place k K)} (hP : P₀ ∪ P₁ = Set.univ) {h : K}
    (hh : ∀ a b : K, (∀ x ∈ P₀, a ∈ x.ring) → (∀ x ∈ P₁, b ∈ x.ring) → a - b ≠ h) {s t : ℕ → V}
    (hs : ∀ n, ∀ x ∈ P₀, s n ∈ L x) (ht : ∀ n, ∀ x ∈ P₁, t n ∈ L x)
    (hst : ∀ n ≤ finrank K V, s n = ∑ i ∈ Finset.range (n + 1),
      ((i.factorial : K)⁻¹ * h ^ i) • (J ^ i) (t (n - i))) : s 0 = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, finrank K V = r := ⟨_, rfl⟩
  rw [hr] at hst
  have hfin : FiniteDimensional K V := .of_basis hL.exists_generic.choose
  induction r generalizing V with
  | zero =>
    have := Module.finrank_zero_iff.1 hr
    exact Subsingleton.elim _ _
  | succ r ih =>
    by_contra hs0
    have h0 : s 0 = t 0 := by simpa using hst 0 (Nat.zero_le _)
    have hmem : s 0 ∈ H0 L := mem_H0.2 fun x ↦ by
      rcases (hP ▸ Set.mem_univ x : x ∈ P₀ ∪ P₁) with hx | hx
      · exact hs 0 x hx
      · exact h0 ▸ ht 0 x hx
    obtain ⟨e, he0, l, m, hle, hme⟩ := hL.exists_eigenvector hnabla hreg hJL hJn hmem hs0
    have hring (x) {f : K} (hf : f • e ∈ L x) : f ∈ x.ring :=
      hL.mem_ring_of_smul_mem (hη x) hδ hnabla (hreg x) he0 hle hf
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact he0 (hJ (by rw [hme, zero_smul, map_zero]))
    have hJe (a : K) : J (a • e) = (m • a) • e := by
      rw [_root_.map_smul, hme, smul_comm, smul_assoc]
    set W := K ∙ e
    have hmkQ (v : V) : W.mkQ v = 0 ↔ ∃ a : K, a • e = v := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton]
    obtain ⟨nabla', hnabla'⟩ : ∃ nabla' : V ⧸ W →+ V ⧸ W,
        ∀ v, nabla' (W.mkQ v) = W.mkQ (nabla v) :=
      ⟨QuotientAddGroup.lift W.toAddSubgroup (W.mkQ.toAddMonoidHom.comp nabla) fun w hw ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
        exact (hmkQ _).2 ⟨δ a + l • a, by rw [hnabla, hle, add_smul, smul_comm, smul_assoc]⟩,
        fun v ↦ rfl⟩
    let J' : Module.End K (V ⧸ W) := W.mapQ W J fun w hw ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact Submodule.mem_span_singleton.2 ⟨_, (hJe a).symm⟩
    have hpow (i : ℕ) (v : V) : W.mkQ ((J ^ i) v) = (J' ^ i) (W.mkQ v) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    have key {s' t' : ℕ → V} (hs' : ∀ n, ∀ x ∈ P₀, s' n ∈ L x) (ht' : ∀ n, ∀ x ∈ P₁, t' n ∈ L x)
        (hst' : ∀ n ≤ r, W.mkQ (s' n) = ∑ i ∈ Finset.range (n + 1),
          ((i.factorial : K)⁻¹ * h ^ i) • (J' ^ i) (W.mkQ (t' (n - i)))) : W.mkQ (s' 0) = 0 := by
      refine ih (V := V ⧸ W) (L := CurveField.quotient L W) (nabla := nabla') (J := J')
        (s := fun n ↦ W.mkQ (s' n)) (t := fun n ↦ W.mkQ (t' n)) (hL.quotient W) ?_ ?_ ?_ ?_ ?_
        (fun n x hx ↦ ⟨_, hs' n x hx, rfl⟩) (fun n x hx ↦ ⟨_, ht' n x hx, rfl⟩) hst' ?_
        inferInstance
      · intro a q
        obtain ⟨v, rfl⟩ := W.mkQ_surjective q
        rw [← _root_.map_smul, hnabla', hnabla, map_add, _root_.map_smul, _root_.map_smul, hnabla']
      · rintro x - ⟨v, hv, rfl⟩
        exact ⟨_, hreg x v hv, (hnabla' v).symm⟩
      · refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
        obtain ⟨v, rfl⟩ := W.mkQ_surjective q
        obtain ⟨a, ha⟩ := (hmkQ _).1 hq
        refine (hmkQ _).2 ⟨m⁻¹ • a, hJ ?_⟩
        rw [hJe, smul_inv_smul₀ hm0, ha]
      · rintro x - ⟨v, hv, rfl⟩
        exact ⟨_, hJL x v hv, rfl⟩
      · intro q
        obtain ⟨v, rfl⟩ := W.mkQ_surjective q
        exact (hnabla' _).trans ((congrArg W.mkQ (hJn v)).trans (congrArg J' (hnabla' v)).symm)
      · have h1 := W.finrank_quotient_add_finrank
        rw [finrank_span_singleton he0, hr] at h1
        omega
    obtain ⟨c, hc⟩ := (hmkQ _).1 <| key hs ht fun n hn ↦ by
      rw [hst n (by omega), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.map_smul, hpow]
    obtain ⟨f, hf⟩ := (hmkQ _).1 <| key (s' := fun n ↦ s (n + 1)) (t' := fun n ↦ t (n + 1))
        (fun n ↦ hs _) (fun n ↦ ht _) fun n hn ↦ by
      have h1 : W.mkQ (t 0) = 0 := (hmkQ _).2 ⟨c, hc.trans h0⟩
      rw [hst _ (by omega), map_sum, Finset.sum_range_succ, _root_.map_smul, hpow, Nat.sub_self, h1,
        map_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [_root_.map_smul, hpow, Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hi)]
    have hg : (f - h * (m • c)) • e = t 1 := by
      have h1 := hst 1 (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_mul,
        Nat.sub_zero, one_smul, pow_one, Nat.sub_self, ← h0, ← hc, hJe, ← hf, Module.End.one_apply,
        smul_smul] at h1
      rw [sub_smul, h1, add_sub_cancel_right]
    obtain ⟨c₀, rfl⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := c) fun x ↦
      hring x (hc ▸ mem_H0.1 hmem x)
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      exact hs0 (by rw [← hc, map_zero, zero_smul])
    refine hh ((m * c₀)⁻¹ • f) ((m * c₀)⁻¹ • (f - h * (m • algebraMap k K c₀))) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) ?_
    · exact (regular x).smul_mem _ (hring x (hf ▸ hs 1 x hx))
    · exact (regular x).smul_mem _ (hring x (hg ▸ ht 1 x hx))
    · rw [← smul_sub, sub_sub_cancel, Algebra.smul_def m, ← map_mul, mul_comm h, ← Algebra.smul_def,
        inv_smul_smul₀ (mul_ne_zero hm0 hc₀)]

end CurveField
