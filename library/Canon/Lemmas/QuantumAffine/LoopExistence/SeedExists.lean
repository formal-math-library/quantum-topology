import Canon.Lemmas.QuantumAffine.LoopExistence.Basic
import Canon.Lemmas.QuantumAffine.LoopExistence.DegreeOneLift
import Canon.Lemmas.QuantumAffine.LoopExistence.MixedBracket
import Canon.QuantumGroup.QuantumAffineRestriction

/-!
# The seed of an action of the finite quantum group with two top vectors

An action `σ` of the finite quantum group on an algebra `A` with vectors `Z`, `B` lying over the
two top vectors of degree `±1` of an action `π` of the quantum affine algebra on `A₀` extends to a
seed of loop generators, provided that the map to `A₀` is injective on the two adjoint orbits and
on the image of the finite quantum group.

## Main statements

* `QuantumGroup.QuantumAffine.exists_loopSeed`.
-/

open Module QuantumGroup

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Central

variable {A₀ : Type*} [Ring A₀] [Algebra ℂ A₀]
  {π : QuantumAffine C q →ₐ[ℂ] A₀} (hπ : π (cHalf C q 1) = 1)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hπ

omit [Fintype I] [DecidableEq I] in
/-- The Cartan modes commute at central charge one. -/
theorem commute_map_h (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    Commute (π (h C q i r)) (π (h C q j t)) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeH j t - freeH j t * freeH i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩))
  simp only [map_sub, map_mul] at hrel
  refine sub_eq_zero.1 (hrel.trans ?_)
  split_ifs
  · simp only [map_smul, map_sub, show ∀ n, π (mk C q (freeCPow n)) = 1 from map_cHalfPow hπ,
      sub_self, smul_zero]
  · simp

include hq

/-- The lowering currents of degree one lie in the space raised from a top vector. -/
theorem exists_preimage_lowering (hC : C.IsFiniteType) (hind : C.IsIndecomposable) {l : List I}
    {j : I} (hpath : IsHighestRootPath C l j) {S : Submodule ℂ A₀}
    (hS : ∀ i, ∀ y ∈ S, adRaise (π (x C q 1 i 0)) (kImage π i) y ∈ S)
    (hy : l.foldr (fun i => adLower (π (x C q (-1) i 0)) (kImage π i)) (π (x C q (-1) j 1)) ∈ S)
    (m : I) : π (x C q (-1) m 1) ∈ S := by
  classical
  by_cases hX : ∀ i, π (x C q (-1) i 1) ≠ 0
  · exact (degreeOne_lowering hπ hC hq).mem_of_stable hC hind hX hpath S hS hy m
  push Not at hX
  obtain ⟨a, ha⟩ := hX
  suffices hall : ∀ i, π (x C q (-1) i 1) = 0 by rw [hall m]; exact zero_mem S
  have hnext : ∀ i l, π (x C q (-1) l 1) = 0 → C.cartan l i ≠ 0 → π (x C q (-1) i 1) = 0 := by
    intro i l hl hli
    have h := map_h_commutator_x hπ (-1) l i ⟨1, one_ne_zero⟩ 0
    rw [← adRaise_lowering hπ hq, hl, map_zero, zero_mul, mul_zero, sub_self, eq_comm,
      smul_eq_zero] at h
    refine h.resolve_left (mul_ne_zero (by simp) ?_)
    exact _root_.QuantumAffine.qInt_ne_zero (hq l) (by simpa using hli)
  have hfull := hind.2 (Finset.univ.filter fun i => π (x C q (-1) i 1) = 0) ⟨a, by simp [ha]⟩
    fun i hi i' hi' => by
      by_contra hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact hi' (hnext i' i hi hne)
  exact fun i => (Finset.mem_filter.1 ((Finset.ext_iff.1 hfull i).2 (Finset.mem_univ i))).2

/-- The raising currents of degree minus one lie in the space raised from a top vector. -/
theorem exists_preimage_raising (hC : C.IsFiniteType) (hind : C.IsIndecomposable) {l : List I}
    {j : I} (hpath : IsHighestRootPath C l j) {S : Submodule ℂ A₀}
    (hS : ∀ i, ∀ y ∈ S, adRaise (π (x C q (-1) i 0)) (kImage π i)⁻¹ y ∈ S)
    (hy : l.foldr (fun i => adLower (π (x C q 1 i 0)) (kImage π i)⁻¹) (π (x C q 1 j (-1))) ∈ S)
    (m : I) : π (x C q 1 m (-1)) ∈ S := by
  classical
  by_cases hX : ∀ i, π (x C q 1 i (-1)) ≠ 0
  · exact (degreeOne_raising hπ hC hq).mem_of_stable hC hind hX hpath S hS hy m
  push Not at hX
  obtain ⟨a, ha⟩ := hX
  suffices hall : ∀ i, π (x C q 1 i (-1)) = 0 by rw [hall m]; exact zero_mem S
  have hnext : ∀ i l, π (x C q 1 l (-1)) = 0 → C.cartan l i ≠ 0 → π (x C q 1 i (-1)) = 0 := by
    intro i l hl hli
    have hc := map_h_commutator_x hπ 1 l i ⟨-1, by decide⟩ 0
    rw [← neg_neg (π (h C q l _)), ← adRaise_raising hπ hq, hl, map_zero, neg_zero, zero_mul,
      mul_zero, sub_self, eq_comm, smul_eq_zero] at hc
    refine hc.resolve_left (mul_ne_zero (by simp) ?_)
    exact _root_.QuantumAffine.qInt_ne_zero (hq l) (by simpa using hli)
  have hfull := hind.2 (Finset.univ.filter fun i => π (x C q 1 i (-1)) = 0) ⟨a, by simp [ha]⟩
    fun i hi i' hi' => by
      by_contra hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact hi' (hnext i' i hi hne)
  exact fun i => (Finset.mem_filter.1 ((Finset.ext_iff.1 hfull i).2 (Finset.mem_univ i))).2

end Central

variable {A A₀ : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Ring A₀] [Algebra ℂ A₀]
  {p : A →ₐ[ℂ] A₀} {π : QuantumAffine C q →ₐ[ℂ] A₀}
  {σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A} {k : I → Aˣ} {Z B : A}

omit [FiniteDimensional ℂ A] in
/-- The brackets of two spans lie in a submodule that has those of the vectors. -/
private theorem lie_mem_of_span {s t : Set A} {R : Submodule ℂ A}
    (h : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ R) {a b : A} (ha : a ∈ Submodule.span ℂ s)
    (hb : b ∈ Submodule.span ℂ t) : ⁅a, b⁆ ∈ R := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [lie_smul]; exact R.smul_mem c h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact add_mem h1 h2
  | smul c _ _ h1 => rw [smul_lie]; exact R.smul_mem c h1

/-- An action of the finite quantum group with two top vectors of degree `±1`, faithful over an
action of the quantum affine algebra, extends to a seed of loop generators. -/
theorem exists_loopSeed (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (hπ : π (cHalf C q 1) = 1)
    (hσ : p.comp σ = π.comp (ofFinite C q))
    (hk : ∀ i, σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k i)
    (hker : ∀ u, p (σ u) = 0 → σ u = 0) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
    {μ ν : I → ℤ} (hZw : Z ∈ adWeight C (qPow C q) k μ) (hBw : B ∈ adWeight C (qPow C q) k ν)
    (hZlow : ∀ i, adLower (σ (Uq.F ℂ q _ i)) (k i) Z = 0)
    (hBlow : ∀ i, adLower (σ (Uq.E ℂ q _ i)) (k i)⁻¹ B = 0)
    (hpZ : p Z = l.foldr (fun i => adLower (π (x C q (-1) i 0)) (kImage π i)) (π (x C q (-1) j 1)))
    (hpB : p B =
      l.foldr (fun i => adLower (π (x C q 1 i 0)) (kImage π i)⁻¹) (π (x C q 1 j (-1))))
    (hZB : ⁅Z, B⁆ ∈ σ.range)
    (hinjZ : ∀ u, p (adjointHom σ u Z) = 0 → adjointHom σ u Z = 0)
    (hinjB : ∀ u, p (adjointHom (σ.comp (Uq.chevalleyHom ℂ q _)) u B) = 0 →
      adjointHom (σ.comp (Uq.chevalleyHom ℂ q _)) u B = 0) :
    ∃ (x' : ℤˣ → I → ℤ → A) (H : ℤˣ → I → A), LoopSeed C q k x' H ∧
      (∀ i, x' 1 i 0 = σ (Uq.E ℂ q _ i)) ∧ (∀ i, x' (-1) i 0 = σ (Uq.F ℂ q _ i)) ∧
      l.foldr (fun i => adLower (x' (-1) i 0) (k i)) (x' (-1) j 1) = Z ∧
      l.foldr (fun i => adLower (x' 1 i 0) (k i)⁻¹) (x' 1 j (-1)) = B := by
  set e := fun i => σ (Uq.E ℂ q (RootDatum.rootLattice C) i) with he
  set f := fun i => σ (Uq.F ℂ q (RootDatum.rootLattice C) i) with hf
  set σ' := σ.comp (Uq.chevalleyHom ℂ q (RootDatum.rootLattice C))
  have hσ'E : ∀ i, σ' (Uq.E ℂ q _ i) = f i := fun i => by simp [σ', f]
  have hσ'F : ∀ i, σ' (Uq.F ℂ q _ i) = e i := fun i => by simp [σ', e]
  have hk' : ∀ i, σ' (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) =
      ((k i)⁻¹ : Aˣ) := fun i => by
    rw [AlgHom.comp_apply, Uq.chevalleyHom_K, map_K_neg_root hk]
  have hpe : ∀ i, p (e i) = π (x C q 1 i 0) := fun i =>
    (DFunLike.congr_fun hσ (Uq.E ℂ q _ i)).trans (congrArg π (Uq.lift_E ..))
  have hpf : ∀ i, p (f i) = π (x C q (-1) i 0) := fun i =>
    (DFunLike.congr_fun hσ (Uq.F ℂ q _ i)).trans (congrArg π (Uq.lift_F ..))
  have hpk : ∀ i, p (k i : A) = (kImage π i : A₀) := fun i => by
    rw [← hk, ← AlgHom.comp_apply, hσ, AlgHom.comp_apply, kImage_val]
    refine congrArg π ((Uq.lift_K ..).trans ?_)
    simp [RootDatum.rootLattice, kMonomial_single]
    rfl
  have hpku : ∀ i, Units.map (p : A →* A₀) (k i) = kImage π i := fun i => Units.ext (hpk i)
  have hpk' : ∀ i, p (((k i)⁻¹ : Aˣ) : A) = ((kImage π i)⁻¹ : A₀ˣ) := fun i => by
    rw [← hpku i, ← map_inv]; rfl
  have hT := chevalleyTriples_of_hom hk
  have hpraise : ∀ (a : A) (u : Aˣ) y, p (adRaise a u y) =
      adRaise (p a) (Units.map (p : A →* A₀) u) (p y) := fun a u y => by
    simp [adRaise_apply, ← map_inv]
  have hXpre : ∀ i, ∃ y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z), p y = π (x C q (-1) i 1) := by
    refine fun i => Submodule.mem_map.1 (exists_preimage_lowering hπ hq hC hind hpath
      (S := (Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (e i) (k i)) Z)).map p.toLinearMap) (fun a y hy => ?_) ?_ i)
    · rw [Submodule.map_span] at hy ⊢
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hy
        refine Submodule.subset_span ⟨_, ⟨a :: w, rfl⟩, ?_⟩
        simp [hpraise, hpku, hpe]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
    · rw [← hpZ]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], rfl⟩)
  have hYpre : ∀ i, ∃ y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (σ' (Uq.E ℂ q _ i)) (k i)⁻¹) B),
        p y = π (x C q 1 i (-1)) := by
    refine fun i => Submodule.mem_map.1 (exists_preimage_raising hπ hq hC hind hpath
      (S := (Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (σ' (Uq.E ℂ q _ i)) (k i)⁻¹) B)).map p.toLinearMap)
      (fun a y hy => ?_) ?_ i)
    · rw [Submodule.map_span] at hy ⊢
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hy
        refine Submodule.subset_span ⟨_, ⟨a :: w, rfl⟩, ?_⟩
        simp [hpraise, map_inv, hpku, hpf, hσ'E]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
    · rw [← hpB]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], rfl⟩)
  have hone : (⟨1, one_ne_zero⟩ : {r : ℤ // r ≠ 0}).1 = 1 := rfl
  obtain ⟨X, H₁, P, hXS, hH₁S, hval, hXk, hH₁k, hPk, hH₁f, hH₁e, hEX, hPf⟩ :=
    exists_degreeOne_lift hk hinjZ hq (X := fun i => π (x C q (-1) i 1))
      (H := fun i => π (h C q i ⟨1, one_ne_zero⟩)) (P := fun i => π (x C q 1 i 1)) hXpre
      (fun i i' => by
        rw [hpk, kImage_val, ← map_mul, ← map_mul, k_mul_x, map_smul, Units.val_neg,
          Units.val_one, neg_one_mul])
      (fun i => by
        rw [hpe, hpk, ← adRaise_lowering hπ hq, Ring.lie_def,
          show (kImage π i : A₀) * adRaise (π (x C q 1 i 0)) (kImage π i) (π (x C q (-1) i 1)) =
            adRaise (π (x C q 1 i 0)) (kImage π i) (π (x C q (-1) i 1)) * kImage π i by
              rw [adRaise_lowering hπ hq, kImage_val, ← map_mul, ← map_mul, k_mul_h_comm],
          adRaise_apply, Units.inv_mul_cancel_right])
      (fun i i' => by
        rw [hpk, kImage_val]; exact (show Commute _ _ from k_mul_h_comm i i' _).map π)
      (fun i i' hne => by
        rw [hpe, Ring.lie_def, ← map_mul, ← map_mul, x_mul_x_of_ne hne, sub_self])
      (fun a i' => by rw [hpf, Ring.lie_def, map_h_commutator_x hπ]; simp)
      (fun a i' => by rw [hpe, Ring.lie_def, map_h_commutator_x hπ]; simp)
  obtain ⟨Y, G, M, hYS, hGS, hval', hYk, hGk, hMk, hGe', hGf', hFY', hMe'⟩ :=
    exists_degreeOne_lift hk' hinjB hq (X := fun i => π (x C q 1 i (-1)))
      (H := fun i => -π (h C q i ⟨-1, by decide⟩)) (P := fun i => π (x C q (-1) i (-1))) hYpre
      (fun i i' => by
        rw [hpk', kImage_inv_val]
        have h := inv_mul_smul (k := kImage π i) (y := π (x C q 1 i' (-1)))
          (c := qPow C q i ^ C.cartan i i')
          (by rw [kImage_val, ← map_mul, ← map_mul, k_mul_x, map_smul]; simp)
        rw [kImage_inv_val, ← zpow_neg] at h
        exact h)
      (fun i => by
        rw [hσ'E, hpf, hpk', ← adRaise_raising hπ hq, Ring.lie_def,
          show ((kImage π i)⁻¹ : A₀ˣ).val * adRaise (π (x C q (-1) i 0)) (kImage π i)⁻¹
              (π (x C q 1 i (-1))) = adRaise (π (x C q (-1) i 0)) (kImage π i)⁻¹
              (π (x C q 1 i (-1))) * ((kImage π i)⁻¹ : A₀ˣ) by
            rw [adRaise_raising hπ hq, mul_neg, neg_mul, kImage_inv_val, ← map_mul, ← map_mul,
              (commute_k_of_commute (k_mul_h_comm i i _) (-1)).eq],
          adRaise_apply, Units.inv_mul_cancel_right])
      (fun i i' => by
        rw [hpk', kImage_inv_val]
        exact ((commute_k_of_commute (k_mul_h_comm i i' _) (-1)).map π).neg_right)
      (fun i i' hne => by
        rw [hσ'E, hpf, Ring.lie_def, ← map_mul, ← map_mul, x_mul_x_of_ne hne.symm, sub_self])
      (fun a i' => by
        rw [hσ'F, hpe, Ring.lie_def, neg_mul, mul_neg, ← neg_sub', map_h_commutator_x hπ,
          neg_inj]
        simp [neg_mul, qInt_neg, inv_neg])
      (fun a i' => by
        rw [hσ'E, hpf, Ring.lie_def, neg_mul, mul_neg, ← neg_sub', map_h_commutator_x hπ,
          ← neg_smul]
        simp [neg_mul, qInt_neg, inv_neg])
  replace hH₁e : ∀ a i', ⁅H₁ a, e i'⁆ = qInt (qPow C q a) (C.cartan a i') • P i' := hH₁e
  replace hH₁f : ∀ a i', ⁅H₁ a, f i'⁆ = -(qInt (qPow C q a) (C.cartan a i') • X i') := hH₁f
  replace hGe' : ∀ a i', ⁅G a, e i'⁆ = -(qInt (qPow C q a) (C.cartan a i') • Y i') := by
    simpa only [hσ'F] using hGe'
  replace hGf' : ∀ a i', ⁅G a, f i'⁆ = qInt (qPow C q a) (C.cartan a i') • M i' := by
    simpa only [hσ'E] using hGf'
  replace hFY' : ∀ i i', ⁅f i, Y i'⁆ = if i = i' then ((k i)⁻¹ : Aˣ) * G i else 0 := by
    simpa only [hσ'E] using hFY'
  replace hMe' : ∀ i i', ⁅M i, e i'⁆ = if i = i' then ((k i)⁻¹ : Aˣ) * G i else 0 := by
    simpa only [hσ'F] using hMe'
  have hmix : ∀ {a b : A},
      a ∈ Submodule.span ℂ (Set.range fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z) →
      b ∈ Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (σ' (Uq.E ℂ q _ i)) (k i)⁻¹) B) → ⁅a, b⁆ ∈ σ.range := by
    intro a b ha hb
    refine lie_mem_of_span (R := σ.range.toSubmodule) ?_ ha hb
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
    simp only [hσ'E]
    exact hT.lie_foldr_mem (R := σ.range) hC hq (fun i => ⟨_, rfl⟩) (fun i => ⟨_, rfl⟩)
      (fun i => ⟨_, hk i⟩)
      (fun i => ⟨_, map_K_neg_root hk i⟩) hZw hBw hZlow hBlow hZB w w'
  have hdet : ∀ y ∈ σ.range, p y = 0 → y = 0 := by rintro _ ⟨u, rfl⟩ h; exact hker u h
  have hR : ∀ i, e i ∈ σ.range ∧ f i ∈ σ.range ∧ (k i : A) ∈ σ.range ∧
      (((k i)⁻¹ : Aˣ) : A) ∈ σ.range := fun i =>
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, hk i⟩, ⟨_, map_K_neg_root hk i⟩⟩
  have hc : ∀ i, qInt (qPow C q i) (C.cartan i i) ≠ 0 := fun i =>
    _root_.QuantumAffine.qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num)
  -- the four brackets of opposite degrees
  have hHG : ∀ a b, Commute (H₁ a) (G b) := fun a b => by
    refine commute_iff_lie_eq.2 (hdet _ (hmix (hH₁S a) (hGS b)) ?_)
    rw [Ring.lie_def, map_sub, map_mul, map_mul, (hval a).2.1, (hval' b).2.1]
    exact sub_eq_zero.2 (commute_map_h hπ a b _ _).neg_right.eq
  have hHY : ∀ a i', ⁅H₁ a, Y i'⁆ = qInt (qPow C q a) (C.cartan a i') • e i' := fun a i' => by
    refine sub_eq_zero.1 (hdet _ (sub_mem (hmix (hH₁S a) (hYS i'))
      (σ.range.smul_mem (hR i').1 _)) ?_)
    rw [Ring.lie_def, map_sub, map_sub, map_mul, map_mul, map_smul, (hval a).2.1, (hval' i').1,
      hpe, map_h_commutator_x hπ, sub_eq_zero]
    simp
  have hGX : ∀ a i', ⁅G a, X i'⁆ = qInt (qPow C q a) (C.cartan a i') • f i' := fun a i' => by
    rw [← lie_skew]
    refine sub_eq_zero.1 (hdet _ (sub_mem (neg_mem (hmix (hXS i') (hGS a)))
      (σ.range.smul_mem (hR i').2.1 _)) ?_)
    rw [Ring.lie_def, map_sub, map_neg, map_sub, map_mul, map_mul, map_smul, (hval i').1,
      (hval' a).2.1, hpf, neg_sub, neg_mul, mul_neg, ← neg_sub', map_h_commutator_x hπ,
      sub_eq_zero]
    simp [qInt_neg, inv_neg]
  have hYX : ∀ i i', ⁅Y i, X i'⁆ = if i = i' then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      ((k i : A) - ((k i)⁻¹ : Aˣ)) else 0 := fun i i' => by
    have hm : ⁅Y i, X i'⁆ ∈ σ.range := by rw [← lie_skew]; exact neg_mem (hmix (hXS i') (hYS i))
    split_ifs with h
    · subst h
      refine sub_eq_zero.1 (hdet _ (sub_mem hm (σ.range.smul_mem
        (sub_mem (hR i).2.2.1 (hR i).2.2.2) _)) ?_)
      rw [Ring.lie_def, map_sub, map_sub, map_mul, map_mul, map_smul, map_sub, (hval' i).1,
        (hval i).1, hpk, hpk', map_x_commutator hπ, neg_add_cancel, phi_zero, phi_zero,
        kImage_val, kImage_inv_val, sub_self]
    · refine hdet _ hm ?_
      rw [Ring.lie_def, map_sub, map_mul, map_mul, (hval' i).1, (hval i').1, ← map_mul, ← map_mul,
        x_mul_x_of_ne h, sub_self]
  have hHM : ∀ a i', ⁅H₁ a, M i'⁆ = -(qInt (qPow C q a) (C.cartan a i') • f i') := fun a i' => by
    refine smul_right_injective A (hc i') ?_
    beta_reduce
    rw [← lie_smul, ← hGf', leibniz_lie, (hHG a i').lie_eq, zero_lie, zero_add, hH₁f, lie_neg,
      lie_smul, hGX, smul_comm, smul_neg]
  have hGP : ∀ a i', ⁅G a, P i'⁆ = -(qInt (qPow C q a) (C.cartan a i') • e i') := fun a i' => by
    refine smul_right_injective A (hc i') ?_
    beta_reduce
    rw [← lie_smul, ← hH₁e, leibniz_lie, (hHG i' a).symm.lie_eq, zero_lie, zero_add, hGe', lie_neg,
      lie_smul, hHY, smul_comm, smul_neg]
  have hPM : ∀ i i', ⁅P i, M i'⁆ = if i = i' then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      ((k i : A) - ((k i)⁻¹ : Aˣ)) else 0 := fun i i' => by
    have h0 : ⁅H₁ i, ⁅e i, M i'⁆⁆ = 0 := by
      rw [← lie_skew (e i), hMe', lie_neg]
      split_ifs with h
      · rw [((hH₁k i' i).symm.units_inv_right.mul_right (hHG i i')).lie_eq, neg_zero]
      · rw [lie_zero, neg_zero]
    refine smul_right_injective A (hc i) ?_
    beta_reduce
    rw [← smul_lie, ← hH₁e, lie_lie, h0, zero_sub, hHM, lie_neg, neg_neg, lie_smul,
      Ring.lie_def (e i), hT.comm i i']
    split_ifs with h
    · subst h; rfl
    · simp
  -- the seed
  let xs : ℤˣ → I → ℤ → A := fun s i r =>
    if r = 0 then (if s = 1 then e i else f i)
    else if r = 1 then (if s = 1 then P i else X i)
    else (if s = 1 then Y i else M i)
  let Hs : ℤˣ → I → A := fun t i => if t = 1 then H₁ i else -G i
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  have hr : ∀ r : ℤ, |r| ≤ 1 → r = 0 ∨ r = 1 ∨ r = -1 := fun r h => by rw [abs_le] at h; omega
  have hfold : ∀ (a : I → A) (u : I → Aˣ) (σ₀ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A) (b : A)
      (_ : ∀ i, σ₀ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = u i)
      (_ : ∀ i, σ₀ (Uq.F ℂ q _ i) = a i) (w : List I),
      ∃ v, w.foldr (fun i => adLower (a i) (u i)) b = adjointHom σ₀ v b := by
    intro a u σ₀ b hu ha w
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons i w ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨Uq.F ℂ q _ i * v, ?_⟩
      rw [List.foldr_cons, hv, ← ha, ← adjointHom_F hu, map_mul, End.mul_apply]
  have horbit : ∀ {σ₀ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A} {u : I → Aˣ} {T y : A}
      (_ : ∀ i, σ₀ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = u i),
      y ∈ Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (σ₀ (Uq.E ℂ q _ i)) (u i)) T) →
      ∃ v, adjointHom σ₀ v T = y := by
    intro σ₀ u T y hu hy
    refine LinearMap.mem_range.1 ((Submodule.span_le.2 ?_ :
      _ ≤ LinearMap.range ((LinearMap.applyₗ (R := ℂ) T).comp (adjointHom σ₀).toLinearMap)) hy)
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons i w ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨Uq.E ℂ q _ i * v, ?_⟩
      simp only [List.foldr_cons, ← hv, ← adjointHom_E hu]
      simp
  have hplow : ∀ (a : A) (u : Aˣ) y, p (adLower a u y) =
      adLower (p a) (Units.map (p : A →* A₀) u) (p y) := fun a u y => by
    simp [adLower_apply, ← map_inv]
  have hpfold : ∀ (a : I → A) (u : I → Aˣ) (b : A) (w : List I),
      p (w.foldr (fun i => adLower (a i) (u i)) b) =
        w.foldr (fun i => adLower (p (a i)) (Units.map (p : A →* A₀) (u i))) (p b) := by
    intro a u b w
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, List.foldr_cons, hplow, ih]
  refine ⟨xs, Hs, ?_, fun i => by simp [xs, e], fun i => by simp [xs, f, hn], ?_, ?_⟩
  rotate_left
  · simp only [xs, hn, if_false, if_true, one_ne_zero]
    obtain ⟨v, hv⟩ := hfold f k σ (X j) hk (fun _ => rfl) l
    obtain ⟨w, hw⟩ := horbit hk (hXS j)
    rw [hv, ← hw, ← End.mul_apply, ← map_mul, ← sub_eq_zero]
    have h := hinjZ (v * w - 1)
    simp only [map_sub, map_one, LinearMap.sub_apply, End.one_apply] at h
    refine h ?_
    rw [map_mul, End.mul_apply, hw, ← hv, hpfold, hpZ, (hval j).1, sub_eq_zero]
    simp [hpf, hpku]
  · simp only [xs, if_true, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, if_false]
    obtain ⟨v, hv⟩ := hfold e (fun i => (k i)⁻¹) σ' (Y j) hk' hσ'F l
    obtain ⟨w, hw⟩ := horbit hk' (hYS j)
    rw [hv, ← hw, ← End.mul_apply, ← map_mul, ← sub_eq_zero]
    have h := hinjB (v * w - 1)
    simp only [map_sub, map_one, LinearMap.sub_apply, End.one_apply] at h
    refine h ?_
    rw [map_mul, End.mul_apply, hw, ← hv, hpfold, hpB, (hval' j).1, sub_eq_zero]
    simp [hpe, map_inv, hpku]
  exact
    { k_comm := hT.k_comm
      k_x := fun s i i' r hr' => by
        rcases Int.units_eq_one_or s with rfl | rfl <;> rcases hr r hr' with rfl | rfl | rfl <;>
          simp only [xs, hn, if_true, if_false, one_ne_zero, Units.val_one, Units.val_neg, one_mul,
            neg_one_mul, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide]
        · exact hT.k_mul_e i i'
        · exact hPk i i'
        · have h := inv_mul_smul (hYk i i')
          rwa [inv_inv, zpow_neg, inv_inv] at h
        · exact hT.k_mul_f i i'
        · exact hXk i i'
        · have h := inv_mul_smul (hMk i i')
          rwa [inv_inv, ← zpow_neg] at h
      k_H := fun i t a => by
        rcases Int.units_eq_one_or t with rfl | rfl <;> simp only [Hs, hn, if_true, if_false]
        · exact hH₁k i a
        · exact (Commute.units_inv_left_iff.1 (hGk i a)).neg_right
      H_x := fun t s a i' r hr1 hr2 => by
        rcases Int.units_eq_one_or t with rfl | rfl <;>
          rcases Int.units_eq_one_or s with rfl | rfl <;>
          rcases hr r hr1 with rfl | rfl | rfl <;>
          first
            | exact absurd hr2 (by decide)
            | simp [xs, Hs, hn, hH₁e, hH₁f, hHY, hHM, hGe', hGf', hGP, hGX]
      x_zero := fun i r hr' => by
        rcases hr r hr' with rfl | rfl | rfl <;> simp only [xs, hn, if_true, if_false, one_ne_zero,
          neg_zero, neg_neg, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide]
        · rw [Ring.lie_def, hT.comm i i, if_pos rfl]
        · rw [hPM, if_pos rfl]
        · rw [hYX, if_pos rfl]
      x_unit_left := fun i t => by
        rcases Int.units_eq_one_or t with rfl | rfl <;> simp [xs, Hs, hn]
        · rw [hPf, if_pos rfl]
        · rw [← lie_skew, hFY', if_pos rfl]
      x_unit_right := fun i t => by
        rcases Int.units_eq_one_or t with rfl | rfl <;> simp [xs, Hs, hn]
        · rw [hEX, if_pos rfl]
        · rw [← lie_skew, hMe', if_pos rfl]
      x_ne_zero := fun i i' hne r hr' => by
        refine commute_iff_lie_eq.2 ?_
        rcases hr r hr' with rfl | rfl | rfl <;> simp only [xs, hn, if_true, if_false, one_ne_zero,
          neg_zero, neg_neg, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide]
        · rw [Ring.lie_def, hT.comm i i', if_neg hne]
        · rw [hPM, if_neg hne]
        · rw [hYX, if_neg hne]
      serre := fun s i i' hne => by
        rcases Int.units_eq_one_or s with rfl | rfl
        · simpa [xs, e, qSerre, map_sum, qPow] using congrArg σ (Uq.qSerre_E hne)
        · simpa [xs, f, hn, qSerre, map_sum, qPow] using congrArg σ (Uq.qSerre_F hne) }

end QuantumGroup.QuantumAffine
