/-
The image of a flat endomorphism is free if it is so on a slice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.SliceTorsion
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Flat endomorphisms on a slice

Vector fields act on a finite free module over a local domain by the Leibniz rule and commute with
an endomorphism that is a projection up to a factor.  Its image is free if it is so on the slice on
which the parameters of the fields vanish.

## Main results

* `StatementNotions.GenusOne.linearIndependent_and_range_eq_span`
-/

open IsLocalRing Module

/-- An additive map that keeps a submodule acts on the quotient. -/
theorem Submodule.exists_addMonoidHom_quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : Submodule R M} {f : M →+ M} (hf : ∀ x ∈ P, f x ∈ P) :
    ∃ f' : M ⧸ P →+ M ⧸ P, ∀ x, f' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  ⟨QuotientAddGroup.map P.toAddSubgroup P.toAddSubgroup f hf, fun _ => rfl⟩

/-- The products with a larger ideal in the quotient of a module. -/
theorem Submodule.mk_mem_map_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I J : Ideal R} (h : I ≤ J) {x : M} :
    (Submodule.Quotient.mk x : M ⧸ (I • ⊤ : Submodule R M)) ∈
      (J.map (Ideal.Quotient.mk I) • ⊤ : Submodule (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M))) ↔
        x ∈ (J • ⊤ : Submodule R M) := by
  constructor
  · intro hx
    generalize hx' : (Submodule.Quotient.mk x : M ⧸ (I • ⊤ : Submodule R M)) = x' at hx
    induction hx using Submodule.smul_induction_on' generalizing x with
    | smul a' ha z' _ =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z'
      have h1 := Submodule.smul_mono h le_rfl
        ((Submodule.Quotient.eq (I • ⊤ : Submodule R M) (x := x) (y := a • z)).1 hx')
      have h2 : a • z ∈ (J • ⊤ : Submodule R M) :=
        Submodule.smul_mem_smul ((Ideal.mem_quotient_iff_mem h).1 ha) trivial
      simpa using add_mem h1 h2
    | add x' _ y' _ hx hy =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y'
      have h1 := hx (x := x - z) (by rw [Submodule.Quotient.mk_sub, hx', add_sub_cancel_right])
      simpa using add_mem h1 (hy rfl)
  · intro hx
    induction hx using Submodule.smul_induction_on' with
    | smul a ha z _ =>
      exact Submodule.smul_mem_smul (M := M ⧸ (I • ⊤ : Submodule R M))
        (n := Submodule.Quotient.mk z) (Ideal.mem_map_of_mem _ ha) trivial
    | add x _ y _ hx hy => exact add_mem hx hy

namespace StatementNotions.GenusOne

variable {O M : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra ℚ O]
  [AddCommGroup M] [Module O M] [Module.Finite O M]

/-- One step: from the slice `y = 0` to the whole space. -/
theorem linearIndependent_and_range_eq_span_of_slice [IsLocalRing O] [IsTorsionFree O M] {y : O}
    (hy : y ∈ maximalIdeal O) (hy' : Prime y) (ξ : Derivation ℤ O O) (hξ : ξ y = 1) (D : M →+ M)
    (hD : ∀ (r : O) (m : M), D (r • m) = ξ r • m + r • D m) (p : M →ₗ[O] M)
    (hp : ∀ m, D (p m) = p (D m)) {c : O} (hpc : ∀ m, p (p m) = c • p m) (hc : ¬ y ∣ c)
    {κ : Type*} [Fintype κ] (e : κ → M) (he : ∀ m, ∃ (a : κ → O) (m' : M),
      p m - ∑ i, a i • p (e i) = y • m')
    (he' : ∀ (a : κ → O) (m' : M), ∑ i, a i • p (e i) = y • m' → ∀ i, y ∣ a i) :
    LinearIndependent O (fun i => p (e i)) ∧
      LinearMap.range p = Submodule.span O (Set.range fun i => p (e i)) := by
  have hspan : Submodule.span O (Set.range fun i => p (e i)) ≤ LinearMap.range p :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  -- elements of the image that are divisible by `y` are so in the image
  have h1 {x : M} (hx : x ∈ LinearMap.range p) {m' : M} (h : x = y • m') :
      ∃ x' ∈ LinearMap.range p, x = y • x' := by
    let D' : LinearMap.range p →+ LinearMap.range p :=
      { toFun x := ⟨D x.1, by obtain ⟨_, m, rfl⟩ := x; exact ⟨D m, (hp m).symm⟩⟩
        map_zero' := Subtype.ext (map_zero D)
        map_add' x x' := Subtype.ext (map_add D x.1 x'.1) }
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨x', hx'⟩ := exists_eq_smul_of_smul_eq (M := LinearMap.range p) ξ hy' hξ D'
      (fun r x => Subtype.ext (hD r x.1)) hc (m := ⟨p m, m, rfl⟩) (m' := ⟨p m', m', rfl⟩)
      (Subtype.ext ((hpc m).symm.trans (by rw [h, map_smul]; rfl)))
    exact ⟨x', x'.2, congrArg Subtype.val hx'⟩
  refine ⟨Fintype.linearIndependent_iff.2 fun a ha i => ?_, le_antisymm ?_ hspan⟩
  · have h2 (n : ℕ) : ∀ a : κ → O, ∑ i, a i • p (e i) = 0 → ∀ i, y ^ n ∣ a i := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro a ha i
        choose b hb using he' a 0 (by rw [ha, smul_zero])
        rw [hb, pow_succ']
        refine mul_dvd_mul_left y (ih b (smul_right_injective M hy'.ne_zero ?_) i)
        simp only [Finset.smul_sum, smul_zero, smul_smul, ← hb, ha]
    by_contra h0
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hy'.not_isUnit h0
    exact hn (h2 _ a ha i)
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {y})
      (IsNoetherian.noetherian _) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact (Ideal.span_singleton_le_iff_mem _).2 hy
    · rintro _ ⟨m, rfl⟩
      obtain ⟨a, m', h⟩ := he m
      have h3 : ∑ i, a i • p (e i) ∈ Submodule.span O (Set.range fun i => p (e i)) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨x', hx', h⟩ := h1 (sub_mem ⟨m, rfl⟩ (hspan h3)) h
      rw [← sub_add_cancel (p m) (∑ i, a i • p (e i)), h, add_comm]
      exact Submodule.add_mem_sup h3
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hx')

/-- **The image of a flat endomorphism is free** if it is so on a slice. -/
theorem linearIndependent_and_range_eq_span [IsLocalRing O] [Module.Free O M] {n : ℕ}
    {y : Fin n → O} (hy : ∀ j, y j ∈ maximalIdeal O)
    (hy' : ∀ j : Fin (n + 1), (Ideal.span (y '' {i | i.castSucc < j})).IsPrime)
    (ξ : Fin n → Derivation ℤ O O) (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0)
    (D : Fin n → M →+ M) (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m)
    (p : M →ₗ[O] M) (hp : ∀ i m, D i (p m) = p (D i m)) {c : O} (hpc : ∀ m, p (p m) = c • p m)
    (hc : c ∉ Ideal.span (Set.range y)) {κ : Type*} [Fintype κ] (e : κ → M)
    (he : ∀ m, ∃ a : κ → O, p m - ∑ i, a i • p (e i) ∈
      Ideal.span (Set.range y) • (⊤ : Submodule O M))
    (he' : ∀ a : κ → O, ∑ i, a i • p (e i) ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M) →
      ∀ i, a i ∈ Ideal.span (Set.range y)) :
    LinearIndependent O (fun i => p (e i)) ∧
      LinearMap.range p = Submodule.span O (Set.range fun i => p (e i)) := by
  induction n generalizing O M with
  | zero =>
    simp only [Set.range_eq_empty, Ideal.span_empty, Submodule.bot_smul, Submodule.mem_bot,
      sub_eq_zero] at he he'
    refine ⟨Fintype.linearIndependent_iff.2 he', le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨a, ha⟩ := he m
      rw [ha]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  | succ n ih =>
    let I := Ideal.span {y 0}
    let J := Ideal.span (Set.range y)
    have hI : I.IsPrime := by
      convert hy' 1
      ext a
      constructor
      · rintro rfl
        exact ⟨0, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rw [show i = 0 from Fin.ext (by simpa [Fin.lt_def] using hi)]
        rfl
    have hp0 : Prime (y 0) := (Ideal.span_singleton_prime fun h => by
      simpa [h] using hξ 0 0).1 hI
    have hIJ : I ≤ J := Ideal.span_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩)
    have hJ : J.map (Ideal.Quotient.mk I) =
        Ideal.span (Set.range fun i : Fin n => Ideal.Quotient.mk I (y i.succ)) := by
      have h : Ideal.Quotient.mk I (y 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [Ideal.map_span, ← Set.range_comp, Fin.range_fin_succ, Function.comp_apply, h]
      exact Submodule.span_insert_zero
    have : IsLocalRing (O ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    let M' := M ⧸ (I • ⊤ : Submodule O M)
    have : Module.Finite (O ⧸ I) M' := .of_restrictScalars_finite O _ _
    have : Module.Free (O ⧸ I) M' := .of_equiv <|
      (TensorProduct.quotTensorEquivQuotSMul M I).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    let p' : M' →ₗ[O ⧸ I] M' := (Submodule.mapQ _ _ p
      (Submodule.smul_top_le_comap_smul_top I p)).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    have hmem {x : M} (hx : x ∈ (I • ⊤ : Submodule O M)) : ∃ z, x = y 0 • z := by
      rw [Submodule.ideal_span_singleton_smul] at hx
      obtain ⟨z, -, rfl⟩ := hx
      exact ⟨z, rfl⟩
    have hmem' (z : M) : y 0 • z ∈ (I • ⊤ : Submodule O M) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    choose ξ' hξ' using fun i : Fin n => Submodule.exists_addMonoidHom_quotient (P := I)
      (f := (ξ i.succ).toLinearMap.toAddMonoidHom) fun x hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        change ξ i.succ (a * y 0) ∈ I
        rw [Derivation.leibniz, hξ, if_neg (Fin.succ_ne_zero i), smul_zero, zero_add]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    choose D' hD' using fun i : Fin n => Submodule.exists_addMonoidHom_quotient
      (P := (I • ⊤ : Submodule O M)) (f := D i.succ) fun x hx => by
        obtain ⟨z, rfl⟩ := hmem hx
        rw [hD, hξ, if_neg (Fin.succ_ne_zero i), zero_smul, zero_add]
        exact hmem' _
    have hξ'' (i) (a : O) : ξ' i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (ξ i.succ a) :=
      hξ' i a
    have hsum (a : κ → O) : ∑ i, Ideal.Quotient.mk I (a i) • p' (Submodule.Quotient.mk (e i)) =
        (Submodule.Quotient.mk (∑ i, a i • p (e i)) : M') := by
      refine Eq.trans ?_ (map_sum (Submodule.mkQ (I • ⊤ : Submodule O M)) _ _).symm
      rfl
    have h1 := ih (O := O ⧸ I) (M := M') (y := fun i => Ideal.Quotient.mk I (y i.succ))
      (fun i => ?_) (fun j => ?_) (fun i => .mk' (ξ' i).toIntLinearMap fun a b => ?_)
      (fun i j => ?_) D' (fun i r m => ?_) p' (fun i m => ?_) (c := Ideal.Quotient.mk I c)
      (fun m => ?_) (fun h => hc ?_) (fun i => Submodule.Quotient.mk (e i)) (fun m => ?_)
      (fun a ha i => ?_)
    · refine linearIndependent_and_range_eq_span_of_slice (hy 0) hp0 (ξ 0) (by simp [hξ]) (D 0)
        (hD 0) p (hp 0) hpc (fun h => hc (hIJ (Ideal.mem_span_singleton.2 h))) e (fun m => ?_)
        fun a m' h i => ?_
      · have h2 : p' (Submodule.Quotient.mk m) ∈ LinearMap.range p' := ⟨_, rfl⟩
        rw [h1.2] at h2
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
        choose b hb using fun i => Ideal.Quotient.mk_surjective (a i)
        simp_rw [← hb] at ha
        rw [hsum] at ha
        exact ⟨b, hmem ((Submodule.Quotient.eq _).1 ha.symm)⟩
      · have h2 := hsum a
        rw [h, (Submodule.Quotient.mk_eq_zero _).2 (hmem' m')] at h2
        exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
          (Fintype.linearIndependent_iff.1 h1.1 _ h2 i))
    · have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
      exact (map_mem_nonunits_iff _ _).2 (hy i.succ)
    · have := hy' j.succ
      have h : I ≤ Ideal.span (y '' {i | i.castSucc < j.succ}) :=
        Ideal.span_mono (Set.singleton_subset_iff.2 ⟨0, by simp, rfl⟩)
      have h2 : (Ideal.span (y '' {i | i.castSucc < j.succ})).map (Ideal.Quotient.mk I) =
          Ideal.span ((fun i : Fin n => Ideal.Quotient.mk I (y i.succ)) ''
            {i | i.castSucc < j}) := by
        rw [Ideal.map_span]
        refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
        · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
          · rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
            exact zero_mem _
          · exact Ideal.subset_span ⟨i, Nat.succ_lt_succ_iff.1 hi, rfl⟩
        · rintro _ ⟨i, hi, rfl⟩
          exact Ideal.subset_span ⟨_, ⟨i.succ, Nat.succ_lt_succ hi, rfl⟩, rfl⟩
      rw [← h2]
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change ξ' i _ = _ • ξ' i _ + _ • ξ' i _
      rw [← map_mul, hξ'', hξ'', hξ'', Derivation.leibniz]
      rfl
    · refine (hξ'' i _).trans ?_
      rw [hξ]
      simp only [Fin.succ_inj]
      split_ifs <;> rfl
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      refine (hD' i (a • x)).trans ?_
      rw [hD]
      change _ = ξ' i _ • _ + _
      rw [hξ'', hD']
      rfl
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [hD']
      exact (hD' i (p x)).trans (congrArg _ (hp i.succ x))
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact congrArg Submodule.Quotient.mk (hpc x)
    · rw [← hJ] at h
      exact (Ideal.mem_quotient_iff_mem hIJ).1 h
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      obtain ⟨a, ha⟩ := he x
      refine ⟨fun i => Ideal.Quotient.mk I (a i), ?_⟩
      rw [hsum, ← hJ]
      exact (Submodule.mk_mem_map_smul_top_iff hIJ).2 ha
    · choose b hb using fun i => Ideal.Quotient.mk_surjective (a i)
      simp_rw [← hb] at ha ⊢
      rw [hsum, ← hJ] at ha
      rw [← hJ]
      exact Ideal.mem_map_of_mem _ (he' b ((Submodule.mk_mem_map_smul_top_iff hIJ).1 ha) i)

end StatementNotions.GenusOne
