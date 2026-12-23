/-
Modules with connections on a slice.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.StatementNotions.GenusOne.SliceFree

/-!
# Modules with connections on a slice

Let `y` be parameters of a regular local ring of characteristic zero and let vector fields `ξ i`
with `ξ i (y j) = δ i j` act on a finite module by the Leibniz rule.  Elements that are independent
on the slice `y = 0` are so to all orders, by Euler's formula, hence independent; and the quotient
of the module by its torsion has no torsion on the slice.  So it is free if the module is free up to
torsion on the slice.

## Main results

* `StatementNotions.GenusOne.linearIndependent_of_slice`: independence on the slice is independence.
* `StatementNotions.GenusOne.linearIndependent_and_span_eq_top_of_slice`: **free on the slice, free**,
  both up to torsion.
* `StatementNotions.GenusOne.exists_smul_mem_of_rank_le`,
  `StatementNotions.GenusOne.linearIndependent_and_span_eq_top_of_rank_le`: the fibre on the slice is
  not larger than the rank, so that a free quotient of it suffices.
-/

open IsLocalRing Module

namespace StatementNotions.GenusOne

section Orders

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ} {y : Fin n → O}

/-- Connections lower the order along an ideal by at most one. -/
theorem mem_pow_smul_top_of_connection {I : Ideal O} (ξ : Derivation ℤ O O) (D : M →+ M)
    (hD : ∀ (r : O) (m : M), D (r • m) = ξ r • m + r • D m) {k : ℕ} {m : M}
    (hm : m ∈ I ^ (k + 1) • (⊤ : Submodule O M)) : D m ∈ I ^ k • (⊤ : Submodule O M) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Submodule.mul_smul] at hm
    induction hm using Submodule.smul_induction_on' with
    | smul a ha m hm =>
      rw [hD]
      refine add_mem (Submodule.smul_mem _ _ hm) ?_
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha (ih hm)
    | add x _ y _ hx hy =>
      rw [map_add]
      exact add_mem hx hy

/-- Euler's formula for the functions of order `k` along a slice. -/
theorem sum_mul_sub_mem_pow (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) {k : ℕ} {x : O}
    (hx : x ∈ Ideal.span (Set.range y) ^ k) :
    ∑ j, y j * ξ j x - k * x ∈ Ideal.span (Set.range y) ^ (k + 1) := by
  set I := Ideal.span (Set.range y)
  have hy (j) : y j ∈ I := Ideal.subset_span ⟨j, rfl⟩
  have hE (x : O) : ∑ j, y j * ξ j x ∈ I := sum_mem fun j _ => I.mul_mem_right _ (hy j)
  have hL (a b : O) : ∑ j, y j * ξ j (a * b) = a * ∑ j, y j * ξ j b + b * ∑ j, y j * ξ j a := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 {b : O} (hb : b ∈ I) : ∑ j, y j * ξ j b - b ∈ I ^ 2 := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      simp [hξ]
    | zero => simp
    | add a b _ _ ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring
    | smul c b hb hb' =>
      rw [smul_eq_mul, hL, show c * ∑ j, y j * ξ j b + b * ∑ j, y j * ξ j c - c * b =
        c * (∑ j, y j * ξ j b - b) + b * ∑ j, y j * ξ j c by ring, pow_two]
      exact add_mem (Ideal.mul_mem_left _ _ (pow_two I ▸ hb')) (Ideal.mul_mem_mul hb (hE c))
  induction k generalizing x with
  | zero => simpa using hE x
  | succ k ih =>
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [hL, show a * ∑ j, y j * ξ j b + b * ∑ j, y j * ξ j a - (k + 1 : ℕ) * (a * b) =
        (∑ j, y j * ξ j a - k * a) * b + a * (∑ j, y j * ξ j b - b) by push_cast; ring]
      refine add_mem (pow_succ I (k + 1) ▸ Ideal.mul_mem_mul (ih ha) hb) ?_
      rw [add_assoc, pow_add]
      exact Ideal.mul_mem_mul ha (h1 hb)
    | add a _ b _ ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring

/-- **Elements that are independent on a slice** are independent if vector fields across the slice
act on the module. -/
theorem linearIndependent_of_slice [IsLocalRing O] [IsNoetherianRing O] [Algebra ℚ O]
    (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
    (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {κ : Type*} [Fintype κ]
    {e : κ → M} (he : ∀ a : κ → O, ∑ i, a i • e i ∈ Ideal.span (Set.range y) •
      (⊤ : Submodule O M) → ∀ i, a i ∈ Ideal.span (Set.range y)) : LinearIndependent O e := by
  set I := Ideal.span (Set.range y)
  have key (k : ℕ) : ∀ a : κ → O, (∀ i, a i ∈ I ^ k) →
      ∑ i, a i • e i ∈ I ^ (k + 1) • (⊤ : Submodule O M) → ∀ i, a i ∈ I ^ (k + 1) := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      intro a ha h i
      have h1 (j) : ξ j (a i) ∈ I ^ (k + 1) := by
        refine ih (fun i => ξ j (a i)) (fun i => ?_) ?_ i
        · simpa using mem_pow_smul_top_of_connection (M := O) (ξ j)
            (ξ j).toLinearMap.toAddMonoidHom (fun r m => by simp [mul_comm, add_comm])
            (m := a i) (by simpa using ha i)
        · have h2 := mem_pow_smul_top_of_connection (ξ j) (D j) (hD j) h
          have h3 : ∑ i, a i • D j (e i) ∈ I ^ (k + 1) • (⊤ : Submodule O M) :=
            sum_mem fun i _ => Submodule.smul_mem_smul (ha i) trivial
          simp only [map_sum, hD, Finset.sum_add_distrib] at h2
          exact (Submodule.add_mem_iff_left _ h3).1 h2
      have h2 := sum_mul_sub_mem_pow ξ hξ (ha i)
      have h3 : ∑ j, y j * ξ j (a i) ∈ I ^ (k + 1 + 1) := sum_mem fun j _ =>
        pow_succ' I (k + 1) ▸ Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) (h1 j)
      have h4 := Ideal.mul_mem_left _ (algebraMap ℚ O ((k + 1 : ℕ) : ℚ)⁻¹)
        ((Submodule.sub_mem_iff_right _ h3).1 h2)
      rwa [← mul_assoc, ← map_natCast (algebraMap ℚ O), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), map_one, one_mul] at h4
  refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
  have h (k : ℕ) : ∀ i, a i ∈ I ^ k := by
    induction k with
    | zero => simp
    | succ k ih => exact key k a ih (by rw [ha]; exact zero_mem _)
  have h1 : a i ∈ ⨅ k : ℕ, I ^ k := (Submodule.mem_iInf _).2 fun k => h k i
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing I fun h => (maximalIdeal.isMaximal O).ne_top
    (top_le_iff.1 (h ▸ Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)))] at h1

end Orders

variable {O M : Type*} [CommRing O] [IsRegularLocalRing O] [Algebra ℚ O] [AddCommGroup M]
  [Module O M] {n : ℕ} {y : Fin n → O}

/-- **No torsion on a slice** with several parameters. -/
theorem mem_smul_top_of_smul_mem [Module.Finite O M] [IsTorsionFree O M]
    (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
    (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {s : O}
    (hs : s ∉ Ideal.span (Set.range y)) {m : M}
    (hm : s • m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M)) :
    m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M) := by
  have := IsRegularLocalRing.isDomain O
  induction n generalizing O M with
  | zero =>
    simp only [Set.range_eq_empty, Ideal.span_empty, Submodule.bot_smul, Submodule.mem_bot,
      smul_eq_zero] at hm hs ⊢
    exact hm.resolve_left hs
  | succ n ih =>
    have h0 : y 0 ∉ maximalIdeal O ^ 2 := fun h0 => by
      have h1 := mem_pow_smul_top_of_connection (M := O) (I := maximalIdeal O) (k := 1) (ξ 0)
        (ξ 0).toLinearMap.toAddMonoidHom (fun r m => by simp [mul_comm, add_comm])
        (m := y 0) (by simpa using h0)
      simp [hξ] at h1
    obtain ⟨_, -⟩ := IsRegularLocalRing.quotient_span_singleton_of_notMem_sq (hy 0) h0
    let I := Ideal.span {y 0}
    let J := Ideal.span (Set.range y)
    have := IsRegularLocalRing.isDomain (O ⧸ I)
    have hp0 : Prime (y 0) := (Ideal.span_singleton_prime fun h => by
      simpa [h] using hξ 0 0).1 ((Ideal.Quotient.isDomain_iff_prime I).1 this)
    have hIJ : I ≤ J := Ideal.span_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩)
    have hJ : J.map (Ideal.Quotient.mk I) =
        Ideal.span (Set.range fun i : Fin n => Ideal.Quotient.mk I (y i.succ)) := by
      have h : Ideal.Quotient.mk I (y 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [Ideal.map_span, ← Set.range_comp, Fin.range_fin_succ, Function.comp_apply, h]
      exact Submodule.span_insert_zero
    let M' := M ⧸ (I • ⊤ : Submodule O M)
    have hmem {x : M} : x ∈ (I • ⊤ : Submodule O M) ↔ ∃ z, x = y 0 • z := by
      rw [Submodule.ideal_span_singleton_smul]
      exact ⟨fun ⟨z, _, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, trivial, h.symm⟩⟩
    have : Module.Finite (O ⧸ I) M' := .of_restrictScalars_finite O _ _
    have : IsTorsionFree (O ⧸ I) M' := by
      refine .of_smul_eq_zero fun s x h => or_iff_not_imp_left.2 fun hs => ?_
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨z, hz⟩ := hmem.1 ((Submodule.Quotient.mk_eq_zero (I • ⊤ : Submodule O M)).1 h)
      exact (Submodule.Quotient.mk_eq_zero _).2 (hmem.2 (exists_eq_smul_of_smul_eq (ξ 0) hp0
        (by simp [hξ]) (D 0) (hD 0) (fun h => hs (Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton.2 h))) hz))
    choose ξ' hξ' using fun i : Fin n => Submodule.exists_addMonoidHom_quotient (P := I)
      (f := (ξ i.succ).toLinearMap.toAddMonoidHom) fun x hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        change ξ i.succ (a * y 0) ∈ I
        rw [Derivation.leibniz, hξ, if_neg (Fin.succ_ne_zero i), smul_zero, zero_add]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    choose D' hD' using fun i : Fin n => Submodule.exists_addMonoidHom_quotient
      (P := (I • ⊤ : Submodule O M)) (f := D i.succ) fun x hx => by
        obtain ⟨z, rfl⟩ := hmem.1 hx
        rw [hD, hξ, if_neg (Fin.succ_ne_zero i), zero_smul, zero_add]
        exact hmem.2 ⟨_, rfl⟩
    have hξ'' (i) (a : O) : ξ' i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (ξ i.succ a) :=
      hξ' i a
    rw [← Submodule.mk_mem_map_smul_top_iff hIJ, hJ] at hm ⊢
    refine ih (O := O ⧸ I) (M := M') (y := fun i => Ideal.Quotient.mk I (y i.succ))
      (fun i => ?_) (fun i => .mk' (ξ' i).toIntLinearMap fun a b => ?_) (fun i j => ?_) D'
      (fun i r m => ?_) (s := Ideal.Quotient.mk I s) (fun h => hs ?_) hm inferInstance
    · have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
      exact (map_mem_nonunits_iff _ _).2 (hy i.succ)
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
    · rwa [← hJ, Ideal.mem_quotient_iff_mem hIJ] at h

section

variable (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
  (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
  (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {κ : Type*} [Fintype κ]
  (e : κ → M)

include hy hξ hD

/-- **Free up to torsion on a slice, free up to torsion**: a finite module on which vector fields
across the slice act is free modulo torsion if it is so on the slice. -/
theorem linearIndependent_and_span_eq_top_of_slice [Module.Finite O M] {N : Type*} [AddCommGroup N]
    [Module O N] [IsTorsionFree O N] {π : M →ₗ[O] N} (hπ : Function.Surjective π)
    (hπ' : ∀ m, π m = 0 → ∃ s : O, s ≠ 0 ∧ s • m = 0)
    (he : ∀ m, ∃ s ∉ Ideal.span (Set.range y), ∃ a : κ → O,
      s • (m - ∑ i, a i • e i) ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M))
    (he' : ∀ s ∉ Ideal.span (Set.range y), ∀ a : κ → O,
      s • ∑ i, a i • e i ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M) →
        ∀ i, a i ∈ Ideal.span (Set.range y)) :
    LinearIndependent O (fun i => π (e i)) ∧
      Submodule.span O (Set.range fun i => π (e i)) = ⊤ := by
  have := IsRegularLocalRing.isDomain O
  have hI : Ideal.span (Set.range y) ≤ maximalIdeal O :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h1 : (1 : O) ∉ Ideal.span (Set.range y) := fun h =>
    (maximalIdeal O).ne_top_iff_one.1 (maximalIdeal.isMaximal O).ne_top (hI h)
  have h2 := linearIndependent_of_slice hy ξ hξ D hD (e := e) fun a ha =>
    he' 1 h1 a (by rwa [one_smul])
  refine ⟨Fintype.linearIndependent_iff.2 fun a ha i => ?_, ?_⟩
  · obtain ⟨s, hs, h⟩ := hπ' (∑ i, a i • e i) (by simpa using ha)
    rw [Finset.smul_sum] at h
    simp only [smul_smul] at h
    exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 h2 _ h i)).resolve_left hs
  · -- the fields act on the quotient, too
    let D' (i) : N →+ N := π.toAddMonoidHom.liftOfSurjective hπ
      ⟨π.toAddMonoidHom.comp (D i), fun m hm => by
        obtain ⟨s, hs, h⟩ := hπ' m hm
        have h3 := congrArg π ((hD i s m).symm.trans (by rw [h, map_zero]))
        rw [map_add, map_smul, map_smul, show π m = 0 from hm, smul_zero, zero_add, map_zero] at h3
        exact (smul_eq_zero.1 h3).resolve_left hs⟩
    have hD' (i m) : D' i (π m) = π (D i m) :=
      π.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _ m
    have : Module.Finite O N := .of_surjective π hπ
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span (Set.range y)) Module.Finite.fg_top ?_ fun x _ => ?_)
    · rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    · obtain ⟨m, rfl⟩ := hπ x
      obtain ⟨s, hs, a, ha⟩ := he m
      have h3 := mem_smul_top_of_smul_mem hy ξ hξ D' (fun i r x => by
        obtain ⟨m, rfl⟩ := hπ x
        rw [← map_smul, hD', hD, map_add, map_smul, map_smul, hD']) hs
        (m := π (m - ∑ i, a i • e i)) (by
          rw [← map_smul]
          exact Submodule.smul_top_le_comap_smul_top _ π ha)
      rw [← sub_add_cancel m (∑ i, a i • e i), map_add, add_comm]
      refine Submodule.add_mem_sup ?_ h3
      rw [map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The rank bounds the fibre on the slice**: what a free quotient of the slice of the same rank
forgets is torsion. -/
theorem exists_smul_mem_of_rank_le {Z : Type*} [AddCommGroup Z] [Module O Z] (ψ : M →ₗ[O] Z)
    (hψ : ∀ a ∈ Ideal.span (Set.range y), ∀ m, ψ (a • m) = 0)
    (he : ∀ a : κ → O, ∑ i, a i • ψ (e i) = 0 → ∀ i, a i ∈ Ideal.span (Set.range y))
    (hM : Module.rank O M ≤ Fintype.card κ) {m : M} (hm : ψ m = 0) :
    ∃ s ∉ Ideal.span (Set.range y), s • m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M) := by
  have := IsRegularLocalRing.isDomain O
  by_contra! h
  -- otherwise the element is independent of the others
  have h1 := linearIndependent_of_slice hy ξ hξ D hD (e := fun i : Option κ => i.elim m e)
    fun a ha => by
      have hle : Ideal.span (Set.range y) • (⊤ : Submodule O M) ≤ LinearMap.ker ψ :=
        Submodule.smul_le.2 fun a ha m _ => hψ a ha m
      have h2 := he (fun i => a (some i)) (by simpa [Fintype.sum_option, hm] using hle ha)
      rw [Fintype.sum_option] at ha
      have h3 : ∑ i, a (some i) • e i ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M) :=
        sum_mem fun i _ => Submodule.smul_mem_smul (h2 i) trivial
      have h4 := (Submodule.add_mem_iff_left _ h3).1 ha
      exact fun i => i.rec (by_contra fun h5 => h _ h5 h4) h2
  have h2 := h1.cardinal_lift_le_rank.trans (Cardinal.lift_le.2 hM)
  simp at h2

/-- **From the slice to the whole space**: the values of `ψ` on the `e i` are a basis of a free
module over the slice, and the rank of the module is not larger than their number. -/
theorem linearIndependent_and_span_eq_top_of_rank_le [Module.Finite O M] {N : Type*}
    [AddCommGroup N] [Module O N] [IsTorsionFree O N] {π : M →ₗ[O] N} (hπ : Function.Surjective π)
    (hπ' : ∀ m, π m = 0 → ∃ s : O, s ≠ 0 ∧ s • m = 0) {Z : Type*} [AddCommGroup Z] [Module O Z]
    (ψ : M →ₗ[O] Z) (hψ : ∀ a ∈ Ideal.span (Set.range y), ∀ m, ψ (a • m) = 0)
    (he : ∀ m, ∃ a : κ → O, ψ m = ∑ i, a i • ψ (e i))
    (he' : ∀ a : κ → O, ∑ i, a i • ψ (e i) = 0 → ∀ i, a i ∈ Ideal.span (Set.range y))
    (hM : Module.rank O M ≤ Fintype.card κ) :
    LinearIndependent O (fun i => π (e i)) ∧
      Submodule.span O (Set.range fun i => π (e i)) = ⊤ := by
  have := IsRegularLocalRing.isDomain O
  refine linearIndependent_and_span_eq_top_of_slice hy ξ hξ D hD e hπ hπ' (fun m => ?_)
    fun s hs a ha i => ?_
  · obtain ⟨a, ha⟩ := he m
    obtain ⟨s, hs, h⟩ := exists_smul_mem_of_rank_le hy ξ hξ D hD e ψ hψ he' hM
      (m := m - ∑ i, a i • e i) (by simp [ha])
    exact ⟨s, hs, a, h⟩
  · have hle : Ideal.span (Set.range y) • (⊤ : Submodule O M) ≤ LinearMap.ker ψ :=
      Submodule.smul_le.2 fun a ha m _ => hψ a ha m
    have h := he' (fun i => s * a i) (by
      simpa [Finset.smul_sum, smul_smul] using hle ha) i
    simpa using mem_smul_top_of_smul_mem (M := O) hy ξ hξ
      (fun j => (ξ j).toLinearMap.toAddMonoidHom) (fun i r m => by simp [mul_comm, add_comm]) hs
      (m := a i) (by simpa using h)

end

end StatementNotions.GenusOne
