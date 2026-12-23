import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.Groups.TypeALattice

/-!
# Faithful characters of the centre in type `A`

The characters of the torus of a semisimple group of type `A` form a cyclic group modulo roots.  A
character is a combination of the simple roots with rational coefficients, and it generates this
group if none of them is an integer.  So the character is faithful on the centre, or the class that
it gives for the dual group comes from a maximal Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_sub_zsmul_mem`: the generator.
* `SatakeTheory.MainEquivalence.injective_pointCharacter_or_exists_simpleRoot`
-/

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory HopfAlgebra LanglandsStatement
  MonoidalCategory

universe u

namespace SatakeTheory.MainEquivalence

/-- The Cartan matrix of type `A` takes second differences. -/
theorem sum_mul_cartanMatrix_A {m : ℕ} {f : ℕ → ℤ} (h₀ : f 0 = 0) (hm : f (m + 1) = 0) (t : Fin m) :
    ∑ j : Fin m, f (j + 1) * CartanMatrix.A m t j = 2 * f (t + 1) - f t - f (t + 2) := by
  have h (s : ℕ) : ∑ j ∈ Finset.range s, f (j + 1) *
        (if (t : ℕ) = j then 2 else if (t : ℕ) + 1 = j ∨ j + 1 = t then -1 else 0) =
      if s < t then 0 else if s = t then -f t else
        if s = t + 1 then 2 * f (t + 1) - f t else 2 * f (t + 1) - f t - f (t + 1 + 1) := by
    induction s with
    | zero => rcases (t : ℕ).eq_zero_or_pos with h | h <;> simp [h, h₀]
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      generalize (t : ℕ) = t
      obtain h | rfl | rfl | rfl | h :
        s + 1 < t ∨ t = s + 1 ∨ s = t ∨ s = t + 1 ∨ t + 1 < s := by omega
      all_goals split_ifs <;> omega
  have ht := t.2
  have h₁ := h m
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (j + 1) *
        (if (t : ℕ) = j then 2 else if (t : ℕ) + 1 = j ∨ j + 1 = t then -1 else 0))] at h₁
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h₁.trans ?_)
  · simp [CartanMatrix.A, Fin.ext_iff]
  · rw [if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · rw [show (t : ℕ) + 2 = m + 1 by omega, hm, sub_zero]
    · rfl

/-- The inverse of the Cartan matrix of type `A`. -/
theorem sum_min_mul_cartanMatrix_A {m : ℕ} (s t : Fin m) :
    ∑ j : Fin m, min ((j : ℤ) + 1) (s + 1) * (m + 1 - max ((j : ℤ) + 1) (s + 1)) *
      CartanMatrix.A m t j = if s = t then (m : ℤ) + 1 else 0 := by
  have hs := s.2
  refine (sum_mul_cartanMatrix_A (m := m)
    (f := fun i => min (i : ℤ) (s + 1) * (m + 1 - max (i : ℤ) (s + 1))) ?_ ?_ t).trans ?_
  · simp
    omega
  · rw [max_eq_left (by omega)]
    push_cast
    ring
  · push_cast
    obtain h | rfl | h := lt_trichotomy s t
    · have h : (s : ℤ) < t := Int.ofNat_lt.2 h
      rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega),
        max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega), if_neg (by omega)]
      ring
    · rw [min_eq_right (by omega), min_eq_left (by omega), min_eq_right (by omega),
        max_eq_left (by omega), max_eq_right (by omega), max_eq_left (by omega), if_pos rfl]
      ring
    · have h : (t : ℤ) < s := Int.ofNat_lt.2 h
      rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
        max_eq_right (by omega), max_eq_right (by omega), max_eq_right (by omega),
        if_neg (by omega)]
      ring

/-- **Generators of a lattice of type `A` modulo roots**: characters without integral
coefficients. -/
theorem exists_sub_zsmul_mem {m : ℕ} {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    {ν : Fin m → Λ} {c : Fin m → Λ →+ ℤ} (hc : ∀ i j, c j (ν i) = CartanMatrix.A m i j) {x : Λ}
    {n : ℤ} {a : Fin m → ℤ} (hn : n ≠ 0) (ha : ∑ i, a i • ν i = n • x) (h : ∀ i, ¬ n ∣ a i) {y : Λ}
    {n' : ℤ} (hn' : n' ≠ 0) (hy : n' • y ∈ AddSubgroup.closure (Set.range ν)) :
    ∃ z : ℤ, y - z • x ∈ AddSubgroup.closure (Set.range ν) := by
  -- the coefficients, times `m + 1`
  let φ (s : Fin m) : Λ →+ ℤ := ∑ j : Fin m, (min ((j : ℤ) + 1) (s + 1) *
    (m + 1 - max ((j : ℤ) + 1) (s + 1))) • c j
  let ψ : Λ →+ ℤ := ∑ j : Fin m, ((j : ℤ) + 1) • c j
  have hφ (s t : Fin m) : φ s (ν t) = if s = t then (m : ℤ) + 1 else 0 := by
    rw [← sum_min_mul_cartanMatrix_A]
    simp [φ, AddMonoidHom.finsetSum_apply, hc]
  have hφ' {b : Fin m → ℤ} (s : Fin m) : φ s (∑ i, b i • ν i) = (m + 1) * b s := by
    simp [map_sum, hφ, mul_comm]
  have hψ (s : Fin m) (v : Λ) : (m + 1 : ℤ) ∣ φ s v + (s + 1) * ψ v := by
    refine ⟨∑ j : Fin m, min ((j : ℤ) + 1) (s + 1) * c j v, ?_⟩
    simp only [φ, ψ, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination -c j v * min_mul_max ((j : ℤ) + 1) (s + 1)
  have hmem {v : Λ} {n : ℤ} (hn : n ≠ 0) (hv : n • v ∈ AddSubgroup.closure (Set.range ν))
      (h : (m + 1 : ℤ) ∣ ψ v) : v ∈ AddSubgroup.closure (Set.range ν) := by
    obtain ⟨b, hb⟩ : ∃ b : Fin m → ℤ, ∑ i, b i • ν i = n • v := by
      rwa [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
        Submodule.mem_span_range_iff_exists_fun] at hv
    choose z hz using fun s : Fin m => (Int.dvd_add_left (h.mul_left (s + 1))).1 (hψ s v)
    have hbz (s : Fin m) : b s = n * z s := by
      have h₁ := hφ' (b := b) s
      rw [hb, map_zsmul, hz, smul_eq_mul] at h₁
      exact mul_left_cancel₀ (by omega : (m + 1 : ℤ) ≠ 0) (h₁.symm.trans (by ring))
    have hv' : v = ∑ i, z i • ν i := by
      refine zsmul_right_injective hn ?_
      simp only [← hb, hbz, mul_smul, Finset.smul_sum]
    rw [hv']
    exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  obtain ⟨u, w, huw⟩ : IsCoprime (ψ x) (m + 1) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨r, hr⟩ := Int.gcd_dvd_left (ψ x) (m + 1)
    obtain ⟨e, he⟩ : Int.gcd (ψ x) (m + 1) ∣ m + 1 :=
      Int.natCast_dvd_natCast.1 (by exact_mod_cast Int.gcd_dvd_right (ψ x) (m + 1))
    generalize Int.gcd (ψ x) (m + 1) = g at *
    have he₀ : e ≠ 0 := by rintro rfl; omega
    have hem : e - 1 < m := by
      have : 2 ≤ g := by
        have : g ≠ 0 := by rintro rfl; omega
        omega
      have : 2 * e ≤ g * e := Nat.mul_le_mul_right e this
      omega
    let s : Fin m := ⟨e - 1, hem⟩
    have h₁ : (m + 1 : ℤ) ∣ (s + 1) * ψ x := by
      refine ⟨r, ?_⟩
      have h₂ : (((e - 1 : ℕ) : ℤ) + 1) = e := by omega
      have h₃ : (m + 1 : ℤ) = g * e := by exact_mod_cast he
      rw [hr, h₂, h₃]
      ring
    obtain ⟨z, hz⟩ := (Int.dvd_add_left h₁).1 (hψ s x)
    refine h s ⟨z, mul_left_cancel₀ (by omega : (m + 1 : ℤ) ≠ 0) ((hφ' s).symm.trans ?_)⟩
    rw [ha, map_zsmul, hz, smul_eq_mul]
    ring
  refine ⟨u * ψ y, hmem (mul_ne_zero hn hn') ?_ ⟨w * ψ y, ?_⟩⟩
  · have h₁ : (n * n') • (y - (u * ψ y) • x) = n • n' • y - (n' * (u * ψ y)) • n • x := by module
    rw [h₁, ← ha]
    exact sub_mem (zsmul_mem hy _) (zsmul_mem (sum_mem fun i _ =>
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _) _)
  · rw [map_sub, map_zsmul, smul_eq_mul]
    linear_combination -ψ y * huw

/-- **Points of a diagonalisable group** are determined by the values of the characters. -/
theorem eq_of_pointCharacter_eq {k A : Type u} [Field k] [AddCommGroup A]
    {z w : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)}
    (h : ∀ χ : A, pointCharacter χ z = pointCharacter χ w) : z = w :=
  (cancel_epi (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k))))).1
    (algHomEquivSpec.symm.injective (AddMonoidAlgebra.algHom_ext
      (fun χ => congrArg Units.val (h χ)) (Subsingleton.elim _ _)))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- A character of the torus of a group of type `A` is **faithful on the centre**, or the class that
it gives for the dual group comes from a maximal Levi subgroup. -/
theorem injective_pointCharacter_or_exists_simpleRoot {P : Pinning k H Λ}
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {m : ℕ} {ν : Fin m → Λ}
    (hν : _root_.MainEquivalence.IsTypeA P ν) [Finite (Λ ⧸ AddSubgroup.closure P.simpleRoots)]
    {x : Λ} {n : ℤ} (hn : n ≠ 0) (hx : n • x ∈ AddSubgroup.closure P.simpleRoots) :
    Function.Injective (pointCharacter (k := k) (x : Λ ⧸ AddSubgroup.closure P.simpleRoots)) ∨
      ∃ α ∈ Pd.simpleRoots, ∃ c, Pd.IsCoroot α c ∧ ∃ z : ℤ,
        n • ((Module.Dual.eval ℤ Λ x).toAddMonoidHom - z • c) ∈
          AddSubgroup.closure {c | ∃ β ∈ Pd.simpleRoots, β ≠ α ∧ Pd.IsCoroot β c} := by
  obtain ⟨ι, _, R, b, hR, hb, hbd⟩ := hdual
  obtain ⟨σ, hσ⟩ := hν.exists_equiv hb
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℤ, ∑ i, a i • ν i = n • x := by
    rwa [← hν.range_eq, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hx
  by_cases h : ∃ s, n ∣ a s
  · obtain ⟨s, z, hz⟩ := h
    let e : Λ →+ Module.Dual ℤ Λ →+ ℤ :=
      AddMonoidHom.mk' (fun v => (Module.Dual.eval ℤ Λ v).toAddMonoidHom) fun _ _ => by ext; simp
    have he (i : Fin m) : Pd.IsCoroot (R.coroot (σ i)) (e (ν i)) := by
      have h : (R.flip.toLinearMap.flip (R.flip.coroot (σ i))).toAddMonoidHom = e (ν i) :=
        AddMonoidHom.ext fun l => (hR _ l).trans (congrArg l (hσ i))
      exact h ▸ hbd.isCoroot (σ i)
    have hmem (i : Fin m) : R.coroot (σ i) ∈ Pd.simpleRoots :=
      hbd.image_support ▸ Set.mem_image_of_mem R.flip.root (σ i).2
    refine .inr ⟨_, hmem s, _, he s, z, ?_⟩
    have h₁ : n • ((Module.Dual.eval ℤ Λ x).toAddMonoidHom - z • e (ν s)) =
        ∑ j ∈ Finset.univ.erase s, a j • e (ν j) := by
      change n • (e x - z • e (ν s)) = _
      rw [smul_sub, ← map_zsmul e, ← ha, smul_smul, ← hz, map_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s), map_zsmul, add_sub_cancel_left]
      simp
    rw [h₁]
    refine sum_mem fun j hj => zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact ⟨_, hmem j, fun h => Finset.ne_of_mem_erase hj (σ.injective (Subtype.ext
      (R.coroot.injective h))), he j⟩
  · push Not at h
    refine .inl fun z w hzw => ?_
    have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
    let E (z) : Λ ⧸ AddSubgroup.closure P.simpleRoots →+ Additive kˣ :=
      AddMonoidHom.mk' (fun χ => .ofMul (pointCharacter χ z)) fun χ χ' =>
        congrArg Additive.ofMul (DFunLike.congr_fun (pointCharacter_add χ χ') z)
    have hE (y : Λ) : E z y = E w y := by
      obtain ⟨u, hu⟩ := exists_sub_zsmul_mem (y := y)
        (n' := Nat.card (Λ ⧸ AddSubgroup.closure P.simpleRoots))
        (fun i j => hν.coroot_apply i j _ (hσ j ▸ hb.isCoroot (σ j))) hn ha h
        (Int.natCast_ne_zero.2 Nat.card_pos.ne') (by
          rw [hν.range_eq, ← QuotientAddGroup.eq_zero_iff, natCast_zsmul, QuotientAddGroup.mk_nsmul,
            card_nsmul_eq_zero'])
      rw [hν.range_eq, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero,
        QuotientAddGroup.mk_zsmul] at hu
      rw [hu, map_zsmul, map_zsmul]
      exact congrArg (u • Additive.ofMul ·) hzw
    refine eq_of_pointCharacter_eq fun χ => ?_
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective χ
    exact congrArg Additive.toMul (hE y)

end SatakeTheory.MainEquivalence
