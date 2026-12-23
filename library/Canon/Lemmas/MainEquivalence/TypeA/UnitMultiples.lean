import Canon.Lemmas.MainEquivalence.TypeA.Components
import Canon.Lemmas.MainEquivalence.TypeA.FaithfulClasses

/-!
# Unit multiples of classes without Levi subgroups

A class of torsors under a semisimple group is a combination of simple coroots with rational
coefficients, modulo coroots. If no coefficient is an integer, then on each component of the Dynkin
diagram the class generates all classes. So if it is a multiple of some class, then this class is a
multiple of it. In the other case the class comes from a maximal Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_zsmul_sub_mem_span`: classes without integral coefficients.
* `SatakeTheory.MainEquivalence.exists_zsmul_sub_mem_or_exists_simpleRoot`
-/

open HopfAlgebra Module

universe u

namespace SatakeTheory.MainEquivalence

/-- **Classes without integral coefficients** are unit multiples of what they are multiples of. -/
theorem exists_zsmul_sub_mem_span {ι Λ Y : Type*} [Finite ι] [AddCommGroup Λ] [IsAddTorsionFree Λ]
    [AddCommGroup Y] {R : RootDatum ι Y Λ} (b : R.Base) {N : ℤ} (hN : N ≠ 0)
    (hN' : ∀ v : Λ, N • v ∈ Submodule.span ℤ (Set.range fun i : b.support => R.coroot i)) {x y : Λ}
    {n : ℤ} (h : x - n • y ∈ Submodule.span ℤ (Set.range fun i : b.support => R.coroot i)) {p : ℤ}
    {a : b.support → ℤ} (ha : ∑ i, a i • R.coroot i = p • x) (ha' : ∀ i, ¬ p ∣ a i) :
    ∃ m : ℤ, y - m • x ∈ Submodule.span ℤ (Set.range fun i : b.support => R.coroot i) := by
  -- the coefficients, times `N`
  have hli : LinearIndependent ℤ fun i : b.support => R.coroot i := b.linearIndepOn_coroot
  let B := Basis.span hli
  let κ : Λ →ₗ[ℤ] b.support → ℤ :=
    B.equivFun ∘ₗ (N • LinearMap.id : Λ →ₗ[ℤ] Λ).codRestrict _ hN'
  have hκ (v : Λ) : ∑ i, κ v i • R.coroot i = N • v := by
    have h := congrArg Subtype.val (B.sum_equivFun ⟨N • v, hN' v⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [SetLike.val_smul, Basis.span_apply]
    rfl
  have hκ' {v : Λ} {c : b.support → ℤ} {q : ℤ} (hc : ∑ i, c i • R.coroot i = q • v) (i) :
      q * κ v i = N * c i := by
    have h : ∑ i, (q * κ v i - N * c i) • R.coroot i = 0 := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hκ, hc]
      exact sub_eq_zero.2 (smul_comm _ _ _)
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h i)
  have hmem {v : Λ} : v ∈ Submodule.span ℤ (Set.range fun i : b.support => R.coroot i) ↔
      ∀ i, N ∣ κ v i := by
    refine ⟨fun hv i => ?_, fun hv => ?_⟩
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
      exact ⟨c i, by simpa using hκ' (q := 1) (hc.trans (one_smul ℤ v).symm) i⟩
    · choose c hc using hv
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, zsmul_right_injective hN ?_⟩
      refine Finset.smul_sum.trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (hκ v))
      rw [hc, mul_smul]
  have hx (i) : ¬ N ∣ κ x i := by
    rintro ⟨z, hz⟩
    refine ha' i ⟨z, mul_left_cancel₀ hN ?_⟩
    rw [← hκ' ha, hz]
    ring
  have hcar (i j : b.support) : R.root' i (R.coroot j) = b.cartanMatrix i j :=
    (R.algebraMap_pairingIn ℤ i j).symm
  have hsum (v : Λ) (i : b.support) : ∑ j, b.cartanMatrix i j * κ v j = N * R.root' i v := by
    rw [← smul_eq_mul, ← map_smul, ← hκ, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hcar, smul_eq_mul, mul_comm]
  have hN₀ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN
  have key (i) : ∃ z : ℤ, N ∣ κ y i - z * κ x i := by
    have hxi (i) : ∃ z : ℤ, ∑ l, (b.cartanMatrix i l : ℚ) * (κ x l / N) = z := by
      refine ⟨R.root' i x, ?_⟩
      rw [← mul_right_inj' hN₀, ← Int.cast_mul, ← hsum, Finset.mul_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun l _ => by push_cast; field_simp
    obtain ⟨r, e, he, ⟨s, rfl⟩, hA, hort, -⟩ := _root_.MainEquivalence.exists_component_eq_A hxi
      (fun i z hz => hx i ⟨z, by exact_mod_cast ((div_eq_iff hN₀).1 hz).trans (mul_comm _ _)⟩) i
    let ρ : Λ →ₗ[ℤ] Fin (r + 1) → ℤ := LinearMap.pi fun t => R.root' (e t)
    have hρ (v) : ∑ t, κ v (e t) • ρ (R.coroot (e t)) = N • ρ v := by
      rw [← map_smul, ← hκ, map_sum]
      refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun t => (map_smul _ _ _).symm
      rw [map_smul, show ρ (R.coroot i) = 0 from funext fun t => (hcar _ _).trans (hort t i hi),
        smul_zero]
    have hA' (t u) : ρ (R.coroot (e t)) u = CartanMatrix.A (r + 1) t u :=
      (hcar _ _).trans ((congrFun (congrFun hA u) t).trans ((CartanMatrix.A_isSymm _).apply t u))
    obtain ⟨z, hz⟩ := exists_sub_zsmul_mem (m := r + 1) (ν := fun t => ρ (R.coroot (e t)))
      (c := fun t => Pi.evalAddMonoidHom _ t) hA' hN (hρ x) (fun t => hx _) (y := ρ y) hN (by
        rw [← hρ]
        exact sum_mem fun t _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self t)) _)
    rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨w, hw⟩ := hz
    let φ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ := ∑ j : Fin (r + 1), (min ((j : ℤ) + 1) (s + 1) *
      ((r + 1 : ℕ) + 1 - max ((j : ℤ) + 1) (s + 1))) • LinearMap.proj j
    have hφ (c : Fin (r + 1) → ℤ) :
        φ (∑ t, c t • ρ (R.coroot (e t))) = ((r + 1 : ℕ) + 1) * c s := by
      have h (t) : φ (ρ (R.coroot (e t))) = if s = t then ((r + 1 : ℕ) + 1 : ℤ) else 0 := by
        rw [← sum_min_mul_cartanMatrix_A]
        simp [φ, hA']
      simp only [map_sum, map_smul, h, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_comm]
    refine ⟨z, w s, mul_left_cancel₀ (by omega : ((r + 1 : ℕ) + 1 : ℤ) ≠ 0) ?_⟩
    have h₁ := hφ fun t => κ (y - z • x) (e t)
    rw [hρ, map_smul φ, map_sub ρ, map_smul ρ, ← hw, hφ, map_sub, map_smul] at h₁
    exact h₁.symm.trans (mul_left_comm _ _ _)
  choose z hz using key
  obtain ⟨m, hm⟩ : n ∣ 1 - ∏ i, (1 - z i * n) := by
    refine Finset.prod_induction _ (fun t => n ∣ 1 - t) (fun t t' h h' => ?_) (by simp)
      fun i _ => ⟨z i, by ring⟩
    exact (dvd_add h (h'.mul_left t)).trans (by ring_nf; rfl)
  refine ⟨m, hmem.2 fun i => ?_⟩
  obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem (fun i => 1 - z i * n) (Finset.mem_univ i)
  have h₁ := hmem.1 h i
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ ⊢
  have h₂ : κ y i - m * κ x i =
      w * (κ y i - z i * κ x i) + (w * z i - m) * (κ x i - n * κ y i) := by
    linear_combination κ y i * hw + κ y i * hm
  rw [h₂]
  exact dvd_add ((hz i).mul_left _) (h₁.mul_left _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- **A class that is a multiple** is a unit multiple, or it comes from a maximal Levi subgroup. -/
theorem exists_zsmul_sub_mem_or_exists_simpleRoot {P : Pinning k H Λ}
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    [Finite (Λ ⧸ AddSubgroup.closure P.simpleRoots)] {x y : Λ} {n N : ℤ}
    (hx : N • x ∈ AddSubgroup.closure P.simpleRoots)
    (h : x - n • y ∈ AddSubgroup.closure P.simpleRoots) :
    (∃ m : ℤ, y - m • x ∈ AddSubgroup.closure P.simpleRoots) ∨
      ∃ α ∈ Pd.simpleRoots, ∃ c, Pd.IsCoroot α c ∧ ∃ z : ℤ,
        N • ((Module.Dual.eval ℤ Λ x).toAddMonoidHom - z • c) ∈
          AddSubgroup.closure {c | ∃ β ∈ Pd.simpleRoots, β ≠ α ∧ Pd.IsCoroot β c} := by
  classical
  obtain ⟨ι, _, R, b, hR, hb, hbd⟩ := hdual
  have hs : P.simpleRoots = Set.range fun i : b.support => R.root i := by
    rw [← hb.image_support, Set.image_eq_range]
    rfl
  have hs' (v : Λ) : v ∈ AddSubgroup.closure P.simpleRoots ↔
      v ∈ Submodule.span ℤ (Set.range fun i : b.flip.support => R.flip.coroot i) := by
    rw [hs, ← Submodule.span_int_eq_addSubgroupClosure]
    rfl
  obtain ⟨a, ha⟩ : ∃ a : b.support → ℤ, ∑ i, a i • R.root i = N • x := by
    rwa [hs, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hx
  by_cases hN : ∃ s, N ∣ a s
  · obtain ⟨s, z, hz⟩ := hN
    let e : Λ →+ Module.Dual ℤ Λ →+ ℤ :=
      AddMonoidHom.mk' (fun v => (Module.Dual.eval ℤ Λ v).toAddMonoidHom) fun _ _ => by ext; simp
    have he (i : b.support) : Pd.IsCoroot (R.coroot i) (e (R.root i)) := by
      have h : (R.flip.toLinearMap.flip (R.flip.coroot i)).toAddMonoidHom = e (R.root i) :=
        AddMonoidHom.ext fun l => hR _ l
      exact h ▸ hbd.isCoroot i
    have hmem (i : b.support) : R.coroot i ∈ Pd.simpleRoots :=
      hbd.image_support ▸ Set.mem_image_of_mem R.flip.root i.2
    refine .inr ⟨_, hmem s, _, he s, z, ?_⟩
    have h₁ : N • ((Module.Dual.eval ℤ Λ x).toAddMonoidHom - z • e (R.root s)) =
        ∑ j ∈ Finset.univ.erase s, a j • e (R.root j) := by
      change N • (e x - z • e (R.root s)) = _
      rw [smul_sub, ← map_zsmul e, ← ha, smul_smul, ← hz, map_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s), map_zsmul, add_sub_cancel_left]
      simp
    rw [h₁]
    refine sum_mem fun j hj => zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact ⟨_, hmem j, fun h => Finset.ne_of_mem_erase hj (Subtype.ext (R.coroot.injective h)), he j⟩
  · push Not at hN
    have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
    obtain ⟨m, hm⟩ := exists_zsmul_sub_mem_span b.flip
      (N := Nat.card (Λ ⧸ AddSubgroup.closure P.simpleRoots))
      (Int.natCast_ne_zero.2 Nat.card_pos.ne') (fun v => (hs' _).1 (by
        rw [← QuotientAddGroup.eq_zero_iff, natCast_zsmul, QuotientAddGroup.mk_nsmul,
          card_nsmul_eq_zero'])) ((hs' _).1 h) ha hN
    exact .inl ⟨m, (hs' _).2 hm⟩

end SatakeTheory.MainEquivalence
