/-
Elements of the Weyl group that fix regular points near a point of the torus, up to conjugation.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixesRegular
import Canon.Lemmas.StatementNotions.GenusOne.RegularRoot
import Canon.Lemmas.StatementNotions.GenusOne.SimplyConnectedLattice

/-!
# Uniqueness of the elements that fix regular points

In a coset of the Weyl group `W'` of the centraliser of a point of the torus, the elements that fix
regular points near this point are conjugate under `W'`
(`StatementNotions.GenusOne.FixesRegular.exists_conj`).

Let `v` and `v'` be two of them, and `l` and `l'` fixed weights that are not orthogonal to any root
of the centraliser. An element `u` of `W'` moves `l` to the chamber of `l'`. Then `u v u⁻¹ v'⁻¹` in
`W'` preserves this chamber, so it fixes a weight inside it. Such an element of `W'` is trivial
(`StatementNotions.GenusOne.eq_one_of_mem_pointWeylGroup`), since on the covering group with simply
connected derived group it fixes regular points of the torus.
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

/-- The Weyl group permutes the roots and their coroots. -/
theorem exists_root_eq_and_coroot'_eq {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} {w : M ≃ₗ[ℤ] M}
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) (i : ι) :
    ∃ j, P.root j = w (P.root i) ∧ ∀ x, P.coroot' j (w x) = P.coroot' i x := by
  have h (k i) : ∃ j, P.root j = P.reflection k (P.root i) ∧
      ∀ x, P.coroot' j (P.reflection k x) = P.coroot' i x :=
    ⟨P.reflectionPerm k i, P.root_reflectionPerm k i, fun x => by
      rw [P.coroot'_reflectionPerm]
      exact congrArg (P.coroot' i) (P.reflection_same k x)⟩
  induction hw using Subgroup.closure_induction'' generalizing i with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    exact h k i
  | one => exact ⟨i, rfl, fun x => rfl⟩
  | mul v w _ _ hv hw =>
    obtain ⟨j, hj, hj'⟩ := hw i
    obtain ⟨k, hk, hk'⟩ := hv j
    exact ⟨k, hk.trans (congrArg v hj), fun x => (hk' _).trans (hj' x)⟩
  | inv_mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    rw [P.reflection_inv]
    exact h k i

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ}
  {v v' : Λ ≃ₗ[ℤ] Λ}

/-- An element of the Weyl group that fixes a point normalises the Weyl group of the centraliser of
this point. -/
theorem conj_mem_pointWeylGroup (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (hs : ∀ x, s (.ofAdd (v x)) = s (.ofAdd x)) {u : Λ ≃ₗ[ℤ] Λ} (hu : u ∈ pointWeylGroup G s) :
    v * u * v⁻¹ ∈ pointWeylGroup G s := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨β, hβ, rfl⟩ := hu
    obtain ⟨γ, hγ, h⟩ := exists_root_eq_and_coroot'_eq hv β
    refine Subgroup.subset_closure ⟨γ, ?_, eq_mul_inv_of_mul_eq (LinearEquiv.ext fun x => ?_)⟩
    · rw [Set.mem_ofPred_eq, hγ, hs]
      exact hβ
    · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, RootPairing.reflection_apply,
        RootPairing.reflection_apply, h, hγ, map_sub, map_smul]
  | one => simp [one_mem]
  | mul u w _ _ hu hw => simpa [mul_assoc] using mul_mem hu hw
  | inv u _ hu => simpa [mul_assoc] using inv_mem hu

/-- An element of the Weyl group that fixes a point permutes the coroots of the centraliser of this
point. -/
theorem exists_coroot'_apply_eq (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (hs : ∀ x, s (.ofAdd (v x)) = s (.ofAdd x)) {β : G.cartan.roots}
    (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
    ∃ γ, s (.ofAdd ((rootDatum G).root γ)) = 1 ∧
      ∀ x, (rootDatum G).coroot' β (v x) = (rootDatum G).coroot' γ x := by
  obtain ⟨γ, hγ, h⟩ := exists_root_eq_and_coroot'_eq (inv_mem hv) β
  refine ⟨γ, ?_, fun x => (h (v x)).symm.trans (congrArg _ (v.symm_apply_apply x))⟩
  rw [← hs, hγ, ← hβ]
  exact congrArg (fun x => s (.ofAdd x)) (v.apply_symm_apply _)

/-- A coroot of a reductive datum as a combination of the simple coroots. -/
theorem rootDatum_coroot'_apply (β : G.cartan.roots) (x : Λ) :
    (rootDatum G).coroot' β x = ∑ i, G.cartan.corootPairing β (Pi.single i 1) * G.coroot i x := by
  change (∑ i, G.cartan.corootPairing β (Pi.single i 1) •
    (G.coroot i).toIntLinearMap : Module.Dual ℤ Λ) x = _
  rw [LinearMap.sum_apply]
  rfl

/-- An element of the Weyl group of the centraliser of a point that fixes a weight which is not
orthogonal to the roots of this centraliser is trivial. -/
theorem eq_one_of_mem_pointWeylGroup {t : Λ ≃ₗ[ℤ] Λ} (ht : t ∈ pointWeylGroup G s) {m : Λ}
    (hm : t m = m)
    (hm' : ∀ β, s (.ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β m ≠ 0) :
    t = 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  obtain ⟨N, hN, h⟩ := exists_pos_forall_exists_coroot_eq G
  obtain ⟨M, ⟨C, hfin, hnorm, root, coroot, hcr⟩, hNM, hC, hroot, hcoroot, hsurj⟩ :=
    exists_reductiveDatum_of_coroot_eq hN h
  subst hC
  set G' : ReductiveDatum I M := ⟨G.cartan, hfin, hnorm, root, coroot, hcr⟩
  have hN' : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun x : Λ => N • x := fun x y h =>
    smul_right_injective Λ hN' (by simpa only [natCast_zsmul] using h)
  have hroot' (β : G.cartan.roots) :
      ((rootDatum G').root β : Λ) = N • (rootDatum G).root β := by
    change ((∑ i, (β : I → ℤ) i • root i : M) : Λ) = N • ∑ i, (β : I → ℤ) i • G.root i
    rw [Submodule.coe_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.coe_smul, smul_comm]
      exact congrArg _ (hroot i)
  have hcoroot' (β : G.cartan.roots) (x : M) :
      N * (rootDatum G').coroot' β x = (rootDatum G).coroot' β (x : Λ) := by
    rw [rootDatum_coroot'_apply, rootDatum_coroot'_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_left_comm]
      exact congrArg _ (hcoroot i x)
  -- the point extends to the torus of the covering group
  obtain ⟨c, -, hc⟩ := exists_fixed_nsmul_eq (w := (1 : Λ ≃ₗ[ℤ] Λ)) (pow_one 1)
    N.coprime_one_left (D := Additive ℂˣ) (fun z => by
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) hN
      have ha0 : a ≠ 0 := fun h => z.toMul.ne_zero (by rw [← ha, h, zero_pow hN.ne'])
      exact ⟨.ofMul (Units.mk0 a ha0), congrArg Additive.ofMul (Units.ext ha)⟩)
    (s := MonoidHom.toAdditiveRight s) fun x => rfl
  let e : M →+ Additive ℂˣ := c.comp M.subtype.toAddMonoidHom
  have he (β : G.cartan.roots) : e ((rootDatum G').root β) =
      .ofMul (s (.ofAdd ((rootDatum G).root β))) :=
    (congrArg c (hroot' β)).trans ((map_nsmul c _ _).trans (DFunLike.congr_fun hc _))
  -- the element acts on the weights of the covering group and fixes this extension
  have hrefl {t} (ht : t ∈ (rootDatum G).reflection ''
      {β | s (.ofAdd ((rootDatum G).root β)) = 1}) :
      ∃ t' ∈ Subgroup.closure (Set.range (rootDatum G').reflection),
        (∀ x : M, (t' x : Λ) = t x) ∧ ∀ x, e (t' x) = e x := by
    obtain ⟨β, hβ, rfl⟩ := ht
    refine ⟨(rootDatum G').reflection β, Subgroup.subset_closure ⟨β, rfl⟩, fun x => ?_, fun x => ?_⟩
    · rw [RootPairing.reflection_apply, RootPairing.reflection_apply, Submodule.coe_sub,
        Submodule.coe_smul, hroot', ← hcoroot', mul_comm, mul_smul, natCast_zsmul]
    · rw [RootPairing.reflection_apply, map_sub, map_zsmul,
        show e ((rootDatum G').root β) = 0 from (he β).trans (congrArg Additive.ofMul hβ),
        smul_zero, sub_zero]
  obtain ⟨t', ht', htt', het'⟩ : ∃ t' ∈ Subgroup.closure (Set.range (rootDatum G').reflection),
      (∀ x : M, (t' x : Λ) = t x) ∧ ∀ x, e (t' x) = e x := by
    clear hm
    induction ht using Subgroup.closure_induction'' with
    | mem t ht => exact hrefl ht
    | one => exact ⟨1, one_mem _, fun x => rfl, fun x => rfl⟩
    | mul t u _ _ ht hu =>
      obtain ⟨t', ht', htt', het'⟩ := ht
      obtain ⟨u', hu', huu', heu'⟩ := hu
      exact ⟨t' * u', mul_mem ht' hu', fun x => (htt' _).trans (congrArg t (huu' x)),
        fun x => (het' _).trans (heu' x)⟩
    | inv_mem t ht =>
      obtain ⟨β, hβ, rfl⟩ := ht
      exact hrefl ⟨β, hβ, (rootDatum G).reflection_inv β⟩
  -- it fixes a regular point of the torus of the covering group
  let f : M →+ ℤ := (((rootDatum G).RootForm m).comp M.subtype).toAddMonoidHom
  have hf (β : G.cartan.roots) (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
      f ((rootDatum G').root β) ≠ 0 := fun h => by
    have h1 := rootForm_self_mul_coroot' (P := rootDatum G) β m
    have h2 : (rootDatum G).RootForm m (N • (rootDatum G).root β) = 0 :=
      (congrArg _ (hroot' β)).symm.trans h
    rw [map_nsmul, nsmul_eq_mul] at h2
    rw [(rootDatum G).rootForm_symmetric.isRefl _ _ ((mul_eq_zero.1 h2).resolve_left hN'),
      mul_zero] at h1
    exact hm' β hβ ((mul_eq_zero.1 h1).resolve_left
      ((rootDatum G).rootForm_pos_of_ne_zero (Submodule.subset_span ⟨β, rfl⟩)
        ((rootDatum G).ne_zero β)).ne')
  have hft (x : M) : f (t' x) = f x := by
    have h := rootForm_apply_apply (Subgroup.closure_mono (Set.image_subset_range _ _) ht) m (x : Λ)
    rw [hm] at h
    exact (congrArg _ (htt' x)).trans h
  obtain ⟨B, hB⟩ := exists_pow_eq_one_forall_mul_zpow_ne_one
    (f := fun β : {β // f ((rootDatum G').root β) ≠ 0} => f ((rootDatum G').root β)) fun β => β.2
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨τ, -, hτ⟩ := hB p hp hpB fun β => (e ((rootDatum G').root β)).toMul
  have h1 : t' = 1 := by
    rw [← pow_one t']
    refine CommutingPairs.pow_eq_one_of_regular (fun μ => by simpa using hsurj μ) ht'
      (y := AddMonoidHom.toMultiplicativeLeft e * cocharacterPoint f τ)
      (fun x => congrArg₂ (· * ·) (congrArg Additive.toMul (het' x)) (congrArg (τ ^ ·) (hft x)))
      fun β => ?_
    by_cases hβ : f ((rootDatum G').root β) = 0
    · rw [MonoidHom.mul_apply, cocharacterPoint_ofAdd, hβ, zpow_zero, mul_one]
      exact fun h => hf β ((congrArg Additive.toMul (he β)).symm.trans h) hβ
    · exact hτ ⟨β, hβ⟩
  refine LinearEquiv.ext fun x => hinj ?_
  change N • t x = N • x
  rw [← map_nsmul, ← htt' ⟨N • x, hNM x⟩, h1]
  rfl

/-- An element that fixes regular points near a point fixes one weight that is not orthogonal to any
root of the centraliser. -/
theorem FixesRegular.exists_fixed_forall (h : FixesRegular G s v) :
    ∃ l, v l = l ∧ ∀ β, s (.ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β l ≠ 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨_, ⟨l, hl, rfl⟩, h⟩ := exists_mem_forall_apply_ne_zero
    ((LinearMap.eqLocus v.toLinearMap LinearMap.id).toAddSubgroup.map AddMonoidHom.eval)
    (fun β : {β // s (.ofAdd ((rootDatum G).root β)) = 1} =>
      ((rootDatum G).coroot' β).toAddMonoidHom) fun β => by
        obtain ⟨l, hl, hβ⟩ := h.exists_fixed β β.2
        exact ⟨_, ⟨l, hl, rfl⟩, hβ⟩
  exact ⟨l, hl, fun β hβ => h ⟨β, hβ⟩⟩

/-- An element that fixes regular points near a point is determined, up to conjugation by the Weyl
group of the centraliser of the point, by its coset. -/
theorem FixesRegular.exists_conj (h : FixesRegular G s v) (h' : FixesRegular G s v')
    (hv : v' * v⁻¹ ∈ pointWeylGroup G s) :
    ∃ u ∈ pointWeylGroup G s, u * v * u⁻¹ = v' := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  obtain ⟨l, hl, hlβ⟩ := h.exists_fixed_forall
  obtain ⟨l', hl', hlβ'⟩ := h'.exists_fixed_forall
  have hW : pointWeylGroup G s ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  have := finite_closure_reflection (P := rootDatum G)
  have := Finite.of_injective _ (Subgroup.inclusion_injective hW)
  obtain ⟨⟨u, hu⟩, hmax⟩ := Finite.exists_max fun u : pointWeylGroup G s =>
    (rootDatum G).RootForm (u.1 l) l'
  -- it moves the first weight to the chamber of the second one
  have hul (β) (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
      0 < (rootDatum G).coroot' β (u l) * (rootDatum G).coroot' β l' := by
    have h1 := hmax ⟨_, mul_mem (Subgroup.subset_closure ⟨β, hβ, rfl⟩) hu⟩
    have h2 := rootForm_self_mul_coroot' (P := rootDatum G) β l'
    have h3 := (rootDatum G).rootForm_pos_of_ne_zero (Submodule.subset_span ⟨β, rfl⟩)
      ((rootDatum G).ne_zero β)
    obtain ⟨γ, hγ, h4⟩ := exists_coroot'_apply_eq (hW hu) (apply_point_of_mem_pointWeylGroup hu) hβ
    rw [LinearEquiv.mul_apply, RootPairing.reflection_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, sub_le_self_iff] at h1
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right ?_ h3)
      (mul_ne_zero (h4 l ▸ hlβ γ hγ) (hlβ' β hβ)).symm
    rw [mul_left_comm, h2, mul_left_comm]
    exact mul_nonneg zero_le_two h1
  have hpos {a b c : ℤ} (h : 0 < a * b) (h' : 0 < b * c) : 0 < a * c :=
    (mul_pos_iff_of_pos_left (mul_self_pos.2 (left_ne_zero_of_mul h'.ne'))).1
      (by linarith [mul_pos h h'])
  -- so the quotient moves the second weight inside its chamber
  have ht : u * v * u⁻¹ * v'⁻¹ ∈ pointWeylGroup G s := by
    convert mul_mem (mul_mem hu (conj_mem_pointWeylGroup h.mem h.apply_point (inv_mem hu)))
      (inv_mem hv) using 1
    group
  have htl : (u * v * u⁻¹ * v'⁻¹) l' = u (v (u⁻¹ l')) :=
    congrArg (fun x => u (v (u⁻¹ x))) (v'.symm_apply_eq.2 hl'.symm)
  have htl' (β) (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
      0 < (rootDatum G).coroot' β ((u * v * u⁻¹ * v'⁻¹) l') * (rootDatum G).coroot' β l' := by
    obtain ⟨γ, hγ, h1⟩ := exists_coroot'_apply_eq (hW hu) (apply_point_of_mem_pointWeylGroup hu) hβ
    obtain ⟨δ, hδ, h2⟩ := exists_coroot'_apply_eq h.mem h.apply_point hγ
    obtain ⟨ε, hε, h3⟩ := exists_coroot'_apply_eq (hW (inv_mem hu))
      (apply_point_of_mem_pointWeylGroup (inv_mem hu)) hδ
    have h4 := hul ε hε
    rw [← h3 (u l), show u⁻¹ (u l) = l from u.symm_apply_apply l, ← h2, hl, ← h1, ← h3, ← h2, ← h1,
      mul_comm] at h4
    exact htl ▸ hpos h4 (hul β hβ)
  set t := u * v * u⁻¹ * v'⁻¹
  have htk (k : ℕ) (β) (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
      0 < (rootDatum G).coroot' β ((t ^ k) l') * (rootDatum G).coroot' β l' := by
    induction k generalizing β with
    | zero => exact mul_self_pos.2 (hlβ' β hβ)
    | succ k ih =>
      obtain ⟨γ, hγ, h1⟩ :=
        exists_coroot'_apply_eq (hW ht) (apply_point_of_mem_pointWeylGroup ht) hβ
      have h2 := ih γ hγ
      rw [← h1, ← h1] at h2
      rw [pow_succ', LinearEquiv.mul_apply]
      exact hpos h2 (htl' β hβ)
  refine ⟨u, hu, mul_inv_eq_one.1 (eq_one_of_mem_pointWeylGroup ht (apply_sum_pow t l')
    fun β hβ h0 => ?_)⟩
  have h1 := Finset.sum_pos (fun k _ => htk k β hβ)
    (Finset.nonempty_range_iff.2 (isOfFinOrder_of_mem_closure (hW ht)).orderOf_pos.ne')
  rw [← Finset.sum_mul, ← map_sum, h0, zero_mul] at h1
  exact h1.false

end StatementNotions.GenusOne
