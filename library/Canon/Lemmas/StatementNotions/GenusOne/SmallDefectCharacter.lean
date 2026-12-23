import Canon.Lemmas.QuantumGroup.DCK.ExistsSmallDefect
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate
import Canon.Lemmas.StatementNotions.GenusOne.FixedRegularRoot
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# Characters of small defect that an element of the Weyl group fixes

Let an element `v` of the Weyl group of a reductive group fix the point `s` of the torus, and a
dominant weight that is regular for the centraliser of `s`.  Over a square root of `s⁻¹` there is a
character of the weights with small defect, for a given root of unity `q`, whose central character
is fixed by `v`.

## Main results

* `StatementNotions.GenusOne.exists_rootLattice_equiv`: the Weyl group acts on the root lattice.
* `StatementNotions.GenusOne.FixesRegular.exists_hasSmallDefect`: the character.
* `StatementNotions.GenusOne.FixesRegular.exists_covering_hasSmallDefect`: the same for the torus of a
  covering group.
-/

noncomputable section

open Finsupp Multiplicative QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum ChainFactorization

namespace QuantumGroup.LatticeDatum

/-- The pairing of the root lattice with itself. -/
theorem rootForm_rootSum {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
    (m μ : I →₀ ℤ) : R.rootForm m (Uq.rootSum R μ) = C.latticeForm m μ := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hm, hn]
  | single i n =>
    rw [← smul_single_one, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, R.rootForm_single,
      Uq.pairing_rootSum, AddMonoidHom.zsmul_apply, Uq.latticeForm_single_left_eq_pairing]

end QuantumGroup.LatticeDatum

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A root as a sum of simple roots. -/
theorem rootSum_equivFunOnFinite_symm (β : G.cartan.roots) :
    Uq.rootSum G.weightDatum (equivFunOnFinite.symm β) = (rootDatum G).root β := by
  rw [rootSum_weightDatum, linearCombination_apply, sum_fintype _ _ (by simp)]
  rfl

/-- The pairing of a root with a weight is a multiple of the coroot. -/
theorem two_mul_rootForm_root (β : G.cartan.roots) (x : Λ) :
    2 * G.weightDatum.rootForm (equivFunOnFinite.symm β) x =
      G.cartan.rootNorm β * (rootDatum G).coroot' β x := by
  have h₁ : (rootDatum G).coroot' β x = G.cartan.corootPairing β fun j => G.coroot j x := by
    rw [rootDatum_coroot'_apply, G.cartan.corootPairing_eq_sum_of_mem_roots β.2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h₁, mul_comm (G.cartan.rootNorm β), G.cartan.corootPairing_mul_rootNorm β.2,
    LatticeDatum.rootForm, liftAddHom_apply, sum_fintype _ _ fun i => map_zero _,
    AddMonoidHom.finsetSum_apply]
  rfl

/-- **The Weyl group acts on the root lattice** and preserves its pairing with the weights. -/
theorem exists_rootLattice_equiv {v : Λ ≃ₗ[ℤ] Λ}
    (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection)) :
    ∃ u : (I →₀ ℤ) ≃+ (I →₀ ℤ),
      (∀ μ, Uq.rootSum G.weightDatum (u μ) = v (Uq.rootSum G.weightDatum μ)) ∧
      ∀ μ x, G.weightDatum.rootForm (u μ) (v x) = G.weightDatum.rootForm μ x := by
  have hinj := injective_rootSum_weightDatum G
  have key (β) : ∃ u : (I →₀ ℤ) ≃+ (I →₀ ℤ),
      (∀ μ, Uq.rootSum G.weightDatum (u μ) =
        (rootDatum G).reflection β (Uq.rootSum G.weightDatum μ)) ∧
      ∀ μ x, G.weightDatum.rootForm (u μ) ((rootDatum G).reflection β x) =
        G.weightDatum.rootForm μ x := by
    let b : I →₀ ℤ := equivFunOnFinite.symm β
    let f : (I →₀ ℤ) →+ (I →₀ ℤ) := AddMonoidHom.id _ - (zmultiplesHom _ b).comp
      (((rootDatum G).coroot' β).toAddMonoidHom.comp (Uq.rootSum G.weightDatum))
    have hf (μ) : f μ = μ - (rootDatum G).coroot' β (Uq.rootSum G.weightDatum μ) • b := rfl
    have hf' (μ) : Uq.rootSum G.weightDatum (f μ) =
        (rootDatum G).reflection β (Uq.rootSum G.weightDatum μ) := by
      rw [hf, map_sub, map_zsmul, rootSum_equivFunOnFinite_symm, RootPairing.reflection_apply]
    have hff (μ) : f (f μ) = μ := hinj (by rw [hf', hf', RootPairing.reflection_same])
    refine ⟨f.toAddEquiv f (AddMonoidHom.ext hff) (AddMonoidHom.ext hff), hf', fun μ x => ?_⟩
    have h1 := two_mul_rootForm_root β x
    have h2 := two_mul_rootForm_root β (Uq.rootSum G.weightDatum μ)
    have h3 := two_mul_rootForm_root β ((rootDatum G).root β)
    rw [RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same] at h3
    rw [LatticeDatum.rootForm_rootSum, G.cartan.latticeForm_comm, ← G.weightDatum.rootForm_rootSum,
      rootSum_equivFunOnFinite_symm] at h2
    change G.weightDatum.rootForm (f μ) _ = _
    rw [hf, RootPairing.reflection_apply]
    simp only [map_sub, AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul]
    refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
    linear_combination (-(rootDatum G).coroot' β x) * h2 -
      (rootDatum G).coroot' β (Uq.rootSum G.weightDatum μ) * h1 +
      (rootDatum G).coroot' β x * (rootDatum G).coroot' β (Uq.rootSum G.weightDatum μ) * h3
  induction hv using Subgroup.closure_induction'' with
  | mem v hv => obtain ⟨β, rfl⟩ := hv; exact key β
  | inv_mem v hv => obtain ⟨β, rfl⟩ := hv; rw [RootPairing.reflection_inv]; exact key β
  | one => exact ⟨.refl _, fun _ => rfl, fun _ _ => rfl⟩
  | mul v w _ _ hv hw =>
    obtain ⟨u, hu, hu'⟩ := hv
    obtain ⟨z, hz, hz'⟩ := hw
    exact ⟨z.trans u, fun μ => (hu _).trans (congrArg v (hz μ)),
      fun μ x => (hu' _ _).trans (hz' _ _)⟩

omit [DecidableEq I] in
/-- The pairing of the root lattice with the sum of the positive roots. -/
theorem twoRhoCoweight_rootSum (μ : I →₀ ℤ) :
    G.twoRhoCoweight (Uq.rootSum G.weightDatum μ) = 2 * G.cartan.rhoForm μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [map_add, map_add, map_add, hμ, hν, mul_add]
  | single i n =>
    rw [rootSum_weightDatum, linearCombination_single, map_zsmul, G.twoRhoCoweight_root,
      CartanDatum.rhoForm_single, smul_eq_mul, mul_left_comm]

/-- **Characters of small defect.**  Let an element `v` of the Weyl group fix the point `s` of the
torus and a dominant weight that is regular for the centraliser of `s`.  Over the square root `t⁻¹`
of `s` there is a character `c` of small defect whose central character `v` fixes. -/
theorem FixesRegular.exists_hasSmallDefect {q : ℂˣ} (hGq : SatisfiesRootOfUnityAssumption G q)
    {s t : Multiplicative Λ →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x) {v : Λ ≃ₗ[ℤ] Λ}
    (h : FixesRegular G s v) {μ : Λ} (hμ : v μ = μ) (hμ0 : ∀ i, 0 ≤ G.coroot i μ)
    (hμs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β μ ≠ 0) :
    ∃ c : Multiplicative Λ →* ℂˣ, (∀ x, c x ^ orderOf q = t x) ∧
      HasSmallDefect G.cartan q (orderOf q)
        (fun ν => (c (ofAdd (Uq.rootSum G.weightDatum ν)) : ℂ)) ∧
      ∀ x, c (ofAdd (v x)) ^ 2 * q ^ G.twoRhoCoweight (v x) =
        c (ofAdd x) ^ 2 * q ^ G.twoRhoCoweight x := by
  have hinj := injective_rootSum_weightDatum G
  have hq := hGq.isFrobeniusOrder
  have hl : 0 < orderOf q := zero_lt_one.trans hq.one_lt
  have hql (n : ℤ) : (q ^ n) ^ orderOf q = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  obtain ⟨N, -, hN, hvN⟩ := h.exists_pow_eq_one hGq
  -- a root of the point that the element fixes
  obtain ⟨b, hbv, hb⟩ := exists_fixed_nsmul_eq hvN hN (D := Additive ℂˣ) (fun z => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) hl
    have ha0 : a ≠ 0 := fun h => z.toMul.ne_zero (by rw [← ha, h, zero_pow hl.ne'])
    exact ⟨.ofMul (Units.mk0 a ha0), congrArg Additive.ofMul (Units.ext ha)⟩)
    (s := MonoidHom.toAdditiveRight s) h.apply_point
  obtain ⟨b, rfl⟩ := MonoidHom.toAdditiveRight.surjective b
  replace hbv (x) : b (ofAdd (v x)) = b (ofAdd x) := hbv x
  replace hb (x) : b x ^ orderOf q = s x := DFunLike.congr_fun hb x
  -- the character with this central character
  obtain ⟨k, hk⟩ := hq.odd
  obtain ⟨r, hr⟩ : ∃ r : Multiplicative Λ →* ℂˣ, ∀ x, r (ofAdd x) = q ^ G.twoRhoCoweight x :=
    ⟨(zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative G.twoRhoCoweight), fun _ => rfl⟩
  have hr1 (x) : r x ^ orderOf q = 1 := (congrArg (· ^ orderOf q) (hr x.toAdd)).trans (hql _)
  obtain ⟨c, hc⟩ : ∃ c : Multiplicative Λ →* ℂˣ, ∀ x, c x = t x * (b x * r x) ^ k :=
    ⟨t * (b * r) ^ k, fun _ => rfl⟩
  have hct (x) : c x ^ orderOf q = t x := by
    rw [hc, mul_pow, ← pow_mul, mul_comm k, pow_mul, mul_pow, hb, hr1, mul_one, ← hts, hk, pow_succ,
      pow_mul, inv_pow]
    simp
  have hcb (x) : c x ^ 2 * r x = (b x)⁻¹ := by
    have h1 : (b x * r x) ^ (2 * k + 1) = s x := by rw [← hk, mul_pow, hb, hr1, mul_one]
    rw [hc, mul_pow, ← pow_mul, mul_comm k, eq_inv_iff_mul_eq_one, mul_assoc, mul_comm (r x),
      mul_assoc, ← pow_succ, h1, ← hts, mul_inv_cancel]
  -- the element on the root lattice
  obtain ⟨u, hu, huf⟩ := exists_rootLattice_equiv h.mem
  have hroot {β : I →₀ ℤ} (hβ : ⇑β ∈ G.cartan.roots) : ∃ γ : G.cartan.roots, ⇑(u β) = γ ∧
      ∀ x, (rootDatum G).coroot' γ (v x) = (rootDatum G).coroot' ⟨β, hβ⟩ x := by
    obtain ⟨γ, hγ, hγ'⟩ := exists_root_eq_and_coroot'_eq h.mem ⟨β, hβ⟩
    refine ⟨γ, congrArg DFunLike.coe (hinj (a₂ := equivFunOnFinite.symm γ) ?_), hγ'⟩
    rw [hu, rootSum_equivFunOnFinite_symm, hγ, ← rootSum_equivFunOnFinite_symm]
    congr 2
    exact (equivFunOnFinite.symm_apply_apply β).symm
  have hval (x) : c (ofAdd (v x)) ^ 2 * q ^ G.twoRhoCoweight (v x) =
      c (ofAdd x) ^ 2 * q ^ G.twoRhoCoweight x := by
    rw [← hr, ← hr, hcb, hcb, hbv]
  have huN (μ : I →₀ ℤ) : u^[N] μ = μ := by
    refine hinj ?_
    have h1 (n : ℕ) : Uq.rootSum G.weightDatum (u^[n] μ) =
        (v ^ n) (Uq.rootSum G.weightDatum μ) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hu, ih, pow_succ', LinearEquiv.mul_apply]
    rw [h1, hvN]
    rfl
  -- it permutes the positive roots among the integral ones
  have hform {ν : I →₀ ℤ} (hν : 0 ≤ ν) : 0 ≤ G.weightDatum.rootForm ν μ := by
    rw [LatticeDatum.rootForm, liftAddHom_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hν i) (mul_nonneg (Int.natCast_nonneg _) (hμ0 i))
  have hpos {β : I →₀ ℤ} (hβ : IsIntegralRoot G.cartan (orderOf q)
      (fun μ => (c (ofAdd (Uq.rootSum G.weightDatum μ)) : ℂ)) β) (hβ0 : 0 ≤ β) : 0 ≤ u β := by
    obtain ⟨γ, hγ, hγ'⟩ := hroot hβ.1
    have h1 := two_mul_rootForm_root ⟨β, hβ.1⟩ μ
    have h2 := two_mul_rootForm_root γ μ
    have h3 := rootSum_equivFunOnFinite_symm (G := G) ⟨β, hβ.1⟩
    rw [show equivFunOnFinite.symm (⇑β) = β from equivFunOnFinite.symm_apply_apply β] at h1 h3
    rw [← hγ, show equivFunOnFinite.symm (⇑(u β)) = u β from equivFunOnFinite.symm_apply_apply _,
      ← hμ, hγ', hμ] at h2
    have h4 : (rootDatum G).coroot' ⟨β, hβ.1⟩ μ ≠ 0 := hμs _ (by
      rw [← h3, ← hts, ← hct, ← pow_mul, mul_comm]
      exact inv_eq_one.2 (Units.ext hβ.2))
    have h5 := G.cartan.rootNorm_pos_of_mem_roots hβ.1
    have h6 := G.cartan.rootNorm_pos_of_mem_roots γ.2
    have h7 := hform hβ0
    have h10 : ⇑(u β) ∈ G.cartan.roots := hγ ▸ γ.2
    refine (G.isFiniteType.nonneg_or_nonpos_of_mem_roots h10).elim id fun h => ?_
    have h8 := hform (neg_nonneg.2 h : (0 : I →₀ ℤ) ≤ -u β)
    rw [map_neg, AddMonoidHom.neg_apply] at h8
    rw [← hγ] at h6
    have h9 : 0 < (rootDatum G).coroot' ⟨β, hβ.1⟩ μ := h4.symm.lt_of_le (by nlinarith)
    nlinarith
  obtain ⟨m, hm, hdef⟩ := exists_hasSmallDefect_fixed G.isFiniteType hq.one_lt hq.odd hq.coprime
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q))
    (c.comp (AddMonoidHom.toMultiplicative (Uq.rootSum G.weightDatum))) u hN huN
    (fun β hβ => by obtain ⟨γ, hγ, -⟩ := hroot hβ; exact hγ ▸ γ.2)
    (fun μ ν => by rw [← G.weightDatum.rootForm_rootSum, hu, huf, G.weightDatum.rootForm_rootSum])
    (fun ν => by
      rw [← twoRhoCoweight_rootSum, ← twoRhoCoweight_rootSum, hu]
      exact (congrArg (fun x => c (ofAdd x) ^ 2 * _) (hu ν)).trans (hval _)) fun β => hpos
  refine ⟨c * (zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative (G.weightDatum.rootForm m)),
    fun x => ?_, ?_, fun x => ?_⟩
  · exact (mul_pow _ _ _).trans ((congrArg₂ (· * ·) (hct x) (hql _)).trans (mul_one _))
  · convert hdef using 4 with ν
    rw [← G.weightDatum.rootForm_rootSum]
    rfl
  · have h1 : G.weightDatum.rootForm m (v x) = G.weightDatum.rootForm m x := by
      rw [← huf m x, hm]
    have h2 (x) : (c * (zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative
        (G.weightDatum.rootForm m))) (ofAdd x) = c (ofAdd x) * q ^ G.weightDatum.rootForm m x := rfl
    rw [h2, h2, h1, mul_pow, mul_pow, mul_right_comm, hval, mul_right_comm]

/-- A root of a point of the torus of a group gives one of the torus of a covering group. -/
theorem exists_root_comp_eq {Λ M : Type*} [AddCommGroup Λ] [AddCommGroup M] {f : Λ →+ M}
    (hf : Function.Injective f) {N l : ℕ} (hNl : N.Coprime l) (hM : ∀ y, N • y ∈ f.range)
    {s : Multiplicative M →* ℂˣ} {c : Multiplicative Λ →* ℂˣ}
    (hc : ∀ x, c (.ofAdd x) ^ l = s (.ofAdd (f x))) :
    ∃ d : Multiplicative M →* ℂˣ, d ^ l = s ∧ ∀ x, d (.ofAdd (f x)) = c (.ofAdd x) := by
  obtain ⟨p, hp⟩ : ∃ p : M →+ Λ, ∀ y, f (p y) = N • y := by
    choose p hp using hM
    exact ⟨AddMonoidHom.mk' p fun a b => hf (by rw [map_add, hp, hp, hp, smul_add]), hp⟩
  have hpf (x) : p (f x) = N • x := hf (by rw [hp, map_nsmul])
  have h1 (b : ℂˣ) : b ^ (N * N.gcdA l + l * N.gcdB l) = b := by
    rw [← Nat.gcd_eq_gcd_ab, hNl.gcd_eq_one, Nat.cast_one, zpow_one]
  refine ⟨(c.comp (AddMonoidHom.toMultiplicative p)) ^ N.gcdA l * s ^ N.gcdB l,
    MonoidHom.ext fun y => ?_, fun x => ?_⟩
  · have h2 : c (.ofAdd (p y.toAdd)) ^ l = s y ^ N := by
      rw [hc, hp, ofAdd_nsmul, map_pow, ofAdd_toAdd]
    have h3 := h1 (s y)
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← h2, ← zpow_natCast,
      ← zpow_natCast, zpow_comm, zpow_comm (s y), zpow_natCast, zpow_natCast, ← mul_pow] at h3
    exact h3
  · change c (.ofAdd (p (f x))) ^ N.gcdA l * s (.ofAdd (f x)) ^ N.gcdB l = _
    rw [hpf, ofAdd_nsmul, map_pow, ← hc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add, h1]

/-- **Characters of small defect of a covering group** whose central character `b` the element `v`
fixes, as a point of the torus of the group. -/
theorem FixesRegular.exists_covering_hasSmallDefect {M : Type} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {G' : ReductiveDatum I M} {f : Λ →+ M} (hC : G'.cartan = G.cartan)
    (hf : Function.Injective f) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) {q : ℂˣ}
    (hGq : SatisfiesRootOfUnityAssumption G q) {N : ℕ} (hNq : N.Coprime (orderOf q))
    (hM : ∀ y, N • y ∈ f.range) {s t : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x)
    {v : Λ ≃ₗ[ℤ] Λ} (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v) {μ : Λ}
    (hμ : v μ = μ) (hμ0 : ∀ i, 0 ≤ G.coroot i μ)
    (hμs : ∀ β, s (ofAdd (f ((rootDatum G).root β))) = 1 → (rootDatum G).coroot' β μ ≠ 0) :
    ∃ c b : Multiplicative M →* ℂˣ, (∀ x, c x ^ orderOf q = t x) ∧
      HasSmallDefect G'.cartan q (orderOf q)
        (fun ν => (c (ofAdd (Uq.rootSum G'.weightDatum ν)) : ℂ)) ∧
      (∀ x, b x = (c x ^ 2 * q ^ G'.twoRhoCoweight x.toAdd)⁻¹) ∧ b ^ orderOf q = s ∧
      ∀ x, b (ofAdd (f (v x))) = b (ofAdd (f x)) := by
  obtain ⟨c₁, h1, h2, h3⟩ := hv.exists_hasSmallDefect hGq
    (t := t.comp (AddMonoidHom.toMultiplicative f)) (fun x => hts _) hμ hμ0 hμs
  obtain ⟨c, h4, h5⟩ := exists_root_comp_eq hf hNq hM (s := t) (c := c₁) fun x => h1 _
  obtain ⟨r, hr⟩ : ∃ r : Multiplicative M →* ℂˣ, ∀ x, r x = q ^ G'.twoRhoCoweight x.toAdd :=
    ⟨(zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative G'.twoRhoCoweight), fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Multiplicative M →* ℂˣ, ∀ x, b x = (c x ^ 2 * r x)⁻¹ :=
    ⟨(c ^ 2 * r)⁻¹, fun _ => rfl⟩
  have hρ (x : Λ) : G'.twoRhoCoweight (f x) = G.twoRhoCoweight x := by
    rw [G'.twoRhoCoweight_apply, G.twoRhoCoweight_apply, hC]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoroot]
  refine ⟨c, b, DFunLike.congr_fun h4, ?_, fun x => by rw [hb, hr], MonoidHom.ext fun x => ?_,
    fun x => ?_⟩
  · rw [show (fun ν => (c (ofAdd (Uq.rootSum G'.weightDatum ν)) : ℂ)) =
      fun ν => (c₁ (ofAdd (Uq.rootSum G.weightDatum ν)) : ℂ) from funext fun ν => by
        rw [← h5, rootSum_weightDatum, rootSum_weightDatum, linearCombination_apply,
          linearCombination_apply, map_finsuppSum f]
        simp_rw [map_zsmul, hroot], hC]
    exact h2
  · have h6 : r x ^ orderOf q = 1 := by
      rw [hr, ← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have h7 : c x ^ orderOf q = t x := DFunLike.congr_fun h4 x
    rw [MonoidHom.pow_apply, hb, inv_pow, mul_pow, h6, mul_one, pow_right_comm, h7, hts]
  · have h6 := h3 x
    rw [← h5, ← h5, ← hρ, ← hρ] at h6
    rw [hb, hb, hr, hr]
    exact congrArg _ h6

end StatementNotions.GenusOne
