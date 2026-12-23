/-
Elements of the De Concini–Kac form that act with rank one on a baby Verma module.
-/
import Canon.Lemmas.QuantumGroup.DCK.BabyVerma
import Canon.Lemmas.QuantumGroup.DCK.ExtremalDepths
import Canon.Lemmas.QuantumGroup.DCK.SimpleQuotient
import Canon.Lemmas.RootSystem.RootSum

/-!
# An element of degree zero of rank one

On the baby Verma module of a character of small defect, some element of degree `0` of the
specialised form `U_ζ` is a projector to the highest vector.

If no element of degree `0` separated the highest vector from the vectors of a depth `δ ≠ 0`, then
`γ + δ` would be a depth of the module for every depth `γ` of its simple quotient.  The extremal
depths of the simple quotient exclude it.

## Main results

* `Uq.IsHighest.exists_rank_one`: such an element, for highest weight modules of small defect.
* `Uq.exists_mul_sub_mem_vermaIdeal`: such an element in terms of the ideal of the highest vector.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

/-- The form with a root `β` takes values in the multiples of half of `(β, β)`. -/
theorem CartanDatum.exists_latticeForm_root_eq {I : Type*} [Fintype I] {C : CartanDatum I}
    {β : I →₀ ℤ} (hβ : ⇑β ∈ C.roots) : ∃ i, C.latticeForm β β = 2 * C.d i ∧
      ∀ δ, (C.d i : ℤ) ∣ C.latticeForm δ β := by
  obtain ⟨x, i, h⟩ := C.mem_roots_iff_exists_wordProd.mp hβ
  obtain rfl := DFunLike.coe_injective h
  refine ⟨i, ?_, fun δ => ?_⟩
  · rw [C.latticeForm_wordProd, C.latticeForm_single_single, C.cartan_diag]
    ring
  · rw [← C.wordProd_apply_reverse x δ, C.latticeForm_wordProd, C.latticeForm_single_right, one_mul]
    exact dvd_mul_right _ _

namespace Uq

section Modules

variable {I : Type} {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ} {L : Type}
  [AddCommGroup L] [Module k L] [Fintype I] [DecidableEq I]
  {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L} {P : (I →₀ ℤ) → Submodule k L}
  {γ : I →₀ ℤ} {v : L} {χ : (I →₀ ℤ) → k} {l : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- If a highest vector of depth `0` generates the module, the elements `K_μ` act on the vectors of
depth `δ` by scalars. -/
theorem IsHighest.K_apply_of_mem (hg : IsGoodValue C ζ)
    (hP : IsDepthGrading ρ P (AddMonoidHom.id _)) (h : IsHighest ρ P 0 v χ)
    (hv : ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤) {δ : I →₀ ℤ} {y : L}
    (hy : y ∈ P δ) (μ : I →₀ ℤ) : ρ (deConciniKacSpecialization.K k C ζ μ) y =
      (((ζ ^ C.latticeForm (-δ) μ : kˣ) : k) * χ μ) • y := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hP.exists_apply_eq hg h.mem hv hy
  change ρ _ (ρ (specHom hg x) v) = _ • ρ (specHom hg x) v
  rw [← Module.End.mul_apply, ← map_mul, ← specHom_K hg, ← map_mul, K_mul_of_mem_gradedPart hx,
    map_smul, map_smul, map_mul, map_mul, specHom_K, LinearMap.smul_apply, Module.End.mul_apply,
    h.K_apply, map_smul, smul_smul]

omit [Fintype I] [DecidableEq I] in
/-- The eigenvalues of the `K_μ` on a highest vector are multiplicative. -/
theorem IsHighest.apply_add (hg : IsGoodValue C ζ) (h : IsHighest ρ P γ v χ) (μ ν : I →₀ ℤ) :
    χ (μ + ν) = χ μ * χ ν := by
  refine smul_left_injective k h.ne_zero ?_
  change χ (μ + ν) • v = (χ μ * χ ν) • v
  rw [← h.K_apply, ← specHom_K hg, ← K_mul_K, map_mul, map_mul, Module.End.mul_apply, specHom_K,
    specHom_K, h.K_apply, map_smul, h.K_apply, smul_smul, mul_comm]

omit [Fintype I] [DecidableEq I] in
/-- The eigenvalue of `K_0` on a highest vector is `1`. -/
theorem IsHighest.apply_zero (hg : IsGoodValue C ζ) (h : IsHighest ρ P γ v χ) : χ 0 = 1 := by
  refine smul_left_injective k h.ne_zero ?_
  change χ 0 • v = (1 : k) • v
  rw [← h.K_apply, ← specHom_K hg, K_zero, map_one, map_one, Module.End.one_apply, one_smul]

/-- **An element of degree zero of rank one.**  Let a highest weight module of small defect have its
depths among those of the monomials with exponents below `l`.  Then some element of degree `0` acts
on it as a projector to the highest vector. -/
theorem IsHighest.exists_rank_one (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hP : IsDepthGrading ρ P (AddMonoidHom.id _)) (hP' : iSup P = ⊤) (h : IsHighest ρ P 0 v χ)
    (h0 : P 0 = Submodule.span k {v})
    (hv : ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤)
    (hχ : HasSmallDefect C ζ l χ) {u : List I} (hu : C.IsLongestWord u)
    (hb : ∀ γ, P γ ≠ ⊥ → ∃ n : Fin u.length → ℕ, (∀ r, n r < l) ∧ γ = ∑ r, n r • C.wordRoot u r) :
    ∃ x ∈ specPart hg 0, ρ x v = v ∧ ∀ z, ρ x z ∈ Submodule.span k {v} := by
  classical
  have key : ∀ δ, δ ≠ 0 → ∃ x ∈ specPart hg 0, ρ x v = v ∧ ∀ y ∈ P δ, ρ x y = 0 := by
    intro δ hδ
    by_contra hno
    have hζδ : ∀ μ, (ζ ^ C.latticeForm (-δ) μ : kˣ) = 1 := by
      by_contra! hμ
      obtain ⟨μ, hμ⟩ := hμ
      have hχμ : χ μ ≠ 0 := left_ne_zero_of_mul_eq_one
        (by rw [← h.apply_add hg μ (-μ), add_neg_cancel, h.apply_zero hg])
      have hc : 1 - ((ζ ^ C.latticeForm (-δ) μ : kˣ) : k) ≠ 0 :=
        sub_ne_zero.mpr fun e => hμ (Units.ext e.symm)
      refine hno ⟨(χ μ * (1 - ((ζ ^ C.latticeForm (-δ) μ : kˣ) : k)))⁻¹ •
        (deConciniKacSpecialization.K k C ζ μ -
          (((ζ ^ C.latticeForm (-δ) μ : kˣ) : k) * χ μ) • 1),
        Submodule.smul_mem _ _ (sub_mem (K_mem_specPart hg μ)
          (Submodule.smul_mem _ _ (one_mem_specPart hg))), ?_, fun y hy => ?_⟩
      · rw [map_smul, map_sub, map_smul, map_one, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, h.K_apply, ← sub_smul, smul_smul]
        convert one_smul k v using 2
        field_simp
      · rw [map_smul, map_sub, map_smul, map_one, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, h.K_apply_of_mem hg hP hv hy, sub_self,
          smul_zero]
    have hlδ : ∀ μ, (l : ℤ) ∣ C.latticeForm δ μ := fun μ => by
      have e := (IsPrimitiveRoot.zpow_eq_one_iff_dvd (IsPrimitiveRoot.coe_units_iff.mp hζ) _).mp
        (hζδ μ)
      rwa [map_neg, AddMonoidHom.neg_apply, dvd_neg] at e
    obtain ⟨M, _, _, ρ', P', v', hP₁, hs, h₁, hQ⟩ := h.exists_isGradedSimple hg hP h0 hv
    have bound : ∀ y, ∃ γ, (l - 1) * C.negativeSum u y ≤ C.latticeForm (γ + δ) y ∧
        (IsIntegralRoot C l χ y →
          C.latticeForm γ y ≤ (l - 1) * C.negativeSum u y + C.latticeForm y y) ∧
        ((∀ β, IsIntegralRoot C l χ β → C.latticeForm β y = 0) →
          C.latticeForm γ y ≤ (l - 1) * C.negativeSum u y) := by
      intro y
      obtain ⟨γ, hγ, hi, ho⟩ := h₁.exists_depth_le hC hg hl hodd hd hζ hP₁ hs hχ hu y
      refine ⟨γ, ?_, hi, ho⟩
      obtain ⟨n, hn, he⟩ := hb (γ + δ) fun h2 => by
        obtain ⟨x, hx, x', hx', hxx⟩ := hQ γ hγ
        refine hno ⟨x' * x, by simpa using mul_mem_specPart hg hx' hx, hxx, fun y hy => ?_⟩
        have h3 : ρ x y ∈ P (γ + δ) := hP.apply_mem hg hx (by simpa using hy)
        rw [h2, Submodule.mem_bot] at h3
        rw [map_mul, Module.End.mul_apply, h3, map_zero]
      rw [he, CartanDatum.negativeSum, Finset.mul_sum, map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      have h4 := hn r
      rcases le_total (C.latticeForm (C.wordRoot u r) y) 0 with h5 | h5
      · rw [min_eq_left h5]
        exact mul_le_mul_of_nonpos_right (by omega) h5
      · rw [min_eq_right h5, mul_zero]
        positivity
    have hge : ∀ y, IsIntegralRoot C l χ y → 0 ≤ C.latticeForm δ y := by
      intro y hy
      obtain ⟨γ, h2, h3, -⟩ := bound y
      have h4 := h3 hy
      rw [map_add, AddMonoidHom.add_apply] at h2
      obtain ⟨i, hi, hdvd⟩ := C.exists_latticeForm_root_eq hy.1
      obtain ⟨m, hm⟩ := hdvd δ
      have hdi : (0 : ℤ) < C.d i := mod_cast C.d_pos i
      obtain ⟨t, rfl⟩ : (l : ℤ) ∣ m := (Int.isCoprime_iff_gcd_eq_one.mpr (by
        simpa using hd i)).dvd_of_dvd_mul_left (hm ▸ hlδ y)
      have h5 : -2 ≤ (l : ℤ) * t := le_of_mul_le_mul_left (by linarith) hdi
      have h6 : 0 ≤ t := by
        by_contra! h7
        have h8 : (3 : ℤ) ≤ l := by obtain ⟨r, rfl⟩ := hodd; omega
        nlinarith
      rw [hm]
      positivity
    have hzero : ∀ y, IsIntegralRoot C l χ y → C.latticeForm y (-δ) = 0 := by
      intro y hy
      have hy' : IsIntegralRoot C l χ (-y) := by
        refine ⟨C.neg_mem_roots hy.1, ?_⟩
        have e : χ y * χ (-y) = 1 := by rw [← h.apply_add hg, add_neg_cancel, h.apply_zero hg]
        rw [← mul_one (χ (-y) ^ (2 * l)), ← hy.2, ← mul_pow, mul_comm, e, one_pow, hy.2]
      have h2 := hge y hy
      have h3 := hge (-y) hy'
      rw [map_neg] at h3 ⊢
      rw [C.latticeForm_comm]
      omega
    obtain ⟨γ, h2, -, h3⟩ := bound (-δ)
    have h4 := h3 hzero
    have h5 := hC δ (by simpa using hδ)
    rw [C.rootNorm_coe] at h5
    rw [map_add, AddMonoidHom.add_apply, map_neg (C.latticeForm δ)] at h2
    omega
  have step : ∀ S : Finset (I →₀ ℤ), 0 ∉ S →
      ∃ x ∈ specPart hg 0, ρ x v = v ∧ ∀ δ ∈ S, ∀ y ∈ P δ, ρ x y = 0 := by
    intro S
    induction S using Finset.induction with
    | empty => exact fun _ => ⟨1, one_mem_specPart hg, by simp, by simp⟩
    | insert δ S _ ih =>
      intro hS
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨x, hx, hxv, hxS⟩ := ih hS.2
      obtain ⟨x', hx', hxv', hxδ⟩ := key δ (Ne.symm hS.1)
      refine ⟨x' * x, by simpa using mul_mem_specPart hg hx' hx, ?_, fun ε hε y hy => ?_⟩
      · rw [map_mul, Module.End.mul_apply, hxv, hxv']
      · rw [map_mul, Module.End.mul_apply]
        rcases Finset.mem_insert.mp hε with rfl | hε
        · exact hxδ _ (hP.apply_mem hg hx (by simpa using hy))
        · rw [hxS ε hε y hy, map_zero]
  obtain ⟨x, hx, hxv, hxS⟩ := step (hP.finite.toFinset.erase 0) (Finset.notMem_erase _ _)
  refine ⟨x, hx, hxv, fun z => ?_⟩
  have hz : z ∈ iSup P := hP'.ge trivial
  induction hz using Submodule.iSup_induction' with
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mem δ y hy =>
    by_cases hδ : δ = 0
    · rw [hδ, h0] at hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, hxv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · by_cases hb : P δ = ⊥
      · rw [hb, Submodule.mem_bot] at hy
        simp [hy]
      · rw [hxS δ (by simp [hδ, hb]) y hy]
        exact zero_mem _

end Modules

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I}

/-- **On the baby Verma module of a character `χ` of small defect** some element `x` of degree `0`
acts as a projector to the highest vector. -/
theorem exists_mul_sub_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {χ : Multiplicative (I →₀ ℤ) →* kˣ}
    (hχ : HasSmallDefect C ζ l fun μ => (χ (.ofAdd μ) : k)) :
    ∃ x ∈ specPart hg 0, x - 1 ∈ vermaIdeal C ζ w l (fun μ => (χ (.ofAdd μ) : k)) ∧
      ∀ y, ∃ c : k, x * y - algebraMap k _ c ∈ vermaIdeal C ζ w l fun μ => (χ (.ofAdd μ) : k) := by
  obtain ⟨L, _, _, ρ, P, v, hP, htop, hv, h0, hgen, hbox, hker⟩ :=
    exists_babyVerma hC hg hl hodd hd hζ hw (χ := fun μ => (χ (.ofAdd μ) : k)) (by simp)
      fun μ ν => by rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨x, hx, hxv, hxL⟩ := hv.exists_rank_one hC hg hl hodd hd hζ hP htop h0 hgen hχ hw hbox
  refine ⟨x, hx, (hker _).mp ?_, fun y => ?_⟩
  · rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, hxv, sub_self]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hxL (ρ y v))
    refine ⟨c, (hker _).mp ?_⟩
    rw [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, ← hc, AlgHom.commutes,
      Module.algebraMap_end_apply, sub_self]

end Uq

end QuantumGroup

end
