/-
A highest weight vector with small defect is seen by an operator of rank one.
-/
import Canon.Lemmas.QuantumGroup.DCK.BabyVerma
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.QuantumGroup.DCK.ExtremalDepth
import Canon.Lemmas.QuantumGroup.DCK.SimpleQuotient
import Canon.Lemmas.RootSystem.RootSum

/-!
# Operators of rank one on baby Verma modules

Let `v` be the highest weight vector of a baby Verma module on which the torus part acts by a
character with small defect.  An element of the specialised form acts on the module as a projector
to the line of `v`: the simple quotient of the module occurs only once in it, also without the
grading.

The depths `δ` with the same torus weight as `v` are the only ones that matter.  An extremal vector
of the simple quotient has a depth `γ` such that `γ + δ` is no depth of the baby Verma module, so an
element that leads from `v` to it and back kills the vectors of depth `δ`.

## Main results

* `QuantumGroup.Uq.IsHighest.exists_rankOne`: the operator on the module.
* `QuantumGroup.Uq.exists_mul_sub_mem_vermaIdeal`: the same in terms of the left ideal.
-/

noncomputable section

open Finsupp Multiplicative

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- A sum of positive roots with coefficients below `l` has at least the least possible form with
each element. -/
theorem le_latticeForm_sum {n : Fin w.length → ℕ} (hn : ∀ r, n r < l) (y : I →₀ ℤ) :
    (l - 1) * C.negativeSum w y ≤ C.latticeForm (∑ r, n r • C.wordRoot w r) y := by
  rw [CartanDatum.negativeSum, map_sum, AddMonoidHom.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  have h₁ : (n r : ℤ) ≤ l - 1 := by have := hn r; omega
  have h₂ : (0 : ℤ) ≤ n r := by positivity
  rcases le_total (C.latticeForm (C.wordRoot w r) y) 0 with h | h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonpos_right h₁ h
  · rw [min_eq_right h, mul_zero]
    exact mul_nonneg h₂ h

/-- **Extremal depths.** Let the torus part act on the highest weight vector of a graded simple
module by a character with small defect. For `δ ≠ 0` with all forms divisible by `l` the module has
a depth `γ` such that `δ + γ` is no sum of positive roots with coefficients below `l`. -/
theorem IsHighest.exists_add_ne (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {M : Type*} [AddCommGroup M] [Module k M]
    {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k M} {P : (I →₀ ℤ) → Submodule k M}
    {v : M} (hP : IsDepthGrading ρ P (AddMonoidHom.id _)) (hs : IsGradedSimple ρ P)
    {ψ : Multiplicative (I →₀ ℤ) →* kˣ} (h : IsHighest ρ P 0 v fun μ => ψ (ofAdd μ))
    (hψ : HasSmallDefect C ζ l fun μ => (ψ (ofAdd μ) : k)) {δ : I →₀ ℤ} (hδ : δ ≠ 0)
    (hlδ : ∀ μ, (l : ℤ) ∣ C.latticeForm δ μ) :
    ∃ γ, P γ ≠ ⊥ ∧ ∀ n : Fin w.length → ℕ, (∀ r, n r < l) →
      δ + γ ≠ ∑ r, n r • C.wordRoot w r := by
  obtain ⟨A, hA⟩ := hψ
  have hex (y : I →₀ ℤ) := h.exists_depth hC hg hl hodd hd hζ hw (y₀ := y) y
    (w := AddMonoidHom.id _) Function.injective_id (fun _ => rfl) hP hs ψ hA
  simp only [sub_zero] at hex
  have hle {γ y : I →₀ ℤ} {n : Fin w.length → ℕ} (hn : ∀ r, n r < l)
      (h : δ + γ = ∑ r, n r • C.wordRoot w r) {t : ℚ}
      (ht : 2 * (C.latticeForm γ y : ℚ) = 2 * (l - 1) * C.negativeSum w y + A y - t) :
      t - A y ≤ 2 * C.latticeForm δ y := by
    have h₁ := le_latticeForm_sum (C := C) hn y
    rw [← h, map_add, AddMonoidHom.add_apply] at h₁
    have h₂ : ((l - 1 : ℤ) * C.negativeSum w y : ℚ) ≤ C.latticeForm δ y + C.latticeForm γ y := by
      exact_mod_cast h₁
    push_cast at h₂
    linarith
  by_cases hI : ∃ β, IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) β ∧ C.latticeForm δ β ≠ 0
  · obtain ⟨y, ⟨hyr, hyl⟩, hy⟩ : ∃ y, IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) y ∧
        C.latticeForm δ y < 0 := by
      obtain ⟨β, hβ, h₀⟩ := hI
      rcases h₀.lt_or_gt with h₀ | h₀
      · exact ⟨β, hβ, h₀⟩
      · refine ⟨-β, ⟨?_, ?_⟩, by simpa using h₀⟩
        · rw [coe_neg]
          exact CartanDatum.neg_mem_roots hβ.1
        · change ((ψ (ofAdd (-β)) : kˣ) : k) ^ (2 * l) = 1
          rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val, inv_pow, hβ.2, inv_one]
    obtain ⟨γ, t, hγ, ht, ht', -⟩ := hex y
    refine ⟨γ, hγ, fun n hn h => ?_⟩
    have h₁ := hle hn h ht
    have h₂ := (abs_le.1 (ht' ⟨hyr, hyl⟩)).1
    obtain ⟨a, ha, -, hAy, -⟩ := hA y ⟨hyr, hyl⟩
    obtain ⟨u, i, hi⟩ := C.mem_roots_iff_exists_wordProd.1 hyr
    obtain rfl := DFunLike.coe_injective hi
    set y := C.wordProd u (single i 1)
    have hyy : C.latticeForm y y = 2 * C.d i := by
      rw [C.latticeForm_wordProd, C.latticeForm_single_single, C.cartan_diag]
      ring
    obtain ⟨c, hc⟩ : ∃ c : ℤ, C.latticeForm δ y = C.d i * c := by
      refine ⟨C.simpleCoroot i (C.wordProd u.reverse δ), ?_⟩
      conv_lhs => rw [← C.wordProd_apply_reverse u δ]
      rw [C.latticeForm_wordProd, C.latticeForm_single_right, one_mul]
    have hlc : (l : ℤ) ∣ c := by
      have h₃ := hlδ y
      rw [hc] at h₃
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast hd i)).dvd_of_dvd_mul_left h₃
    -- the form with `δ` is too large
    have hc₀ : c < 0 := by
      have : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      rw [hc] at hy
      nlinarith
    have hcl : c ≤ -3 := by
      obtain ⟨b, rfl⟩ := hlc
      have h₄ : 3 ≤ l := by obtain ⟨m, rfl⟩ := hodd; omega
      have h₅ : b < 0 := by
        by_contra h₆
        exact hc₀.not_ge (mul_nonneg (by positivity) (not_lt.1 h₆))
      have : (3 : ℤ) ≤ l := by exact_mod_cast h₄
      nlinarith
    have hd₀ : (0 : ℚ) < C.d i := by exact_mod_cast C.d_pos i
    have ha' : (a : ℚ) ≤ 1 := by exact_mod_cast (abs_le.1 ha).2
    have hc' : (c : ℚ) ≤ -3 := by exact_mod_cast hcl
    rw [hAy, hyy, hc] at h₁
    rw [hyy] at h₂
    push_cast at h₁ h₂
    nlinarith
  · push Not at hI
    obtain ⟨γ, t, hγ, ht, -, ht'⟩ := hex (-δ)
    refine ⟨γ, hγ, fun n hn h => hδ ?_⟩
    have h₁ := hle hn h ht
    rw [ht' fun β hβ => by rw [map_neg, C.latticeForm_comm, hI β hβ, neg_zero], sub_self, map_neg,
      ← C.rootNorm_coe] at h₁
    refine DFunLike.coe_injective (hC.eq_zero_of_rootNorm_eq_zero (le_antisymm ?_
      (hC.rootNorm_nonneg _)))
    have h₂ : (C.rootNorm δ : ℚ) ≤ 0 := by push_cast at h₁; linarith
    exact_mod_cast h₂

omit [Fintype I] [DecidableEq I] in
/-- The torus part acts on the vectors of a depth by a multiple of its values at the highest weight
vector. -/
theorem IsHighest.K_apply_of_mem (hg : IsGoodValue C ζ) {L : Type*} [AddCommGroup L] [Module k L]
    {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L} {P : (I →₀ ℤ) → Submodule k L}
    {v : L} {χ : (I →₀ ℤ) → k} (hP : IsDepthGrading ρ P (AddMonoidHom.id _))
    (h : IsHighest ρ P 0 v χ)
    (hv : ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤) {δ : I →₀ ℤ} {z : L}
    (hz : z ∈ P δ) (μ : I →₀ ℤ) : ρ (deConciniKacSpecialization.K k C ζ μ) z =
      (((ζ ^ C.latticeForm (-δ) μ : kˣ) : k) * χ μ) • z := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hP.exists_apply_eq hg h.mem hv hz
  have h₁ := congrArg (specHom hg) (K_mul_of_mem_gradedPart hx μ)
  rw [map_mul, map_smul, map_mul, specHom_K] at h₁
  change ρ _ (ρ (specHom hg x) v) = _ • ρ (specHom hg x) v
  rw [← Module.End.mul_apply, ← map_mul, h₁, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, h.K_apply, map_smul, smul_smul]

/-- **The operator of rank one.** Let `v` be the highest weight vector of a baby Verma module on
which the torus part acts by a character with small defect. An element of degree zero of the
specialised form acts as a projector to the line of `v`. -/
theorem IsHighest.exists_rankOne (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {L : Type*} [AddCommGroup L] [Module k L]
    {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L} {P : (I →₀ ℤ) → Submodule k L}
    {v : L} {ψ : Multiplicative (I →₀ ℤ) →* kˣ} (hP : IsDepthGrading ρ P (AddMonoidHom.id _))
    (htop : iSup P = ⊤) (h : IsHighest ρ P 0 v fun μ => ψ (ofAdd μ))
    (h0 : P 0 = Submodule.span k {v})
    (hv : ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤)
    (hdep : ∀ γ, P γ ≠ ⊥ → ∃ n : Fin w.length → ℕ, (∀ r, n r < l) ∧ γ = ∑ r, n r • C.wordRoot w r)
    (hψ : HasSmallDefect C ζ l fun μ => (ψ (ofAdd μ) : k)) :
    ∃ e ∈ specPart hg 0, ρ e v = v ∧ ∀ z, ρ e z ∈ Submodule.span k {v} := by
  -- one depth at a time
  have hex (δ : I →₀ ℤ) (hδ : δ ≠ 0) :
      ∃ u ∈ specPart hg 0, ρ u v = v ∧ ∀ z ∈ P δ, ρ u z = 0 := by
    by_cases hlδ : ∀ μ, (l : ℤ) ∣ C.latticeForm δ μ
    · obtain ⟨M, _, _, ρ', P', v', hP', hs', h', hM⟩ := h.exists_isGradedSimple hg hP h0 hv
      obtain ⟨γ, hγ, hγδ⟩ := h'.exists_add_ne hC hg hl hodd hd hζ hw hP' hs' hψ hδ hlδ
      obtain ⟨x, hx, x', hx', hxx⟩ := hM γ hγ
      refine ⟨x' * x, by simpa using mul_mem_specPart hg hx' hx, hxx, fun z hz => ?_⟩
      have h₁ : ρ x z ∈ P (δ + γ) := hP.apply_mem hg hx (by simpa using hz)
      have h₂ : P (δ + γ) = ⊥ := by
        by_contra h₂
        obtain ⟨n, hn, hn'⟩ := hdep _ h₂
        exact hγδ n hn hn'
      rw [h₂, Submodule.mem_bot] at h₁
      rw [map_mul, Module.End.mul_apply, h₁, map_zero]
    · push Not at hlδ
      obtain ⟨μ, hμ⟩ := hlδ
      set c : k := ((ζ ^ C.latticeForm (-δ) μ : kˣ) : k) * ψ (ofAdd μ)
      have hc : (ψ (ofAdd μ) : k) - c ≠ 0 := fun h₀ => hμ <| by
        have h₁ : ζ ^ C.latticeForm (-δ) μ = 1 := by
          refine Units.ext (mul_right_cancel₀ (ψ (ofAdd μ)).ne_zero ?_)
          rw [Units.val_one, one_mul]
          exact (sub_eq_zero.1 h₀).symm
        rwa [(IsPrimitiveRoot.coe_units_iff.1 hζ).zpow_eq_one_iff_dvd, map_neg,
          AddMonoidHom.neg_apply, Int.dvd_neg] at h₁
      refine ⟨((ψ (ofAdd μ) : k) - c)⁻¹ • (deConciniKacSpecialization.K k C ζ μ - c • 1),
        Submodule.smul_mem _ _ (sub_mem (K_mem_specPart hg μ)
          (Submodule.smul_mem _ _ (one_mem_specPart hg))), ?_, fun z hz => ?_⟩
      · rw [map_smul, map_sub, map_smul, map_one, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, h.K_apply, ← sub_smul, inv_smul_smul₀ hc]
      · rw [map_smul, map_sub, map_smul, map_one, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, h.K_apply_of_mem hg hP hv hz, sub_self,
          smul_zero]
  -- all depths
  have hfin (s : Finset (I →₀ ℤ)) (hs : 0 ∉ s) :
      ∃ u ∈ specPart hg 0, ρ u v = v ∧ ∀ δ ∈ s, ∀ z ∈ P δ, ρ u z = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem_specPart hg, by simp, by simp⟩
    | insert δ s _ ih =>
      obtain ⟨hδ, hs⟩ := not_or.1 (Finset.mem_insert.not.1 hs)
      obtain ⟨u, hu, huv, hus⟩ := ih hs
      obtain ⟨a, ha, hav, haδ⟩ := hex δ (Ne.symm hδ)
      refine ⟨a * u, by simpa using mul_mem_specPart hg ha hu, ?_, fun ε hε z hz => ?_⟩
      · rw [map_mul, Module.End.mul_apply, huv, hav]
      · rw [map_mul, Module.End.mul_apply]
        rcases Finset.mem_insert.1 hε with rfl | hε
        · exact haδ _ (hP.apply_mem hg hu (by simpa using hz))
        · rw [hus ε hε z hz, map_zero]
  obtain ⟨u, hu₀, huv, hu⟩ := hfin (hP.finite.toFinset.erase 0) (Finset.notMem_erase _ _)
  refine ⟨u, hu₀, huv, fun z => ?_⟩
  have hz : iSup P ≤ (Submodule.span k {v}).comap (ρ u) := iSup_le fun δ z hz => by
    rcases eq_or_ne δ 0 with rfl | hδ
    · rw [h0] at hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [Submodule.mem_comap, map_smul, huv]
      exact hz
    · rcases eq_or_ne (P δ) ⊥ with h₁ | h₁
      · rw [h₁, Submodule.mem_bot] at hz
        exact hz ▸ zero_mem _
      · rw [Submodule.mem_comap, hu δ (by simp [hδ, h₁]) z hz]
        exact zero_mem _
  exact hz (htop ▸ Submodule.mem_top)

/-- **The operator of rank one on a baby Verma module**, in terms of its left ideal `J`: the element
`e` of degree zero acts on the quotient by `J` as a projector to the line of the class of `1`. -/
theorem exists_mul_sub_mem_vermaIdeal {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k]
    {C : CartanDatum I} {ζ : kˣ} {w : List I} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {ψ : Multiplicative (I →₀ ℤ) →* kˣ}
    (hψ : HasSmallDefect C ζ l fun μ => (ψ (ofAdd μ) : k)) :
    ∃ e ∈ specPart hg 0, e - 1 ∈ vermaIdeal C ζ w l (fun μ => (ψ (ofAdd μ) : k)) ∧ ∀ x, ∃ c : k,
        e * x - algebraMap k _ c ∈ vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k) := by
  obtain ⟨L, _, _, ρ, P, v, hP, htop, h, h0, hv, hdep, hJ⟩ := exists_babyVerma
    (χ := fun μ => (ψ (ofAdd μ) : k)) hC hg hl hodd hd hζ hw (by simp) fun μ ν => by
      rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨e, he₀, hev, he⟩ := h.exists_rankOne hC hg hl hodd hd hζ hw hP htop h0 hv hdep hψ
  refine ⟨e, he₀, (hJ _).1 (by simp [hev]), fun x => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (he (ρ x v))
  exact ⟨c, (hJ _).1 (by simp [← hc, Algebra.algebraMap_eq_smul_one])⟩

end Uq

end QuantumGroup

end
