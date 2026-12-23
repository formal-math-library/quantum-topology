import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Subfactor.Extremal

/-!
# Extremality in a Jones tower

For a Jones tower `T`, `e`, `tr` of an inclusion `N ⊆ M` of factors of type II₁ of index `δ²`:
the Markov constant is `tr (e 1) = δ⁻²`, the centres of `T 0` and `T 1` consist of the scalars,
and a Pimsner–Popa basis of `M` over `N` gives dual bases of `T 1` over `T 0`. If the inclusion
is extremal, these satisfy `∑ j, a j * y * b j = τ⁻¹ * tr y` for every `y` in `(T 0)' ∩ T 1`:
the tower is extremal at the bottom.
-/

open scoped ENNReal

namespace Subfactor

namespace Tower

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The Markov constant of a Jones tower of an inclusion of index `δ ^ 2` is `δ⁻²`. -/
theorem tr_e_one_eq_of_jonesIndex_eq (hJ : IsJonesTower N M T e tr) {δ : ℝ} (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    tr (e 1) = ((δ : ℂ) ^ 2)⁻¹ := by
  obtain ⟨r, hr, hre⟩ := hJ.isAlgebraic.exists_tau_pos
  have h1 := hJ.jonesIndex_eq
  rw [hindex, hre, Complex.ofReal_re] at h1
  have h2 : δ ^ 2 = r⁻¹ :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h1
  rw [hre, ← Complex.ofReal_pow, h2]
  push_cast
  rw [inv_inv]

/-- A star-subalgebra `S` of the level `T 1` which corresponds, under an identification of `M`
with `T 1`, to a factor `P` inside `M` has only the scalars in its centre. -/
private theorem exists_eq_smul_one_of_commute {P : VonNeumannAlgebra H} (hP : P.IsFactorB)
    (hPM : P ≤ M) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) {S : StarSubalgebra ℂ B}
    (hS : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ S ↔ (x : H →L[ℂ] H) ∈ P) (hS1 : S ≤ T 1) :
    ∀ x ∈ relativeCommutant S S, ∃ c : ℂ, x = c • (1 : B) := by
  intro x hx
  have hxS : x ∈ S := (StarSubalgebra.mem_inf.mp hx).2
  have hxc : ∀ a ∈ S, a * x = x * a := fun a ha =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (StarSubalgebra.mem_inf.mp hx).1 a ha).1
  set m : M.toStarSubalgebra := ι.symm ⟨x, hS1 hxS⟩ with hm
  have hιm : (ι m : B) = x := by rw [hm, ι.apply_symm_apply]
  have hmP : (m : H →L[ℂ] H) ∈ P := (hS m).1 (by rw [hιm]; exact hxS)
  have hcomm : (m : H →L[ℂ] H) ∈ P.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hgS : (ι ⟨g, hPM hg⟩ : B) ∈ S := (hS ⟨g, hPM hg⟩).2 hg
    have h1 := hxc _ hgS
    rw [← hιm] at h1
    have h2 : ι (⟨g, hPM hg⟩ * m) = ι (m * ⟨g, hPM hg⟩) := by
      apply Subtype.ext
      rw [map_mul, map_mul]
      exact h1
    exact congrArg Subtype.val (ι.injective h2)
  obtain ⟨c, hc⟩ := hP _ hmP hcomm
  refine ⟨c, ?_⟩
  have h3 : m = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
  rw [← hιm, h3, map_smul, map_one]
  rfl

/-- The centre of the level `T 0` of a Jones tower consists of the scalars. -/
theorem exists_eq_smul_one_of_mem_relativeCommutant_zero (hJ : IsJonesTower N M T e tr) :
    ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B) := by
  obtain ⟨ι, hι0, -⟩ := hJ.exists_equiv
  exact exists_eq_smul_one_of_commute hJ.isIIOneFactor_fst.1 hJ.le ι hι0 (hJ.level_le_succ 0)

/-- The centre of the level `T 1` of a Jones tower consists of the scalars. -/
theorem exists_eq_smul_one_of_mem_relativeCommutant_one (hJ : IsJonesTower N M T e tr) :
    ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B) := by
  obtain ⟨ι, -, -⟩ := hJ.exists_equiv
  exact exists_eq_smul_one_of_commute hJ.isIIOneFactor_snd.1 le_rfl ι
    (fun x => ⟨fun _ => x.2, fun _ => (ι x).2⟩) le_rfl

/-- A Jones tower of an extremal inclusion is extremal at the bottom: there are dual bases
`a`, `b` of `T 1` over `T 0` with `∑ j, a j * y * b j = τ⁻¹ * tr y` for `y` in
`(T 0)' ∩ T 1`. -/
theorem exists_isBasisPair_of_isExtremal (hJ : IsJonesTower N M T e tr)
    (hext : IsExtremal N M) :
    ∃ (n : ℕ) (a b : Fin n → B), IsBasisPair T e a b ∧
      ∀ y ∈ relativeCommutant (T 0) (T 1),
        ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B) := by
  have h := hJ.isAlgebraic
  obtain ⟨ι, hι0, hιtr⟩ := hJ.exists_equiv
  obtain ⟨τ, hτ⟩ := hJ.isIIOneFactor_snd.2.2
  have hM := hJ.isIIOneFactor_snd.1
  have hNM := hJ.le
  obtain ⟨n, b, hbM, hb⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ hJ.index_ne_top
  -- the star-homomorphism of `M` into the ambient algebra
  let φ : M.toStarSubalgebra →⋆ₐ[ℂ] B :=
    (T 1).subtype.comp (ι : M.toStarSubalgebra →⋆ₐ[ℂ] T 1)
  have hφ1 : ∀ x, φ x ∈ T 1 := fun x => (ι x).2
  have hφ0 : ∀ x : M.toStarSubalgebra, φ x ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N := hι0
  have hφtr : ∀ x : M.toStarSubalgebra, tr (φ x) = τ x := hιtr τ hτ
  have hφsurj : ∀ y ∈ T 1, ∃ x, φ x = y := fun y hy =>
    ⟨ι.symm ⟨y, hy⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨y, hy⟩)⟩
  have hφinj : Function.Injective φ := fun x y hxy => ι.injective (Subtype.ext hxy)
  have hEN : ∀ x ∈ M, VonNeumannAlgebra.traceExpectation N τ x ∈ N := fun x hx =>
    hτ.traceExpectation_mem hNM hx
  -- the conditional expectation of the tower is the trace-preserving expectation of `M`
  have hcexp : ∀ m : M.toStarSubalgebra, cexp T tr 0 (φ m) =
      φ ⟨VonNeumannAlgebra.traceExpectation N τ m, hNM (hEN m m.2)⟩ := by
    intro m
    refine cexp_eq h (hφ1 m) ((hφ0 _).2 (hEN m m.2)) fun z hz => ?_
    obtain ⟨w, rfl⟩ := hφsurj z (h.mono 0 hz)
    have hwN : (w : H →L[ℂ] H) ∈ N := (hφ0 w).1 hz
    rw [← map_mul, ← map_mul, hφtr, hφtr]
    exact hτ.traceExpectation_mul hNM m.2 hwN
  -- the expansion in the basis, transported
  have hexp : ∀ m : M.toStarSubalgebra,
      ∑ j, φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) = φ m := by
    intro m
    have h1 : ∀ j, φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) =
        φ (⟨b j, hbM j⟩ * ⟨VonNeumannAlgebra.traceExpectation N τ (star (b j) * m),
          hNM (hEN _ (mul_mem (star_mem (hbM j)) m.2))⟩) := by
      intro j
      rw [map_mul, ← map_mul φ ⟨star (b j), star_mem (hbM j)⟩ m, hcexp]
      rfl
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hb m m.2
  -- the transported basis is a pair of dual bases
  have hpair : IsBasisPair T e (fun j => φ ⟨b j, hbM j⟩)
      fun j => φ ⟨star (b j), star_mem (hbM j)⟩ := by
    refine ⟨fun j => hφ1 _, fun j => hφ1 _, ?_⟩
    obtain ⟨n₀, a₀, b₀, ha₀, hb₀, hab₀⟩ := exists_isBasisPair h
    have key : ∀ x ∈ T 1, (∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩) *
        (x * e 1) = x * e 1 := by
      intro x hx
      obtain ⟨m, rfl⟩ := hφsurj x hx
      rw [Finset.sum_mul]
      have h1 : ∀ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩ * (φ m * e 1) =
          φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) * e 1 := by
        intro j
        have h2 := e_mul_mul_e_eq_cexp h (k := 0) (mul_mem (hφ1 ⟨star (b j), star_mem (hbM j)⟩)
          (hφ1 m))
        simp only [zero_add] at h2
        rw [mul_assoc (φ ⟨b j, hbM j⟩) _ (e 1), ← h2]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, hexp]
    calc ∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩
        = (∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩) *
            ∑ i, a₀ i * e 1 * b₀ i := by rw [hab₀, mul_one]
      _ = ∑ i, a₀ i * e 1 * b₀ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← mul_assoc, mul_assoc _ (a₀ i) (e 1), key _ (ha₀ i)]
      _ = 1 := hab₀
  refine ⟨n, _, _, hpair, fun y hy => ?_⟩
  have hy1 : y ∈ T 1 := (StarSubalgebra.mem_inf.mp hy).2
  have hyc : ∀ a ∈ T 0, a * y = y * a := fun a ha =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (StarSubalgebra.mem_inf.mp hy).1 a ha).1
  obtain ⟨m, rfl⟩ := hφsurj y hy1
  have hmN : (m : H →L[ℂ] H) ∈ N.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have h1 := hyc _ ((hφ0 ⟨g, hNM hg⟩).2 hg)
    rw [← map_mul, ← map_mul] at h1
    exact congrArg Subtype.val (hφinj h1)
  have hext' := hext.2.2.2.2 τ (VonNeumannAlgebra.traceExpectation N τ) n b hτ
    ((hτ.isExpectation_traceExpectation hNM).isConditionalExpectation hτ
      fun x hx => hτ.traceExpectation_trace hNM hx) ⟨hbM, hb⟩ m m.2 hmN
  have h3 : (∑ j, (⟨b j, hbM j⟩ : M.toStarSubalgebra) * m * ⟨star (b j), star_mem (hbM j)⟩) =
      τ m • ∑ j, (⟨b j, hbM j⟩ : M.toStarSubalgebra) * ⟨star (b j), star_mem (hbM j)⟩ := by
    apply Subtype.ext
    simpa using hext'
  have h4 := hpair.smul_sum_mul h
  have h5 : ∑ j, φ ⟨b j, hbM j⟩ * φ ⟨star (b j), star_mem (hbM j)⟩ = (tr (e 1))⁻¹ • (1 : B) := by
    rw [← h4, smul_smul, inv_mul_cancel₀ h.tau_ne_zero, one_smul]
  have h6 := congrArg φ h3
  rw [map_sum, map_smul, map_sum] at h6
  simp only [map_mul] at h6
  rw [h6, h5, smul_smul, hφtr, mul_comm]

end Tower

end Subfactor
