import Canon.Lemmas.Subfactor.Normalizer.Basic
import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.TracePositive
import Canon.Subfactor.Extremal

/-!
# Normalising unitaries of a subfactor and the intermediate factor they generate

On a Jones tower of von Neumann algebras of an irreducible inclusion `N ⊆ M`, every projection of
trace `τ` of `N' ∩ M₁` comes from a unitary of `M` that normalises `N`, projections of equal
trace in a factor being equivalent. A normalising unitary of order `k` modulo `N` spans with `N`
an intermediate factor of index `k` over `N`, cut out by the sum of the `k` projections.

## Main results

* `VonNeumannAlgebra.IsTrace.exists_partialIsometry_of_trace_eq`
* `Subfactor.Normalizer.exists_isNormalizing_of_tr_eq`
* `Subfactor.Normalizer.exists_intermediate`: the intermediate factor, and `[M : N] = [M : Q] k`.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- In a factor with a trace two projections of the same trace are the initial and the final
projection of a partial isometry of the factor. -/
theorem IsTrace.exists_partialIsometry_of_trace_eq (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p)
    (hqq : IsStarProjection q) (h : τ p = τ q) :
    ∃ v ∈ M, v * p = v ∧ star v * v = p ∧ v * star v = q := by
  obtain ⟨v, hvM, hv, hvp, hqv, hcase⟩ := exists_partialIsometry_comparison M hM hp hq hpp hqq
  have he : IsStarProjection (star v * v) := isStarProjection_star_mul_self_of_partialIsometry hv
  have hf : IsStarProjection (v * star v) := by
    refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
    calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
      _ = v * star v := by rw [hv]
  have heM : star v * v ∈ M := mul_mem (star_mem hvM) hvM
  have hfM : v * star v ∈ M := mul_mem hvM (star_mem hvM)
  have hep : star v * v * p = star v * v := by rw [mul_assoc, hvp]
  have hfq : v * star v * q = v * star v := by
    have h1 := congrArg star hqv
    rw [star_mul, hqq.isSelfAdjoint.star_eq] at h1
    rw [mul_assoc, h1]
  have hcomm := hτ.mul_comm (star_mem hvM) hvM
  refine ⟨v, hvM, hvp, ?_⟩
  rcases hcase with h1 | h1
  · refine ⟨h1, ?_⟩
    by_contra hne
    have hpos := hτ.re_pos_of_isStarProjection (sub_mem hq hfM) (hf.sub_of_mul_eq_left hqq hfq)
      (fun h0 => hne (sub_eq_zero.1 h0).symm)
    rw [hτ.map_sub hq hfM, ← hcomm, h1, h, sub_self, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  · refine ⟨?_, h1⟩
    by_contra hne
    have hpos := hτ.re_pos_of_isStarProjection (sub_mem hp heM) (he.sub_of_mul_eq_left hpp hep)
      (fun h0 => hne (sub_eq_zero.1 h0).symm)
    rw [hτ.map_sub hp heM, hcomm, h1, h, sub_self, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

end VonNeumannAlgebra

namespace Subfactor.Normalizer

open Tower VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- Irreducibility of the first step of a tower on a space, in the form the lemmas on normalising
unitaries use. -/
theorem exists_eq_smul_one_of_commute (hirr : IsIrreducible (L 0) (L 1)) :
    ∀ x ∈ (L 1).toStarSubalgebra, (∀ n ∈ (L 0).toStarSubalgebra, n * x = x * n) →
      ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) :=
  fun x hx hn => hirr.2 x hx (mem_commutant_iff.2 hn)

/-- **Projections of trace `τ` come from normalising unitaries.** -/
theorem exists_isNormalizing_of_tr_eq
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hfac : (L 2).IsFactorB) (htr : (L 2).IsTrace fun x => tr x)
    (hirr : IsIrreducible (L 0) (L 1)) {p : H →L[ℂ] H}
    (hp : p ∈ relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra)
    (hpp : IsStarProjection p) (htp : tr p = tr (e 1)) :
    ∃ m, IsNormalizing (fun k => (L k).toStarSubalgebra) m ∧ proj e m = p := by
  obtain ⟨hpc, hp2⟩ := StarSubalgebra.mem_inf.mp hp
  obtain ⟨v, hv, hve, hvv, hvs⟩ := htr.exists_partialIsometry_of_trace_eq hfac (h.e_mem 0) hp2
    (h.e_isStarProjection 0) hpp htp.symm
  obtain ⟨m, hm, hmp⟩ := exists_isNormalizing_of_partialIsometry h
    (exists_eq_smul_one_of_commute hirr) hv hve hvv fun n hn => by
      rw [hvs]
      exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hpc n hn).1
  exact ⟨m, hm, hmp.trans hvs⟩

/-- The sum of the projections of the powers of a normalising unitary. -/
noncomputable def orbitSum (e : ℕ → H →L[ℂ] H) (m : H →L[ℂ] H) (k : ℕ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range k, proj e (m ^ i)

/-- **The intermediate factor of a normalising unitary.** Let `m` normalise `N = L 0` and let `k`
be the least positive number with `m ^ k ∈ N`. The elements of `M = L 1` that commute with the sum
of the `k` projections form a factor `Q` of type II₁ between `N` and `M`, it is
`N + m N + ⋯ + m ^ (k - 1) N`, and `[M : N] = [M : Q] * k`. -/
theorem exists_intermediate (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hN : (L 0).IsIIOneFactor) (hM : (L 1).IsIIOneFactor)
    (htr : (L 1).IsTrace fun x => tr x)
    (hirr : IsIrreducible (L 0) (L 1)) {m : H →L[ℂ] H}
    (hm : IsNormalizing (fun k => (L k).toStarSubalgebra) m) {k : ℕ} (hk : 1 ≤ k)
    (hmk : m ^ k ∈ L 0) (hmin : ∀ i, 1 ≤ i → i < k → m ^ i ∉ L 0) :
    (∀ i < k, ∀ j < k, i ≠ j → proj e (m ^ i) * proj e (m ^ j) = 0) ∧
    ∃ Q : VonNeumannAlgebra H, Q.IsIIOneFactor ∧ L 0 ≤ Q ∧ Q ≤ L 1 ∧
      (∀ x ∈ L 1, x * orbitSum e m k = orbitSum e m k * x → x ∈ Q) ∧
      (∀ x ∈ Q, x = ∑ i ∈ Finset.range k,
        m ^ i * cexp (fun k => (L k).toStarSubalgebra) tr 0 (star (m ^ i) * x)) ∧
      jonesIndex (L 0) (L 1) = jonesIndex Q (L 1) * k := by
  set T : ℕ → StarSubalgebra ℂ (H →L[ℂ] H) := fun k => (L k).toStarSubalgebra with hT
  have hle : L 0 ≤ L 1 := h.mono 0
  have hirr' := exists_eq_smul_one_of_commute hirr
  have horth : ∀ i < k, ∀ j < k, i ≠ j → proj e (m ^ i) * proj e (m ^ j) = 0 := by
    have key : ∀ i j, i < j → j < k → cexp T tr 0 (star (m ^ i) * m ^ j) = 0 := fun i j hij hjk => by
      refine ((hm.pow i).star_mul_mem_or_cexp_eq_zero h hirr' (hm.pow j)).resolve_left fun h1 => ?_
      refine hmin (j - i) (by omega) (by omega) ?_
      rwa [show j = i + (j - i) by omega, pow_add, ← mul_assoc, (hm.pow i).isometry,
        one_mul] at h1
    intro i hi j hj hij
    rw [(hm.pow i).proj_mul_proj h (hm.pow j)]
    have h0 : cexp T tr 0 (star (m ^ i) * m ^ j) = 0 := by
      rcases Nat.lt_or_lt_of_ne hij with h1 | h1
      · exact key i j h1 hj
      · have h2 := congrArg star (key j i h1 hi)
        rwa [star_zero, ← cexp_star h (mul_mem (star_mem (hm.pow j).mem) (hm.pow i).mem),
          star_mul, star_star] at h2
    rw [h0, mul_zero, zero_mul, zero_mul]
  refine ⟨horth, ?_⟩
  -- the intermediate algebra
  set f := orbitSum e m k with hf
  have hfs : star f = f := by
    rw [hf, orbitSum, star_sum]
    exact Finset.sum_congr rfl fun i _ =>
      ((hm.pow i).isStarProjection_proj h).isSelfAdjoint.star_eq
  let Q : VonNeumannAlgebra H :=
    { toStarSubalgebra :=
        StarSubalgebra.centralizer ℂ (((L 1).commutant : Set (H →L[ℂ] H)) ∪ {f})
      centralizer_centralizer' := Set.centralizer_centralizer_centralizer _ }
  have hQ : ∀ x, x ∈ Q ↔ x ∈ L 1 ∧ x * f = f * x := fun x => by
    change x ∈ StarSubalgebra.centralizer ℂ _ ↔ _
    rw [StarSubalgebra.mem_centralizer_iff]
    constructor
    · intro h'
      refine ⟨?_, (h' f (Or.inr rfl)).1.symm⟩
      rw [← commutant_commutant (L 1), mem_commutant_iff]
      exact fun y hy => (h' y (Or.inl hy)).1
    · rintro ⟨hx, hxf⟩ y (hy | hy)
      · rw [← commutant_commutant (L 1), mem_commutant_iff] at hx
        exact ⟨hx y hy, hx _ (star_mem hy)⟩
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hxf.symm, by rw [hfs]; exact hxf.symm⟩
  have hNQ : L 0 ≤ Q := fun n hn => (hQ n).2 ⟨hle hn, by
    rw [hf, orbitSum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hm.pow i).proj_commute h hn⟩
  have hQM : Q ≤ L 1 := fun x hx => ((hQ x).1 hx).1
  -- the sum is invariant under `m`
  have hshift : ∀ i, m * proj e (m ^ i) * star m = proj e (m ^ (i + 1)) := fun i => by
    rw [proj, proj, pow_succ', star_mul]
    simp only [mul_assoc]
  have hlast : proj e (m ^ k) = proj e (m ^ 0) := by
    have hc := h.e_commute 0 hmk
    rw [proj, proj, pow_zero, star_one, one_mul, mul_one, ← hc, mul_assoc,
      (hm.pow k).coisometry, mul_one]
  have hmQ : m ∈ Q := (hQ m).2 ⟨hm.mem, by
    have h1 : m * f * star m = f := by
      rw [hf, orbitSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun i _ => hshift i]
      have h2 := Finset.sum_range_succ' (fun i => proj e (m ^ i)) k
      rw [Finset.sum_range_succ, hlast] at h2
      exact (add_right_cancel h2).symm
    calc m * f = m * f * (star m * m) := by rw [hm.isometry, mul_one]
      _ = m * f * star m * m := by simp only [mul_assoc]
      _ = f * m := by rw [h1]⟩
  have hexp : ∀ x ∈ Q, x = ∑ i ∈ Finset.range k, m ^ i * cexp T tr 0 (star (m ^ i) * x) := by
    intro x hx
    obtain ⟨hx1, hxf⟩ := (hQ x).1 hx
    have hfe : f * e 1 = e 1 := by
      rw [hf, orbitSum, Finset.sum_mul, Finset.sum_eq_single 0]
      · rw [proj, pow_zero, star_one, one_mul, mul_one, h.e_mul_self 0]
      · intro i hi hi0
        have h1 := horth i (Finset.mem_range.1 hi) 0 hk hi0
        have h2 : proj e (m ^ 0) = e 1 := by rw [proj, pow_zero, star_one, one_mul, mul_one]
        rwa [h2] at h1
      · intro h0
        exact absurd (Finset.mem_range.2 hk) h0
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0 (sub_mem hx1 (sum_mem fun i _ =>
      mul_mem (hm.pow i).mem (h.mono 0 (cexp_mem T tr 0 _)))) ?_)
    rw [sub_mul, sub_eq_zero]
    calc x * e 1 = x * (f * e 1) := by rw [hfe]
      _ = f * (x * e 1) := by rw [← mul_assoc, hxf, mul_assoc]
      _ = _ := by
        rw [hf, orbitSum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [proj, mul_assoc (m ^ i * _), mul_assoc (m ^ i), mul_assoc (m ^ i),
          ← e_mul_mul_e_eq_cexp h (mul_mem (star_mem (hm.pow i).mem) hx1)]
        simp only [mul_assoc]
  -- it is a factor of type II₁
  have hH : Nontrivial H := nontrivial_of_isTrace htr
  have hQfac : Q.IsFactorB := fun z hz hz' => hirr.2 z (hQM hz)
    (mem_commutant_iff.2 fun n hn => mem_commutant_iff.1 hz' n (hNQ hn))
  have hQ1 : Q.IsIIOneFactor := by
    refine ⟨hQfac, fun hfinQ => hN.2.1 ?_, _, htr.of_le hQM⟩
    let incl : (L 0).toStarSubalgebra →ₗ[ℂ] Q.toStarSubalgebra :=
      { toFun := fun x => ⟨x.1, hNQ x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective incl fun x y hxy =>
      Subtype.ext (congrArg (fun z : Q.toStarSubalgebra => (z : H →L[ℂ] H)) hxy)
  refine ⟨Q, hQ1, hNQ, hQM, fun x hx hxf => (hQ x).2 ⟨hx, hxf⟩, hexp, ?_⟩
  -- the basis of `Q` over `N`
  have htrQ : Q.IsTrace fun x => tr x := htr.of_le hQM
  have hE := htrQ.isExpectation_traceExpectation hNQ
  have hτE : ∀ x ∈ Q, tr (traceExpectation (L 0) (fun x => tr x) x) = tr x :=
    fun x hx => htrQ.traceExpectation_trace hNQ hx
  have hEeq : ∀ x ∈ Q, traceExpectation (L 0) (fun x => tr x) x = cexp T tr 0 x := fun x hx =>
    htrQ.traceExpectation_eq hNQ hx (cexp_mem T tr 0 x) fun a ha => tr_cexp_mul h (hQM hx) ha
  have hb : IsQuasiBasis Q (traceExpectation (L 0) fun x => tr x) fun i : Fin k => m ^ (i : ℕ) := by
    refine ⟨fun i => pow_mem hmQ _, fun x hx => ?_⟩
    conv_rhs => rw [hexp x hx, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hEeq _ (mul_mem (star_mem (pow_mem hmQ _)) hx)]
  have hsum : ∑ i : Fin k, m ^ (i : ℕ) * star (m ^ (i : ℕ)) = ((k : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Finset.sum_congr (g := fun _ : Fin k => (1 : H →L[ℂ] H)) rfl fun (i : Fin k) _ =>
      (hm.pow (i : ℕ)).coisometry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  have hidx : jonesIndex (L 0) Q = k := by
    rw [jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE htrQ hτE hb hsum]
    exact ENNReal.ofReal_natCast k
  rw [jonesIndex_mul_of_basis (fun N M τ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top
    hM hNM hτ h) hN.1 hQfac hM.1 hNQ hQM htr, hidx]

end Subfactor.Normalizer
