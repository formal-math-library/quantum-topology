/-
Exactness of the complex of the charts of a projective scheme, from depth.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Acyclicity
import Canon.Lemmas.StatementNotions.GenusOne.ChartFamily
import Canon.Lemmas.StatementNotions.GenusOne.Cochains
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Exactness of the complex of the charts

Lemmas only: the cohomology of a sheaf on a projective scheme over a noetherian ring vanishes, if
its depth at every prime is greater than the dimension of the fibre.

## Main results

* `StatementNotions.GenusOne.isExact_of_isWeaklyRegular`: exactness by depth for a small covering.
* `StatementNotions.GenusOne.IsChartFamily.isExact_sections`: **the vanishing of the cohomology.**
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R W : Type u} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [Fintype κ]
  {G : Finset κ → Submodule R W}

theorem isWeaklyRegular_cochains {i : ℕ} {rs : List R}
    (h : ∀ t : Finset κ, t.card + i = Fintype.card κ → IsWeaklyRegular (G t) rs) :
    IsWeaklyRegular (cochains G i) rs :=
  isWeaklyRegular_pi (C := fun t : Finset κ => if t.card + i = Fintype.card κ then G t else ⊥)
    fun t => by
      by_cases ht : t.card + i = Fintype.card κ
      · exact (congrArg (fun C : Submodule R W => IsWeaklyRegular C rs) (if_pos ht)).mpr (h t ht)
      · exact (congrArg (fun C : Submodule R W => IsWeaklyRegular C rs) (if_neg ht)).mpr
          (isWeaklyRegular_bot rs)

variable [LinearOrder κ]

/-- **Exactness by depth**: the complex of the parts of `n` charts is exact, if there are weakly
regular sequences of length `n` on the sections over the charts, and of length `n + 1` on the global
sections, in an ideal a power of which kills the cohomology. -/
theorem isExact_of_isWeaklyRegular (hG : Monotone G) {I : Ideal R}
    (h₀ : ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ Fintype.card κ + 1 ≤ rs.length ∧
      IsWeaklyRegular (G ∅) rs)
    (h₁ : ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ Fintype.card κ ≤ rs.length ∧
      ∀ t : Finset κ, t.Nonempty → IsWeaklyRegular (G t) rs)
    (hI : ∀ c : Finset κ → W, (∀ t, c t ∈ G t) → coboundary c = 0 → ∃ m, ∀ r ∈ I ^ m,
      ∃ b : Finset κ → W, (∀ t, b t ∈ G t) ∧ coboundary b = r • c) : IsExact G := by
  intro c hc h0
  have hP : ∀ i, Fintype.card κ < i → Subsingleton (cochains G i) := fun i hi =>
    ⟨fun b c => Subtype.ext (by
      rw [← (mem_cochains_iff.1 b.2).2, ← (mem_cochains_iff.1 c.2).2]
      exact funext fun t => by rw [part, part, if_neg (by omega), if_neg (by omega)])⟩
  have hreg : ∀ i, ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ i + 1 ≤ rs.length ∧
      IsWeaklyRegular (cochains G i) rs := fun i => by
    obtain hi | rfl | hi := lt_trichotomy i (Fintype.card κ)
    · obtain ⟨rs, hrs, hl, h⟩ := h₁
      exact ⟨rs, hrs, by omega, isWeaklyRegular_cochains fun t ht =>
        h t (Finset.card_pos.1 (by omega))⟩
    · obtain ⟨rs, hrs, hl, h⟩ := h₀
      exact ⟨rs, hrs, hl, isWeaklyRegular_cochains fun t ht => by
        rwa [Finset.card_eq_zero.1 (show t.card = 0 by omega)]⟩
    · exact ⟨List.replicate (i + 1) 0, fun r hr => by
        rw [List.eq_of_mem_replicate hr]
        exact I.zero_mem, by rw [List.length_replicate],
        isWeaklyRegular_cochains fun t ht => by omega⟩
  have hd : ∀ i, LinearMap.range (cochainsMap hG (i + 1)) ≤ LinearMap.ker (cochainsMap hG i) := by
    rintro i _ ⟨c, rfl⟩
    exact Subtype.ext (coboundary_coboundary c.1)
  have hr : ∀ i, ∀ x : cochains G i, coboundary x.1 = 0 → ∃ m, ∀ r ∈ I ^ m,
      r • x ∈ LinearMap.range (cochainsMap hG i) := fun i x hx => by
    obtain ⟨m, hm⟩ := hI x.1 (mem_cochains_iff.1 x.2).1 hx
    refine ⟨m, fun r hr => ?_⟩
    obtain ⟨b, hb, hbx⟩ := hm r hr
    exact ⟨⟨part (i + 1) b, part_mem hb _⟩, Subtype.ext ((coboundary_part _ b).trans (by
      rw [hbx]
      exact (mem_cochains_iff.1 (r • x).2).2))⟩
  have hex : ∀ i, ∃ b : Finset κ → W, (∀ t, b t ∈ G t) ∧ coboundary b = part i c := fun i => by
    suffices h : (⟨part i c, part_mem hc i⟩ : cochains G i) ∈ LinearMap.range (cochainsMap hG i) by
      obtain ⟨b, hb⟩ := h
      exact ⟨b.1, (mem_cochains_iff.1 b.2).1, congrArg Subtype.val hb⟩
    have hker : ∀ i, ∀ x ∈ LinearMap.ker (cochainsMap hG i), ∃ m, ∀ r ∈ I ^ m,
        r • x ∈ LinearMap.range (cochainsMap hG (i + 1)) := fun i x hx =>
      hr (i + 1) x (congrArg Subtype.val (LinearMap.mem_ker.1 hx))
    obtain _ | i := i
    · obtain ⟨m, hm⟩ := hr 0 ⟨part 0 c, part_mem hc 0⟩ (coboundary_part_zero c)
      exact mem_range_of_isWeaklyRegular (cochainsMap hG) hP hd hreg hker hm
    · rw [← ker_eq_range_of_isWeaklyRegular (cochainsMap hG) hP hd (fun i => (hreg i).imp
        fun _ h => ⟨h.1, Nat.le_of_succ_le h.2.1, h.2.2⟩) hker i]
      exact Subtype.ext ((coboundary_part i c).trans (by
        rw [h0]
        exact funext fun t => ite_self _))
  choose b hb hbc using hex
  refine ⟨∑ i ∈ Finset.range (Fintype.card κ + 1), b i, fun t => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_mem fun i _ => hb i t
  · rw [coboundary_sum]
    simp only [hbc]
    exact sum_part c

/-- The elements that bring a cocycle into the coboundaries. -/
def coboundaryIdeal (G : Finset κ → Submodule R W) (c : Finset κ → W) : Ideal R where
  carrier := {r | ∃ b : Finset κ → W, (∀ t, b t ∈ G t) ∧ coboundary b = r • c}
  add_mem' := by
    rintro r s ⟨b, hb, hbc⟩ ⟨b', hb', hbc'⟩
    exact ⟨b + b', fun t => add_mem (hb t) (hb' t), by rw [coboundary_add, hbc, hbc', add_smul]⟩
  zero_mem' := ⟨0, fun t => zero_mem _, by
    rw [← zero_smul R (0 : Finset κ → W), coboundary_smul, zero_smul, zero_smul]⟩
  smul_mem' s r := by
    rintro ⟨b, hb, hbc⟩
    exact ⟨s • b, fun t => (G t).smul_mem s (hb t), by
      rw [coboundary_smul, hbc, smul_eq_mul, mul_smul]⟩

/-- A cocycle that is a coboundary over the local ring is one after multiplication with an element
outside the prime. -/
theorem exists_mem_coboundaryIdeal (ξ : Ideal R) [ξ.IsPrime] {c : Finset κ → W}
    (h : ∃ b : Finset κ → W, (∀ t, b t ∈ atPrime ξ (G t)) ∧ coboundary b = c) :
    ∃ a ∉ ξ, a ∈ coboundaryIdeal G c := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨a, ha, hab⟩ := exists_forall_smul_mem Finset.univ ξ fun t _ => hb t
  exact ⟨a, ha, a • b, fun t => hab t (Finset.mem_univ t), coboundary_smul a b⟩

/-- A complex is exact, if it is exact over all local rings. -/
theorem isExact_of_forall_atPrime
    (h : ∀ (ξ : Ideal R) [ξ.IsPrime], IsExact fun t => atPrime ξ (G t)) : IsExact G := by
  intro c hc h0
  have htop : coboundaryIdeal G c = ⊤ := by
    by_contra hne
    obtain ⟨ξ, hξ, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hξ.isPrime
    obtain ⟨a, ha, hac⟩ := exists_mem_coboundaryIdeal ξ
      (h ξ c (fun t => le_atPrime ξ _ (hc t)) h0)
    exact ha (hle hac)
  obtain ⟨b, hb, hbc⟩ := (Ideal.eq_top_iff_one _).1 htop
  exact ⟨b, hb, by rw [hbc, one_smul]⟩

variable {K : Type u} [Field K] [Algebra R K] [Module K W] [IsScalarTower R K W]

/-- If a complex is exact over the local rings of all smaller primes, then a power of the prime
kills the cohomology over its local ring. -/
theorem exists_pow_le_coboundaryIdeal [IsNoetherianRing R] [FaithfulSMul R K] (ξ : Ideal R)
    [ξ.IsPrime] (h : ∀ (p : Ideal R) [p.IsPrime], p < ξ → IsExact fun t => atPrime p (G t))
    {c : Finset κ → W} (hc : ∀ t, c t ∈ atPrime ξ (G t)) (h0 : coboundary c = 0) :
    ∃ m, ξ ^ m ≤ coboundaryIdeal (fun t => atPrime ξ (G t)) c := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun r hr => ?_) (IsNoetherian.noetherian ξ)
  by_contra hrad
  obtain ⟨p, hp, hle, hdis⟩ := Ideal.exists_le_prime_disjoint
    (coboundaryIdeal (fun t => atPrime ξ (G t)) c) (ξ.primeCompl ⊔ Submonoid.powers r)
    (Set.disjoint_left.2 fun s hs hs' => by
      obtain ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hs'
      obtain ⟨b, hb, hbc⟩ := hs
      have ha0 : algebraMap R K a ≠ 0 := by
        rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
        rintro rfl
        exact ha ξ.zero_mem
      refine hrad ⟨n, (algebraMap R K a)⁻¹ • b, fun t => ?_, ?_⟩
      · obtain ⟨s, hs, hsb⟩ := hb t
        refine ⟨s * a, ξ.primeCompl.mul_mem hs ha, ?_⟩
        rwa [mul_smul, ← algebraMap_smul K a, Pi.smul_apply, smul_inv_smul₀ ha0]
      · rw [coboundary_smul, hbc, mul_smul, ← algebraMap_smul K a, inv_smul_smul₀ ha0])
  have hpξ : p ≤ ξ := fun s hs => by
    by_contra hsξ
    exact Set.disjoint_left.1 hdis hs (Submonoid.mem_sup_left hsξ)
  have hne : p ≠ ξ := by
    rintro rfl
    exact Set.disjoint_left.1 hdis hr (Submonoid.mem_sup_right ⟨1, pow_one r⟩)
  obtain ⟨a, ha, b, hb, hbc⟩ := exists_mem_coboundaryIdeal p (h p (lt_of_le_of_ne hpξ hne) c
    (fun t => (hc t).imp fun _ h => ⟨fun hp => h.1 (hpξ hp), h.2⟩) h0)
  exact ha (hle ⟨b, fun t => le_atPrime ξ _ (hb t), hbc⟩)

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x : ι → K} {C : ι → Submodule R W}

/-- **Exactness of the complex of the charts**: the augmented complex
`⋂ C i → ⊕ C i → ⊕ C i ∩ C j → ..` is exact, if over the local ring at each prime `ξ` either one
chart covers, or `e + 1` charts cover and there are sequences in `ξ` of length `e + 1` that are
weakly regular on all charts, and of length `e + 2` that are weakly regular on the global
sections. -/
theorem IsChartFamily.isExact_sections [IsNoetherianRing R] [FaithfulSMul R K] [Nonempty ι]
    (hC : IsChartFamily x C) (h : ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ (e : ℕ) (y : Fin (e + 1) → K),
      (∀ j, y j ∈ Submodule.span R (Set.range x)) ∧
      (∃ k : ℕ, Submodule.span R (Set.range x) ^ (k + 1) ≤ atPrime ξ
        (Submodule.span R (Set.range y) * Submodule.span R (Set.range x) ^ k)) ∧
      (e = 0 ∨
        (∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ e + 1 ≤ rs.length ∧
          ∀ i, IsWeaklyRegular (atPrime ξ (C i)) rs) ∧
        ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ e + 2 ≤ rs.length ∧
          IsWeaklyRegular (atPrime ξ (⨅ i, C i)) rs)) : IsExact (sections x C x) := by
  refine isExact_of_forall_atPrime fun ξ hξ => ?_
  induction hn : ξ.height using WellFoundedLT.induction generalizing ξ with
  | ind n ih =>
  obtain ⟨e, y, hy, ⟨k, hk⟩, he⟩ := h ξ
  classical
  -- no `y j` need be zero
  let i₀ : ι := Classical.arbitrary ι
  let y' : Fin (e + 1) → K := fun j => if y j = 0 then x i₀ else y j
  have hy' : ∀ j, y' j ∈ Submodule.span R (Set.range x) := fun j => by
    dsimp only [y']
    split_ifs
    exacts [Submodule.subset_span ⟨i₀, rfl⟩, hy j]
  have hy0 : ∀ j, y' j ≠ 0 := fun j => by
    dsimp only [y']
    split_ifs with hj
    exacts [hC.ne_zero i₀, hj]
  have hle : Submodule.span R (Set.range y) ≤ Submodule.span R (Set.range y') := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : y j = 0
    · rw [hj]
      exact zero_mem _
    · exact Submodule.subset_span ⟨j, if_neg hj⟩
  have hk' : Submodule.span R (Set.range x) ^ (k + 1) ≤ atPrime ξ
      (Submodule.span R (Set.range y') * Submodule.span R (Set.range x) ^ k) :=
    hk.trans (atPrime_mono ξ (mul_le_mul_left hle _))
  refine (hC.isExact_iff hy' hy0 ξ hk').2 ?_
  obtain rfl | ⟨⟨rs, hrs, hl, hreg⟩, rs', hrs', hl', hreg'⟩ := he
  · exact hC.isExact_of_one hy' hy0 ξ hk'
  · refine isExact_of_isWeaklyRegular ((hC.isChartSystem hy' hy0).atPrime ξ).mono
      ⟨rs', hrs', by rwa [Fintype.card_fin], by rwa [sections_empty]⟩
      ⟨rs, hrs, by rwa [Fintype.card_fin], fun t ht =>
        hC.isWeaklyRegular_sections hy' hy0 ξ hreg ht⟩
      fun c hc h0 => exists_pow_le_coboundaryIdeal (K := K) ξ (fun p _ hp => ?_) hc h0
    refine (hC.isExact_iff hy' hy0 p (k := k) (hk'.trans ?_)).1 (ih _ ?_ p inferInstance rfl)
    · exact fun w hw => hw.imp fun _ h => ⟨fun h' => h.1 (hp.le h'), h.2⟩
    · rw [← hn]
      exact Ideal.height_strict_mono_of_isPrime hp

end StatementNotions.GenusOne
