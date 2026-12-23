import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.KernelTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.QuasiPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A canonical series with regular coefficients

The root vectors of a word lie in the form over `ℤ[q, q⁻¹]`, so in the span of the monomials
over the ring of regular parameters, and so do the coefficients of the q-exponentials. As their
product along a word of the longest element inverts the pairing, expanding it on monomials gives
a canonical series over that ring, which has an image at every parameter where the sums
`1 + q + ⋯ + q^n` are units.

## Main results

* `Canon.QuantumGroup.exists_isCanonicalSeries`: a canonical series at such a parameter.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel
open NegativeHalf (qVar_pow_ne_one barPos barPos_surjective barEmbedding_eq_posHom barPos_smul
  barPos_theta)

variable {I : Type*} {D : CartanDatum I}

/-- Powers of the variable are regular. -/
lemma qVar_zpow_mem_range (n : ℤ) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ regularRatHom.range :=
  ⟨((regularVar ^ n : RegularRingˣ) : RegularRing), by
    rw [← map_regularRatHom_regularVar, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]⟩

/-- Inverses of quantum factorials are regular. -/
lemma inv_qFactorial_mem_range {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (qFactorial (qVar ^ d) n)⁻¹ ∈ regularRatHom.range := by
  obtain ⟨u, hu⟩ := isUnit_qFactorial isUnit_geom_regularVar hd n
  refine ⟨((u⁻¹ : RegularRingˣ) : RegularRing), ?_⟩
  rw [map_units_inv, hu, map_qFactorial, map_pow, map_regularRatHom_regularVar]

/-- The coefficients of the quasi-R-matrix in rank one are regular. -/
lemma quasiRCoefficient_mem_range {d : ℕ} (hd : 0 < d) (n : ℕ) :
    quasiRCoefficient (qVar ^ d) n ∈ regularRatHom.range := by
  rw [quasiRCoefficient]
  refine mul_mem (mul_mem ?_ (pow_mem (sub_mem (one_mem _) ?_) _)) (inv_qFactorial_mem_range hd n)
  · refine pow_mem ?_ _
    rw [← zpow_natCast qVar d]
    exact qVar_zpow_mem_range _
  · rw [← zpow_natCast qVar d, ← zpow_natCast (qVar ^ (d : ℤ)) 2, ← zpow_mul, ← zpow_neg]
    exact qVar_zpow_mem_range _

variable (D) in
/-- The span over the regular parameters of the monomials in the half. -/
def regularSpan : Submodule regularRatHom.range (Pos D qVar) :=
  Submodule.span regularRatHom.range (Set.range fun a : List I => (a.map (theta D qVar)).prod)

/-- Words lie in the regular span. -/
lemma word_mem_regularSpan (a : List I) : (a.map (theta D qVar)).prod ∈ regularSpan D :=
  Submodule.subset_span ⟨a, rfl⟩

/-- The unit lies in the regular span. -/
lemma one_mem_regularSpan : (1 : Pos D qVar) ∈ regularSpan D := by
  simpa using word_mem_regularSpan (D := D) []

/-- The regular span is closed under regular scalars. -/
lemma smul_mem_regularSpan {c : RatFunc ℚ} (hc : c ∈ regularRatHom.range) {x : Pos D qVar}
    (hx : x ∈ regularSpan D) : c • x ∈ regularSpan D :=
  Submodule.smul_mem _ (⟨c, hc⟩ : regularRatHom.range) hx

/-- The regular span is closed under products. -/
lemma mul_mem_regularSpan {x y : Pos D qVar} (hx : x ∈ regularSpan D) (hy : y ∈ regularSpan D) :
    x * y ∈ regularSpan D := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      simpa using word_mem_regularSpan (D := D) (a ++ b)
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- The elements of the half that are integral in `U⁺` lie in the span. -/
lemma mem_regularSpan_of_posHom_mem {y : Pos D qVar}
    (hy : posHom D qVar y ∈ integerForm D) : y ∈ regularSpan D := by
  obtain ⟨x, rfl⟩ := barPos_surjective (D := D) y
  rw [← barEmbedding_eq_posHom, NegativeHalf.barEmbedding_mem_integerForm_iff] at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨l, m⟩, rfl⟩ := hz
    simp only [NegativeHalf.dividedPower, barPos_smul, map_pow, barPos_theta]
    refine smul_mem_regularSpan ?_ ?_
    · rw [map_inv₀, show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl,
        map_qFactorial]
      have h : Units.map (barQ.toRingHom : RatFunc ℚ →* RatFunc ℚ) (qVar ^ D.d l) =
          (qVar ^ D.d l)⁻¹ := Units.ext (by
        rw [Units.coe_map, ← zpow_natCast qVar, ← zpow_neg]
        exact barQ_qVar_zpow _)
      rw [h, qFactorial_inv]
      exact inv_qFactorial_mem_range (D.d_pos l) m
    · simpa using word_mem_regularSpan (D := D) (List.replicate m l)
  | algebraMap p =>
    rw [NegativeHalf.algebraMap_laurent, Algebra.algebraMap_eq_smul_one, barPos_smul, map_one]
    refine smul_mem_regularSpan ?_ one_mem_regularSpan
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | C_mul_T n c =>
      rw [map_mul, map_mul, integralLaurentHom_T, barQ_qVar_zpow]
      refine mul_mem ?_ (qVar_zpow_mem_range _)
      simp [integralLaurentHom]
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem_regularSpan ha hb

/-- A homogeneous element of the span is a combination of the monomials of its degree. -/
lemma exists_sum_words {β : I →₀ ℤ} {y : Pos D qVar} (hy : y ∈ regularSpan D)
    (hβ : y ∈ Pos.degreePart D qVar β) :
    ∃ r : List I →₀ RegularRing, (∀ a ∈ r.support, Pos.wordDegree a = β) ∧
      y = r.sum fun a c => regularRatHom c • (a.map (theta D qVar)).prod := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : List I →₀ RegularRing,
      y = r.sum fun a c => regularRatHom c • (a.map (theta D qVar)).prod := by
    clear hβ
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨single a 1, by rw [sum_single_index] <;> simp⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨⟨r, rfl⟩, ⟨r', rfl⟩⟩ := And.intro hu hv
      exact ⟨r + r', (sum_add_index' (by simp) fun _ _ _ => by rw [map_add, add_smul]).symm⟩
    | smul c u _ hu =>
      obtain ⟨r, rfl⟩ := hu
      obtain ⟨_, e, rfl⟩ := c
      refine ⟨e • r, ?_⟩
      rw [sum_smul_index (by simp), Finsupp.smul_sum]
      exact Finset.sum_congr rfl fun a _ =>
        (smul_smul _ _ _).trans (congrArg (· • _) (map_mul regularRatHom e (r a)).symm)
  refine ⟨r.filter fun a => Pos.wordDegree a = β, fun a ha => ?_, ?_⟩
  · rw [support_filter, Finset.mem_filter] at ha
    exact ha.2
  · conv_lhs => rw [← Pos.degreeProj_of_mem hβ, hr, map_finsuppSum]
    rw [sum_filter_index, support_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_smul]
    split_ifs with h
    · rw [Pos.degreeProj_of_mem (h ▸ Pos.word_mem_degreePart a)]
    · rw [Pos.degreeProj_of_mem_ne (Pos.word_mem_degreePart a) h, smul_zero]

/-- Finite type has a canonical series with regular coefficients. -/
theorem exists_isCanonicalSeries_regularVar (hD : D.IsFiniteType) :
    ∃ θ, D.IsCanonicalSeries regularVar θ := by
  classical
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨P, Q, hPQ⟩ := exists_halfRootVectors qVar_pow_ne_one hD hw.1
  have hflip : ∀ y : Pos D qVar,
      flipHom D.rootLattice qVar (negHom D qVar y) = posHom D qVar y :=
    fun y => by rw [← flipHom_posHom, flipHom_flipHom]
  have hneg : Function.Injective (negHom D qVar) := fun y z h =>
    posHom_injective (by rw [← hflip, h, hflip])
  have hP : ∀ r, P r ∈ regularSpan D := fun r => mem_regularSpan_of_posHom_mem (by
    rw [(hPQ r).2.2.1]
    simpa [qFactorial, qInt, qNat] using inv_qFactorial_smul_rootVectorE_pow_mem (D := D) w r 1)
  have hQ : ∀ r, Q r ∈ regularSpan D := fun r => mem_regularSpan_of_posHom_mem (by
    rw [← hflip, (hPQ r).2.2.2]
    exact flipHom_mem_integerForm
      (by simpa [qFactorial, qInt, qNat] using
        inv_qFactorial_smul_rootVectorF_pow_mem (D := D) w r 1))
  have hmon : ∀ {R : Fin w.length → Pos D qVar}, (∀ r, R r ∈ regularSpan D) →
      ∀ m : Fin w.length → ℕ, (List.ofFn fun r => R r ^ m r).prod ∈ regularSpan D := fun hR m => by
    refine List.prod_induction (· ∈ regularSpan D) (fun _ _ => mul_mem_regularSpan)
      one_mem_regularSpan fun x hx => ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    induction m r with
    | zero => rw [pow_zero]; exact one_mem_regularSpan
    | succ n ih => rw [pow_succ]; exact mul_mem_regularSpan ih (hR r)
  choose eP hPdeg heP using fun m : Fin w.length → ℕ =>
    exists_sum_words (hmon hP m) (prod_pow_mem_degreePart P _ (fun r => (hPQ r).1) m)
  choose eQ hQdeg heQ using fun m : Fin w.length → ℕ =>
    exists_sum_words (hmon hQ m) (prod_pow_mem_degreePart Q _ (fun r => (hPQ r).2.1) m)
  choose C hC using fun m : Fin w.length → ℕ =>
    show (∏ r, quasiRCoefficient (qVar ^ D.d (w.get r)) (m r)) ∈ regularRatHom.range from
      prod_mem fun r _ => quasiRCoefficient_mem_range (D.d_pos _) (m r)
  let s := fun β : I →₀ ℤ => (finite_setOf_sum_wordRoot hD hw.1 β).toFinset
  have hs : ∀ {β : I →₀ ℤ} {m : Fin w.length → ℕ}, m ∈ s β → (∑ r, m r • D.wordRoot w r) = β :=
    fun hm => by simpa [s] using hm
  refine ⟨fun a => if a = [] then single [] 1 else
    ∑ m ∈ s (Pos.wordDegree a), (C m * eP m a) • eQ m, ⟨if_pos rfl, fun a b hb => ?_,
    fun x y hxy => ?_⟩⟩
  · by_cases ha : a = []
    · rw [if_pos ha] at hb
      rw [ha, Finset.mem_singleton.1 (support_single_subset hb)]
    · rw [if_neg ha] at hb
      obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.1 (support_finsetSum hb)
      rw [← wordDegree_eq_iff_perm, hQdeg m b (support_smul hb'), hs hm]
  by_cases hx : x = []
  · subst hx
    obtain rfl := hxy.nil_eq
    simp [List.permutations, List.permutationsAux, CartanDatum.wordPairing,
      CartanDatum.wordScalar, CartanDatum.seriesExponent, List.permutationsAux.rec]
  set β := Pos.wordDegree x with hβ
  have hperm : ∀ a : List I, a ∈ x.permutations.toFinset ↔ Pos.wordDegree a = β := fun a => by
    rw [List.mem_toFinset, List.mem_permutations, ← wordDegree_eq_iff_perm]
  set u : Pos D qVar := (x.map (theta D qVar)).prod with hu
  obtain ⟨g, hg⟩ := (posHom D qVar).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 posHom_injective)
  have hmem : ∀ z, g (posHom D qVar z) = z := LinearMap.congr_fun hg
  have key := quasiRPart_pairing qVar_pow_ne_one hD hw β (Pos.word_mem_degreePart x)
    ((Pos.pairing D qVar u ∘ₗ Pos.rev D qVar) ∘ₗ g) (fun z => by simp [hmem, hu])
  have hcon : ∑ m ∈ s β, (regularRatHom (C m) *
      Pos.pairing D qVar u (Pos.rev D qVar (List.ofFn fun r => P r ^ m r).prod)) •
        (List.ofFn fun r => Q r ^ m r).prod = D.degreeScalar qVar β • u := by
    refine hneg ?_
    rw [map_smul, ← key, quasiRPart_eq_sum hD hw.1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [quasiRMonomial, map_smul, map_smul, contractFirst_tmul, smul_smul, hC,
      map_list_prod (negHom D qVar), List.map_ofFn]
    have hPr : (List.ofFn fun r => rootVectorE D.rootLattice qVar w r ^ m r).prod =
        posHom D qVar (List.ofFn fun r => P r ^ m r).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (fun f => (List.ofFn f).prod) (funext fun r => by simp [(hPQ r).2.2.1])
    rw [hPr]
    simp [Function.comp_def, hmem, fun r => (hPQ r).2.2.2]
  apply regularRatHom_injective
  have := congrArg (fun z => Pos.pairing D qVar z (y.map (theta D qVar)).prod) hcon
  simp only [hu, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Pos.pairing_word, CartanDatum.degreeScalar_wordDegree qVar_pow_ne_one, hβ] at this
  simp only [map_sum, map_mul, CartanDatum.map_wordScalar, CartanDatum.map_wordPairing,
    map_regularRatHom_regularVar]
  rw [← this]
  calc _ = ∑ a ∈ x.permutations.toFinset, ∑ m ∈ s β,
        regularRatHom (C m) * regularRatHom (eP m a) * D.wordPairing qVar x a.reverse *
          (eQ m).sum fun b c => regularRatHom c * D.wordPairing qVar b y := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hane : a ≠ [] := fun h => hx <| by
          rw [List.mem_toFinset, List.mem_permutations] at ha
          exact List.Perm.eq_nil (h ▸ ha).symm
        rw [if_neg hane, (hperm a).1 ha, map_finsuppSum, ← Finsupp.sum_finsetSum_index
          (by simp) (fun _ _ _ => by rw [add_mul, add_mul, map_add])]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [CartanDatum.map_wordPairing]
        ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [heQ m, map_finsuppSum, LinearMap.finsupp_sum_apply, ← Finset.sum_mul]
      congr 1
      · rw [heP m, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum, Finsupp.sum_of_support_subset _
          (s := x.permutations.toFinset)
          (fun a ha => (hperm a).2 ((hPdeg m a ha).trans (hs hm))) _ (by simp)]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [map_smul, smul_eq_mul, Pos.rev_word, Pos.pairing_word]
        ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [Pos.pairing_word]

/-- Finite type has a canonical series at every parameter at which the sums
`1 + q + ⋯ + q^n` are units. -/
theorem exists_isCanonicalSeries (hD : D.IsFiniteType) {S : Type*} [CommRing S] [Algebra ℚ S]
    (q : Sˣ) (hq : ∀ n : ℕ, IsUnit (∑ j ∈ Finset.range (n + 1), (q : S) ^ j)) :
    ∃ θ, D.IsCanonicalSeries q θ := by
  obtain ⟨θ, h⟩ := exists_isCanonicalSeries_regularVar hD
  exact ⟨_, map_regularVar q hq ▸ h.map (regularHom q hq)⟩

end Canon.QuantumGroup

end
