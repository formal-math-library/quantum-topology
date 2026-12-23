import Canon.Lemmas.Links3.Proofs.QuantumGroup.SeriesOperators

/-!
# Canonical series over a field

Over a field in which `q` is no root of unity the pairing of the half of the quantum group is
nondegenerate in every degree, so that dual bases, written in monomials, give a canonical series.

## Main result

* `Published3.Links.StandardSeries.exists_isCanonicalSeries`
-/

open Finsupp

noncomputable section

namespace Published3.Links.StandardSeries

open Canon.RootDatum.TriangularModel

/-- Over a field in which the parameter is no root of unity there is a canonical series. -/
theorem exists_isCanonicalSeries {I : Type*} (D : Canon.CartanDatum I) {K : Type*} [Field K]
    {q : Kˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) : ∃ θ, D.IsCanonicalSeries q θ := by
  classical
  have hN := fun ν => Canon.QuantumGroup.isNondegenerateAt (D := D) hq ν
  have hex : ∀ (ν : I →₀ ℤ) (x : Pos.degreePart D q ν), ∃ r : List I →₀ K,
      (∀ a ∈ r.support, Pos.wordDegree a = ν) ∧
        r.sum (fun a c => c • (a.map (theta D q)).prod) = (x : Pos D q) := fun ν x => by
    obtain ⟨r, hr, hx⟩ := (Finsupp.mem_span_image_iff_linearCombination K
      (s := {a : List I | Pos.wordDegree a = ν})).1 x.2
    exact ⟨r, fun a ha => hr ha, hx⟩
  choose r hr hrx using hex
  refine ⟨fun a => if a = [] then single [] 1 else ∑ b,
      (D.degreeScalar q (Pos.wordDegree a) * r _ (Pos.partBasis D q _ b) a.reverse) •
        r _ (Pos.dualVec D q (Pos.wordDegree a) b), if_pos rfl, fun a b hb => ?_, fun x y hxy => ?_⟩
  · by_cases ha : a = []
    · rw [if_pos ha] at hb
      rw [ha, Finset.mem_singleton.1 (support_single_subset hb)]
    · rw [if_neg ha] at hb
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (support_finsetSum hb)
      exact Canon.wordDegree_eq_iff_perm.1 (hr _ _ b (support_smul hj)).symm
  · by_cases hx : x = []
    · subst hx
      obtain rfl := hxy.nil_eq
      simp [List.permutations, List.permutationsAux, Canon.CartanDatum.wordPairing,
        Canon.CartanDatum.wordScalar, Canon.CartanDatum.seriesExponent,
        List.permutationsAux.rec]
    set β := Pos.wordDegree x with hβ
    have hperm : ∀ a : List I, a ∈ x.permutations.toFinset ↔ Pos.wordDegree a = β := fun a => by
      rw [List.mem_toFinset, List.mem_permutations, ← Canon.wordDegree_eq_iff_perm]
    have key := congrArg (fun z => D.degreeScalar q β * Pos.pairing D q z (y.map (theta D q)).prod)
      (Pos.sum_pairing_smul_dualVec (hN β) (Pos.word_mem_degreePart x))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Pos.pairing_word, Canon.CartanDatum.degreeScalar_wordDegree hq, hβ] at key
    have hpair : ∀ (z : Pos.degreePart D q β) (w : List I),
        Pos.pairing D q (z : Pos D q) (w.map (theta D q)).prod =
          (r β z).sum fun b c => c * D.wordPairing q b w := fun z w => by
      conv_lhs => rw [← hrx β z, map_finsuppSum, LinearMap.finsupp_sum_apply]
      simp [Pos.pairing_word]
    rw [← key, Finset.mul_sum]
    calc _ = ∑ a ∈ x.permutations.toFinset, ∑ j, D.wordScalar q x *
          (r β (Pos.partBasis D q β j) a.reverse * D.wordPairing q a.reverse x *
            Pos.pairing D q (Pos.dualVec D q β j : Pos D q) (y.map (theta D q)).prod) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hane : a ≠ [] := fun h => hx <| by
            rw [List.mem_toFinset, List.mem_permutations] at ha
            exact List.Perm.eq_nil (h ▸ ha).symm
          rw [if_neg hane, (hperm a).1 ha, ← Finsupp.sum_finsetSum_index (by simp)
            (fun _ _ _ => by rw [add_mul, add_mul])]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finsupp.sum_smul_index (by simp), hpair, Finsupp.mul_sum, Finsupp.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Pos.pairing_word (q := q) x, Pos.pairing_comm, Pos.pairing_word,
            ← Canon.CartanDatum.degreeScalar_wordDegree hq]
          ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 2
        rw [hpair, Finsupp.sum_of_support_subset _
          (s := x.permutations.toFinset) (fun a ha => (hperm a).2 (hr _ _ a ha)) _ (by simp)]
        refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ (by simp) (by simp) fun a _ => rfl
        all_goals
          intro a ha
          rw [List.mem_toFinset, List.mem_permutations] at ha ⊢
          exact a.reverse_perm.trans ha

end Published3.Links.StandardSeries
