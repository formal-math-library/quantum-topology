import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Strata
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Surjectivity

/-!
# Strata of KLR algebras over a commutative ring

Over any commutative ring the modules induced from the divided powers of a word, ordered by the
length of the last run from the longest down and then recursively by the rest of the word, stratify
`R(ν)`: their idempotents generate the unit ideal, and modulo the earlier ones each has no
endomorphisms of negative degree and only scalars in degree zero. No field is needed, as the
corner of a tail is spanned by juxtapositions up to longer tails over any ring.

## Main statements

* `Canon.KLR.exists_strata`: the strata, with classes made of products of divided powers.
-/

noncomputable section

namespace Canon.KLR

open GradedProjective TensorProduct

open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

/-- The module of a divided power has only scalars in degrees at most zero. -/
lemma isScalarModulo_dividedPowerSummand (i : I) (n : ℕ) :
    IsScalarModulo (⊥ : Submodule k (KLRAlgebra P (Finsupp.single i n)))
      (dividedPowerSummand P i n) := by
  intro d hd M hM
  have hy : M () () ∈ degreePiece P (Finsupp.single i n) d := by simpa using hM.1 () ()
  have h : M () () * dividedPowerIdempotent P i n = M () () :=
    (Fintype.sum_unique fun _ : Unit => M () () * dividedPowerIdempotent P i n).symm.trans
      (congrFun (congrFun hM.2.2 ()) ())
  obtain ⟨c, hc, he⟩ := exists_smul_dividedPower P i n hd hy h
  refine ⟨c, hc, fun _ _ => (Submodule.mem_bot k).2 ?_⟩
  exact sub_eq_zero.2 he

/-- The unit module has only scalars in degrees at most zero. -/
lemma isScalarModulo_unitModule :
    IsScalarModulo (entryIdeal (∅ : Set (Proj P (0 : I →₀ ℕ)))) (unitModule P) := by
  intro d _ M hM
  have hy : M () () ∈ degreePiece P (0 : I →₀ ℕ) d := by simpa using hM.1 () ()
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨c, hc⟩ := (algebraMap_bijective_of_weight_zero P rfl).2 (M () ())
    refine ⟨c, fun h => absurd rfl h, fun p q => ?_⟩
    have : M p q - c • (unitModule P).idem p q = 0 := sub_eq_zero.2
      (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))
    rw [this]
    exact zero_mem _
  · rw [degreePiece_of_weight_zero P rfl, if_neg hd, Submodule.mem_bot] at hy
    refine ⟨0, fun _ => rfl, fun p q => ?_⟩
    have : M p q - (0 : k) • (unitModule P).idem p q = 0 := by rw [zero_smul, sub_zero]; exact hy
    rw [this]
    exact zero_mem _

variable {μ : I →₀ ℕ} {i : I} {n : ℕ}

/-- Inducing the ideal of a set of modules gives the ideal of the induced modules. -/
lemma juxtapose_tmul_mem_entryIdeal {S₀ : Set (Proj P μ)}
    {S : Set (Proj P (μ + Finsupp.single i n))}
    (h : ∀ Q ∈ S₀, ∀ p q, (indObj P Q (dividedPowerSummand P i n)).idem p q ∈ entryIdeal S)
    {x : KLRAlgebra P μ} (hx : x ∈ entryIdeal S₀) (b : KLRAlgebra P (Finsupp.single i n)) :
    juxtapose P μ (Finsupp.single i n) (x ⊗ₜ b) ∈ entryIdeal S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, p, q, a, a', rfl⟩ := hx
    have hb : b ∈ factorIdeal k (dividedPowerIdempotent P i n) := by
      simpa using mul_mul_mem_factorIdeal (one_mem_factorIdeal_dividedPower P i n) b 1
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨c, c', rfl⟩ := hb
      rw [← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
        map_mul]
      exact mul_mul_mem_entryIdeal (h Q hQ (p, ()) (q, ())) _ _
    | zero => simp
    | add b b' _ _ hb hb' => rw [tmul_add, map_add]; exact add_mem hb hb'
    | smul c b _ hb => rw [tmul_smul, map_smul]; exact Submodule.smul_mem _ c hb
  | zero => simp
  | add x y _ _ hx hy => rw [add_tmul, map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ c hx

/-- Inducing a layered list along a tail gives a layered list, modulo the longer tails. -/
lemma isLayered_indObj : ∀ {l : List (Proj P μ)} {S₀ : Set (Proj P μ)}
    {S : Set (Proj P (μ + Finsupp.single i n))}, IsLayered S₀ l →
      tailUnit P _ i (n + 1) ∈ entryIdeal S →
      (∀ Q ∈ S₀, ∀ p q, (indObj P Q (dividedPowerSummand P i n)).idem p q ∈ entryIdeal S) →
      IsLayered S (l.map fun Q => indObj P Q (dividedPowerSummand P i n))
  | [], _, _, _, _, _ => trivial
  | Q :: l, S₀, S, h, ht, hS => by
    refine ⟨?_, isLayered_indObj h.2 (entryIdeal_mono (Set.subset_insert _ _) ht)
      fun Q' hQ' => ?_⟩
    · exact ((h.1.box (isScalarModulo_dividedPowerSummand P i n)).map
        (map_mem_of_mem_tensorPiece (juxtapose P μ (Finsupp.single i n))
          (juxtapose_mem_degreePiece P μ (Finsupp.single i n)))
        (splitsModulo_juxtapose P μ i n) (fun a b x hx => mul_mul_mem_entryIdeal hx a b)
        (factorIdeal_le_entryIdeal ht) fun x hx => by
          have hle : Submodule.map₂ (TensorProduct.mk k _ _) (entryIdeal S₀) ⊤ ≤
              (entryIdeal S).comap (juxtapose P μ (Finsupp.single i n) :
                KLRAlgebra P μ ⊗[k] KLRAlgebra P (Finsupp.single i n) →ₗ[k] _) :=
            Submodule.map₂_le.2 fun x hx b _ => juxtapose_tmul_mem_entryIdeal P hS hx b
          exact hle hx :)
    · rcases hQ' with rfl | hQ'
      · exact fun p q => idem_mem_entryIdeal (Set.mem_insert _ _) p q
      · exact fun p q => entryIdeal_mono (Set.subset_insert _ _) (hS Q' hQ' p q)

/-- The list induced along a tail generates the tail. -/
lemma tailUnit_mem_entryIdeal {l : List (Proj P μ)}
    (h : (1 : KLRAlgebra P μ) ∈ entryIdeal {Q | Q ∈ l}) :
    tailUnit P (μ + Finsupp.single i n) i n ∈
      entryIdeal {Y | Y ∈ l.map fun Q => indObj P Q (dividedPowerSummand P i n)} := by
  rw [← concatUnit_single, ← juxtapose_one]
  exact juxtapose_tmul_mem_entryIdeal P
    (fun Q hQ p q => idem_mem_entryIdeal
      (S := {Y | Y ∈ l.map fun Q => indObj P Q (dividedPowerSummand P i n)})
      (List.mem_map_of_mem hQ) p q) h 1

/-- Over any commutative ring `R(ν)` has a stratified family whose classes lie in every submodule
that holds the unit and is closed under multiplication by divided powers. -/
theorem exists_strata (S : Submodule (LaurentPolynomial ℤ) (K0 P))
    (h1 : K0.of P (unitModule P) ∈ S)
    (hmul : ∀ x ∈ S, ∀ i n, indProduct P x (K0.of P (dividedPowerSummand P i n)) ∈ S)
    (ν : I →₀ ℕ) :
    ∃ (N : ℕ) (M : Fin N → Proj P ν), IsStratified M ∧ ∀ c, K0.of P (M c) ∈ S := by
  suffices key : ∀ N (ν : I →₀ ℕ), size ν = N → ∃ l : List (Proj P ν), IsLayered ∅ l ∧
      (1 : KLRAlgebra P ν) ∈ entryIdeal {X | X ∈ l} ∧ ∀ X ∈ l, K0.of P X ∈ S by
    obtain ⟨l, hl, h, hS⟩ := key _ ν rfl
    exact ⟨l.length, l.get, hl.isStratified h, fun c => hS _ (List.get_mem l c)⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ν hs
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := eq_zero_of_size_eq_zero hs
    refine ⟨[unitModule P], ⟨isScalarModulo_unitModule P, trivial⟩, ?_, by simpa using h1⟩
    exact idem_mem_entryIdeal (X := unitModule P) (by simp) () ()
  have hsupp : ∀ i m, i ∉ ν.support → 1 ≤ m → tailUnit P ν i m = 0 := fun i m hi hm =>
    tailUnit_eq_zero P (by rw [Finsupp.notMem_support_iff.1 hi]; omega)
  suffices tails : ∀ n, 1 ≤ n → n ≤ N + 1 → ∃ l : List (Proj P ν), IsLayered ∅ l ∧
      (∀ i, tailUnit P ν i n ∈ entryIdeal {X | X ∈ l}) ∧ ∀ X ∈ l, K0.of P X ∈ S by
    obtain ⟨l, hl, ht, hS⟩ := tails 1 le_rfl (by omega)
    refine ⟨l, hl, ?_, hS⟩
    rw [← sum_e P]
    refine sum_mem fun s _ => ?_
    obtain ⟨i, hi⟩ := exists_hasTail_one (hs ▸ hN) s
    simpa [e_mul_tailUnit, hi] using mul_mul_mem_entryIdeal (ht i) (e P s) 1
  intro n hn hnN
  induction hnN using Nat.decreasingInduction with
  | self =>
    refine ⟨[], trivial, fun i => ?_, by simp⟩
    rw [tailUnit_eq_zero P (by
      have := Multiset.count_le_card i (Finsupp.toMultiset ν)
      rw [Finsupp.count_toMultiset] at this
      rw [size] at hs
      omega)]
    exact zero_mem _
  | of_succ n hnN ih' =>
    obtain ⟨l, hl, ht, hlS⟩ := ih' (by omega)
    suffices blocks : ∀ is : List I, ∃ l' : List (Proj P ν), IsLayered {X | X ∈ l} l' ∧
        (∀ i ∈ is, tailUnit P ν i n ∈ entryIdeal {X | X ∈ l ++ l'}) ∧
        ∀ X ∈ l', K0.of P X ∈ S by
      obtain ⟨l', hl', ht', hS'⟩ := blocks ν.support.toList
      refine ⟨l ++ l', hl.append (by simpa using hl'), fun i => ?_, fun X hX =>
        (List.mem_append.1 hX).elim (hlS X) (hS' X)⟩
      by_cases hi : i ∈ ν.support
      · exact ht' i (Finset.mem_toList.2 hi)
      · rw [hsupp i n hi hn]; exact zero_mem _
    intro is
    induction is with
    | nil => exact ⟨[], trivial, by simp, by simp⟩
    | cons i is ihis =>
      obtain ⟨l', hl', ht', hS'⟩ := ihis
      by_cases hin : n ≤ ν i
      swap
      · refine ⟨l', hl', fun j hj => ?_, hS'⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [tailUnit_eq_zero P (by omega)]; exact zero_mem _
        · exact ht' j hj
      obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i n :=
        ⟨ν - Finsupp.single i n, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hin)).symm⟩
      obtain ⟨l₀, hl₀, h₀, hS₀⟩ := ih (size μ) (by simp at hs; omega) μ rfl
      set B := l₀.map fun Q => indObj P Q (dividedPowerSummand P i n)
      refine ⟨l' ++ B, hl'.append (isLayered_indObj P hl₀ ?_ fun _ h => absurd h
        (Set.notMem_empty _)), fun j hj => ?_, fun X hX => ?_⟩
      · exact entryIdeal_mono Set.subset_union_left (ht i)
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact entryIdeal_mono (fun X hX => List.mem_append_right _ (List.mem_append_right _ hX))
            (tailUnit_mem_entryIdeal P h₀)
        · refine entryIdeal_mono (fun X hX => ?_) (ht' j hj)
          simp only [Set.mem_ofPred_eq, List.mem_append] at hX ⊢
          tauto
      · rcases List.mem_append.1 hX with hX | hX
        · exact hS' X hX
        · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hX
          rw [← indProduct_of]
          exact hmul _ (hS₀ Q hQ) i n

end Canon.KLR

end
