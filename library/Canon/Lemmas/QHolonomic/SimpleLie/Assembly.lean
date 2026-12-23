/-
The framed state sums of the irreducible modules of a quantum group on a braid word of a knot, as
a function of the highest weight, grow like a `q`-holonomic function.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.UnfoldBraiding
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim
import Canon.Lemmas.QHolonomic.SimpleLie.StrandSum
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.LongKnotStrand

/-!
# The growth of the state sums of a knot as a function of the highest weight

Let `C` be a Cartan datum of finite type, `s` a unit of a field that is not a root of unity and
`u` a braid word whose closure is a knot.  This file assembles the following facts into one
statement about the framed state sums `QuantumInvariant.wordTrace C s ρ w₀ u` of the irreducible
modules `ρ` of highest weight `λ`, as a function of `λ`.

* The state sum is `J' (λ)` times the quantum dimension, where `J' (λ)` is the scalar by which
  the long knot acts (`QuantumInvariant.exists_longKnot`), and the quantum dimension is a
  `q`-proper function of `λ` (`QuantumGroup.exists_quantumDim`).
* The braiding and its inverse are sums of tensors of monomial operators, presented by data
  that do not depend on the module (`QuantumGroup.exists_scheme_braiding`).
* Along the long knot these monomial operators multiply to monomial operators, whose
  coefficient on the highest weight vector is a multisum of a `q`-proper function of `λ` and of
  the parameters (`QuantumGroup.exists_strandSum`, from `QuantumGroup.exists_vev`).

## Main result

* `QuantumGroup.exists_hasGrowth_wordTrace`: there is a function `F` on the weight lattice,
  vanishing off the dominant weights, whose spaces of shifts grow at most like
  `(m + 1) ^ r`, with `r` the rank, and whose value at every dominant weight `λ` is the framed
  state sum on `u` of every irreducible module of highest weight `λ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QuantumGroup

open QHolonomic QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}

/-- The indicator of the weights with non-negative coordinates, as a function of a weight and
of further parameters, is `q`-proper. -/
theorem isQProper_prod_heav_inl (hs : ¬ IsOfFinOrder s) (W : Type*) [Fintype W]
    [DecidableEq W] :
    IsQProper s (fun z : I ⊕ W → ℤ => ∏ i, heav K (z (Sum.inl i))) := by
  have h1 := isQProper_prod (v := s) Finset.univ
    (fun (i : I) (z : I ⊕ W → ℤ) => heav K (z (Sum.inl i)))
    fun i _ => (isQProperOne_heav s (zpow_ne_one_of_not_isOfFinOrder hs)).comp_aff
      (isAff_coord (Sum.inl i))
  have h2 : (∏ i, fun z : I ⊕ W → ℤ => heav K (z (Sum.inl i))) =
      fun z => ∏ i, heav K (z (Sum.inl i)) := by
    funext z
    rw [Finset.prod_apply]
  rwa [h2] at h1

omit [Fintype I] [DecidableEq I] in
/-- The indicator of the weights with non-negative coordinates is `1` at a dominant weight. -/
theorem prod_heav_of_isDominant [Fintype I] {lam : I → ℤ} (h : C.IsDominant lam) :
    ∏ i, heav K (lam i) = 1 :=
  Finset.prod_eq_one fun i _ => by simp [heav, h i]

omit [Fintype I] [DecidableEq I] in
/-- The indicator of the weights with non-negative coordinates is `0` at a weight that is not
dominant. -/
theorem prod_heav_of_not_isDominant [Fintype I] {lam : I → ℤ} (h : ¬ C.IsDominant lam) :
    ∏ i, heav K (lam i) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heav, hi])

/-- **The growth of the state sums of a knot.**  Let `C` be a Cartan datum of finite type, `s`
a unit that is not a root of unity, `w₀` a reduced word of the longest element of the Weyl
group and `u` a braid word on `m + 1` strands that form one cycle.  There is a function `F` on
the weight lattice, vanishing at the weights that are not dominant, whose spaces of shifts grow
at most like `(m + 1) ^ r`, with `r` the rank, and whose value at every dominant weight `lam`
is the framed state sum on `u` of every irreducible module of highest weight `lam`. -/
theorem exists_hasGrowth_wordTrace (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {m : ℕ} (u : List (Fin (m + 1 - 1) × Bool))
    (hu : ∀ j k, (Braid.strandPerm u).SameCycle j k) :
    ∃ F : (I → ℤ) → K, HasGrowth s (Fintype.card I) F ∧
      (∀ lam, ¬ C.IsDominant lam → F lam = 0) ∧
      ∀ lam, C.IsDominant lam → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
        IsLinkValue.IsHighestWeightSum C s ρ (fun _ => lam) →
          wordTrace C s ρ w₀ u = F lam := by
  classical
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨V, _, _, gA, gB, wA, wB, hproper, hbr⟩ :=
    exists_scheme_braiding (K := K) (s := s) hC hs hw₀
  obtain ⟨Dq, hDq, hDqval⟩ := exists_quantumDim (K := K) C s hC hs
  obtain ⟨Ψ, hΨ, hΨval⟩ := exists_strandSum C s hs hC (fun l => gA (u.get l).2)
    (fun l => gB (u.get l).2) (fun l => wA (u.get l).2) (fun l => wB (u.get l).2)
    (fun l => ⟨(hproper _).1, (hproper _).2.1⟩) (fun l => ⟨(hproper _).2.2.1, (hproper _).2.2.2⟩)
    (longKnotVisits u) (mem_longKnotVisits u hu)
  -- the state sum of a module of highest weight `lam` is a sum of `Ψ` over the parameters
  have key : ∀ lam, C.IsDominant lam → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
      IsLinkValue.IsHighestWeightSum C s ρ (fun _ => lam) →
        (Function.support fun k : Fin u.length × V → ℤ => Ψ (Sum.elim lam k)).Finite ∧
          wordTrace C s ρ w₀ u = (∑ᶠ k : Fin u.length × V → ℤ, Ψ (Sum.elim lam k)) * Dq lam := by
    intro lam hlam ι _ _ hne ρ hρ
    have hW := hρ.iSup_weightVectors_eq_top hq
    obtain ⟨a⟩ := hne
    obtain ⟨η, hη0, -, hηwt, hηsing⟩ := (hρ.2 a).1
    obtain ⟨T, hT, hc⟩ := hbr ρ hW
    obtain ⟨J', htr, hJ⟩ := exists_longKnot hs hC hρ hw₀ u hu
    have hsum := hJ T (fun l κ => monoOp C s ρ (gA (u.get l).2) (wA (u.get l).2) κ)
      (fun l κ => monoOp C s ρ (gB (u.get l).2) (wB (u.get l).2) κ) fun l => hc (u.get l).2
    obtain ⟨hfin, hJ'⟩ := hΨval ρ hW lam η hη0 hηwt hηsing J' T
      (fun l κ hκ => hT (u.get l).2 κ hκ) hsum
    have : Nonempty ι := ⟨a⟩
    exact ⟨hfin, by rw [wordTrace, htr, hDqval ρ lam hlam hρ, hJ']⟩
  -- the summand: `Ψ` times the quantum dimension, cut off at the dominant weights
  obtain ⟨Ψ', hΨ', hval⟩ : ∃ Ψ' : (I ⊕ (Fin u.length × V) → ℤ) → K, IsQMultisum s Ψ' ∧
      ∀ (lam : I → ℤ) (k : Fin u.length × V → ℤ), Ψ' (Sum.elim lam k) =
        Ψ (Sum.elim lam k) * ((∏ i, heav K (lam i)) * Dq lam) :=
    ⟨_, hΨ.mul_isQProper ((isQProper_prod_heav_inl hs _).mul (hDq.comp_reindex Sum.inl)),
      fun lam k => rfl⟩
  have hzero : ∀ lam, ¬ C.IsDominant lam → ∀ k : Fin u.length × V → ℤ,
      Ψ' (Sum.elim lam k) = 0 := fun lam hlam k => by
    rw [hval, prod_heav_of_not_isDominant (K := K) hlam, zero_mul, mul_zero]
  have hfin : ∀ lam : I → ℤ,
      (Function.support fun k : Fin u.length × V → ℤ => Ψ' (Sum.elim lam k)).Finite := by
    intro lam
    by_cases hlam : C.IsDominant lam
    · obtain ⟨N, ρ₀, hN, hρ₀⟩ := exists_isHighestWeightSum_const C s hC hq hlam
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      refine (key lam hlam ρ₀ hρ₀).1.subset fun k hk => ?_
      rw [Function.mem_support, hval] at hk
      exact left_ne_zero_of_mul hk
    · have h0 : (fun k : Fin u.length × V → ℤ => Ψ' (Sum.elim lam k)) = 0 :=
        funext fun k => hzero lam hlam k
      rw [h0, Function.support_zero]
      exact Set.finite_empty
  have hgrowth := hΨ'.hasGrowth
  rw [Fintype.card_sum] at hgrowth
  refine ⟨fun lam => ∑ᶠ k : Fin u.length × V → ℤ, Ψ' (Sum.elim lam k),
    HasGrowth.finsum_sumElim hgrowth hfin, fun lam hlam => ?_, fun lam hlam ι _ _ _ ρ hρ => ?_⟩
  · exact finsum_eq_zero_of_forall_eq_zero fun k => hzero lam hlam k
  · obtain ⟨hfinΨ, htr⟩ := key lam hlam ρ hρ
    rw [htr, finsum_mul' _ _ hfinΨ]
    refine finsum_congr fun k => ?_
    rw [hval, prod_heav_of_isDominant (K := K) hlam, one_mul]

end QuantumGroup

end
