import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Classification
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.RationalPart

/-!
# Descent of associators to rational coefficients

Let the parts of an associator below degree `n` be rational and `v` its part of degree `n`. The
linearised equations send `v` to rational elements, so they kill `θ v - v` for a rational part
`θ`, and a twist moves the part of degree `n` to `θ v`. Repeating this degree by degree converges
to an associator with rational coefficients.
-/

noncomputable section

namespace Canon.FiniteType

open GradedCompletion ChordSeries FramedChordSpace

section Products

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m n : ℕ}

/-- In degree `n` a product of series that are rational below `n` is the sum of the parts of
degree `n` of the factors, up to a rational element. -/
theorem ChordSeries.component_mul_sub_add_mem_span (hn : n ≠ 0) {x y : ChordSeries K m}
    (hx₀ : GradedCompletion.component 0 x = 1) (hy₀ : GradedCompletion.component 0 y = 1)
    (hx : ∀ k < n, ChordSeries.component K m k x ∈ Submodule.span ℚ (Set.range (ofDiagram K)))
    (hy : ∀ k < n, ChordSeries.component K m k y ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    ChordSeries.component K m n (x * y) -
        (ChordSeries.component K m n x + ChordSeries.component K m n y) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := by
  let T (z : ChordSeries K m) : ChordSeries K m :=
    ChordSeries.mk fun k => if k < n then ChordSeries.component K m k z else 0
  have hT : ∀ z, z - T z ∈ degreeGE n ∧ ChordSeries.component K m n (T z) = 0 := fun z =>
    ⟨mem_degreeGE_iff.2 fun k hk => by rw [map_sub, ChordSeries.component_mk, if_pos hk, sub_self],
      by rw [ChordSeries.component_mk, if_neg (lt_irrefl n)]⟩
  have hTx₀ : GradedCompletion.component 0 (T x) = 1 := by
    have h := (hT x).1 0 (Nat.pos_of_ne_zero hn)
    rwa [map_sub, hx₀, sub_eq_zero, eq_comm] at h
  have key := ChordSeries.component_mul_sub_mul (hT x).1 (hT y).1 hTx₀ hy₀
  rw [map_sub, map_sub, map_sub, (hT x).2, (hT y).2, sub_zero, sub_zero] at key
  rw [← key, sub_sub_cancel]
  have hmem : ∀ z, (∀ k < n, ChordSeries.component K m k z ∈
      Submodule.span ℚ (Set.range (ofDiagram K))) → ∀ k ≤ n, ChordSeries.component K m k (T z) ∈
        Submodule.span ℚ (Set.range (ofDiagram K)) := fun z hz k _ => by
    rw [ChordSeries.component_mk]
    split_ifs with h
    · exact hz k h
    · exact zero_mem _
  exact component_mul_mem_span (hmem x hx) (hmem y hy)

end Products

/-- Two series are equal if, for every `n`, they agree up to degree `n` with two equal series. -/
theorem eq_of_forall_exists_mem_degreeGE {R : Type*} [CommRing R] {m : ℕ} {x y : ChordSeries R m}
    (h : ∀ n, ∃ a b, a = b ∧ x - a ∈ degreeGE (n + 1) ∧ y - b ∈ degreeGE (n + 1)) : x = y := by
  refine GradedCompletion.ext fun k => ?_
  obtain ⟨a, b, rfl, hx, hy⟩ := h k
  have hx := hx k k.lt_succ_self
  have hy := hy k k.lt_succ_self
  rw [map_sub, sub_eq_zero] at hx hy
  rw [hx, hy]

variable {K : Type*} [Field K] [CharZero K]

/-- A series that agrees to every order with some associator is an associator. -/
theorem isAssociator_of_forall_exists {Φ : ChordSeries K 3}
    (h : ∀ n, ∃ Φ', IsAssociator Φ' ∧ Φ - Φ' ∈ degreeGE (n + 1)) : IsAssociator Φ := by
  choose P hP hd using h
  have hz : ∀ {m n : ℕ} (x : ChordSeries K m), x - x ∈ degreeGE n := fun x => by
    rw [sub_self]; exact zero_mem _
  have he : ∀ {m : ℕ} (ι : Fin 3 ↪ Fin m) n,
      ChordSeries.extendStrands ι Φ - ChordSeries.extendStrands ι (P n) ∈ degreeGE (n + 1) :=
    fun ι n => by rw [← map_sub]; exact extendStrands_mem_degreeGE _ (hd n)
  have hp : ∀ {m : ℕ} (f : Fin m → Fin 3) n,
      ChordSeries.pullStrands f Φ - ChordSeries.pullStrands f (P n) ∈ degreeGE (n + 1) :=
    fun f n => by rw [← map_sub]; exact pullStrands_mem_degreeGE _ (hd n)
  exact .of_hexagon (fun i => eq_of_forall_exists_mem_degreeGE fun n =>
      ⟨_, _, (hP n).1 i, hp _ n, hz 1⟩)
    ⟨eq_of_forall_exists_mem_degreeGE fun n =>
      ⟨_, _, (hP n).2.1.1, mul_sub_mul_mem_degreeGE (hd n) (he _ n), hz 1⟩,
    eq_of_forall_exists_mem_degreeGE fun n =>
      ⟨_, _, (hP n).2.1.2, mul_sub_mul_mem_degreeGE (he _ n) (hd n), hz 1⟩⟩
    (eq_of_forall_exists_mem_degreeGE fun n => ⟨_, _, (hP n).2.2.1,
      mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE (he _ n) (hp _ n)) (he _ n),
      mul_sub_mul_mem_degreeGE (hp _ n) (hp _ n)⟩)
    (eq_of_forall_exists_mem_degreeGE fun n => ⟨_, _, (hP n).2.2.2.1,
      mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE (he _ n) (hz _)) (hd n),
      mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE (hz _) (he _ n)) (hz _)⟩)

section LinearEquations

variable {n : ℕ} {Φ : ChordSeries K 3} (hΦ : IsAssociator Φ)
  (hlow : ∀ k < n + 1,
    ChordSeries.component K 3 k Φ ∈ Submodule.span ℚ (Set.range (ofDiagram K)))
include hΦ hlow

omit hΦ in
theorem component_extendStrands_mem_span {m : ℕ} (ι : Fin 3 ↪ Fin m) :
    ∀ k < n + 1, ChordSeries.component K m k (ChordSeries.extendStrands ι Φ) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := fun k hk => by
  rw [component_extendStrands]; exact extendStrands_mem_span _ (hlow k hk)

omit hΦ in
theorem component_pullStrands_mem_span {m : ℕ} (f : Fin m → Fin 3) :
    ∀ k < n + 1, ChordSeries.component K m k (ChordSeries.pullStrands f Φ) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := fun k hk => by
  rw [component_pullStrands]; exact pullStrands_mem_span _ (hlow k hk)

theorem skew_mem_span :
    ((FramedChordSpace.permuteStrands (Equiv.swap 0 2) + LinearMap.id :
      FramedChordSpace K (Skeleton.strands 3) (n + 1) →ₗ[K] _))
        (ChordSeries.component K 3 (n + 1) Φ) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  have key := component_mul_sub_add_mem_span (Nat.add_one_ne_zero n) hΦ₀
    (ChordSeries.component_zero_extendStrands (Equiv.swap 0 2).toEmbedding hΦ₀) hlow
    (component_extendStrands_mem_span hlow _)
  rw [show Φ * ChordSeries.extendStrands (Equiv.swap 0 2).toEmbedding Φ = 1 from hΦ.2.1.1,
    component_extendStrands] at key
  have := sub_mem component_one_mem_span key
  rw [sub_sub_cancel] at this
  convert this using 1
  exact add_comm _ _

theorem coboundary_mem_span :
    ((FramedChordSpace.extendStrands (Fin.succEmb 3) + FramedChordSpace.doubleStrand 1 +
      FramedChordSpace.extendStrands Fin.castSuccEmb -
      (FramedChordSpace.doubleStrand 2 + FramedChordSpace.doubleStrand 0) :
        FramedChordSpace K (Skeleton.strands 3) (n + 1) →ₗ[K] _))
        (ChordSeries.component K 3 (n + 1) Φ) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  have e0 {m : ℕ} (ι : Fin 3 ↪ Fin m) := ChordSeries.component_zero_extendStrands ι hΦ₀
  have p0 {m : ℕ} (f : Fin m → Fin 3) := ChordSeries.component_zero_pullStrands f hΦ₀
  have lE {m : ℕ} (ι : Fin 3 ↪ Fin m) := component_extendStrands_mem_span hlow ι
  have lP {m : ℕ} (f : Fin m → Fin 3) := component_pullStrands_mem_span hlow f
  have l₁ := component_mul_sub_add_mem_span (Nat.add_one_ne_zero n) (e0 (Fin.succEmb 3))
    (p0 (1 : Fin 3).predAbove) (lE _) (lP _)
  have l₂ := component_mul_sub_add_mem_span (Nat.add_one_ne_zero n)
    (component_zero_mul_eq_one (e0 (Fin.succEmb 3)) (p0 (1 : Fin 3).predAbove))
    (e0 Fin.castSuccEmb) (fun k hk => component_mul_mem_span
      (fun i hi => lE _ i (hi.trans_lt hk)) fun i hi => lP _ i (hi.trans_lt hk)) (lE _)
  have r := component_mul_sub_add_mem_span (Nat.add_one_ne_zero n) (p0 (2 : Fin 3).predAbove)
    (p0 (0 : Fin 3).predAbove) (lP _) (lP _)
  have key := sub_mem r (add_mem l₂ l₁)
  have e : ChordSeries.component K 4 (n + 1) (ChordSeries.extendStrands (Fin.succEmb 3) Φ *
        ChordSeries.pullStrands (1 : Fin 3).predAbove Φ *
        ChordSeries.extendStrands Fin.castSuccEmb Φ) =
      ChordSeries.component K 4 (n + 1) (ChordSeries.pullStrands (2 : Fin 3).predAbove Φ *
        ChordSeries.pullStrands (0 : Fin 3).predAbove Φ) := congrArg _ hΦ.2.2.1
  rw [← e, component_extendStrands, component_extendStrands, component_pullStrands,
    component_pullStrands, component_pullStrands] at key
  convert key using 1
  simp only [LinearMap.add_apply, LinearMap.sub_apply, FramedChordSpace.doubleStrand]
  abel

theorem cyclic_mem_span :
    ((LinearMap.id + FramedChordSpace.permuteStrands (finRotate 3) +
      FramedChordSpace.permuteStrands (finRotate 3) ∘ₗ
        FramedChordSpace.permuteStrands (finRotate 3) :
          FramedChordSpace K (Skeleton.strands 3) (n + 1) →ₗ[K] _))
        (ChordSeries.component K 3 (n + 1) Φ) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  have hn := Nat.add_one_ne_zero n
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  have e0 {m : ℕ} (ι : Fin 3 ↪ Fin m) := ChordSeries.component_zero_extendStrands ι hΦ₀
  have lE {m : ℕ} (ι : Fin 3 ↪ Fin m) := component_extendStrands_mem_span hlow ι
  have hD : GradedCompletion.component 0
      (ChordSeries.doubleStrand 1 (expHalfChord (R := K) (0 : Fin 2) 1)) = 1 :=
    ChordSeries.component_zero_pullStrands _ (component_zero_expHalfChord 0 1)
  have hexp' : ∀ k, ChordSeries.component K 3 k
      (ChordSeries.doubleStrand 1 (expHalfChord (0 : Fin 2) 1)) ∈
        Submodule.span ℚ (Set.range (ofDiagram K)) := fun k => by
    rw [ChordSeries.doubleStrand, component_pullStrands]
    exact pullStrands_mem_span _ (component_expHalfChord_mem_span 0 1 k)
  have hexp (i j : Fin 3) (k : ℕ) := component_expHalfChord_mem_span (K := K) i j k
  have l₁ := component_mul_sub_add_mem_span hn (e0 (finRotate 3).toEmbedding) hD (lE _)
    fun k _ => hexp' k
  have l₂ := component_mul_sub_add_mem_span hn
    (component_zero_mul_eq_one (e0 (finRotate 3).toEmbedding) hD) hΦ₀
    (fun k hk => component_mul_mem_span (fun i hi => lE _ i (hi.trans_lt hk)) fun i _ => hexp' i)
    hlow
  have r₁ := component_mul_sub_add_mem_span hn
    (component_zero_expHalfChord (R := K) (0 : Fin 3) 2)
    (e0 (Equiv.swap 0 1).toEmbedding) (fun k _ => hexp 0 2 k) (lE _)
  have r₂ := component_mul_sub_add_mem_span hn
    (component_zero_mul_eq_one (component_zero_expHalfChord (R := K) (0 : Fin 3) 2)
      (e0 (Equiv.swap 0 1).toEmbedding))
    (component_zero_expHalfChord (R := K) (0 : Fin 3) 1)
    (fun k hk => component_mul_mem_span (fun i _ => hexp 0 2 i)
      fun i hi => lE _ i (hi.trans_lt hk)) fun k _ => hexp 0 1 k
  -- the rotated skew symmetry exchanges the third summand of the cyclic sum
  have key := add_mem (sub_mem (add_mem (sub_mem (add_mem r₂ r₁) (add_mem l₂ l₁))
    (add_mem (hexp 0 2 (n + 1)) (hexp 0 1 (n + 1)))) (hexp' (n + 1)))
    (extendStrands_mem_span (finRotate 3).toEmbedding
      (extendStrands_mem_span (finRotate 3).toEmbedding (skew_mem_span hΦ hlow)))
  have e : ChordSeries.component K 3 (n + 1)
        (ChordSeries.extendStrands (finRotate 3).toEmbedding Φ *
          ChordSeries.doubleStrand 1 (expHalfChord 0 1) * Φ) =
      ChordSeries.component K 3 (n + 1)
        (expHalfChord 0 2 * ChordSeries.extendStrands (Equiv.swap 0 1).toEmbedding Φ *
          expHalfChord 0 1) := congrArg _ hΦ.2.2.2.1
  rw [← e, component_extendStrands, component_extendStrands] at key
  have hrot : FramedChordSpace.extendStrands (finRotate 3).toEmbedding
      (FramedChordSpace.extendStrands (finRotate 3).toEmbedding
        (FramedChordSpace.extendStrands (Equiv.swap (0 : Fin 3) 2).toEmbedding
          (ChordSeries.component K 3 (n + 1) Φ))) =
      FramedChordSpace.extendStrands (Equiv.swap (0 : Fin 3) 1).toEmbedding
        (ChordSeries.component K 3 (n + 1) Φ) := by
    simp only [FramedChordSpace.extendStrands_extendStrands]
    congr 2
    ext s
    fin_cases s <;> decide
  convert key using 1
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add,
    FramedChordSpace.permuteStrands, hrot]
  abel

/-- An associator that is rational below degree `n + 1` agrees there with an associator that is
rational in degree `n + 1` as well. -/
theorem IsAssociator.exists_rational_succ (π : K →ₗ[ℚ] ℚ) (hπ : π 1 = 1) :
    ∃ Φ', IsAssociator Φ' ∧ Φ' - Φ ∈ degreeGE (n + 1) ∧
      ChordSeries.component K 3 (n + 1) Φ' ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  obtain ⟨θ, hθ⟩ := FramedChordSpace.exists_isRationalPart (X := Skeleton.strands 3) (n := n + 1) π
  set v := ChordSeries.component K 3 (n + 1) Φ with hv
  have kill : ∀ {m : ℕ} (f : FramedChordSpace K (Skeleton.strands 3) (n + 1) →ₗ[K]
      FramedChordSpace K (Skeleton.strands m) (n + 1)),
      (∀ r ∈ Submodule.span ℚ (Set.range (ofDiagram K)),
        f r ∈ Submodule.span ℚ (Set.range (ofDiagram K))) →
      f v ∈ Submodule.span ℚ (Set.range (ofDiagram K)) → f (θ v - v) = 0 := fun {m} f hf hfv => by
    obtain ⟨η, hη⟩ := FramedChordSpace.exists_isRationalPart (X := Skeleton.strands m)
      (n := n + 1) π
    exact hθ.map_sub_eq_zero hη hπ f hf hfv
  obtain ⟨F, hs, hdel, hF, hcomp⟩ := hΦ.exists_twist_component_eq (φ := θ v - v)
    (fun i => kill _ (fun r hr => pullStrands_mem_span _ hr) (by
      rw [FramedChordSpace.deleteStrand, hv, ← component_pullStrands,
        show ChordSeries.pullStrands i.succAbove Φ = 1 from hΦ.1 i]
      exact component_one_mem_span))
    (eq_neg_of_add_eq_zero_left
      (kill _ (fun r hr => add_mem (extendStrands_mem_span _ hr) hr) (skew_mem_span hΦ hlow)))
    (sub_eq_zero.1 (kill _ (fun r hr => sub_mem
      (add_mem (add_mem (extendStrands_mem_span _ hr) (pullStrands_mem_span _ hr))
        (extendStrands_mem_span _ hr))
      (add_mem (pullStrands_mem_span _ hr) (pullStrands_mem_span _ hr)))
      (coboundary_mem_span hΦ hlow)))
    (kill _ (fun r hr => add_mem (add_mem hr (extendStrands_mem_span _ hr))
      (extendStrands_mem_span _ (extendStrands_mem_span _ hr))) (cyclic_mem_span hΦ hlow))
  refine ⟨ChordSeries.twist F Φ, hΦ.twist hs fun i => ⟨1, by rw [hdel i, map_one]⟩, ?_, ?_⟩
  · simpa using twist_sub_twist_mem_degreeGE (G := 1) (by rwa [Units.val_one]) Φ
  · rw [map_sub, ← hv, sub_left_inj] at hcomp
    rw [hcomp]
    exact hθ.apply_mem v

end LinearEquations

/-- An associator over a field of characteristic zero gives one with rational coefficients. -/
theorem IsAssociator.exists_isRational {Φ : ChordSeries K 3} (hΦ : IsAssociator Φ) :
    ∃ Ψ : ChordSeries K 3, IsAssociator Ψ ∧ IsRational Ψ := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have hπ₁ : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  let Good (n : ℕ) := {Ψ : ChordSeries K 3 // IsAssociator Ψ ∧
    ∀ k < n + 1, ChordSeries.component K 3 k Ψ ∈ Submodule.span ℚ (Set.range (ofDiagram K))}
  let start : Good 0 := ⟨Φ, hΦ, fun k hk => by
    obtain rfl : k = 0 := by omega
    rw [component_zero_eq_one_iff.1 (component_zero_of_isStronglyInvertible hΦ.1)]
    exact Submodule.subset_span ⟨ChordDiagram.empty _, rfl⟩⟩
  have next : ∀ n (P : Good n), ∃ Q : Good (n + 1), Q.1 - P.1 ∈ degreeGE (n + 1) := by
    rintro n ⟨P, hP, hlow⟩
    obtain ⟨Q, hQ, hQP, hr⟩ := hP.exists_rational_succ hlow π hπ₁
    refine ⟨⟨Q, hQ, fun k hk => ?_⟩, hQP⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have := mem_degreeGE_iff.1 hQP k hk
      rw [map_sub, sub_eq_zero] at this
      rw [this]
      exact hlow k hk
    · exact hr
  choose Q hQ using next
  let P : ∀ n, Good n := fun n => Nat.rec start (fun k Pk => Q k Pk) n
  have stable : ∀ k n, k ≤ n →
      ChordSeries.component K 3 k (P n).1 = ChordSeries.component K 3 k (P k).1 := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ n hkn ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact mem_degreeGE_iff.1 (hQ n (P n)) k (by omega)
  refine ⟨ChordSeries.mk fun k => ChordSeries.component K 3 k (P k).1,
    isAssociator_of_forall_exists fun n => ⟨(P n).1, (P n).2.1,
      mem_degreeGE_iff.2 fun k hk => ?_⟩, isRational_iff.2 fun k => ?_⟩
  · rw [map_sub, ChordSeries.component_mk, stable k n (by omega), sub_self]
  · rw [ChordSeries.component_mk]
    exact (P k).2.2 k k.lt_succ_self

end Canon.FiniteType

end
