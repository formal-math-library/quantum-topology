import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.ClassicalTensor
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Assembly
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorData

/-!
# The weights along a sector

Above some bound every dominant weight, shifted by the weight of a row of tokens, is dominant and
big for a tensor power. A sector that is not zero has factors of weights of the given sum, so the
weights of its first places are weights of the powers of a family containing the tokens and the
summands.

## Main results

* `Canon.WeightRepresentation.exists_isBig_add`
* `Canon.WeightRepresentation.Summands.exists_weights_of_colourSector_ne_bot`
* `Canon.WeightRepresentation.Summands.sectorWeights_mem`
* `Canon.injOn_casimirValue`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {I : Type} {D : CartanDatum I}

/-- Where the differences of the Casimir values separate the differences of weights, they separate
the weights. -/
theorem injOn_casimirValue [Fintype I] {l : I → ℤ} {S : Finset (I → ℤ)}
    (hsep : ∀ μ ∈ S, ∀ μ' ∈ S, ∀ ν ∈ S, ∀ ν' ∈ S,
      D.casimirValue (l + μ) - D.casimirValue (l + μ') =
        D.casimirValue (l + ν) - D.casimirValue (l + ν') → μ - μ' = ν - ν') :
    Set.InjOn (fun ν => D.casimirValue (l + ν)) S := fun μ hμ μ' hμ' h =>
  sub_eq_zero.1 ((hsep μ hμ μ' hμ' μ hμ μ hμ
    (by linear_combination h)).trans (sub_self μ))

namespace WeightRepresentation

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- Bigness only grows with the weight. -/
theorem IsBig.mono {U : WeightRepresentation D.weightLattice q} {l l' : I → ℤ} (h : IsBig U l)
    (hl : ∀ i, l i ≤ l' i) : IsBig U l' :=
  fun η μ hμ hμ' i => (h η μ hμ hμ' i).trans (hl i)

/-- Above some bound a weight plus weights of nonnegative coordinates is dominant and big. -/
theorem exists_isBig_add (hD : D.IsFiniteType) (U : WeightRepresentation D.weightLattice q) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ l : I → ℤ, (∀ i, N ≤ l i) → ∀ τ : List (I → ℤ),
      (∀ ρ ∈ τ, ∀ i, 0 ≤ ρ i) → D.weightLattice.IsDominant (l + τ.sum) ∧ IsBig U (l + τ.sum) := by
  obtain ⟨N, hN0, hN⟩ := exists_isBig hD U
  refine ⟨N, hN0, fun l hl τ hτ => ?_⟩
  have hsum : ∀ i, 0 ≤ τ.sum i := fun i => by
    induction τ with
    | nil => simp
    | cons ρ τ ih =>
      rw [List.sum_cons, Pi.add_apply]
      exact add_nonneg (hτ ρ (by simp) i) (ih fun ρ' h => hτ ρ' (by simp [h]))
  have hle : ∀ i, l i ≤ (l + τ.sum) i := fun i => by simp [hsum i]
  exact ⟨fun i => show 0 ≤ (l + τ.sum) i from hN0.trans ((hl i).trans (hle i)),
    (hN l hl).mono hle⟩

/-- A product of nonzero weight vectors is nonzero. -/
theorem tensorPower_weightSpace_ne_bot {Z : WeightRepresentation D.weightLattice q} :
    ∀ {μs : List (I → ℤ)}, (∀ μ ∈ μs, Z.weightSpace μ ≠ ⊥) →
      ∃ x ∈ (Z.tensorPower μs.length).weightSpace μs.sum, x ≠ 0
  | [], _ => ⟨powerVec Z 0 [], powerVec_mem .nil, (one_ne_zero : (1 : k) ≠ 0)⟩
  | μ :: μs, h => by
    obtain ⟨x, hx, hx0⟩ := tensorPower_weightSpace_ne_bot fun ν hν =>
      h ν (List.mem_cons_of_mem _ hν)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h μ List.mem_cons_self)
    refine ⟨x ⊗ₜ[k] y, by
      rw [List.sum_cons, add_comm]
      exact (Z.tensorPower _).tmul_mem_tensorWeightSpace Z hx hy, fun e => ?_⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hy0
    have e' : φ y • x = 0 := by
      let F : (Z.tensorPower μs.length).space ⊗[k] Z.space →ₗ[k] _ :=
        (TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor _ φ
      have := (congrArg F e).trans (map_zero F)
      simpa [F] using this
    exact smul_ne_zero hφ hx0 e'

section Family

variable {A : Type u} [CommRing A] {qA : Aˣ} (T : Type u) [Field T] [Algebra A T]

/-- A sum of weights of an extension is a weight of the power of the family. -/
theorem list_sum_mem_of_weightSpace_baseChange_ne_bot
    {Z : WeightRepresentation D.weightLattice qA} {j : ℕ} {s : Finset (I → ℤ)}
    (hs : ∀ μ ∉ s, (Z.tensorPower j).weightSpace μ = ⊥) {μs : List (I → ℤ)}
    (hlen : μs.length = j) (hμs : ∀ μ ∈ μs, (Z.baseChange T).weightSpace μ ≠ ⊥) :
    μs.sum ∈ s := by
  subst hlen
  obtain ⟨x, hx, hx0⟩ := tensorPower_weightSpace_ne_bot hμs
  by_contra h
  exact hx0 ((Submodule.mem_bot T).1 (tensorPower_baseChange_weightSpace_eq_bot T (hs _ h) ▸ hx))

end Family

namespace Summands

variable {Z : WeightRepresentation D.weightLattice q} {R : Type} (S : Summands Z R)

/-- The highest weight of a summand is a weight. -/
theorem weightSpace_wt_ne_bot (r : R) : Z.weightSpace (S.wt r) ≠ ⊥ := fun h => by
  have hx := (S.incl r).map_mem _ _ (S.isHighest r).mem
  rw [h, Submodule.mem_bot, ← map_zero (S.incl r).toLinearMap] at hx
  have h1 := (S.isHighest r).apply_self
  rw [S.incl_injective r hx, map_zero] at h1
  exact zero_ne_one h1

/-- A sector that is not zero has factors of weights of the given colours and sum. -/
theorem exists_weights_of_colourSector_ne_bot {n : ℕ} {col : Fin n → I → ℤ} {μ : I → ℤ}
    (h : S.colourSector col μ ≠ ⊥) :
    ∃ (r : Fin n → R) (ν : Fin n → I → ℤ), ((List.ofFn r).map S.wt).Perm (List.ofFn col) ∧
      ∑ j, ν j = μ ∧ ∀ j, (S.rep (r j)).weightSpace (ν j) ≠ ⊥ := by
  by_contra hno
  refine h (eq_bot_iff.2 (Submodule.span_le.2 ?_))
  rintro _ ⟨a, u, ⟨hperm, hsum⟩, hu, rfl⟩
  by_contra hu0
  refine hno ⟨fun j => (a j).1, fun j => (a j).2, hperm, hsum, fun j hj => hu0 ?_⟩
  have huj : u j = 0 := by simpa [hj] using hu j
  exact (Submodule.mem_bot k).2 (MultilinearMap.map_coord_zero _ j huj)

open Module in
/-- A weight of a summand is a weight of a representation receiving summands of the same ranks. -/
theorem weightSpace_ne_bot_of_finrank_eq {q' : kˣ}
    {W Z' : WeightRepresentation D.weightLattice q'} (S' : Summands W R) (f : W ⟶ Z')
    (hf : Function.Injective f.toLinearMap)
    (hrank : ∀ r ν, finrank k ((S.rep r).weightSpace ν) = finrank k ((S'.rep r).weightSpace ν))
    {r : R} {ν : I → ℤ} (h : (S.rep r).weightSpace ν ≠ ⊥) : Z'.weightSpace ν ≠ ⊥ := fun h' => by
  have := (S.rep r).finite
  refine h (Submodule.finrank_eq_zero.1 ?_)
  suffices hb : (S'.rep r).weightSpace ν = ⊥ by rw [hrank, hb, finrank_bot]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx' := f.map_mem _ _ ((S'.incl r).map_mem _ _ hx)
  rw [h', Submodule.mem_bot, ← map_zero f.toLinearMap] at hx'
  exact S'.incl_injective r ((hf hx').trans (map_zero _).symm)

variable {A : Type u} [CommRing A] {qA : Aˣ} {T : Type u} [Field T] [Algebra A T]
  {ZA : WeightRepresentation D.weightLattice qA} {η : List I} {n : ℕ} {col : Fin n → I → ℤ}
  {μ : I → ℤ}

/-- Where a sector is not zero, the weights of its first places are weights of the powers of a
family whose extension has the weights of the tokens and of the summands. -/
theorem sectorWeights_mem (h : S.colourSector col μ ≠ ⊥) {ω : I → I → ℤ}
    (htok : ∀ i, (ZA.baseChange T).weightSpace (ω i) ≠ ⊥)
    (hrep : ∀ r ν, (S.rep r).weightSpace ν ≠ ⊥ → (ZA.baseChange T).weightSpace ν ≠ ⊥)
    {s : ℕ → Finset (I → ℤ)} (hs : ∀ j, ∀ ν ∉ s j, (ZA.tensorPower j).weightSpace ν = ⊥) :
    (∀ k, 0 < k → k ≤ η.length → ((η.drop (η.length - k)).map ω).sum ∈ s k) ∧
      ∀ k ≤ η.length, ((η.drop (η.length - η.length)).map ω).sum + μ +
        ((η.drop (η.length - k)).map ω).sum ∈ s (η.length + n + k) := by
  obtain ⟨r, ν, -, hsum, hν⟩ := S.exists_weights_of_colourSector_ne_bot h
  have hmap : ∀ {L : List I}, ∀ ρ ∈ L.map ω, (ZA.baseChange T).weightSpace ρ ≠ ⊥ :=
    fun ρ hρ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hρ
      exact htok i
  refine ⟨fun k _ hk => list_sum_mem_of_weightSpace_baseChange_ne_bot T (hs k)
    (by simp; omega) hmap, fun k hk => ?_⟩
  have key := list_sum_mem_of_weightSpace_baseChange_ne_bot T (hs (η.length + n + k))
    (μs := η.map ω ++ List.ofFn ν ++ (η.drop (η.length - k)).map ω) (by simp; omega)
    fun ρ hρ => by
      simp only [List.mem_append, List.mem_ofFn] at hρ
      rcases hρ with (h | ⟨j, rfl⟩) | h
      · exact hmap ρ h
      · exact hrep _ _ (hν j)
      · exact hmap ρ h
  simpa [List.sum_ofFn, hsum, add_assoc] using key

end Summands

end WeightRepresentation

end Canon

end
