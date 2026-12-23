/-
A chain homotopy from the composite of two continuation maps to the identity from balanced counts.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BoundaryCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse

/-!
# The chain homotopy of the contraction

The rigid solutions along the contraction of interpolating data followed by their reverse to the
constant data form a one-manifold whose ends are the composite solutions, the constant solutions
and the exceptional solutions broken against a trajectory on either side.  Its balance says that
the counts of exceptional solutions are a chain homotopy from the composite to the identity.

## Main results

* `FarTopology.InstantonClosed.sub_eq_of_endSign`: the balance of the ends of the four kinds.
* `FarTopology.InstantonClosed.exists_homotopy_of_balance`: the chain homotopy from the balance.
* `FarTopology.InstantonClosed.exists_homotopy_of_moduli`: the chain homotopy from one-manifolds
  with these ends.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- When the ends are composite pairs, constant solutions and two kinds of broken solutions, with
one common sign and the composites opposite to the others, the composite count minus the constant
one is the sum of the two broken counts. -/
theorem sub_eq_of_endSign {X ι C U B B' : Type*} [TopologicalSpace X] [T2Space X] [Fintype C]
    [Fintype U] [Fintype B] [Fintype B'] {P Q : B → Type*} {P' Q' : B' → Type*}
    [∀ b, Fintype (P b)] [∀ b, Fintype (Q b)] [∀ b, Fintype (P' b)] [∀ b, Fintype (Q' b)]
    {φ : ι → OpenPartialHomeomorph X ℝ}
    {e : C ⊕ U ⊕ (Σ b, P b × Q b) ⊕ (Σ b, P' b × Q' b) → ℝ → X}
    {σ : C ⊕ U ⊕ (Σ b, P b × Q b) ⊕ (Σ b, P' b × Q' b) → ℤ}
    (hφ : IsOrientedAtlas φ) (h : IsEndSystem φ e σ) {ε : ℤ} (hε : IsUnit ε)
    {u : C → ℤ} {v : U → ℤ} {s : ∀ b, P b → ℤ} {t : ∀ b, Q b → ℤ} {s' : ∀ b, P' b → ℤ}
    {t' : ∀ b, Q' b → ℤ}
    (h₁ : ∀ c, σ (.inl c) = ε * u c) (h₂ : ∀ c, σ (.inr (.inl c)) = -(ε * v c))
    (h₃ : ∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (s b p * t b q)))
    (h₄ : ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s' b p * t' b q))) :
    (∑ c, u c) - ∑ c, v c =
      (∑ b, (∑ p, s b p) * ∑ q, t b q) + ∑ b, (∑ p, s' b p) * ∑ q, t' b q := by
  have h0 := h.sum_eq_zero hφ
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, h₁, h₂, h₃, h₄,
    Finset.sum_neg_distrib, ← Finset.mul_sum] at h0
  simp only [Finset.sum_mul_sum]
  refine mul_left_cancel₀ hε.ne_zero ?_
  simp only [Finset.mul_sum, mul_sub, mul_add] at h0 ⊢
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The chain homotopy from balanced counts**: if the classes are finitely many and the
solutions of index zero of `H` and of `K` finitely many, each with one sign, and a matrix `N`
balances the signed composite pairs against the unit matrix, the composite of the two continuation
maps is homotopic to the identity. -/
theorem exists_homotopy_of_balance [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')] (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (d : OrientationData P π) (d' : OrientationData P' π')
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hA' : ∀ b c, (Prod.fst '' K.indexZeroSolutions d' d b c).Finite)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (t' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P π → (ℝ → Form M) → ℤ)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (ht' : ∀ b c, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b c,
      K.IsSolutionSign d' d b c A (t' b c A) ∧
        ∀ σ, K.IsSolutionSign d' d b c A σ → σ = t' b c A)
    (N : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℤ)
    [DecidableEq (IrreducibleCriticalClass P π)] (hbal : ∀ a c,
      (∑ p ∈ (finite_pairsOver (hA a) fun b => hA' b c).toFinset,
          t a p.1 p.2.1 * t' p.1 c p.2.2) - (if a = c then 1 else 0) =
        (∑ᶠ b, N a b * count d b c) + ∑ᶠ b, count d a b * N b c) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  refine exists_homotopy_of_counts (count d) _ _ N fun a c => ?_
  rw [finsum_signedSum_mul_eq (hA a) (fun b => hA' b c) (ht a) fun b => ht' b c]
  exact hbal a c

/-- **The chain homotopy from the moduli of the contraction**: if for each two classes `a`, `c`
an oriented one-manifold has as ends, with the signs and one common unit, the composite pairs, the
constant solution when `a = c`, and the exceptional solutions broken against a trajectory on
either side, the composite of the two continuation maps is homotopic to the identity. -/
theorem exists_homotopy_of_moduli [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')] (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (d : OrientationData P π) (d' : OrientationData P' π')
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hA' : ∀ b c, (Prod.fst '' K.indexZeroSolutions d' d b c).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (t' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P π → (ℝ → Form M) → ℤ)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (ht' : ∀ b c, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b c,
      K.IsSolutionSign d' d b c A (t' b c A) ∧
        ∀ σ, K.IsSolutionSign d' d b c A σ → σ = t' b c A)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (W : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Type)
    [∀ a b, Fintype (W a b)] (w : ∀ a b, W a b → ℤ)
    (hmod : ∀ a c, ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (ι : Type)
      (φ : ι → OpenPartialHomeomorph X ℝ)
      (f : pairsOver (fun b => Prod.fst '' H.indexZeroSolutions d d' a b)
          (fun b => Prod.fst '' K.indexZeroSolutions d' d b c) ⊕ {_u : Unit // a = c} ⊕
          (Σ b, W a b × trajectoryOrbits d b c) ⊕ (Σ b, trajectoryOrbits d a b × W b c) →
        ℝ → X)
      (σ : _ → ℤ) (ε : ℤ), IsOrientedAtlas φ ∧ IsEndSystem φ f σ ∧ IsUnit ε ∧
        (∀ p, σ (.inl p) = ε * (t a p.1.1 p.1.2.1 * t' p.1.1 c p.1.2.2)) ∧
        (∀ u, σ (.inr (.inl u)) = -(ε * 1)) ∧
        (∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (w a b p * s b c q.1))) ∧
        ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s a b p.1 * w b c q))) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  classical
  have := Fintype.ofFinite (IrreducibleCriticalClass P π)
  refine exists_homotopy_of_balance H K d d' hA hA' t t' ht ht' (fun a b => ∑ x, w a b x)
    fun a c => ?_
  obtain ⟨X, _, _, ι, φ, f, σ, ε, hφ, hf, hε, h₁, h₂, h₃, h₄⟩ := hmod a c
  have := (finite_pairsOver (hA a) fun b => hA' b c).fintype
  have : ∀ a b, Fintype (trajectoryOrbits d a b) := fun a b => (hO a b).fintype
  have h := sub_eq_of_endSign hφ hf hε h₁ h₂ h₃ h₄
  have hcount : ∀ a b, count d a b = ∑ O : trajectoryOrbits d a b, s a b O.1 := fun a b => by
    rw [count, signedSum_eq_finsum (hs a b), finsum_mem_eq_finite_toFinset_sum _ (hO a b)]
    exact Finset.sum_subtype _ (fun O => (hO a b).mem_toFinset) fun O => s a b O
  simp only [← hcount] at h
  rw [Finset.sum_subtype _ (fun p => (finite_pairsOver (hA a) fun b => hA' b c).mem_toFinset),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Eq.trans (congrArg _ ?_) h
  split_ifs with hac
  · simp [Fintype.card_subtype, hac]
  · simp [hac]

end FarTopology.InstantonClosed
