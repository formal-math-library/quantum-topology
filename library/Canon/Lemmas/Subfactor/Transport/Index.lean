import Canon.Subfactor.Index
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# The Jones index is invariant under a star-isomorphism of the pair

Let `N₁ ≤ M₁` and `N₂ ≤ M₂` be inclusions of von Neumann algebras, on two Hilbert spaces, and let
`φ` be a star-isomorphism of `M₁` onto `M₂` that carries `N₁` onto `N₂`. No continuity of `φ` is
assumed.

* `VonNeumannAlgebra.IsDualBasis.exists_of_starAlgEquiv`: a finite dual basis `(b, f)` of the left
  `N₁`-module `M₁` is carried by `φ` to a dual basis `(b', f')` of the left `N₂`-module `M₂`, with
  `f' i (b' i) = φ (f i (b i))`.
* `VonNeumannAlgebra.exists_starAlgHom_of_starAlgEquiv`: the restriction of `φ` to `N₁`, as a
  star-homomorphism into `N₂`.
* `VonNeumannAlgebra.jonesIndex_eq_of_starAlgEquiv'`: if `N₁` is a factor with a trace and `N₂` has
  a trace, then `[M₂ : N₂] = [M₁ : N₁]`. The traces correspond because a star-homomorphism of a
  factor preserves the trace (`VonNeumannAlgebra.IsTrace.apply_starAlgHom`).
* `VonNeumannAlgebra.jonesIndex_eq_of_starAlgEquiv`: the case of factors of type II₁.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

universe u₁ u₂

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {M₁ N₁ : VonNeumannAlgebra H₁} {M₂ N₂ : VonNeumannAlgebra H₂}

/-- **Transport of a dual basis.** Let `φ` be a star-isomorphism of `M₁` onto `M₂` carrying the
subalgebra `N₁` onto `N₂`. A finite dual basis `(b, f)` of the left `N₁`-module `M₁` gives the dual
basis `b' i = φ (b i)`, `f' i y = φ (f i (φ⁻¹ y))` (and `0` outside `M₂`) of the left `N₂`-module
`M₂`; the diagonal entries of the attached idempotents correspond: `f' i (b' i) = φ (f i (b i))`. -/
theorem IsDualBasis.exists_of_starAlgEquiv
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    {n : ℕ} {b : Fin n → H₁ →L[ℂ] H₁} {f : Fin n → (H₁ →L[ℂ] H₁) → H₁ →L[ℂ] H₁}
    (hbf : IsDualBasis N₁ M₁ b f) :
    ∃ (b' : Fin n → H₂ →L[ℂ] H₂) (f' : Fin n → (H₂ →L[ℂ] H₂) → H₂ →L[ℂ] H₂),
      IsDualBasis N₂ M₂ b' f' ∧
        ∀ i, ∀ h : f i (b i) ∈ M₁, f' i (b' i) = (φ ⟨f i (b i), h⟩ : H₂ →L[ℂ] H₂) := by
  classical
  obtain ⟨hb, hfN, hfadd, hflin, hsum⟩ := hbf
  -- the data on the subtype
  let B : Fin n → M₁.toStarSubalgebra := fun i => ⟨b i, hb i⟩
  let F : Fin n → M₁.toStarSubalgebra → M₁.toStarSubalgebra :=
    fun i x => ⟨f i x, hN₁ (hfN i x x.2)⟩
  have hFN : ∀ i x, ((F i x : M₁.toStarSubalgebra) : H₁ →L[ℂ] H₁) ∈ N₁ := fun i x => hfN i x x.2
  have hFadd : ∀ i x y, F i (x + y) = F i x + F i y := fun i x y =>
    Subtype.ext (hfadd i x x.2 y y.2)
  have hFlin : ∀ i (a x : M₁.toStarSubalgebra), (a : H₁ →L[ℂ] H₁) ∈ N₁ →
      F i (a * x) = a * F i x := fun i a x ha => Subtype.ext (hflin i a ha x x.2)
  have hFsum : ∀ x : M₁.toStarSubalgebra, ∑ i, F i x * B i = x := by
    intro x
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum x x.2
  let f' : Fin n → (H₂ →L[ℂ] H₂) → H₂ →L[ℂ] H₂ :=
    fun i y => if hy : y ∈ M₂ then (φ (F i (φ.symm ⟨y, hy⟩)) : H₂ →L[ℂ] H₂) else 0
  have hf' : ∀ i y (hy : y ∈ M₂), f' i y = (φ (F i (φ.symm ⟨y, hy⟩)) : H₂ →L[ℂ] H₂) :=
    fun i y hy => dif_pos hy
  refine ⟨fun i => (φ (B i) : H₂ →L[ℂ] H₂), f', ⟨fun i => (φ (B i)).2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i y hy
    rw [hf' i y hy]
    exact (hφ _).2 (hFN i _)
  · intro i x hx y hy
    rw [hf' i x hx, hf' i y hy, hf' i _ (add_mem hx hy)]
    have e : (⟨x + y, add_mem hx hy⟩ : M₂.toStarSubalgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, hFadd, map_add]
    rfl
  · intro i a ha x hx
    rw [hf' i x hx, hf' i _ (mul_mem (hN₂ ha) hx)]
    have e : (⟨a * x, mul_mem (hN₂ ha) hx⟩ : M₂.toStarSubalgebra) = ⟨a, hN₂ ha⟩ * ⟨x, hx⟩ := rfl
    have ha' : ((φ.symm ⟨a, hN₂ ha⟩ : M₁.toStarSubalgebra) : H₁ →L[ℂ] H₁) ∈ N₁ := by
      rw [← hφ, StarAlgEquiv.apply_symm_apply]
      exact ha
    rw [e, map_mul, hFlin _ _ _ ha', map_mul, StarAlgEquiv.apply_symm_apply]
    rfl
  · intro x hx
    have h1 := congrArg (fun z : M₁.toStarSubalgebra => (φ z : H₂ →L[ℂ] H₂))
      (hFsum (φ.symm ⟨x, hx⟩))
    simp only [map_sum, map_mul, StarAlgEquiv.apply_symm_apply] at h1
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [hf' i x hx]
    rfl
  · intro i h
    have hmem : ((φ (B i) : M₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) ∈ M₂ := (φ (B i)).2
    change f' i (φ (B i) : H₂ →L[ℂ] H₂) = _
    rw [hf' i _ hmem]
    have e : (⟨(φ (B i) : H₂ →L[ℂ] H₂), hmem⟩ : M₂.toStarSubalgebra) = φ (B i) := rfl
    rw [e, StarAlgEquiv.symm_apply_apply]

/-- **Restriction of a star-isomorphism to a subalgebra.** A star-isomorphism `φ` of `M₁` onto `M₂`
that carries `N₁` into `N₂` restricts to a unital star-homomorphism of `N₁` into `N₂`. -/
theorem exists_starAlgHom_of_starAlgEquiv
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (hN₁ : N₁ ≤ M₁)
    (hφ : ∀ x : M₁.toStarSubalgebra, (x : H₁ →L[ℂ] H₁) ∈ N₁ → (φ x : H₂ →L[ℂ] H₂) ∈ N₂) :
    ∃ θ : N₁.toStarSubalgebra →⋆ₐ[ℂ] N₂.toStarSubalgebra,
      ∀ (z : N₁.toStarSubalgebra) (h : (z : H₁ →L[ℂ] H₁) ∈ M₁),
        (θ z : H₂ →L[ℂ] H₂) = (φ ⟨z, h⟩ : H₂ →L[ℂ] H₂) := by
  let ι : N₁.toStarSubalgebra → M₁.toStarSubalgebra := fun z => ⟨z, hN₁ z.2⟩
  refine ⟨{ toFun := fun z => ⟨(φ (ι z) : H₂ →L[ℂ] H₂), hφ _ z.2⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_
            map_star' := ?_ }, fun z h => rfl⟩
  · apply Subtype.ext
    have e : ι 1 = 1 := rfl
    change (φ (ι 1) : H₂ →L[ℂ] H₂) = 1
    rw [e, map_one]
    rfl
  · intro x y
    apply Subtype.ext
    have e : ι (x * y) = ι x * ι y := rfl
    change (φ (ι (x * y)) : H₂ →L[ℂ] H₂) = (φ (ι x) : H₂ →L[ℂ] H₂) * (φ (ι y) : H₂ →L[ℂ] H₂)
    rw [e, map_mul]
    rfl
  · apply Subtype.ext
    have e : ι 0 = 0 := rfl
    change (φ (ι 0) : H₂ →L[ℂ] H₂) = 0
    rw [e, map_zero]
    rfl
  · intro x y
    apply Subtype.ext
    have e : ι (x + y) = ι x + ι y := rfl
    change (φ (ι (x + y)) : H₂ →L[ℂ] H₂) = (φ (ι x) : H₂ →L[ℂ] H₂) + (φ (ι y) : H₂ →L[ℂ] H₂)
    rw [e, map_add]
    rfl
  · intro r
    apply Subtype.ext
    have e : ι (algebraMap ℂ N₁.toStarSubalgebra r) = algebraMap ℂ M₁.toStarSubalgebra r := rfl
    change (φ (ι (algebraMap ℂ N₁.toStarSubalgebra r)) : H₂ →L[ℂ] H₂) =
      ((algebraMap ℂ N₂.toStarSubalgebra r : N₂.toStarSubalgebra) : H₂ →L[ℂ] H₂)
    rw [e, AlgEquivClass.commutes φ r]
    rfl
  · intro x
    apply Subtype.ext
    have e : ι (star x) = star (ι x) := rfl
    change (φ (ι (star x)) : H₂ →L[ℂ] H₂) = star (φ (ι x) : H₂ →L[ℂ] H₂)
    rw [e, map_star]
    rfl

/-- One half of the invariance of the index: the index of the image pair is at most the index of
the pair, when the subalgebra `N₁` is a factor and its image `N₂` has a trace. -/
theorem jonesIndex_le_of_starAlgEquiv
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    (hfac : N₁.IsFactorB) (htr : ∃ τ, N₂.IsTrace τ) : jonesIndex N₂ M₂ ≤ jonesIndex N₁ M₁ := by
  obtain ⟨τ₂, hτ₂⟩ := htr
  obtain ⟨θ, hθ⟩ := exists_starAlgHom_of_starAlgEquiv φ hN₁ (fun x hx => (hφ x).2 hx)
  unfold jonesIndex
  refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ₁ =>
    le_iInf fun hbf => le_iInf fun hτ₁ => ?_
  obtain ⟨b', f', hbf', hval⟩ := hbf.exists_of_starAlgEquiv φ hN₁ hN₂ hφ
  refine iInf_le_of_le n (iInf_le_of_le b' (iInf_le_of_le f' (iInf_le_of_le τ₂
    (iInf_le_of_le hbf' (iInf_le_of_le hτ₂ (le_of_eq ?_))))))
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmemN : f i (b i) ∈ N₁ := hbf.2.1 i _ (hbf.1 i)
  rw [hval i (hN₁ hmemN), ← hθ ⟨f i (b i), hmemN⟩ (hN₁ hmemN)]
  exact hτ₁.apply_starAlgHom hfac hτ₂ θ ⟨f i (b i), hmemN⟩

/-- The other half: the index of the pair is at most the index of the image pair, when the
subalgebra `N₁` is a factor with a trace. -/
theorem jonesIndex_le_of_starAlgEquiv_symm
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    (hfac : N₁.IsFactorB) (htr : ∃ τ, N₁.IsTrace τ) : jonesIndex N₁ M₁ ≤ jonesIndex N₂ M₂ := by
  obtain ⟨τ₁, hτ₁⟩ := htr
  obtain ⟨θ, hθ⟩ := exists_starAlgHom_of_starAlgEquiv φ hN₁ (fun x hx => (hφ x).2 hx)
  have hφ' : ∀ y : M₂.toStarSubalgebra,
      (φ.symm y : H₁ →L[ℂ] H₁) ∈ N₁ ↔ (y : H₂ →L[ℂ] H₂) ∈ N₂ := by
    intro y
    rw [← hφ, StarAlgEquiv.apply_symm_apply]
  unfold jonesIndex
  refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ₂ =>
    le_iInf fun hbf => le_iInf fun hτ₂ => ?_
  obtain ⟨b', f', hbf', hval⟩ := hbf.exists_of_starAlgEquiv φ.symm hN₂ hN₁ hφ'
  refine iInf_le_of_le n (iInf_le_of_le b' (iInf_le_of_le f' (iInf_le_of_le τ₁
    (iInf_le_of_le hbf' (iInf_le_of_le hτ₁ (le_of_eq ?_))))))
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmemN : f i (b i) ∈ N₂ := hbf.2.1 i _ (hbf.1 i)
  have hmemN' : f' i (b' i) ∈ N₁ := hbf'.2.1 i _ (hbf'.1 i)
  have h1 := hτ₁.apply_starAlgHom hfac hτ₂ θ ⟨f' i (b' i), hmemN'⟩
  rw [← h1, hθ ⟨f' i (b' i), hmemN'⟩ (hN₁ hmemN')]
  congr 1
  have e : (⟨f' i (b' i), hN₁ hmemN'⟩ : M₁.toStarSubalgebra) =
      φ.symm ⟨f i (b i), hN₂ hmemN⟩ := Subtype.ext (hval i (hN₂ hmemN))
  change ((φ ⟨f' i (b' i), hN₁ hmemN'⟩ : M₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) = f i (b i)
  rw [e, StarAlgEquiv.apply_symm_apply]

/-- **The Jones index is invariant under a star-isomorphism of the pair**, general form. Let `φ`
be a star-isomorphism of `M₁` onto `M₂` carrying the von Neumann subalgebra `N₁` onto `N₂`. If
`N₁` is a factor with a trace and `N₂` has a trace, then `[M₂ : N₂] = [M₁ : N₁]`. Neither normality
nor continuity of `φ` is assumed. -/
theorem jonesIndex_eq_of_starAlgEquiv'
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    (hfac : N₁.IsFactorB) (htr₁ : ∃ τ, N₁.IsTrace τ) (htr₂ : ∃ τ, N₂.IsTrace τ) :
    jonesIndex N₂ M₂ = jonesIndex N₁ M₁ :=
  le_antisymm (jonesIndex_le_of_starAlgEquiv φ hN₁ hN₂ hφ hfac htr₂)
    (jonesIndex_le_of_starAlgEquiv_symm φ hN₁ hN₂ hφ hfac htr₁)

/-- **The Jones index is invariant under a star-isomorphism of the pair.** Let `M₁` and `M₂` be
factors of type II₁, `φ` a star-isomorphism of `M₁` onto `M₂`, and `N₁ ≤ M₁`, `N₂ ≤ M₂`
von Neumann subalgebras with `φ x ∈ N₂` exactly when `x ∈ N₁`. If `N₁` is a factor of type II₁,
then `[M₂ : N₂] = [M₁ : N₁]`. -/
theorem jonesIndex_eq_of_starAlgEquiv (_hM₁ : M₁.IsIIOneFactor) (hM₂ : M₂.IsIIOneFactor)
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) {N₁ : VonNeumannAlgebra H₁}
    {N₂ : VonNeumannAlgebra H₂} (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    (h : N₁.IsIIOneFactor) : jonesIndex N₂ M₂ = jonesIndex N₁ M₁ := by
  obtain ⟨τ, hτ⟩ := hM₂.2.2
  exact jonesIndex_eq_of_starAlgEquiv' φ hN₁ hN₂ hφ h.1 h.2.2 ⟨τ, hτ.of_le hN₂⟩

end VonNeumannAlgebra
