import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.QuantumTeichmuller.Projective.Model
import Canon.Lemmas.QuantumTeichmuller.Projective.Transfer

/-!
# The operators of the symmetries on representations with central character

Given the characters and an irreducible model at every triangulation, the composites of flip
intertwiners and transports on any family of representations `V_{λ,T}` agree up to a phase with
operators attached to the symmetries alone, which multiply up to phases.

## Main results

* `FareySet.IdealTriangulation.exists_monomialIntertwiner`: monomial intertwiners.
* `FareySet.IdealTriangulation.exists_transport`: transports of the generators.
* `FareySet.IdealTriangulation.exists_symmetryOperators`: the operators of the symmetries.
-/

open QuantumTeichmuller Cluster WeylSystem Relation
open LinearIsometryEquiv (phases mk_eq_mk_iff)
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Re-indexing keeps non-degeneracy. -/
theorem IsNondegenerate.reindex {T : IdealTriangulation G p cusp ι} (h : T.IsNondegenerate)
    (α : Equiv.Perm ι) : (T.reindex α).IsNondegenerate := by
  have := T.isFareyAction
  exact isNondegenerate_iff.2 fun i => by
    rw [cornerCount_reindex]; exact isNondegenerate_iff.1 h (α i)

omit [Fintype ι] [DecidableEq ι] in
/-- A symmetry keeps non-degeneracy. -/
theorem IsNondegenerate.smul {T : IdealTriangulation G p cusp ι} (h : T.IsNondegenerate)
    (φ : orderNormalizer G C) : (φ • T).IsNondegenerate :=
  isNondegenerate_iff.2 fun i => by rw [cornerCount_smul]; exact isNondegenerate_iff.1 h i

variable {ħ : ℝ} {lam : C → ℝ}
  {θ : IdealTriangulation G p cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ}
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)]
  {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

/-- The form is carried along by a re-indexed symmetry. -/
theorem xForm_funLeft_smul (T : IdealTriangulation G p cusp ι) (φ : orderNormalizer G C)
    (σ : Equiv.Perm ι) (u v : ι → ℝ) :
    xForm ħ ((φ • T).reindex σ).signedAdjacency (fun _ => 1) (LinearMap.funLeft ℝ ℝ σ u)
      (LinearMap.funLeft ℝ ℝ σ v) = xForm ħ T.signedAdjacency (fun _ => 1) u v := by
  simp only [xForm_one_apply, signedAdjacency_reindex, signedAdjacency_smul,
    LinearMap.funLeft_apply, Matrix.submatrix_apply]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun a => Fintype.sum_equiv σ _ _ fun b => rfl

variable [∀ T, CompleteSpace (V T)]

/-- A flip has a monomial intertwiner, unique up to a phase. -/
theorem exists_monomialIntertwiner (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T))
    (hθ : ∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
      θ T' r = θ T (monomialMap T.signedAdjacency i r))
    {T T' : NondegenerateTriangulation G p cusp ι} {k : ι} (hf : T.1.IsFlip T'.1 k) :
    ∃ K : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K ∧
      ∀ K₂ : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K₂ →
        ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K x := by
  obtain ⟨K, hK⟩ := (hW T).exists_intertwines hħ.ne' (hW T')
    (monomialMap_surjective T.1.signedAdjacency k)
    (fun u v => by
      rw [hf.signedAdjacency_eq]; exact xForm_monomialMap T.1.signedAdjacency_apply_eq_neg ħ u v)
    fun r hr => (hθ T.1 T'.1 k hf r hr).symm
  have hiff := isMonomialIntertwiner_iff T.2 (hW T) (hW T') hf
  exact ⟨K, (hiff K).2 hK, fun K₂ h₂ => (hW T').exists_phase hK ((hiff K₂).1 h₂)⟩

omit [∀ T, CompleteSpace (V T)] in
/-- A transport of the generators transports all the operators. -/
theorem transport_apply
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι} {φ : orderNormalizer G C}
    (hT' : T'.1 = (φ • T.1).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
    (v : ι → ℝ) (x : V T) : J (W T v x) = W T' (v ∘ σ) (J x) := by
  refine intertwines_of_generators (hW T').weyl (hW T).weyl (L := LinearMap.funLeft ℝ ℝ σ)
    (K := (J.toContinuousLinearEquiv : V T →L[ℂ] V T')) (fun u w => ?_) (fun l t y => ?_) v x
  · rw [hT']; exact xForm_funLeft_smul T.1 φ σ u w
  · obtain ⟨i, rfl⟩ := σ.surjective l
    rw [show LinearMap.funLeft ℝ ℝ σ (Pi.single (σ i) (1 : ℝ)) = Pi.single i 1 by
      ext r; simp [Pi.single_apply]]
    exact hJ i t y

/-- The generators have a transport by a symmetry that keeps the character, unique up to a
phase. -/
theorem exists_transport (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T))
    (hθ' : ∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
      θ (T.reindex α) (r ∘ α) = θ T r)
    {φ : orderNormalizer G C} (hφ : ∀ T, ∀ r ∈ formRadical T.signedAdjacency,
      θ (φ • T) r = θ T r)
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    (hT' : T'.1 = (φ • T.1).reindex σ) :
    ∃ J : V T ≃ₗᵢ[ℂ] V T',
      (∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) ∧
      ∀ J₂ : V T ≃ₗᵢ[ℂ] V T', (∀ i (t : ℝ) x,
        J₂ (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J₂ x)) →
          ∃ z : Circle, ∀ x, J₂ x = (z : ℂ) • J x := by
  obtain ⟨J, hJ⟩ := (hW T').exists_intertwines hħ.ne' (hW T)
    (L := LinearMap.funLeft ℝ ℝ σ) (fun v => ⟨v ∘ σ.symm, funext fun i => by simp⟩)
    (fun u v => by rw [hT']; exact xForm_funLeft_smul T.1 φ σ u v)
    fun r hr => by
      rw [hT', ← hφ T.1 r hr]
      exact hθ' (φ • T.1) σ r (by rwa [signedAdjacency_smul])
  refine ⟨J, fun i t x => ?_, fun J₂ h₂ => (hW T).exists_phase (L := LinearMap.funLeft ℝ ℝ σ) hJ
    (transport_apply hW hT' h₂)⟩
  rw [hJ, _root_.map_smul,
    show LinearMap.funLeft ℝ ℝ σ (Pi.single (σ i) (1 : ℝ)) = Pi.single i 1 by
      ext r; simp [Pi.single_apply]]

variable [IsFareyAction G C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W₀ : IdealTriangulation G p cusp ι → (ι → ℝ) → H →L[ℂ] H}

/-- **The operators of the symmetries** that keep the character. -/
theorem exists_symmetryOperators (hħ : 0 < ħ)
    (hV : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T))
    (hW₀ : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W₀ T))
    (hθ : ∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
      θ T' r = θ T (monomialMap T.signedAdjacency i r))
    (hθ' : ∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
      θ (T.reindex α) (r ∘ α) = θ T r)
    (hφ : ∀ φ : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
      ∀ T, ∀ r ∈ formRadical T.signedAdjacency, θ (φ • T) r = θ T r)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T : NondegenerateTriangulation G p cusp ι) :
    ∃ P : orderNormalizer G C → (V T ≃ₗᵢ[ℂ] V T),
      (∀ φ φ' : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        (∀ d, lam ((φ' : Equiv.Perm C) d) = lam d) →
          ∃ z : Circle, ∀ x, P φ (P φ' x) = (z : ℂ) • P (φ * φ') x) ∧
      (∀ φ φ' : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        (∀ d, lam ((φ' : Equiv.Perm C) d) = lam d) →
        (∀ A : IdealTriangulation G p cusp ι, φ • A = φ' • A) →
          ∃ z : Circle, ∀ x, P φ x = (z : ℂ) • P φ' x) ∧
      ∀ φ : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        (∃ (T' : NondegenerateTriangulation G p cusp ι) (σ : Equiv.Perm ι) (J : V T ≃ₗᵢ[ℂ] V T')
          (R : V T' →L[ℂ] V T) (w : List (ι ⊕ Equiv.Perm ι)),
          T'.1 = (φ • T.1).reindex σ ∧ IsFlipChainOperator hV w T T' R ∧
          ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) ∧
        ∀ (T' : NondegenerateTriangulation G p cusp ι) (σ : Equiv.Perm ι) (J : V T ≃ₗᵢ[ℂ] V T')
          (R : V T' →L[ℂ] V T) (w : List (ι ⊕ Equiv.Perm ι)),
          T'.1 = (φ • T.1).reindex σ → IsFlipChainOperator hV w T T' R →
          (∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) →
            ∃ z : Circle, ∀ x, P φ x = (z : ℂ) • R (J x) := by
  obtain ⟨Ψ, hΨ, hΨflip, hΨre, hΨnat⟩ := exists_projectiveHolonomy hħ hW₀ hθ hθ'
  have hΨone : ∀ A, Ψ A A = 1 := fun A => mul_eq_left.1 (hΨ A A A)
  -- the identifications with the models
  choose U hU using fun A : NondegenerateTriangulation G p cusp ι =>
    (hW₀ A.1).exists_intertwines hħ.ne' (hW A) (L := LinearMap.id) Function.surjective_id
      (fun _ _ => rfl) fun _ _ => rfl
  let conj : ∀ A B : NondegenerateTriangulation G p cusp ι, (V A ≃ₗᵢ[ℂ] V B) → H ≃ₗᵢ[ℂ] H :=
    fun A B K => (U A).symm.trans (K.trans (U B))
  -- the symmetries on the models
  have hem : ∀ φ : orderNormalizer G C, ∀ A : IdealTriangulation G p cusp ι, ∃ e : H ≃ₗᵢ[ℂ] H,
      (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        ∀ v x, e (W₀ A v x) = W₀ (φ • A) v (e x) := by
    intro φ A
    by_cases h : ∀ d, lam ((φ : Equiv.Perm C) d) = lam d
    · obtain ⟨e, he⟩ := (hW₀ (φ • A)).exists_intertwines hħ.ne' (hW₀ A) (L := LinearMap.id)
        Function.surjective_id (fun u v => by rw [signedAdjacency_smul]; rfl) (hφ φ h A)
      exact ⟨e, fun _ => he⟩
    · exact ⟨LinearIsometryEquiv.refl ℂ H, fun h' => absurd h' h⟩
  choose e he using hem
  let hat : orderNormalizer G C → (H ≃ₗᵢ[ℂ] H) ⧸ phases H :=
    fun φ => Ψ (φ • T.1) T.1 * QuotientGroup.mk (e φ T.1)
  let P : orderNormalizer G C → (V T ≃ₗᵢ[ℂ] V T) :=
    fun φ => (U T).trans ((hat φ).out.trans (U T).symm)
  have hP : ∀ (φ : orderNormalizer G C) (B : V T ≃ₗᵢ[ℂ] V T),
      hat φ = QuotientGroup.mk (conj T T B) → ∃ z : Circle, ∀ x, P φ x = (z : ℂ) • B x := by
    intro φ B hB
    obtain ⟨z, hz⟩ := mk_eq_mk_iff.1 ((QuotientGroup.out_eq' (hat φ)).trans hB)
    exact ⟨z, fun x => by simp [P, hz, conj]⟩
  have hPconj : ∀ φ, QuotientGroup.mk (conj T T (P φ)) = hat φ := by
    intro φ
    conv_rhs => rw [← QuotientGroup.out_eq' (hat φ)]
    congr 1
    ext x
    simp [P, conj]
  -- the chains
  have hchain : ∀ (A B : NondegenerateTriangulation G p cusp ι) (R : V B →L[ℂ] V A)
      (w : List (ι ⊕ Equiv.Perm ι)), IsFlipChainOperator hV w A B R → ∃ K : V B ≃ₗᵢ[ℂ] V A, (∀ x, R x = K x) ∧
        Ψ B.1 A.1 = QuotientGroup.mk (conj B A K) := by
    intro A B R w hR
    induction hR with
    | refl A =>
      refine ⟨LinearIsometryEquiv.refl ℂ _, fun x => rfl, ?_⟩
      rw [hΨone, ← QuotientGroup.mk_one]
      congr 1
      ext x
      simp [conj]
    | @flip _ A A' B k hk K hK R _ ih =>
      obtain ⟨K', hK', hΨ'⟩ := ih
      have hu := ((hW A).weyl.group (xFrame k)).calculus_mem_unitary
        (f := fockGoncharovPhiLine ħ) (norm_fockGoncharovPhiLine hħ)
      set Φk := Unitary.linearIsometryEquiv ⟨_, hu⟩ with hΦk
      have hop : ∀ x, flipIntertwiner (hV A) k hk (hV A') hK x = Φk (K x) := fun x => by
        rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
        rfl
      refine ⟨K'.trans (K.trans Φk), fun x => by simp [hop, hK'], ?_⟩
      have hX : IsXMutationOperator ħ (fun _ => 1) A.1.signedAdjacency k
          (by exact (hW A).weyl) (W A')
          ((K.trans Φk).toContinuousLinearEquiv : V A' →L[ℂ] V A) := by
        refine ⟨1, (K.toContinuousLinearEquiv : V A' →L[ℂ] V A),
          (isMonomialIntertwiner_iff A.2 (hW A) (hW A') hk K).1 hK, ?_⟩
        rw [one_smul]
        refine ContinuousLinearMap.ext fun x => ?_
        simp only [div_one]
        rfl
      have h0 := hX.relabel (σ := 1) (d₁ := fun _ => 1) (ε₁ := A.1.signedAdjacency)
        (fun a b => rfl) rfl (hW A).weyl (hW₀ A.1).weyl (U A) (U A') (fun v x => hU A v x)
        (fun v x => hU A' v x)
      have h1 := hΨflip A.1 A'.1 k hk (conj A' A (K.trans Φk)) h0
      rw [← hΨ B.1 A'.1 A.1, hΨ', h1, ← QuotientGroup.mk_mul]
      congr 1
      ext x
      simp [conj]
    | @relabel _ A A' B σ hσ J hJ R _ ih =>
      obtain ⟨K', hK', hΨ'⟩ := ih
      refine ⟨K'.trans J.symm, fun x => by simp [hK'], ?_⟩
      have hσ' : A'.1 = ((1 : orderNormalizer G C) • A.1).reindex σ := by rwa [one_smul]
      have h1 : Ψ A.1 A'.1 = QuotientGroup.mk (conj A A' J) := by
        rw [hσ]
        refine hΨre A.1 σ _ fun v y => ?_
        have e2 : ∀ z, (U A).symm (W₀ A.1 v z) = W A v ((U A).symm z) := fun z =>
          (U A).injective (by simp [hU])
        simp [conj, e2, transport_apply hW hσ' hJ, hU, hσ]
      have h2 : Ψ A'.1 A.1 = (QuotientGroup.mk (conj A A' J))⁻¹ := by
        rw [← h1]
        exact eq_inv_of_mul_eq_one_left ((hΨ A.1 A'.1 A.1).trans (hΨone A.1))
      rw [← hΨ B.1 A'.1 A.1, hΨ', h2, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      congr 1
      ext x
      simp [conj]
  -- the transports
  have hval : ∀ (φ : orderNormalizer G C), (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
      ∀ (T' : NondegenerateTriangulation G p cusp ι) (σ : Equiv.Perm ι) (J : V T ≃ₗᵢ[ℂ] V T')
        (R : V T' →L[ℂ] V T) (w : List (ι ⊕ Equiv.Perm ι)),
        T'.1 = (φ • T.1).reindex σ → IsFlipChainOperator hV w T T' R →
        (∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) →
          ∃ z : Circle, ∀ x, P φ x = (z : ℂ) • R (J x) := by
    intro φ hlam T' σ J R w hT' hR hJ
    obtain ⟨K, hK, hΨK⟩ := hchain T T' R w hR
    have hJall := transport_apply hW hT' hJ
    have h2 : Ψ (φ • T.1) T'.1 = QuotientGroup.mk (conj T T' J * (e φ T.1)⁻¹) := by
      rw [hT']
      refine hΨre (φ • T.1) σ _ fun v y => ?_
      have e1 : (e φ T.1).symm (W₀ (φ • T.1) v y) = W₀ T.1 v ((e φ T.1).symm y) :=
        (e φ T.1).injective (by simp [he φ T.1 hlam])
      have e2 : ∀ z, (U T).symm (W₀ T.1 v z) = W T v ((U T).symm z) := fun z =>
        (U T).injective (by simp [hU])
      simp [conj, e1, e2, hJall, hU, hT']
    obtain ⟨z, hz⟩ := hP φ (J.trans K) (by
      show Ψ (φ • T.1) T.1 * _ = _
      rw [← hΨ (φ • T.1) T'.1 T.1, hΨK, h2, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      ext x
      simp [conj])
    exact ⟨z, fun x => by rw [hz, hK]; rfl⟩
  refine ⟨P, fun φ φ' h h' => ?_, fun φ φ' h h' heq => ?_, fun φ h => ⟨?_, hval φ h⟩⟩
  · have hmul : ∀ d, lam (((φ * φ' : orderNormalizer G C) : Equiv.Perm C) d) = lam d :=
      fun d => (h _).trans (h' d)
    have key : hat φ * hat φ' = hat (φ * φ') := by
      show Ψ (φ • T.1) T.1 * _ * (Ψ (φ' • T.1) T.1 * _) = Ψ ((φ * φ') • T.1) T.1 * _
      rw [mul_assoc, ← mul_assoc (QuotientGroup.mk (e φ T.1)),
        ← hΨnat φ (e φ) (fun A => he φ A h) (φ' • T.1) T.1, mul_assoc,
        ← mul_assoc (Ψ (φ • T.1) T.1), hΨ, mul_smul φ φ' T.1, ← QuotientGroup.mk_mul]
      congr 1
      exact mk_eq_mk_iff.2 ((hW₀ T.1).exists_phase (L := LinearMap.id)
        (W := W₀ (φ • φ' • T.1))
        (fun v x => by rw [he _ T.1 hmul, mul_smul]; rfl)
        (fun v x => by simp [he φ' T.1 h', he φ (φ' • T.1) h]))
    obtain ⟨z, hz⟩ := hP (φ * φ') ((P φ').trans (P φ)) (by
      rw [← key, ← hPconj φ, ← hPconj φ', ← QuotientGroup.mk_mul]
      congr 1
      ext x
      simp [conj])
    exact ⟨z⁻¹, fun x => by simp [hz, smul_smul]⟩
  · refine hP φ (P φ') ?_
    rw [hPconj]
    show Ψ (φ • T.1) T.1 * _ = Ψ (φ' • T.1) T.1 * _
    rw [heq T.1]
    congr 1
    exact mk_eq_mk_iff.2 ((hW₀ T.1).exists_phase (L := LinearMap.id) (W := W₀ (φ' • T.1))
      (fun v x => he φ' T.1 h' v x) (fun v x => by rw [he φ T.1 h, heq]; rfl))
  · obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T.1 (φ • T.1) (hin T.1)
      (isNondegenerate_iff.1 T.2) (isNondegenerate_iff.1 (T.2.smul φ))
    let T' : NondegenerateTriangulation G p cusp ι :=
      ⟨(φ • T.1).reindex σ, (T.2.smul φ).reindex σ⟩
    have hR : ∀ (A : IdealTriangulation G p cusp ι), ReflTransGen
        (fun A B : IdealTriangulation G p cusp ι => (∃ i, A.IsFlip B i) ∧
          (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0) A T'.1 →
        ∀ hA : A.IsNondegenerate, ∃ w R, IsFlipChainOperator hV w ⟨A, hA⟩ T' R := by
      intro A hA
      induction hA using ReflTransGen.head_induction_on with
      | refl => exact fun _ => ⟨_, _, .refl T'⟩
      | @head A B hAB _ ih =>
        intro hA
        obtain ⟨⟨k, hk⟩, -, hB⟩ := hAB
        obtain ⟨w, R, hR⟩ := ih (isNondegenerate_iff.2 hB)
        obtain ⟨K, hK, -⟩ := exists_monomialIntertwiner hħ hW hθ
          (T := ⟨A, hA⟩) (T' := ⟨B, isNondegenerate_iff.2 hB⟩) (k := k) hk
        exact ⟨_, _, .flip k hk K hK hR⟩
    obtain ⟨w, R, hR⟩ := hR T.1 hσ T.2
    obtain ⟨J, hJ, -⟩ := exists_transport hħ hW hθ' (hφ φ h) (T := T) (T' := T') (σ := σ) rfl
    exact ⟨T', σ, J, R, w, rfl, hR, hJ⟩

end IdealTriangulation

end FareySet
