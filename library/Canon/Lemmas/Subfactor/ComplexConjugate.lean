import Canon.Subfactor.ComplexConjugate
import Canon.Subfactor.FactorPrincipalGraph
import Canon.VonNeumann.Hyperfinite
import Canon.Lemmas.Subfactor.SemilinearTransport.PrincipalGraph

/-!
# The complex conjugate of a subfactor

The complex conjugate of a factor of type II₁ is one, that of a hyperfinite algebra is hyperfinite,
and the conjugate of an inclusion has the same Jones index and the same principal graphs.

* `VonNeumannAlgebra.IsIIOneFactor.complexConjugate`,
  `VonNeumannAlgebra.IsHyperfiniteB.complexConjugate`,
  `VonNeumannAlgebra.jonesIndex_complexConjugate`,
  `VonNeumannAlgebra.IsPrincipalGraph.complexConjugate`.
-/

open scoped ComplexConjugate

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The passage to the conjugate space is conjugate-linear. -/
theorem conjugateSpaceEquiv_smul (c : ℂ) (a : H →L[ℂ] H) :
    conjugateSpaceEquiv H (c • a) = conj c • conjugateSpaceEquiv H a := by
  refine ContinuousLinearMap.ext fun x => ?_
  show ConjugateSpace.toConj (c • a (ConjugateSpace.toConj.symm x)) =
    ConjugateSpace.toConj (conj (conj c) • a (ConjugateSpace.toConj.symm x))
  rw [Complex.conj_conj]

/-- The passage back from the conjugate space is conjugate-linear. -/
theorem conjugateSpaceEquiv_symm_smul (c : ℂ) (a : ConjugateSpace H →L[ℂ] ConjugateSpace H) :
    (conjugateSpaceEquiv H).symm (c • a) = conj c • (conjugateSpaceEquiv H).symm a := by
  apply (conjugateSpaceEquiv H).injective
  rw [conjugateSpaceEquiv_smul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    Complex.conj_conj]

/-- Passing to the conjugate space is a homeomorphism for the weak operator topologies. -/
noncomputable def conjugateSpaceHomeomorph [CompleteSpace H] :
    (H →WOT[ℂ] H) ≃ₜ (ConjugateSpace H →WOT[ℂ] ConjugateSpace H) where
  toFun T := ContinuousLinearMapWOT.ofCLM (conjugateSpaceEquiv H T.toCLM)
  invFun T := ContinuousLinearMapWOT.ofCLM ((conjugateSpaceEquiv H).symm T.toCLM)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
    have h : Continuous fun T : H →WOT[ℂ] H =>
        conj (inner ℂ (ConjugateSpace.toConj.symm y) (T (ConjugateSpace.toConj.symm x))) :=
      Complex.continuous_conj.comp ((ContinuousLinearMapWOT.continuous_iff.1 continuous_id) _ _)
    exact h.congr fun T => inner_conj_symm _ _
  continuous_invFun := by
    refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
    have h : Continuous fun T : ConjugateSpace H →WOT[ℂ] ConjugateSpace H =>
        conj (inner ℂ (ConjugateSpace.toConj y) (T (ConjugateSpace.toConj x))) :=
      Complex.continuous_conj.comp ((ContinuousLinearMapWOT.continuous_iff.1 continuous_id) _ _)
    exact h.congr fun T => inner_conj_symm _ _

end ContinuousLinearMap

namespace VonNeumannAlgebra

open ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H}

/-- An operator lies in the conjugate algebra exactly when it comes from the algebra. -/
theorem conjugateSpaceEquiv_mem_complexConjugate {a : H →L[ℂ] H} :
    conjugateSpaceEquiv H a ∈ M.complexConjugate ↔ a ∈ M := by
  refine ⟨?_, fun h => ⟨a, h, rfl⟩⟩
  rintro ⟨b, hb, h⟩
  rwa [← (conjugateSpaceEquiv H).injective h]

/-- An operator lies in the conjugate algebra exactly when its preimage lies in the algebra. -/
theorem mem_complexConjugate_iff {a : ConjugateSpace H →L[ℂ] ConjugateSpace H} :
    a ∈ M.complexConjugate ↔ (conjugateSpaceEquiv H).symm a ∈ M := by
  conv_lhs => rw [← (conjugateSpaceEquiv H).apply_symm_apply a]
  exact conjugateSpaceEquiv_mem_complexConjugate

/-- The algebra and its conjugate as rings. -/
noncomputable def complexConjugateEquiv (M : VonNeumannAlgebra H) :
    M.toSubalgebra ≃+* M.complexConjugate.toSubalgebra where
  toFun a := ⟨conjugateSpaceEquiv H a, conjugateSpaceEquiv_mem_complexConjugate.2 a.2⟩
  invFun a := ⟨(conjugateSpaceEquiv H).symm a, mem_complexConjugate_iff.1 a.2⟩
  left_inv a := Subtype.ext ((conjugateSpaceEquiv H).symm_apply_apply a)
  right_inv a := Subtype.ext ((conjugateSpaceEquiv H).apply_symm_apply a)
  map_mul' a b := Subtype.ext (map_mul (conjugateSpaceEquiv H) a.1 b.1)
  map_add' a b := Subtype.ext (map_add (conjugateSpaceEquiv H) a.1 b.1)

/-- Conjugation keeps inclusions. -/
theorem complexConjugate_le (h : N ≤ M) : N.complexConjugate ≤ M.complexConjugate :=
  fun _ ha => mem_complexConjugate_iff.2 (h (mem_complexConjugate_iff.1 ha))

/-- The conjugate of a factor is a factor. -/
theorem IsFactorB.complexConjugate (hM : M.IsFactorB) : M.complexConjugate.IsFactorB := by
  intro z hz hz'
  obtain ⟨a, rfl⟩ := (conjugateSpaceEquiv H).surjective z
  have ha' : a ∈ M.commutant := mem_commutant_iff.2 fun g hg =>
    (conjugateSpaceEquiv H).injective (by
      rw [map_mul, map_mul]
      exact mem_commutant_iff.1 hz' _ (conjugateSpaceEquiv_mem_complexConjugate.2 hg))
  obtain ⟨c, rfl⟩ := hM a (conjugateSpaceEquiv_mem_complexConjugate.1 hz) ha'
  exact ⟨conj c, by rw [conjugateSpaceEquiv_smul, map_one]⟩

/-- The trace of the conjugate algebra: `τ̄ (ā) = conj (τ a)`. -/
theorem IsTrace.complexConjugate {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    M.complexConjugate.IsTrace fun a => conj (τ ((conjugateSpaceEquiv H).symm a)) := by
  obtain ⟨⟨ξ, hξ, hsum⟩, hone, hcomm, hfaith⟩ := hτ
  refine ⟨⟨fun n => ConjugateSpace.toConj (ξ n), hξ, fun a ha => ?_⟩, by simp [hone],
    fun a ha b hb => ?_, fun a ha h => ?_⟩
  · dsimp only
    rw [hsum _ (mem_complexConjugate_iff.1 ha), Complex.conj_tsum]
    exact tsum_congr fun n => inner_conj_symm _ _
  · simp only [map_mul]
    rw [hcomm _ (mem_complexConjugate_iff.1 ha) _ (mem_complexConjugate_iff.1 hb)]
  · rw [map_eq_zero] at h
    have hs : (conjugateSpaceEquiv H).symm (star a * a) =
        star ((conjugateSpaceEquiv H).symm a) * (conjugateSpaceEquiv H).symm a := by
      apply (conjugateSpaceEquiv H).injective
      rw [map_mul (conjugateSpaceEquiv H), ← conjugateSpaceEquiv_star, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]
    rw [hs] at h
    simpa using congrArg (conjugateSpaceEquiv H)
      (hfaith _ (mem_complexConjugate_iff.1 ha) h)

/-- A trace of the conjugate algebra gives a trace of the algebra. -/
theorem IsTrace.of_complexConjugate {τ : (ConjugateSpace H →L[ℂ] ConjugateSpace H) → ℂ}
    (hτ : M.complexConjugate.IsTrace τ) :
    M.IsTrace fun a => conj (τ (conjugateSpaceEquiv H a)) := by
  obtain ⟨⟨ξ, hξ, hsum⟩, hone, hcomm, hfaith⟩ := hτ
  refine ⟨⟨fun n => ConjugateSpace.toConj.symm (ξ n), hξ, fun a ha => ?_⟩, by simp [hone],
    fun a ha b hb => ?_, fun a ha h => ?_⟩
  · dsimp only
    rw [hsum _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha), Complex.conj_tsum]
    exact tsum_congr fun n => inner_conj_symm _ _
  · simp only [map_mul]
    rw [hcomm _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha) _
      (conjugateSpaceEquiv_mem_complexConjugate.2 hb)]
  · rw [map_eq_zero, map_mul, ← conjugateSpaceEquiv_star] at h
    simpa using hfaith _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha) h

/-- The conjugate of a factor of type II₁ is one. -/
theorem IsIIOneFactor.complexConjugate (hM : M.IsIIOneFactor) :
    M.complexConjugate.IsIIOneFactor := by
  obtain ⟨hf, hfd, τ, hτ⟩ := hM
  refine ⟨hf.complexConjugate, fun h => hfd ?_, _, hτ.complexConjugate⟩
  let g : M.complexConjugate.toStarSubalgebra →ₗ⋆[ℂ] M.toStarSubalgebra :=
    { toFun := fun a => ⟨(conjugateSpaceEquiv H).symm a.1, mem_complexConjugate_iff.1 a.2⟩
      map_add' := fun a b => Subtype.ext (map_add (conjugateSpaceEquiv H).symm a.1 b.1)
      map_smul' := fun c a => Subtype.ext (conjugateSpaceEquiv_symm_smul c a.1) }
  exact Module.Finite.of_surjective g fun b =>
    ⟨⟨conjugateSpaceEquiv H b.1, conjugateSpaceEquiv_mem_complexConjugate.2 b.2⟩,
      Subtype.ext ((conjugateSpaceEquiv H).symm_apply_apply _)⟩

/-- The image of a star-subalgebra of operators on the conjugate space. -/
noncomputable def conjugateStarSubalgebra (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (ConjugateSpace H →L[ℂ] ConjugateSpace H) where
  carrier := conjugateSpaceEquiv H '' (A : Set (H →L[ℂ] H))
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, map_mul _ a b⟩
  one_mem' := ⟨1, one_mem A, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ a b⟩
  zero_mem' := ⟨0, zero_mem A, map_zero _⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (H →L[ℂ] H) (conj c), A.algebraMap_mem (conj c), rfl⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, star_mem ha, (conjugateSpaceEquiv_star a).symm⟩

/-- The conjugate of a hyperfinite algebra is hyperfinite. -/
theorem IsHyperfiniteB.complexConjugate (hM : M.IsHyperfiniteB) :
    M.complexConjugate.IsHyperfiniteB := by
  obtain ⟨A, hmono, hfd, hcl⟩ := hM
  refine ⟨fun n => conjugateStarSubalgebra (A n), fun m n h => Set.image_mono (hmono h),
    fun n => ?_, ?_⟩
  · have := hfd n
    let g : A n →ₗ⋆[ℂ] conjugateStarSubalgebra (A n) :=
      { toFun := fun a => ⟨conjugateSpaceEquiv H a.1, a.1, a.2, rfl⟩
        map_add' := fun a b => Subtype.ext (map_add (conjugateSpaceEquiv H) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (conjugateSpaceEquiv_smul c a.1) }
    refine Module.Finite.of_surjective g ?_
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · have h1 : ∀ S : Set (H →L[ℂ] H), ContinuousLinearMapWOT.ofCLM '' (conjugateSpaceEquiv H '' S) =
        conjugateSpaceHomeomorph '' (ContinuousLinearMapWOT.ofCLM '' S) := fun S => by
      rw [Set.image_image, Set.image_image]
      rfl
    show ContinuousLinearMapWOT.ofCLM '' (conjugateSpaceEquiv H '' (M : Set (H →L[ℂ] H))) =
      closure (ContinuousLinearMapWOT.ofCLM ''
        ⋃ n, conjugateSpaceEquiv H '' (A n : Set (H →L[ℂ] H)))
    rw [← Set.image_iUnion, h1, h1, hcl, Homeomorph.image_closure]

/-- Conjugation keeps the Jones index. -/
theorem jonesIndex_complexConjugate (N M : VonNeumannAlgebra H) :
    jonesIndex N.complexConjugate M.complexConjugate = jonesIndex N M := by
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ => le_iInf fun hbf =>
      le_iInf fun hτ => ?_
    obtain ⟨hb, hfN, hfa, hfl, hsum⟩ := hbf
    refine iInf_le_of_le n (iInf_le_of_le (fun i => conjugateSpaceEquiv H (b i)) (iInf_le_of_le
      (fun i a => conjugateSpaceEquiv H (f i ((conjugateSpaceEquiv H).symm a)))
      (iInf_le_of_le (fun a => conj (τ ((conjugateSpaceEquiv H).symm a))) (iInf_le_of_le
      ⟨fun i => conjugateSpaceEquiv_mem_complexConjugate.2 (hb i),
        fun i a ha => conjugateSpaceEquiv_mem_complexConjugate.2
          (hfN i _ (mem_complexConjugate_iff.1 ha)), fun i a ha c hc => ?_,
        fun i a ha c hc => ?_, fun a ha => ?_⟩ (iInf_le_of_le hτ.complexConjugate ?_)))))
    · dsimp only
      rw [map_add, hfa i _ (mem_complexConjugate_iff.1 ha) _ (mem_complexConjugate_iff.1 hc),
        map_add]
    · dsimp only
      rw [map_mul, hfl i _ (mem_complexConjugate_iff.1 ha) _ (mem_complexConjugate_iff.1 hc),
        map_mul, RingEquiv.apply_symm_apply]
    · have h := congrArg (conjugateSpaceEquiv H) (hsum _ (mem_complexConjugate_iff.1 ha))
      rw [RingEquiv.apply_symm_apply, map_sum] at h
      simpa only [map_mul] using h
    · simp only [RingEquiv.symm_apply_apply, Complex.re_sum, Complex.conj_re, le_refl]
  · refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ => le_iInf fun hbf =>
      le_iInf fun hτ => ?_
    obtain ⟨hb, hfN, hfa, hfl, hsum⟩ := hbf
    refine iInf_le_of_le n (iInf_le_of_le (fun i => (conjugateSpaceEquiv H).symm (b i))
      (iInf_le_of_le (fun i a => (conjugateSpaceEquiv H).symm (f i (conjugateSpaceEquiv H a)))
      (iInf_le_of_le (fun a => conj (τ (conjugateSpaceEquiv H a))) (iInf_le_of_le
      ⟨fun i => mem_complexConjugate_iff.1 (hb i),
        fun i a ha => mem_complexConjugate_iff.1
          (hfN i _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha)), fun i a ha c hc => ?_,
        fun i a ha c hc => ?_, fun a ha => ?_⟩ (iInf_le_of_le hτ.of_complexConjugate ?_)))))
    · dsimp only
      rw [map_add, hfa i _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha) _
        (conjugateSpaceEquiv_mem_complexConjugate.2 hc), map_add]
    · dsimp only
      rw [map_mul, hfl i _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha) _
        (conjugateSpaceEquiv_mem_complexConjugate.2 hc), map_mul, RingEquiv.symm_apply_apply]
    · have h := congrArg (conjugateSpaceEquiv H).symm
        (hsum _ (conjugateSpaceEquiv_mem_complexConjugate.2 ha))
      rw [RingEquiv.symm_apply_apply, map_sum] at h
      simpa only [map_mul] using h
    · simp only [RingEquiv.apply_symm_apply, Complex.re_sum, Complex.conj_re, le_refl]

/-- The conjugate of an inclusion has the same principal graphs. -/
theorem IsPrincipalGraph.complexConjugate {V : Type*} {Γ : PointedGraph V}
    (h : IsPrincipalGraph N M Γ) :
    IsPrincipalGraph N.complexConjugate M.complexConjugate Γ := by
  obtain ⟨hN, hM, hle, hind, hg⟩ := h
  exact ⟨hN.complexConjugate, hM.complexConjugate, complexConjugate_le hle,
    (jonesIndex_complexConjugate N M).trans_ne hind,
    hg.of_conjLinearEquiv M.complexConjugateEquiv
      (fun c a => Subtype.ext (conjugateSpaceEquiv_smul c a.1))
      fun _ => conjugateSpaceEquiv_mem_complexConjugate⟩

end VonNeumannAlgebra
