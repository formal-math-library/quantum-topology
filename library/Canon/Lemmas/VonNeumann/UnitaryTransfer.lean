import Canon.Subfactor.Index
import Canon.VonNeumann.Hyperfinite
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Von Neumann algebras along a unitary between two Hilbert spaces

A unitary `e` of `H` onto `K` gives the star-isomorphism `e.conjStarAlgEquiv` of the bounded
operators, `x ↦ e x e⁻¹`.  It carries double centralisers to double centralisers, so it carries
von Neumann algebras to von Neumann algebras, and everything that is said of a concrete von
Neumann algebra or of an inclusion of two of them is carried along.

Throughout, two algebras `M` on `H` and `M'` on `K` correspond when `e x e⁻¹ ∈ M' ↔ x ∈ M`.

## Main results

* `LinearIsometryEquiv.image_centralizer_centralizer`: double centralisers are carried along.
* `VonNeumannAlgebra.exists_map_conj`: the image of a von Neumann algebra is one.
* `VonNeumannAlgebra.IsIIOneFactor.conj`, `VonNeumannAlgebra.IsHyperfiniteB.conj`,
  `VonNeumannAlgebra.IsTrace.conj`, `VonNeumannAlgebra.jonesIndex_conj`: transport of the
  properties and of the index of an inclusion.
-/

open scoped ENNReal InnerProductSpace

namespace LinearIsometryEquiv

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Conjugation by a unitary carries centralisers to centralisers. -/
theorem image_centralizer (e : H ≃ₗᵢ[ℂ] K) (S : Set (H →L[ℂ] H)) :
    e.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (e.conjStarAlgEquiv '' S) := by
  ext y
  obtain ⟨x, rfl⟩ := EquivLike.surjective e.conjStarAlgEquiv y
  simp [Set.mem_centralizer_iff, (EquivLike.injective e.conjStarAlgEquiv).mem_set_image,
    ← map_mul, (EquivLike.injective e.conjStarAlgEquiv).eq_iff]

/-- Conjugation by a unitary carries double centralisers to double centralisers. -/
theorem image_centralizer_centralizer (e : H ≃ₗᵢ[ℂ] K) (S : Set (H →L[ℂ] H)) :
    e.conjStarAlgEquiv '' Set.centralizer (Set.centralizer S) =
      Set.centralizer (Set.centralizer (e.conjStarAlgEquiv '' S)) := by
  rw [e.image_centralizer, e.image_centralizer]

/-- Conjugation by a unitary commutes with adjoints of sets of operators. -/
theorem image_union_star_image (e : H ≃ₗᵢ[ℂ] K) (S : Set (H →L[ℂ] H)) :
    e.conjStarAlgEquiv '' (S ∪ star '' S) =
      e.conjStarAlgEquiv '' S ∪ star '' (e.conjStarAlgEquiv '' S) := by
  rw [Set.image_union, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => map_star e.conjStarAlgEquiv x)

/-- The inner product with a conjugated operator is that with the operator itself. -/
theorem inner_conjStarAlgEquiv_apply (e : H ≃ₗᵢ[ℂ] K) (x : H →L[ℂ] H) (u v : H) :
    ⟪e u, e.conjStarAlgEquiv x (e v)⟫_ℂ = ⟪u, x v⟫_ℂ := by
  rw [e.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]

/-- Conjugation by a unitary is a homeomorphism for the weak operator topologies. -/
noncomputable def conjWOT (e : H ≃ₗᵢ[ℂ] K) : (H →WOT[ℂ] H) ≃ₜ (K →WOT[ℂ] K) where
  toFun T := ContinuousLinearMapWOT.ofCLM (e.conjStarAlgEquiv T.toCLM)
  invFun T := ContinuousLinearMapWOT.ofCLM (e.conjStarAlgEquiv.symm T.toCLM)
  left_inv T := congrArg ContinuousLinearMapWOT.ofCLM
    (e.conjStarAlgEquiv.symm_apply_apply T.toCLM)
  right_inv T := congrArg ContinuousLinearMapWOT.ofCLM
    (e.conjStarAlgEquiv.apply_symm_apply T.toCLM)
  continuous_toFun := by
    refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
    refine Continuous.congr
      (ContinuousLinearMapWOT.continuous_iff.1 continuous_id (e.symm x) (e.symm y)) fun T => ?_
    change ⟪e.symm y, T (e.symm x)⟫_ℂ = ⟪y, e (T.toCLM (e.symm x))⟫_ℂ
    rw [← e.inner_map_map, e.apply_symm_apply]
    rfl
  continuous_invFun := by
    refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
    refine Continuous.congr
      (ContinuousLinearMapWOT.continuous_iff.1 continuous_id (e x) (e y)) fun T => ?_
    change ⟪e y, T (e x)⟫_ℂ = ⟪y, e.symm (T.toCLM (e x))⟫_ℂ
    rw [← e.symm.inner_map_map, e.symm_apply_apply]
    rfl

end LinearIsometryEquiv

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {e : H ≃ₗᵢ[ℂ] K} {M N : VonNeumannAlgebra H} {M' N' : VonNeumannAlgebra K}

/-- The image of a von Neumann algebra under the conjugation by a unitary is one. -/
theorem exists_map_conj (e : H ≃ₗᵢ[ℂ] K) (M : VonNeumannAlgebra H) :
    ∃ M' : VonNeumannAlgebra K, (M' : Set (K →L[ℂ] K)) = e.conjStarAlgEquiv '' M :=
  ⟨{ toStarSubalgebra :=
      M.toStarSubalgebra.map (e.conjStarAlgEquiv : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))
     centralizer_centralizer' := by
      show Set.centralizer (Set.centralizer (e.conjStarAlgEquiv '' (M : Set (H →L[ℂ] H)))) =
        e.conjStarAlgEquiv '' (M : Set (H →L[ℂ] H))
      rw [← e.image_centralizer_centralizer, M.centralizer_centralizer] }, rfl⟩

/-- An algebra whose carrier is the image corresponds to the algebra. -/
theorem conj_mem_iff_of_coe_eq (hM : (M' : Set (K →L[ℂ] K)) = e.conjStarAlgEquiv '' M)
    (x : H →L[ℂ] H) : e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M := by
  rw [← SetLike.mem_coe, hM, (EquivLike.injective e.conjStarAlgEquiv).mem_set_image]
  rfl

/-- Correspondence of algebras is symmetric. -/
theorem conj_symm_mem_iff (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M) (y : K →L[ℂ] K) :
    e.symm.conjStarAlgEquiv y ∈ M ↔ y ∈ M' := by
  rw [← hM, ← e.symm_conjStarAlgEquiv, StarAlgEquiv.apply_symm_apply]

/-- Corresponding algebras have corresponding commutants. -/
theorem conj_mem_commutant_iff (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M)
    (x : H →L[ℂ] H) : e.conjStarAlgEquiv x ∈ M'.commutant ↔ x ∈ M.commutant := by
  simp only [mem_commutant_iff]
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · exact EquivLike.injective e.conjStarAlgEquiv
      (by rw [map_mul, map_mul, h _ ((hM g).2 hg)])
  · obtain ⟨g, rfl⟩ := EquivLike.surjective e.conjStarAlgEquiv g
    rw [← map_mul, ← map_mul, h g ((hM g).1 hg)]

/-- Inclusions are carried along. -/
theorem conj_le (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M)
    (hN : ∀ x, e.conjStarAlgEquiv x ∈ N' ↔ x ∈ N) (h : N ≤ M) : N' ≤ M' := fun y hy => by
  obtain ⟨x, rfl⟩ := EquivLike.surjective e.conjStarAlgEquiv y
  exact (hM x).2 (h ((hN x).1 hy))

/-- An algebra that corresponds to a factor is a factor. -/
theorem IsFactorB.conj (h : M.IsFactorB) (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M) :
    M'.IsFactorB := fun z hz hz' => by
  obtain ⟨x, rfl⟩ := EquivLike.surjective e.conjStarAlgEquiv z
  obtain ⟨c, rfl⟩ := h x ((hM x).1 hz) ((conj_mem_commutant_iff hM x).1 hz')
  exact ⟨c, by rw [map_smul, map_one]⟩

/-- A trace gives a trace of the corresponding algebra. -/
theorem IsTrace.conj {τ : (H →L[ℂ] H) → ℂ} (h : M.IsTrace τ)
    (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M) :
    M'.IsTrace fun y => τ (e.symm.conjStarAlgEquiv y) := by
  obtain ⟨⟨ξ, hξ, hτ⟩, h1, hc, hf⟩ := h
  have hmem := fun {y} => (conj_symm_mem_iff hM y).2
  refine ⟨⟨fun n => e (ξ n), by simpa using hξ, fun y hy => ?_⟩, by simp [h1],
    fun x hx y hy => by simpa using hc _ (hmem hx) _ (hmem hy), fun x hx h0 => ?_⟩
  · refine (hτ _ (hmem hy)).trans (tsum_congr fun n => ?_)
    conv_rhs => rw [← e.conjStarAlgEquiv.apply_symm_apply y]
    rw [e.inner_conjStarAlgEquiv_apply, e.symm_conjStarAlgEquiv]
  · refine EquivLike.injective e.symm.conjStarAlgEquiv ?_
    rw [map_zero]
    exact hf _ (hmem hx) (by rwa [← map_star, ← map_mul])

/-- An algebra that corresponds to a factor of type II₁ is one. -/
theorem IsIIOneFactor.conj (h : M.IsIIOneFactor)
    (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M) : M'.IsIIOneFactor := by
  obtain ⟨hf, hd, τ, hτ⟩ := h
  refine ⟨hf.conj hM, fun hfin => hd ?_, _, hτ.conj hM⟩
  let L : M.toStarSubalgebra →ₗ[ℂ] M'.toStarSubalgebra :=
    { toFun := fun x => ⟨e.conjStarAlgEquiv x, (hM x).2 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add e.conjStarAlgEquiv (x : H →L[ℂ] H) y)
      map_smul' := fun c x => Subtype.ext (map_smul e.conjStarAlgEquiv c (x : H →L[ℂ] H)) }
  exact FiniteDimensional.of_injective L fun x y hxy =>
    Subtype.ext (EquivLike.injective e.conjStarAlgEquiv (congrArg Subtype.val hxy))

/-- An algebra that corresponds to a hyperfinite one is hyperfinite. -/
theorem IsHyperfiniteB.conj (h : M.IsHyperfiniteB)
    (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M) : M'.IsHyperfiniteB := by
  obtain ⟨A, hA, hfin, hcl⟩ := h
  let Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K) := e.conjStarAlgEquiv
  refine ⟨fun n => (A n).map Φ, fun m n hmn => StarSubalgebra.map_mono (hA hmn), fun n => ?_, ?_⟩
  · have := hfin n
    let L : A n →ₗ[ℂ] (A n).map Φ :=
      { toFun := fun x => ⟨Φ x, x, x.2, rfl⟩
        map_add' := fun x y => Subtype.ext (map_add Φ (x : H →L[ℂ] H) y)
        map_smul' := fun c x => Subtype.ext (map_smul Φ c (x : H →L[ℂ] H)) }
    refine Module.Finite.of_surjective L ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · have hM' : (M' : Set (K →L[ℂ] K)) = e.conjStarAlgEquiv '' M := by
      ext y
      obtain ⟨x, rfl⟩ := EquivLike.surjective e.conjStarAlgEquiv y
      simp [hM, (EquivLike.injective e.conjStarAlgEquiv).mem_set_image]
    have hU : (⋃ n, ((A n).map Φ : Set (K →L[ℂ] K))) =
        e.conjStarAlgEquiv '' ⋃ n, (A n : Set (H →L[ℂ] H)) := by
      simp only [StarSubalgebra.coe_map, Set.image_iUnion]
      rfl
    have hcomm : ∀ S : Set (H →L[ℂ] H),
        ContinuousLinearMapWOT.ofCLM '' (e.conjStarAlgEquiv '' S) =
          e.conjWOT '' (ContinuousLinearMapWOT.ofCLM '' S) := fun S => by
      simp only [Set.image_image]
      rfl
    rw [hU, hM', hcomm, hcomm, hcl, Homeomorph.image_closure]

/-- A dual basis of an inclusion gives one of the corresponding inclusion. -/
theorem IsDualBasis.conj {n : ℕ} {b : Fin n → H →L[ℂ] H}
    {f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H} (h : IsDualBasis N M b f)
    (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M)
    (hN : ∀ x, e.conjStarAlgEquiv x ∈ N' ↔ x ∈ N) :
    IsDualBasis N' M' (fun i => e.conjStarAlgEquiv (b i))
      fun i y => e.conjStarAlgEquiv (f i (e.symm.conjStarAlgEquiv y)) := by
  obtain ⟨hb, hf, hadd, hlin, hsum⟩ := h
  have hmM := fun {y} => (conj_symm_mem_iff hM y).2
  have hmN := fun {y} => (conj_symm_mem_iff hN y).2
  have hΦ : ∀ y, e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv y) = y := fun y => by
    rw [← e.symm_conjStarAlgEquiv, StarAlgEquiv.apply_symm_apply]
  refine ⟨fun i => (hM _).2 (hb i), fun i y hy => (hN _).2 (hf i _ (hmM hy)),
    fun i x hx y hy => ?_, fun i a ha x hx => ?_, fun x hx => ?_⟩
  · simp only [map_add, hadd i _ (hmM hx) _ (hmM hy)]
  · simp only [map_mul, hlin i _ (hmN ha) _ (hmM hx), hΦ]
  · simp only [← map_mul, ← map_sum, hsum _ (hmM hx), hΦ]

/-- One half of the invariance of the index. -/
theorem jonesIndex_conj_le (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M)
    (hN : ∀ x, e.conjStarAlgEquiv x ∈ N' ↔ x ∈ N) : jonesIndex N' M' ≤ jonesIndex N M := by
  unfold jonesIndex
  refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ =>
    le_iInf fun hbf => le_iInf fun hτ => ?_
  refine iInf_le_of_le n (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le _
    (iInf_le_of_le (hbf.conj hM hN) (iInf_le_of_le (hτ.conj hN) (le_of_eq ?_))))))
  have hΦ : ∀ x, e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv x) = x := fun x => by
    rw [← e.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  simp only [hΦ]

/-- **The index of an inclusion is carried along by a unitary.** -/
theorem jonesIndex_conj (hM : ∀ x, e.conjStarAlgEquiv x ∈ M' ↔ x ∈ M)
    (hN : ∀ x, e.conjStarAlgEquiv x ∈ N' ↔ x ∈ N) : jonesIndex N' M' = jonesIndex N M :=
  le_antisymm (jonesIndex_conj_le hM hN)
    (jonesIndex_conj_le (e := e.symm) (fun x => conj_symm_mem_iff hM x)
      fun x => conj_symm_mem_iff hN x)

end VonNeumannAlgebra
