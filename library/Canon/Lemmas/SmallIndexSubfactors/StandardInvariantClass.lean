import Canon.Subfactor.StandardInvariantClass
import Canon.Subfactor.Extremal
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Lemmas.Subfactor.TowerLatticeIso
import Canon.Lemmas.Subfactor.TowerLatticeProperties
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Lemmas.LambdaLattice.Dual

/-!
# Working with classes of standard invariants

The facts about standard invariants that the classification of subfactors of small index uses:
two standard invariants of one inclusion are isomorphic, and the index, irreducibility and being
Temperley–Lieb–Jones are read from them. So they pass along isomorphisms of standard invariants
and to duals. Existence, and with it extremality, is in
`Canon/Subfactor/SmallIndex/Proofs/StandardInvariant.lean`.

## Main results

* `SmallIndexSubfactors.standardInvariant_isomorphic`: uniqueness.
* `SmallIndexSubfactors.haveIsomorphic_symm`, `haveIsomorphic_trans`, `haveDual_congr`,
  `haveDual_unique`.
* `SmallIndexSubfactors.isExtremal_of_isIrreducible`, and the passage of irreducibility and of
  being Temperley–Lieb–Jones to duals.
-/

open Module
open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

universe u v w x

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {R S : VonNeumannAlgebra L}

open Subfactor

/-! ### One inclusion -/

section

variable {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}

/-- An inclusion with a standard invariant is one of factors of type II₁ of finite index. -/
theorem isIIOneFactor_of_standardInvariant (h : IsStandardInvariant N M G) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := h
  exact ⟨hT.isIIOneFactor_fst, hT.isIIOneFactor_snd, hT.le, hT.index_ne_top⟩

/-- Standard invariants of conjugate inclusions are isomorphic. -/
theorem standardInvariant_isomorphic_of_conjugate
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ y : M.toStarSubalgebra, (θ y : K →L[ℂ] K) ∈ P ↔ (y : H →L[ℂ] H) ∈ N)
    (h : IsStandardInvariant N M G) (h' : IsStandardInvariant P Q G') : G.Isomorphic G' := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hJ, φ, hφ⟩ := h
  obtain ⟨-, B', _, _, _, _, T', e', tr', hJ', φ', hφ'⟩ := h'
  exact Tower.isomorphic_of_realisations (hJ.of_starAlgEquiv hJ'.isIIOneFactor_fst
    hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top θ hθ) hJ' φ hφ φ' hφ'

/-- Any two standard invariants of one inclusion are isomorphic. -/
theorem standardInvariant_isomorphic (h : IsStandardInvariant N M G)
    (h' : IsStandardInvariant N M G') : G.Isomorphic G' :=
  standardInvariant_isomorphic_of_conjugate (StarAlgEquiv.refl ℂ _) (fun _ => Iff.rfl) h h'

/-- A λ-lattice isomorphic to a Temperley–Lieb–Jones one is Temperley–Lieb–Jones. -/
theorem isTemperleyLiebJones_of_isomorphic (e : G.Isomorphic G') (hT : G.IsTemperleyLiebJones) :
    G'.IsTemperleyLiebJones := by
  obtain ⟨φ, hφ, he, -, -⟩ := e
  intro i j
  have himage : (G.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) = G'.alg i j := by
    ext y
    refine ⟨?_, fun hy => ⟨φ.symm y, (hφ i j _).2 (by simpa using hy), by simp⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hφ i j z).1 hz
  rw [← himage, hT i j, StarAlgHom.map_adjoin]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨k, h₁, h₂, rfl⟩, rfl⟩
    exact ⟨k, h₁, h₂, he k⟩
  · rintro ⟨k, h₁, h₂, rfl⟩
    exact ⟨G.e k, ⟨k, h₁, h₂, rfl⟩, he k⟩

/-- The index is the square of the modulus of the standard invariant. -/
theorem jonesIndex_eq_modulus_sq (h : IsStandardInvariant N M G) :
    jonesIndex N M = ENNReal.ofReal (G.modulus ^ 2) := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, -, hφe, hφR, -⟩ := h
  have he : G.e 1 ∈ G.alg 0 2 := G.e_mem 1 le_rfl
  have h1 := hφR 0 1 ⟨G.e 1, he⟩ 1 (one_mem _)
  rw [mul_one, mul_one, G.condR_e 0 1 le_rfl ⟨G.e 1, he⟩ rfl, map_smul, map_one, hφe 1] at h1
  have h2 : (tr (e 1)).re = (G.modulus⁻¹) ^ 2 := by
    rw [← h1, SetLike.val_smul, OneMemClass.coe_one, map_smul, hT.isAlgebraic.tr_one,
      smul_eq_mul, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hT.jonesIndex_eq, h2, inv_pow, inv_inv]

/-- An inclusion is irreducible exactly when the algebra `A 0 1` of its standard invariant is the
scalars. -/
theorem isIrreducible_iff (h : IsStandardInvariant N M G) :
    IsIrreducible N M ↔ G.alg 0 1 = ⊥ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, -⟩ := h
  obtain ⟨ι, hι, -⟩ := hT.exists_equiv
  have hle := hT.le
  constructor
  · rintro ⟨-, hirr⟩
    refine le_antisymm (fun y hy => ?_) bot_le
    have hy' := (Tower.mem_relativeCommutant_iff).1 ((hφ 0 1 y).1 hy)
    obtain ⟨m, hm⟩ := ι.surjective ⟨(φ y : B), hy'.1⟩
    have hm' : (ι m : B) = φ y := congrArg Subtype.val hm
    obtain ⟨c, hc⟩ := hirr m m.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun s hs => by
      have h3 := hy'.2 _ ((hι ⟨s, hle hs⟩).2 hs)
      rw [← hm'] at h3
      have h4 : ι (⟨s, hle hs⟩ * m) = ι (m * ⟨s, hle hs⟩) :=
        Subtype.ext (by rw [map_mul, map_mul]; exact h3)
      exact congrArg Subtype.val (ι.injective h4))
    have h5 : m = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
    have h6 : φ y = φ (c • (1 : 𝔄)) := Subtype.ext (by
      rw [← hm', h5, map_smul, map_one, map_smul, map_one]
      rfl)
    rw [StarSubalgebra.mem_bot]
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact (φ.injective h6).symm⟩
  · refine fun hbot => ⟨hle, fun m hm hmN => ?_⟩
    have hrel : (ι ⟨m, hm⟩ : B) ∈ relativeCommutant (T 0) (T 1) := by
      refine (Tower.mem_relativeCommutant_iff).2 ⟨(ι ⟨m, hm⟩).2, fun s hs => ?_⟩
      have hs1 : s ∈ T 1 := hT.isAlgebraic.mono_le (Nat.zero_le 1) hs
      obtain ⟨n, hn⟩ := ι.surjective ⟨s, hs1⟩
      have hn' : (ι n : B) = s := congrArg Subtype.val hn
      have hnN : (n : H →L[ℂ] H) ∈ N := (hι n).1 (hn' ▸ hs)
      have h4 : n * ⟨m, hm⟩ = (⟨m, hm⟩ : M.toStarSubalgebra) * n :=
        Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hmN _ hnN)
      have h5 := congrArg (fun z => (ι z : B)) h4
      rw [map_mul, map_mul] at h5
      rw [← hn']
      exact h5
    have hU : (ι ⟨m, hm⟩ : B) ∈
        (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) :=
      le_iSup (fun j => relativeCommutant (T 0) (T j)) 1 hrel
    obtain ⟨y, hy⟩ := φ.surjective ⟨_, hU⟩
    have hy' : (φ y : B) = ι ⟨m, hm⟩ := congrArg Subtype.val hy
    have hmem : y ∈ G.alg 0 1 := (hφ 0 1 y).2 (hy' ▸ hrel)
    rw [hbot, StarSubalgebra.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have h6 : ι ⟨m, hm⟩ = ι (c • (1 : M.toStarSubalgebra)) := Subtype.ext (by
      rw [← hy', ← hc, Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one]
      rfl)
    exact congrArg Subtype.val (ι.injective h6)

end

/-- An irreducible inclusion of factors of type II₁ of finite index is extremal. -/
theorem isExtremal_of_isIrreducible (h : IsIrreducible N M) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hfin : jonesIndex N M ≠ ⊤) : IsExtremal N M := by
  refine ⟨hN, hM, h.1, hfin, fun τ E n b hτ _ _ y hy hyN => ?_⟩
  obtain ⟨c, rfl⟩ := h.2 y hy hyN
  rw [hτ.map_smul c (one_mem M), hτ.map_one, mul_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, mul_one, smul_mul_assoc]

/-! ### Isomorphic standard invariants -/

/-- Having isomorphic standard invariants is symmetric. -/
theorem haveIsomorphic_symm (h : HaveIsomorphicStandardInvariants N M P Q) :
    HaveIsomorphicStandardInvariants P Q N M := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', e⟩ := h
  exact ⟨𝔅, 𝔄, j₁, j₂, j₃, j₄, i₁, i₂, i₃, i₄, G', G, hG', hG, e.symm⟩

/-- Having isomorphic standard invariants is transitive. -/
theorem haveIsomorphic_trans (h : HaveIsomorphicStandardInvariants N M P Q)
    (h' : HaveIsomorphicStandardInvariants P Q R S) :
    HaveIsomorphicStandardInvariants N M R S := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, e⟩ := h
  obtain ⟨ℭ, 𝔇, k₁, k₂, k₃, k₄, l₁, l₂, l₃, l₄, G₃, G₄, h₃, h₄, e'⟩ := h'
  exact ⟨𝔄, 𝔇, i₁, i₂, i₃, i₄, l₁, l₂, l₃, l₄, G₁, G₄, h₁, h₄,
    e.trans ((standardInvariant_isomorphic h₂ h₃).trans e')⟩

/-- Inclusions with isomorphic standard invariants have the same index. -/
theorem jonesIndex_congr (h : HaveIsomorphicStandardInvariants N M P Q) :
    jonesIndex N M = jonesIndex P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', e⟩ := h
  rw [jonesIndex_eq_modulus_sq hG, jonesIndex_eq_modulus_sq hG', e.modulus_eq]

/-- A Temperley–Lieb–Jones inclusion is irreducible. -/
theorem isIrreducible_of_isTemperleyLiebJones (hT : IsTemperleyLiebJones N M) :
    IsIrreducible N M := by
  obtain ⟨𝔄, _, _, _, _, G, hG, hT⟩ := hT
  refine (isIrreducible_iff hG).2 ((hT 0 1).trans ?_)
  exact le_antisymm (StarAlgebra.adjoin_le fun _ ⟨_, h₁, h₂, _⟩ => absurd h₂ (by omega)) bot_le

/-! ### Dual standard invariants -/

/-- Duality respects isomorphism of standard invariants on both sides. -/
theorem haveDual_congr {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] {P' Q' : VonNeumannAlgebra K'}
    (h : HaveDualStandardInvariants N M P Q) (hl : HaveIsomorphicStandardInvariants N M R S)
    (hr : HaveIsomorphicStandardInvariants P Q P' Q') :
    HaveDualStandardInvariants R S P' Q' := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', hd⟩ := h
  obtain ⟨_, 𝔄₂, _, _, _, _, k₁, k₂, k₃, k₄, G₁, G₂, h₁, h₂, e⟩ := hl
  obtain ⟨_, 𝔅₂, _, _, _, _, l₁, l₂, l₃, l₄, G₃, G₄, h₃, h₄, e'⟩ := hr
  exact ⟨𝔄₂, 𝔅₂, k₁, k₂, k₃, k₄, l₁, l₂, l₃, l₄, G₂, G₄, h₂, h₄,
    hd.congr ((standardInvariant_isomorphic hG h₁).trans e)
      ((standardInvariant_isomorphic hG' h₃).trans e')⟩

/-- Two duals of one inclusion have isomorphic standard invariants. -/
theorem haveDual_unique (h : HaveDualStandardInvariants N M P Q)
    (h' : HaveDualStandardInvariants N M R S) : HaveIsomorphicStandardInvariants P Q R S := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, hd⟩ := h
  obtain ⟨ℭ, 𝔇, k₁, k₂, k₃, k₄, l₁, l₂, l₃, l₄, G₃, G₄, h₃, h₄, hd'⟩ := h'
  exact ⟨𝔅, 𝔇, j₁, j₂, j₃, j₄, l₁, l₂, l₃, l₄, G₂, G₄, h₂, h₄,
    hd.isomorphic (hd'.congr (standardInvariant_isomorphic h₃ h₁) (.refl _))⟩

/-- The dual of a Temperley–Lieb–Jones inclusion is Temperley–Lieb–Jones. -/
theorem isTemperleyLiebJones_of_haveDual (h : HaveDualStandardInvariants N M P Q)
    (hT : IsTemperleyLiebJones N M) : IsTemperleyLiebJones P Q := by
  obtain ⟨ℭ, k₁, k₂, k₃, k₄, G₀, hG₀, hT⟩ := hT
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', hd⟩ := h
  obtain ⟨ψ, hψ, hmem, hsurj, he, -, -⟩ :=
    hd.congr (standardInvariant_isomorphic hG hG₀) (.refl _)
  refine ⟨𝔅, j₁, j₂, j₃, j₄, G', hG', fun i j => ?_⟩
  apply StarSubalgebra.map_injective hψ
  have himage : (G'.alg i j).map ψ = G₀.alg (i + 1) (j + 1) := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hmem i j z).1 hz
    · obtain ⟨z, rfl⟩ := hsurj i j y hy
      exact ⟨z, (hmem i j z).2 hy, rfl⟩
  rw [himage, hT (i + 1) (j + 1), StarAlgHom.map_adjoin]
  congr 1
  ext y
  constructor
  · rintro ⟨k, h₁, h₂, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨G'.e k, ⟨k, by omega, by omega, rfl⟩, he k (by omega)⟩
  · rintro ⟨z, ⟨k, h₁, h₂, rfl⟩, rfl⟩
    exact ⟨k + 1, by omega, by omega, he k (by omega)⟩

/-- The dual of an irreducible inclusion is irreducible. -/
theorem isIrreducible_of_haveDual (h : HaveDualStandardInvariants N M P Q)
    (hirr : IsIrreducible N M) : IsIrreducible P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', ψ, hψ, hmem, -⟩ := h
  have hbot : G.alg 1 2 = ⊥ := by
    have h1 := G.finrank_alg_succ 0 1 (Nat.zero_le 1)
    rw [(isIrreducible_iff hG).1 hirr] at h1
    have := G.alg_finite 1 2
    have h2 : finrank ℂ (G.alg 1 2).toSubalgebra = 1 := by
      refine h1.symm.trans ?_
      have := G.nontrivial
      exact Subalgebra.finrank_bot
    exact StarSubalgebra.toSubalgebra_injective (Subalgebra.eq_bot_of_finrank_one h2)
  refine (isIrreducible_iff hG').2 (le_antisymm (fun y hy => ?_) bot_le)
  have hy' : ψ y ∈ G.alg 1 2 := (hmem 0 1 y).1 hy
  rw [hbot, StarSubalgebra.mem_bot] at hy'
  obtain ⟨c, hc⟩ := hy'
  rw [StarSubalgebra.mem_bot]
  exact ⟨c, hψ (by rw [← hc, AlgHomClass.commutes])⟩

end SmallIndexSubfactors
