import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.DisjointSupports
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Extend
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Fourier
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.MatrixUnits
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The standard λ-lattice of the cyclic group of order five is unique

A standard λ-lattice of index five with trivial `A 0 1` and commutative five-dimensional `A 0 2`
has `A 0 3` equal to five-by-five matrices indexed by `ℤ/5`, with `A 0 2` the diagonal and `A 1 3`
the matrices invariant under translation. Two of them are isomorphic.

## Main results

* `SmallIndexSubfactors.exists_coordinates_zmod`: the coordinates.
* `SmallIndexSubfactors.isomorphic_of_five_atoms`: uniqueness.
-/

open Module Matrix
open scoped ComplexOrder

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- A trivial one-step algebra is followed by a trivial one one step down. -/
theorem alg_succ_succ_eq_bot {i : ℕ} (h : L.alg i (i + 1) = ⊥) :
    L.alg (i + 1) (i + 2) = ⊥ := by
  refine StarSubalgebra.toSubalgebra_injective ?_
  rw [StarSubalgebra.bot_toSubalgebra]
  refine Subalgebra.eq_bot_of_finrank_one ?_
  change finrank ℂ (L.alg (i + 1) (i + 2)) = 1
  rw [← L.finrank_alg_succ i (i + 1) (by omega), h]
  change finrank ℂ (⊥ : StarSubalgebra ℂ 𝔄).toSubalgebra = 1
  have : Nontrivial 𝔄 := ⟨⟨1, 0, fun h10 =>
    one_ne_zero (α := ℂ) (by rw [← L.tr_one, h10, map_zero])⟩⟩
  rw [StarSubalgebra.bot_toSubalgebra, Subalgebra.finrank_bot]

/-- Where `A (i + 1) (i + 2)` is trivial, `e (i + 2)` commutes with `A (i + 1) (i + 3)`. -/
theorem mul_e_comm_of_eq_bot {i : ℕ} (h : L.alg (i + 1) (i + 2) = ⊥) {x : 𝔄}
    (hx : x ∈ L.alg (i + 1) (i + 3)) : x * L.e (i + 2) = L.e (i + 2) * x := by
  have he := L.e_isStarProjection (i + 2) (by omega)
  have hscal : ∀ z ∈ L.alg (i + 1) (i + 3), ∃ c : ℂ, z * L.e (i + 2) = c • L.e (i + 2) := by
    intro z hz
    obtain ⟨a, ha, hae⟩ := L.exists_mem_mul_e_eq (j := i + 2) (by omega) hz
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 (h ▸ ha)
    exact ⟨c, by rw [← hae, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  obtain ⟨c, hc⟩ := hscal x hx
  obtain ⟨c', hc'⟩ := hscal _ (star_mem hx)
  have hl : L.e (i + 2) * x = star c' • L.e (i + 2) := by
    have := congrArg star hc'
    rwa [star_mul, star_star, he.isSelfAdjoint.star_eq, star_smul,
      he.isSelfAdjoint.star_eq] at this
  have h1 : c • L.e (i + 2) = star c' • L.e (i + 2) := by
    calc c • L.e (i + 2) = L.e (i + 2) * (x * L.e (i + 2)) := by
          rw [hc, mul_smul_comm, he.isIdempotentElem.eq]
      _ = star c' • L.e (i + 2) := by
          rw [← mul_assoc, hl, smul_mul_assoc, he.isIdempotentElem.eq]
  rw [hc, hl, h1]

/-- The trace form reads off one entry. -/
theorem trace_star_mul_diagonal (M N : Matrix (Fin 5) (Fin 5) ℂ) (g h : Fin 5) :
    (star M * diagonal (Pi.single g 1) * N * diagonal (Pi.single h 1)).trace =
      star (M g h) * N g h := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, Matrix.star_apply,
    mul_assoc]

/-- **Coordinates.** The first levels of a standard λ-lattice of index five with trivial `A 0 1`
and commutative five-dimensional `A 0 2`. -/
theorem exists_coordinates_zmod (hst : L.IsStandard) (hd : L.modulus ^ 2 = 5)
    (h1 : L.alg 0 1 = ⊥) (hcomm : ∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * y = y * x)
    (hdim : finrank ℂ (L.alg 0 2) = 5) :
    ∃ ι : Matrix (ZMod 5) (ZMod 5) ℂ →⋆ₐ[ℂ] 𝔄, Function.Injective ι ∧
      (∀ x, x ∈ L.alg 0 3 ↔ ∃ M, ι M = x) ∧
      (∀ M, ι M ∈ L.alg 0 2 ↔ ∃ v, diagonal v = M) ∧
      (∀ M, ι M ∈ L.alg 1 3 ↔ ∀ a b k, M (a + k) (b + k) = M a b) ∧
      ι (diagonal (Pi.single 0 1)) = L.e 1 ∧ ι (of fun _ _ => (5 : ℂ)⁻¹) = L.e 2 ∧
      ∀ M, L.tr (ι M) = (5 : ℂ)⁻¹ * M.trace := by
  classical
  obtain ⟨ι, hrange, hdiag, he2, htr⟩ := exists_matrixUnits (i := 0) hd h1 hcomm hdim
  have hinj : Function.Injective ι := fun M N hMN => by
    have h0 : (star (M - N) * (M - N)).trace = 0 := by
      have := htr (star (M - N) * (M - N))
      rw [map_mul, map_sub, hMN, sub_self, mul_zero, map_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_left (inv_ne_zero (by norm_num))
    exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h0)
  -- the first Jones projection is one diagonal entry
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, ι (diagonal (Pi.single g₀ 1)) = L.e 1 := by
    obtain ⟨v, hv⟩ := (hdiag _).1 (L.e_mem 1 le_rfl)
    have h01 : ∀ g, v g = 0 ∨ v g = 1 := fun g => by
      have hvv : diagonal v * diagonal v = diagonal v :=
        hinj (by rw [map_mul, hv, (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq])
      rw [diagonal_mul_diagonal] at hvv
      have := congrFun (diagonal_injective hvv) g
      rcases eq_or_ne (v g) 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (this.trans (mul_one _).symm))
    have hsum : ((Finset.univ.filter fun g => v g = 1).card : ℂ) = 1 := by
      have := htr (diagonal v)
      rw [hv, L.tr_e le_rfl, inv_modulus_sq_eq_five hd, trace_diagonal] at this
      rw [← Finset.sum_boole]
      refine (Finset.sum_congr rfl fun g _ => ?_).trans
        (mul_left_cancel₀ (inv_ne_zero (by norm_num : (5 : ℂ) ≠ 0))
          ((mul_one _).trans this)).symm
      rcases h01 g with h | h <;> simp [h]
    obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 (Nat.cast_eq_one.1 hsum)
    refine ⟨g₀, ?_⟩
    rw [← hv]
    congr 2
    funext g
    have hg := Finset.ext_iff.1 hg₀ g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hg
    rcases eq_or_ne g g₀ with rfl | hne
    · rw [Pi.single_eq_same, hg.2 rfl]
    · rw [Pi.single_eq_of_ne hne, ((h01 g).resolve_right fun h => hne (hg.1 h))]
  -- the algebra `A 1 3`
  let A : Subalgebra ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
    ((L.alg 1 3).comap ι).toSubalgebra
  have hA : ∀ M, M ∈ A ↔ ι M ∈ L.alg 1 3 := fun _ => Iff.rfl
  have hconst : (of fun _ _ : Fin 5 => (5 : ℂ)⁻¹) = (5 : ℂ)⁻¹ • of fun _ _ => (1 : ℂ) := by
    ext g h; simp
  have := L.alg_finite 2 4
  have hcomm24 : ∀ x ∈ L.alg 2 4, ∀ y ∈ L.alg 2 4, x * y = y * x := fun x hx y hy => by
    obtain ⟨x', hx', rfl⟩ := exists_shift_eq hx
    obtain ⟨y', hy', rfl⟩ := exists_shift_eq hy
    rw [← shift_mul, ← shift_mul, hcomm x' hx' y' hy']
  have hdim24 : finrank ℂ (L.alg 2 4) = 5 := by
    rw [← L.finrank_alg_succ 1 3 (by omega), ← L.finrank_alg_succ 0 2 (by omega), hdim]
  obtain ⟨y, hy, hyorth, -, hyspan⟩ := exists_atoms L (L.alg 2 4) hcomm24 hdim24
  choose x hx hxe using fun k => exists_mul_asc_eq_mul_e (L := L) 0 (k := 2) (by omega) (hy k).1
  have hx03 : ∀ k, x k ∈ L.alg 0 3 := fun k => L.alg_mono _ _ _ _ (by omega) le_rfl (hx k)
  choose η hη using fun k => (hrange _).1 (hx03 k)
  obtain ⟨e, he0, he⟩ := exists_equiv_zmod_of_disjoint_supports (A := A) η
    (fun k => (hA _).2 (by rw [hη]; exact hx k))
    (fun M hM => by
      obtain ⟨z, hz, hze⟩ := exists_mul_e_eq_mul_asc (L := L) 0 (k := 2) (by omega) ((hA M).1 hM)
      obtain ⟨v, rfl⟩ := hyspan z hz
      refine ⟨v, hinj (sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (i := 1) (j := 3) (by omega)
        (sub_mem ((hA M).1 hM) ?_) ?_))⟩
      · rw [map_sum]
        exact sum_mem fun k _ => by
          rw [map_smul, hη]; exact (L.alg 1 3).smul_mem (hx k) _
      · rw [sub_mul, map_sum, ← hze, Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
        exact Finset.sum_congr rfl fun k _ => by
          rw [map_smul, hη, smul_mul_assoc, smul_mul_assoc, hxe])
    (fun k hk => (hy k).2.2.1 (eq_of_mul_asc_eq (L := L) (i := 1) (m := 1) (n := 4) (hy k).1
      (zero_mem _) (by rw [zero_mul, hxe, ← hη, hk, map_zero, zero_mul])))
    (fun k l g h hkl => by
      have hp := (hdiag _).2 ⟨Pi.single g 1, rfl⟩
      have hq := (hdiag _).2 ⟨Pi.single h 1, rfl⟩
      have h0 := cond_star_mul_mul_eq_zero hst 0 (k := 2) (by omega) hp (hy k).1 (hx k) (hx l)
        (hxe k) (hxe l) (by rw [(hy k).2.1.isSelfAdjoint.star_eq, hyorth k l hkl])
      have h2 := L.tr_cond_mul 0 2 (star (x k) * ι (diagonal (Pi.single g 1)) * x l) _ hq
      rw [h0, zero_mul, map_zero, ← hη k, ← hη l, ← map_star, ← map_mul, ← map_mul, ← map_mul,
        htr, trace_star_mul_diagonal, eq_comm, mul_eq_zero, mul_eq_zero, star_eq_zero] at h2
      exact h2.resolve_left (inv_ne_zero (by norm_num)))
    (by
      have h5 : (of fun _ _ : Fin 5 => (1 : ℂ)) = (5 : ℂ) • of fun _ _ => (5 : ℂ)⁻¹ := by
        ext g h; simp
      rw [h5]
      exact A.smul_mem ((hA _).2 (by rw [he2]; exact L.e_mem 2 (by omega))) _)
    (fun M hM => by
      have hh := mul_e_comm_of_eq_bot (i := 0) (alg_succ_succ_eq_bot h1) ((hA M).1 hM)
      rw [← he2, ← map_mul, ← map_mul, hconst, mul_smul_comm, smul_mul_assoc] at hh
      exact smul_right_injective _ (inv_ne_zero (by norm_num : (5 : ℂ) ≠ 0)) (hinj hh))
    g₀
  let R : Matrix (ZMod 5) (ZMod 5) ℂ →⋆ₐ[ℂ] Matrix (Fin 5) (Fin 5) ℂ :=
    { (reindexAlgEquiv ℂ ℂ e).toAlgHom with
      map_star' := fun M => (conjTranspose_submatrix M e.symm e.symm).symm }
  have hR : ∀ M g h, R M g h = M (e.symm g) (e.symm h) := fun _ _ _ => rfl
  have hRsurj : ∀ N, ∃ M, R M = N := fun N =>
    ⟨N.submatrix e e, by ext g h; simp [hR]⟩
  have hRdiag : ∀ v, R (diagonal v) = diagonal (v ∘ e.symm) := fun v =>
    submatrix_diagonal_equiv v e.symm
  have hRinj : Function.Injective R := (reindexAlgEquiv ℂ ℂ e).injective
  refine ⟨ι.comp R, hinj.comp hRinj, fun z => ⟨fun hz => ?_, ?_⟩, fun M => ⟨fun hM => ?_, ?_⟩,
    fun M => ?_, ?_, ?_, fun M => ?_⟩
  · obtain ⟨N, rfl⟩ := (hrange z).1 hz
    obtain ⟨M, rfl⟩ := hRsurj N
    exact ⟨M, rfl⟩
  · rintro ⟨M, rfl⟩
    exact (hrange _).2 ⟨_, rfl⟩
  · obtain ⟨v, hv⟩ := (hdiag _).1 hM
    refine ⟨v ∘ e, hRinj (Eq.trans ?_ (hinj hv))⟩
    rw [hRdiag]
    congr 1
    funext g
    simp
  · rintro ⟨v, rfl⟩
    exact (hdiag _).2 ⟨_, congrArg ι (hRdiag v).symm⟩
  · rw [StarAlgHom.comp_apply, ← hA, he]
    simp only [hR, Equiv.symm_apply_apply]
  · rw [StarAlgHom.comp_apply, ← hg₀, hRdiag]
    congr 2
    funext g
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq, he0]
  · rw [StarAlgHom.comp_apply, ← he2]
    rfl
  · rw [StarAlgHom.comp_apply, htr]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, hR]
    exact e.symm.sum_comp fun a => M a a

/-- Both rows are generated by the Jones projections from the level three on. -/
theorem alg_le_adjoin_of_five_atoms (hK : L.modulus ^ 2 = 5) (hK1 : L.alg 0 1 = ⊥)
    (hKc : ∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * y = y * x) (hKd : finrank ℂ (L.alg 0 2) = 5)
    {κ : Matrix (ZMod 5) (ZMod 5) ℂ →⋆ₐ[ℂ] 𝔄} (hKr : ∀ x, x ∈ L.alg 0 3 ↔ ∃ M, κ M = x)
    (hKci : ∀ M, κ M ∈ L.alg 1 3 ↔ ∀ a b k, M (a + k) (b + k) = M a b) {i : ℕ} (hi : i ≤ 1)
    {k : ℕ} (hk : 3 ≤ k) :
    L.alg i (k + 1) ≤ StarAlgebra.adjoin ℂ (insert (L.e k) (L.alg i k : Set 𝔄)) := by
  interval_cases i
  · exact alg_le_adjoin_of_one_mem_span (i := 0) (k := 2) (by omega)
      (one_mem_span_of_matrixUnits hK hK1 hKc hKd) (by omega)
  refine alg_le_adjoin_of_one_mem_span (i := 1) (k := 3) (by omega)
    (one_mem_span_of_matrixUnits (i := 1) hK (alg_succ_succ_eq_bot hK1) (fun x hx y hy => ?_) ?_)
    hk
  · obtain ⟨M, rfl⟩ := (hKr x).1 (L.alg_mono _ _ _ _ (by omega) le_rfl hx)
    obtain ⟨N, rfl⟩ := (hKr y).1 (L.alg_mono _ _ _ _ (by omega) le_rfl hy)
    rw [← map_mul, ← map_mul]
    congr 1
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv ((Equiv.subLeft (a + b))) _ _ fun c => ?_
    rw [Equiv.subLeft_apply, mul_comm]
    congr 1
    · rw [← (hKci N).1 hy c b (a - c), add_sub_cancel, show b + (a - c) = a + b - c by ring]
    · rw [← (hKci M).1 hx a c (b - c), add_sub_cancel, show a + (b - c) = a + b - c by ring]
  · rw [← L.finrank_alg_succ 0 2 (by omega), hKd]

/-- **Uniqueness for the cyclic pair.** Two standard λ-lattices of index five with trivial
`A 0 1` and commutative five-dimensional `A 0 2` are isomorphic. -/
theorem isomorphic_of_five_atoms (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus ^ 2 = 5) (hd' : L'.modulus ^ 2 = 5)
    (h1 : L.alg 0 1 = ⊥) (h1' : L'.alg 0 1 = ⊥)
    (hcomm : ∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * y = y * x)
    (hcomm' : ∀ x ∈ L'.alg 0 2, ∀ y ∈ L'.alg 0 2, x * y = y * x)
    (hdim : finrank ℂ (L.alg 0 2) = 5) (hdim' : finrank ℂ (L'.alg 0 2) = 5) :
    L.Isomorphic L' := by
  obtain ⟨ι, hi, hr, hdg, hci, he1, he2, htr⟩ := exists_coordinates_zmod hst hd h1 hcomm hdim
  obtain ⟨ι', hi', hr', hdg', hci', he1', he2', htr'⟩ :=
    exists_coordinates_zmod hst' hd' h1' hcomm' hdim'
  have hmod : L.modulus = L'.modulus :=
    (sq_eq_sq₀ L.modulus_pos.le L'.modulus_pos.le).1 (hd.trans hd'.symm)
  refine isomorphic_of_pairing_of_generated hmod (n := 2) (by omega) (ι.prod ι').range
    ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
    (fun i hi k hk => alg_le_adjoin_of_five_atoms hd h1 hcomm hdim hr hci hi hk)
    (fun i hi k hk => alg_le_adjoin_of_five_atoms hd' h1' hcomm' hdim' hr' hci' hi hk)
  · rintro _ ⟨M, rfl⟩
    exact ⟨(hr _).2 ⟨M, rfl⟩, (hr' _).2 ⟨M, rfl⟩⟩
  · rintro _ ⟨M, rfl⟩
    exact (htr M).trans (htr' M).symm
  · intro a ha
    obtain ⟨M, rfl⟩ := (hr a).1 ha
    exact ⟨_, ⟨M, rfl⟩, rfl⟩
  · intro b hb
    obtain ⟨M, rfl⟩ := (hr' b).1 hb
    exact ⟨_, ⟨M, rfl⟩, rfl⟩
  · intro m hm hm'
    interval_cases m
    · exact ⟨_, Prod.ext he1 he1'⟩
    · exact ⟨_, Prod.ext he2 he2'⟩
  rintro i hile j hj _ ⟨M, rfl⟩
  change ι M ∈ L.alg i j ↔ ι' M ∈ L'.alg i j
  have hbot : L.alg i j = ⊥ → L'.alg i j = ⊥ → (ι M ∈ L.alg i j ↔ ι' M ∈ L'.alg i j) := by
    intro hb hb'
    rw [hb, hb', StarSubalgebra.mem_bot, StarSubalgebra.mem_bot]
    constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, ?_⟩
    · rw [hi ((AlgHomClass.commutes ι c).trans hc) |>.symm, AlgHomClass.commutes]
    · rw [hi' ((AlgHomClass.commutes ι' c).trans hc) |>.symm, AlgHomClass.commutes]
  interval_cases i <;> interval_cases j
  · exact hbot (L.alg_eq_bot 0 0 le_rfl) (L'.alg_eq_bot 0 0 le_rfl)
  · exact hbot h1 h1'
  · exact (hdg M).trans (hdg' M).symm
  · exact iff_of_true ((hr _).2 ⟨M, rfl⟩) ((hr' _).2 ⟨M, rfl⟩)
  · exact hbot (L.alg_eq_bot 1 0 (by omega)) (L'.alg_eq_bot 1 0 (by omega))
  · exact hbot (L.alg_eq_bot 1 1 le_rfl) (L'.alg_eq_bot 1 1 le_rfl)
  · exact hbot (alg_succ_succ_eq_bot h1) (alg_succ_succ_eq_bot h1')
  · exact (hci M).trans (hci' M).symm

end SmallIndexSubfactors
