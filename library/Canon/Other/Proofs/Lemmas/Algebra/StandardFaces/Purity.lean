import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Purity of the standard faces

A domain with leading-term data is finite over a polynomial algebra in `dim` parameters, on which
the degree is the weighted degree, and the degree is spectral: it is additive against the
parameters. As the first parameter is supported on faces of full rank, every standard element
lies in such a face, and the transcendence degree is the dimension.

## Main results

* `Canon.StandardFaces.Data.exists_isFace_rank_eq_dim_mem`
* `Canon.StandardFaces.Data.trdeg_eq_dim`
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.StandardFaces.Data

variable {ι : Type*} [Finite ι] {S : Shape ι} {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  [IsDomain A] (D : Data S k A)

omit [IsDomain A] in
/-- Monomials times small members, written with polynomial coefficients of bounded degree. -/
lemma exists_eq_sum_aeval_mul {n : ℕ} {y : Fin n → A} {dy : Fin n → ℕ}
    (hy : ∀ i, D.deg (y i) ≤ dy i) {W M : ℕ} [Fintype {q : S.L // S.weight q < W}] {x : A}
    (hx : x ∈ D.monomialSpan y dy W ∅ M) :
    ∃ c : {q : S.L // S.weight q < W} → MvPolynomial (Fin n) k,
      x = ∑ q, aeval y (c q) * D.basis q.1 ∧
      ∀ q, D.deg (aeval y (c q)) + S.weight q.1 ≤ (M : WithBot ℕ) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, q, -, hqW, hM, rfl⟩ := hx
    refine ⟨Pi.single ⟨q, hqW⟩ (monomial α 1), ?_, fun r => ?_⟩
    · rw [sum_eq_single ⟨q, hqW⟩, Pi.single_eq_same]
      · intro r _ hr
        rw [Pi.single_eq_of_ne hr, map_zero, zero_mul]
      · intro h
        exact absurd (mem_univ _) h
    · rcases eq_or_ne r ⟨q, hqW⟩ with rfl | hr
      · rw [Pi.single_eq_same]
        refine (add_le_add (D.deg_aeval_monomial_le hy α) le_rfl).trans ?_
        exact_mod_cast hM
      · simp [Pi.single_eq_of_ne hr, D.deg_eq_bot.2]
  | zero => exact ⟨0, by simp, fun r => by simp [D.deg_eq_bot.2]⟩
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨c, hc, hcd⟩ := h₁
    obtain ⟨d, hd, hdd⟩ := h₂
    refine ⟨c + d, by simp [hc, hd, add_mul, sum_add_distrib], fun r => ?_⟩
    rw [Pi.add_apply, map_add]
    refine (add_le_add (D.deg_add_le _ _) le_rfl).trans ?_
    rw [← max_add_add_right]
    exact max_le (hcd r) (hdd r)
  | smul a x₁ _ h₁ =>
    obtain ⟨c, hc, hcd⟩ := h₁
    refine ⟨a • c, by simp [hc, smul_sum], fun r => ?_⟩
    rw [Pi.smul_apply, map_smul]
    refine (add_le_add ?_ le_rfl).trans (hcd r)
    rw [deg_le_iff]
    intro s hs
    exact D.le_deg fun h => hs (by simp [h])

/-- **Parameters of a domain.** A domain with data of a shape is algebraic over `dim`
algebraically independent elements against which the degree is additive, the first of them
supported on positive multiples of sums of faces of full rank. -/
theorem exists_additive_parameters :
    ∃ y : Fin S.dim → A, AlgebraicIndependent k y ∧
      Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) A ∧
      (∀ p : MvPolynomial (Fin S.dim) k, p ≠ 0 → ∀ a,
        D.deg (aeval y p * a) = D.deg (aeval y p) + D.deg a) ∧
      ∀ i : Fin S.dim, (i : ℕ) = 0 → ∀ s : S.L, D.basis.repr (y i) s ≠ 0 → ∃ F, S.IsFace F ∧
        Shape.rank F = S.dim ∧ ∃ μ : ℕ, 0 < μ ∧ (s : ι → ℕ) = μ • ∑ h ∈ F, h := by
  classical
  obtain ⟨n, y, dy, W, rfl, hy, htop, hreach⟩ := D.exists_parameters
  have hdy := fun i => (hy i).1
  have hdeg := D.deg_aeval_eq rfl hdy (fun i => (hy i).2) hreach
  have hind : AlgebraicIndependent k y := by
    rw [algebraicIndependent_iff_injective_aeval (R := k), injective_iff_map_eq_zero]
    intro p hp
    rw [← weightedTotalDegree'_eq_bot_iff dy, ← hdeg, D.deg_eq_bot]
    exact hp
  have hinj : Function.Injective (aeval (R := k) y) :=
    algebraicIndependent_iff_injective_aeval.1 hind
  let : Algebra (MvPolynomial (Fin S.dim) k) A := (aeval y).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin S.dim) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let w : MvPolynomial (Fin S.dim) k → WithBot ℕ := fun p => D.deg (aeval y p)
  have hw : SpectralDegree.IsDegree w :=
    { eq_bot_iff := fun p => D.deg_eq_bot.trans (map_eq_zero_iff _ hinj)
      add_le := fun p q => by simpa only [w, map_add] using D.deg_add_le _ _
      neg := fun p => by simpa only [w, map_neg] using D.deg_neg _
      mul_le := fun p q => by simpa only [w, map_mul] using D.deg_mul_le _ _
      pow := fun p m => by simpa only [w, map_pow] using D.deg_pow _ m }
  have hmul : ∀ p q, w (p * q) = w p + w q := fun p q => by
    refine le_antisymm (hw.mul_le p q) ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simp [hw.map_zero]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [hw.map_zero]
    show D.deg (aeval y p) + D.deg (aeval y q) ≤ D.deg (aeval y (p * q))
    rw [hdeg, hdeg, hdeg, weightedTotalDegree_coe _ _ hp, weightedTotalDegree_coe _ _ hq,
      weightedTotalDegree_coe _ _ (mul_ne_zero hp hq), ← WithBot.coe_add, WithBot.coe_le_coe]
    exact (weightedTotalDegree_add_le_mul dy hp hq)
  have hfin : {q : S.L | S.weight q < W}.Finite :=
    ((S.finite_weight_le W).preimage Subtype.val_injective.injOn).subset
      fun q hq => ⟨S.subset_closure q.2, le_of_lt hq⟩
  have : Fintype {q : S.L // S.weight q < W} := hfin.fintype
  have hg : SpectralDegree.IsAdapted w D.deg
      (fun q : {q : S.L // S.weight q < W} => D.basis q.1) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp, fun l => by simp [hw.map_zero]⟩
    obtain ⟨m, hm⟩ := SpectralDegree.exists_eq_cast fun h => ha (D.deg_eq_bot.1 h)
    obtain ⟨c, hc, hcd⟩ := D.exists_eq_sum_aeval_mul (fun i => (hy i).2)
      (D.le_le_monomialSpan hdy hreach m (D.mem_le_iff.2 hm.le))
    exact ⟨c, hc, fun l => by rw [D.deg_basis, hm]; exact hcd l⟩
  refine ⟨y, hind, ⟨fun a => ?_⟩, fun p hp a => ?_, htop⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact isAlgebraic_zero
    obtain ⟨α, hα⟩ := SpectralDegree.exists_eq_cast fun h => ha (D.deg_eq_bot.1 h)
    obtain ⟨f, hfm, hf, -⟩ := SpectralDegree.exists_monic_bounded hw hmul D.isDegree hg
      (fun l => D.basis.ne_zero l.1) hα
    let g : MvPolynomial (Fin S.dim) k →+* Algebra.adjoin k (Set.range y) :=
      ((aeval y).codRestrict _ fun p => by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, rfl⟩).toRingHom
    refine IsIntegral.isAlgebraic ⟨f.map g, hfm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hf
  · exact SpectralDegree.map_algebraMap_mul hw hmul D.isDegree (fun _ => rfl) hg
      (fun l => D.basis.ne_zero l.1) hp a

include D in
/-- **The transcendence degree is the dimension.** -/
theorem trdeg_eq_dim : Algebra.trdeg k A = S.dim := by
  obtain ⟨y, hind, halg, -, -⟩ := D.exists_additive_parameters
  simpa using (hind.isTranscendenceBasis_iff_isAlgebraic.2 halg).lift_cardinalMk_eq_trdeg.symm

include D in
/-- **Purity.** Every standard element lies in the monoid of a face of full rank. -/
theorem exists_isFace_rank_eq_dim_mem {s : ι → ℕ} (hs : s ∈ S.L) :
    ∃ F, S.IsFace F ∧ Shape.rank F = S.dim ∧ s ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) := by
  classical
  rcases Nat.eq_zero_or_pos S.dim with hd | hd
  · obtain ⟨F, hF, hsF⟩ := S.exists_isStandard_mem hs
    refine ⟨_, hF.isFace_saturate.1, ?_, AddSubmonoid.closure_mono
      (coe_subset.2 (Shape.subset_saturate hF.1)) hsF⟩
    have := hF.rank_le
    rw [hF.isFace_saturate.2]
    omega
  obtain ⟨y, hind, -, hadd, htop⟩ := D.exists_additive_parameters
  have hy0 : y ⟨0, hd⟩ ≠ 0 := hind.ne_zero ⟨0, hd⟩
  obtain ⟨e, he⟩ := SpectralDegree.exists_eq_cast fun h => hy0 (D.deg_eq_bot.1 h)
  have hprod : D.deg (y ⟨0, hd⟩ * D.basis ⟨s, hs⟩) = (e + S.weight s : ℕ) := by
    have := hadd (X ⟨0, hd⟩) (X_ne_zero _) (D.basis ⟨s, hs⟩)
    rwa [aeval_X, he, D.deg_basis, ← Nat.cast_add] at this
  obtain ⟨z, hz, hz0, -⟩ := D.exists_top hprod
  obtain ⟨t, s', -, -, ht, hs', hsum⟩ := D.exists_add_eq_of_repr_mul_ne_zero he.le
    (D.deg_basis _).le hz hz0
  obtain rfl : s' = ⟨s, hs⟩ := by
    rw [D.basis.repr_self, Finsupp.single_apply_ne_zero] at hs'
    exact hs'.1
  obtain ⟨F, hF, hrank, μ, hμ, htμ⟩ := htop ⟨0, hd⟩ rfl t ht
  refine ⟨F, hF, hrank, hF.mem_of_add_mem hrank (S.subset_closure hs) ?_⟩
  have hFm : ∑ h ∈ F, h ∈ S.monoid := Shape.sum_mem_monoid hF.1.1
  refine Shape.left_mem (add_mem (S.subset_closure hs) hFm) (nsmul_mem hFm (μ - 1)) ?_
  have e' : s + ∑ h ∈ F, h + (μ - 1) • ∑ h ∈ F, h = (t : ι → ℕ) + s := by
    rw [htμ, add_assoc, ← succ_nsmul', Nat.sub_add_cancel hμ, add_comm]
  rw [e']
  exact hsum ▸ z.2

end Canon.StandardFaces.Data
