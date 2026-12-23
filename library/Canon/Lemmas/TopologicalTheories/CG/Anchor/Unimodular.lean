/-
Unimodular hermitian pairings over complex Laurent polynomials have constant signature.
-/
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Chord
import Canon.Lemmas.LinearAlgebra.HermitianInertia
import Canon.Lemmas.Tame.Laurent

/-!
# Pairings that are unimodular away from `t = 1`

Let a module `M` over `ℂ[t, t⁻¹]` be spanned by vectors `D x`, let each index `x` also give a
functional `e x` on `M`, with `e x (D y)` the conjugate of `e y (D x)`, and let every functional,
multiplied by a fixed `q`, be some `e x`.  If any `b + 1` vectors are dependent and `b` indices
have a Gram matrix with determinant not zero, then, up to the square norm of `q`, this Gram
matrix is congruent to one which is invertible off the zeros of `q`.  So its signature is
constant on the arcs of the circle free of the zeros of `q`, and equal to that at `t = 1` when
it is nonsingular there.

## Main results

* `FarTopology.CG.Anchor.exists_congruent_of_span`: the congruence.
* `FarTopology.CG.Anchor.exists_forall_signature_eq`: the constancy.
-/

open scoped LaurentPolynomial ComplexConjugate Matrix Topology
open Filter Set
open Knot.IsTwistedIntersectionMatrix (conjugate conjugateHom conjugateHom_apply
  conjugate_conjugate eval_conjugate isHermitian_map_eval)
open Knot.IsCassonGordonSignature (hermitianSignature hermitianSignature_eq_card_sub
  eventually_hermitianSignature_eq continuous_eval_exp)

noncomputable section

namespace FarTopology.CG.Anchor

open WittCircle (ev sqNorm)

section Congruence

variable {b : ℕ}

/-- A congruence by an invertible matrix and a positive factor keep the numbers of positive and
of negative eigenvalues. -/
theorem card_pos_le_of_congr {A B P : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hP : P.det ≠ 0) {c : ℝ} (hc : 0 < c) (h : (c : ℂ) • A = Pᴴ * B * P)
    (ε : ℝ) : Fintype.card {i // 0 < ε * hA.eigenvalues i} ≤
      Fintype.card {i // 0 < ε * hB.eigenvalues i} := by
  obtain ⟨L, hL, hpos⟩ := hA.exists_finrank_eq_card_pos ε
  have hPinj : Function.Injective P.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det P).2 hP.isUnit)
  have hle := hB.finrank_le_card_pos ε (LinearMap.range (P.mulVecLin ∘ₗ L)) fun v hv hne => by
    obtain ⟨w, rfl⟩ := hv
    have hw : w ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have e : star ((P.mulVecLin ∘ₗ L) w) ⬝ᵥ B *ᵥ (P.mulVecLin ∘ₗ L) w =
        (c : ℂ) * (star (L w) ⬝ᵥ A *ᵥ L w) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h, LinearMap.comp_apply,
        Matrix.mulVecLin_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e, Complex.re_ofReal_mul, mul_left_comm]
    exact mul_pos hc (hpos w hw)
  have hinj : Function.Injective (P.mulVecLin ∘ₗ L) := hPinj.comp hL
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at hle

/-- A congruence by an invertible matrix and a positive factor keep the signature. -/
theorem hermitianSignature_eq_of_congr {A B P : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hP : P.det ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : (c : ℂ) • A = Pᴴ * B * P) : hermitianSignature A = hermitianSignature B := by
  have hPu : IsUnit P.det := hP.isUnit
  have h' : ((c⁻¹ : ℝ) : ℂ) • B = (P⁻¹)ᴴ * A * P⁻¹ := by
    have e : A = ((c⁻¹ : ℝ) : ℂ) • (Pᴴ * B * P) := by
      rw [← h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
        one_smul]
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      Matrix.mul_nonsing_inv _ hPu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hPu, Matrix.mul_one]
  have hP' : (P⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP
  rw [hermitianSignature_eq_card_sub hA, hermitianSignature_eq_card_sub hB,
    (card_pos_le_of_congr hA hB hP hc h 1).antisymm
      (card_pos_le_of_congr hB hA hP' (inv_pos.2 hc) h' 1),
    (card_pos_le_of_congr hA hB hP hc h (-1)).antisymm
      (card_pos_le_of_congr hB hA hP' (inv_pos.2 hc) h' (-1))]

end Congruence

section Module

variable {M ι : Type*} [AddCommGroup M] [Module ℂ[T;T⁻¹] M]

/-- **The congruence.**  The Gram matrix of `b` indices is, up to the square norm of `q`,
congruent to a hermitian matrix that has an inverse up to that square norm. -/
theorem exists_congruent_of_span {e : ι → Module.Dual ℂ[T;T⁻¹] M} {D : ι → M}
    (hspan : Submodule.span ℂ[T;T⁻¹] (range D) = ⊤)
    (hsymm : ∀ x y, e x (D y) = conjugate (e y (D x))) {q : ℂ[T;T⁻¹]}
    (hsurj : ∀ f : Module.Dual ℂ[T;T⁻¹] M, ∃ x, e x = q • f) {b : ℕ}
    (hrank : ∀ v : Fin (b + 1) → M,
      ∃ c : Fin (b + 1) → ℂ[T;T⁻¹], c ≠ 0 ∧ ∑ i, c i • v i = 0)
    {y : Fin b → ι} (hdet : (Matrix.of fun i j => e (y i) (D (y j))).det ≠ 0) :
    ∃ P H C : Matrix (Fin b) (Fin b) ℂ[T;T⁻¹], (∀ i j, conjugate (H j i) = H i j) ∧
      H * C = sqNorm q • (1 : Matrix (Fin b) (Fin b) ℂ[T;T⁻¹]) ∧
      sqNorm q • (Matrix.of fun i j => e (y i) (D (y j))) =
        P * H * (P.map conjugateHom).transpose := by
  classical
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  set G : Matrix (Fin b) (Fin b) ℂ[T;T⁻¹] := Matrix.of fun i j => e (y i) (D (y j)) with hG
  let Φ : M →ₗ[ℂ[T;T⁻¹]] Fin b → ℂ[T;T⁻¹] := LinearMap.pi fun i => e (y i)
  -- what the chosen functionals kill is killed by all functionals
  have hker : ∀ (v : M), Φ v = 0 → ∀ f : Module.Dual ℂ[T;T⁻¹] M, f v = 0 := by
    intro v hv f
    obtain ⟨c, hc, hsum⟩ := hrank (Fin.cons v fun j => D (y j))
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    have hGc : G *ᵥ (fun j : Fin b => c j.succ) = 0 := by
      funext i
      have h := congrArg (e (y i)) hsum
      rw [map_add, map_sum, map_smul, map_zero, show e (y i) v = 0 from congrFun hv i,
        smul_zero, zero_add] at h
      rw [Pi.zero_apply, ← h, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have htail : ∀ j : Fin b, c j.succ = 0 :=
      congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hGc)
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext (Fin.cases h0 htail))
    have h := congrArg f hsum
    rw [map_add, map_sum, map_smul, map_zero, Finset.sum_eq_zero fun j _ => by
      rw [htail, zero_smul, map_zero], add_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hc0
  -- the image of the chosen functionals is free of rank `b`
  obtain ⟨r, β⟩ := Submodule.basisOfPid (Pi.basisFun ℂ[T;T⁻¹] (Fin b)) (LinearMap.range Φ)
  have hr : r = b := by
    refine le_antisymm ?_ ?_
    · have := (β.linearIndependent.map' (LinearMap.range Φ).subtype
        (Submodule.ker_subtype _)).fintype_card_le_finrank
      simpa using this
    · have hli : LinearIndependent ℂ[T;T⁻¹]
          fun j => (⟨Φ (D (y j)), ⟨_, rfl⟩⟩ : LinearMap.range Φ) := by
        refine LinearIndependent.of_comp (LinearMap.range Φ).subtype ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc
        refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_))
        have h := congrFun hc i
        simp only [Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h
        rw [Pi.zero_apply] at h
        rw [Pi.zero_apply, ← h, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_eq_card_basis β] using this
  subst hr
  let lam : Fin r → Module.Dual ℂ[T;T⁻¹] M := fun k => (β.coord k).comp Φ.rangeRestrict
  choose z hz using fun k : Fin r => Φ.surjective_rangeRestrict (β k)
  have hexp : ∀ (f : Module.Dual ℂ[T;T⁻¹] M) (v : M), f v = ∑ k, lam k v * f (z k) := by
    intro f v
    have h0 : Φ (v - ∑ k, lam k v • z k) = 0 := by
      have h := congrArg Subtype.val (β.sum_repr (Φ.rangeRestrict v))
      rw [Submodule.coe_sum] at h
      rw [map_sub, map_sum, sub_eq_zero]
      refine h.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_smul, ← hz k]
      rfl
    have h := hker _ h0 f
    rw [map_sub, map_sum, sub_eq_zero] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul])
  choose u hu using fun k => hsurj (lam k)
  -- the transferred pairing
  let H : Matrix (Fin r) (Fin r) ℂ[T;T⁻¹] := Matrix.of fun k m => e (u k) (D (u m))
  have hHs : ∀ i j, conjugate (H j i) = H i j := fun i j => (hsymm _ _).symm
  have hqlam : ∀ k v, q * lam k v = e (u k) v := fun k v => by rw [hu]; rfl
  have key : ∀ (x : ι) (k : Fin r),
      conjugate q * e (u k) (D x) = ∑ m, H k m * conjugate (e x (z m)) := by
    intro x k
    have hb : ∀ m, conjugate q * conjugate (lam m (D (u k))) = H k m := fun m => by
      rw [← conjugateHom_apply, ← conjugateHom_apply, ← map_mul, hqlam, conjugateHom_apply]
      exact hHs k m
    rw [hsymm, hexp (e x) (D (u k)), ← conjugateHom_apply, ← conjugateHom_apply, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← mul_assoc, conjugateHom_apply, conjugateHom_apply, conjugateHom_apply, hb]
  have hspan' : ∀ m, ∃ c : ι →₀ ℂ[T;T⁻¹], Finsupp.linearCombination ℂ[T;T⁻¹] D c = z m :=
    fun m => (Finsupp.mem_span_range_iff_exists_finsupp.1
      (hspan.symm ▸ Submodule.mem_top : z m ∈ Submodule.span ℂ[T;T⁻¹] (range D))).imp
        fun c hc => by rw [Finsupp.linearCombination_apply]; exact hc
  choose c hc using hspan'
  refine ⟨Matrix.of fun i k => e (y i) (z k), H,
    Matrix.of fun i m => (c m).sum fun x a => a * conjugate (e x (z i)), hHs, ?_, ?_⟩
  · refine Matrix.ext fun k m => ?_
    have hδ : q * lam k (z m) = if k = m then q else 0 := by
      change q * β.coord k (Φ.rangeRestrict (z m)) = _
      rw [hz, Module.Basis.coord_apply, β.repr_self, Finsupp.single_apply]
      by_cases h : k = m
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    have h := congrArg (conjugate q * ·) ((hqlam k (z m)).symm.trans hδ)
    rw [← hc m, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.mul_sum] at h
    have hl : (H * Matrix.of fun i m => (c m).sum fun x a => a * conjugate (e x (z i))) k m =
        (c m).sum fun x a => a * (conjugate q * e (u k) (D x)) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finsupp.sum, key, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hl]
    refine Eq.trans (Finsupp.sum_congr fun x _ => ?_) (h.trans ?_)
    · rw [map_smul, smul_eq_mul]
      ring
    · rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sqNorm]
      split_ifs <;> ring
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, hG, Matrix.of_apply, smul_eq_mul, hexp (e (y i)) (D (y j)),
      Finset.mul_sum, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, Matrix.mul_apply, sqNorm]
    calc q * conjugate q * (lam k (D (y j)) * e (y i) (z k))
        = e (y i) (z k) * (conjugate q * e (u k) (D (y j))) := by rw [← hqlam]; ring
      _ = _ := by
        rw [key]
        rfl

end Module

/-- **Constancy of the signature.**  If, up to the square norm of a polynomial with no zero on
the circle but at `t = 1`, a matrix is congruent to one which is invertible up to that square
norm, and it is nonsingular at `t = 1`, then its signature at every point of the circle where it
is nonsingular is that at `t = 1`. -/
theorem exists_forall_signature_eq {b : ℕ} {G P H C : Matrix (Fin b) (Fin b) ℂ[T;T⁻¹]}
    (hG : ∀ i j, conjugate (G j i) = G i j) {q : ℂ[T;T⁻¹]}
    (hq : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), ev x q ≠ 0)
    (hH : ∀ i j, conjugate (H j i) = H i j)
    (hHC : H * C = sqNorm q • (1 : Matrix (Fin b) (Fin b) ℂ[T;T⁻¹]))
    (hPH : sqNorm q • G = P * H * (P.map conjugateHom).transpose)
    (h1 : (G.map (ev 0)).det ≠ 0) (ζ : Circle)
    (hζ : LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ) G.det ≠ 0) :
    hermitianSignature (G.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))) =
      hermitianSignature (G.map (ev 0)) := by
  have hGh : ∀ x : ℝ, (G.map (ev x)).IsHermitian := fun x => isHermitian_map_eval hG _
  have hHh : ∀ x : ℝ, (H.map (ev x)).IsHermitian := fun x => isHermitian_map_eval hH _
  have hcG : Continuous fun x : ℝ => G.map (ev x) :=
    continuous_matrix fun i j => continuous_eval_exp (G i j)
  have hcH : Continuous fun x : ℝ => H.map (ev x) :=
    continuous_matrix fun i j => continuous_eval_exp (H i j)
  have hn : ∀ x, (ev x) (sqNorm q) = (Complex.normSq (ev x q) : ℂ) := fun x => by
    rw [sqNorm, map_mul, eval_conjugate, Complex.mul_conj]
  have hGdet : ∀ x, (ev x) G.det = (G.map (ev x)).det := fun x => (ev x).map_det G
  have hconst : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi),
      hermitianSignature (H.map (ev x)) = hermitianSignature (H.map (ev Real.pi)) := by
    intro x hx
    have hlc : IsLocallyConstant fun y : Ioo (0 : ℝ) (2 * Real.pi) =>
        hermitianSignature (H.map (ev y)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
        eventually_hermitianSignature_eq (fun y' : Ioo (0 : ℝ) (2 * Real.pi) => hHh y')
          (hcH.comp continuous_subtype_val).continuousAt fun h0 => ?_
      have h := congrArg (fun M => Matrix.det (M.map (ev y))) hHC
      simp only [Matrix.map_mul, Matrix.det_mul, h0, zero_mul] at h
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_map (map_zero _),
        Matrix.det_diagonal] at h
      simp only [Finset.prod_const, Pi.smul_apply, smul_eq_mul, mul_one,
        hn] at h
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 (hq y y.2)).ne') h.symm
    have hconn : PreconnectedSpace (Ioo (0 : ℝ) (2 * Real.pi)) :=
      Subtype.preconnectedSpace isPreconnected_Ioo
    exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩
      ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hcongr : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), (G.map (ev x)).det ≠ 0 →
      hermitianSignature (G.map (ev x)) = hermitianSignature (H.map (ev x)) := by
    intro x hx hdet
    have hpos : 0 < Complex.normSq (ev x q) := Complex.normSq_pos.2 (hq x hx)
    have e : (Complex.normSq (ev x q) : ℂ) • G.map (ev x) =
        P.map (ev x) * H.map (ev x) * (P.map (ev x))ᴴ := by
      have h := congrArg (fun M => M.map (ev x)) hPH
      simp only [Matrix.map_mul] at h
      rw [show ((P.map conjugateHom).transpose).map (ev x) = (P.map (ev x))ᴴ from
        Matrix.ext fun i j => eval_conjugate _ _] at h
      rw [← hn, ← h]
      exact Matrix.ext fun i j => ((ev x).map_mul _ _).symm
    refine hermitianSignature_eq_of_congr (hGh x) (hHh x) (P := (P.map (ev x))ᴴ) ?_ hpos
      (by rw [Matrix.conjTranspose_conjTranspose, e])
    intro h0
    have hd := congrArg Matrix.det e
    rw [Matrix.det_smul, Matrix.det_mul, h0, mul_zero] at hd
    exact hdet ((mul_eq_zero.1 hd).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hpos.ne')))
  obtain ⟨x₀, hx₀, hx₀det, hx₀sig⟩ : ∃ x ∈ Ioo (0 : ℝ) (2 * Real.pi),
      (G.map (ev x)).det ≠ 0 ∧
        hermitianSignature (G.map (ev x)) = hermitianSignature (G.map (ev 0)) := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ (G.map (ev x)).det ≠ 0 ∧
        hermitianSignature (G.map (ev x)) = hermitianSignature (G.map (ev 0)) :=
      Eventually.and (Ioo_mem_nhdsGT Real.two_pi_pos) (nhdsWithin_le_nhds
        (((hcG.matrix_det.continuousAt).eventually_ne h1).and
          (eventually_hermitianSignature_eq hGh hcG.continuousAt h1)))
    obtain ⟨x, hx, hd, hs⟩ := h.exists
    exact ⟨x, hx, hd, hs⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (2 * Real.pi), Circle.exp x = ζ := by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = ζ := ⟨_, Circle.exp_arg ζ⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ,
      Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rcases hx.1.eq_or_lt with rfl | h0
  · rfl
  have hdet : (G.map (ev x)).det ≠ 0 := fun h => hζ ((hGdet x).trans h)
  rw [hcongr x ⟨h0, hx.2⟩ hdet, hconst x ⟨h0, hx.2⟩, ← hconst x₀ hx₀, ← hcongr x₀ hx₀ hx₀det,
    hx₀sig]

end FarTopology.CG.Anchor
