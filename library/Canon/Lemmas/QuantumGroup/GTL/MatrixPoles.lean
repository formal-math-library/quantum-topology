/-
The poles of the Cartan currents of a Yangian module are the poles of their eigenvalues.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.ExtremalVector
import Canon.FurtherNotions.YangianSpectrum

/-!
# The poles of a Yangian module are those of the eigenvalues

On a finite-dimensional module over a Yangian a pole of the operator-valued function `ξ_i(u)` is a
pole of one of its eigenvalues: the unipotent part of `ξ_i(u)` adds no poles.  At a number `p` that
is no pole of an eigenvalue the parts of `ξ_i(u)` are nilpotent, and the action on extremal vectors
shows that they vanish on the simple modules over the algebra of the node.  So they lie in the
Jacobson radical of this algebra, and the commutation relations push them into all its powers.

## Main results

* `QuantumGroup.Yangian.eigenvaluePoles_eq_iUnion_xiPoles`
-/

noncomputable section

open Polynomial Finset LinearRecurrence Module

namespace QuantumGroup.GTL

open Yangian

universe u

/-- Products of linear factors are coprime after a shift which separates their roots. -/
theorem isCoprime_polesPoly_comp {S T : Finset ℂ} {K L : ℕ} {e : ℂ}
    (h : ∀ q ∈ S, ∀ r ∈ T, q - e ≠ r) :
    IsCoprime ((polesPoly S K).comp (X + Polynomial.C e)) (polesPoly T L) := by
  rw [polesPoly, Polynomial.prod_comp]
  refine IsCoprime.prod_left fun q hq => IsCoprime.prod_right fun r hr => ?_
  rw [pow_comp, sub_comp, X_comp, C_comp,
    show X + Polynomial.C e - Polynomial.C q = X - Polynomial.C (q - e) by rw [C_sub]; ring]
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (h q hq r hr)).isUnit).pow

/-- An exchange relation between the terms of two sequences holds between their values. -/
theorem exchanges_evalSeq {M : Type*} [AddCommGroup M] [Module ℂ M] {S T : ℕ → Module.End ℂ M}
    {k : ℂ} (h : ∀ r s, S (r + 1) * T s - S r * T (s + 1) - k • (S r * T s) =
      T s * S (r + 1) - T (s + 1) * S r + k • (T s * S r)) :
    Exchanges (-k) (evalSeq S) (evalSeq T) := by
  intro f g
  rw [neg_smul, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [mul_add, map_add, add_mul, smul_add]
    linear_combination (norm := abel) h₁ + h₂
  | monomial n b =>
    simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ', map_smul,
      evalSeq_X_pow, smul_mul_assoc]
    rw [smul_comm _ b, smul_comm _ b, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add]
    refine congrArg (b • ·) ?_
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [mul_add, map_add, add_mul, smul_add]
      linear_combination (norm := abel) h₁ + h₂
    | monomial m d =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ', map_smul,
        evalSeq_X_pow, smul_mul_assoc]
      rw [smul_comm _ d, smul_comm _ d, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add, h]

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A} {i : I}

/-- The currents of a node act on every module over its algebra. -/
theorem isNodeAction {M : Type*} [AddCommGroup M] [Module ℂ M]
    (φ : nodeAlgebra ρ i →ₐ[ℂ] Module.End ℂ M) :
    IsNodeAction (shift C ħ i i) (C.pairing i i) (fun s => evalSeq fun r => φ (nodeX ρ i s r))
      (evalSeq fun r => φ (nodeXi ρ i r)) where
  commute f g := by
    have h : ∀ r f, Commute (φ (nodeXi ρ i r)) (evalSeq (fun r => φ (nodeXi ρ i r)) f) := by
      intro r f
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact ha.add_right hb
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow]
        refine Commute.smul_right ?_ b
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
        exact congrArg φ (Subtype.ext (by simpa [coe_nodeXi] using (xiSeq_commute ρ i i r n).eq))
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow]
      exact (h n g).smul_left b
  commutator f g := by
    have h : ∀ r s, φ (nodeX ρ i true r) * φ (nodeX ρ i false s) -
        φ (nodeX ρ i false s) * φ (nodeX ρ i true r) = φ (nodeXi ρ i (r + s)) := fun r s => by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact congrArg φ (Subtype.ext (by simp [coe_nodeXi, nodeX, xSeq_commutator]))
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, add_mul, mul_add, add_sub_add_comm, h₁, h₂, add_mul, map_add]
    | monomial n b =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ =>
        rw [map_add, add_mul, mul_add, add_sub_add_comm, h₁, h₂, mul_add, map_add]
      | monomial m d =>
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
          smul_mul_assoc, mul_smul_comm, ← pow_add]
        rw [smul_comm d b, ← smul_sub, ← smul_sub, h]
        exact smul_comm _ _ _
  weight s g := by
    rw [← pow_zero X, evalSeq_X_pow]
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, mul_add, add_mul, smul_add, h₁, h₂]
      abel
    | monomial m d =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
        smul_mul_assoc, mul_smul_comm]
      rw [smul_comm _ d, ← smul_add]
      refine congrArg (d • ·) ?_
      rw [← map_mul, ← map_mul, ← map_smul, ← map_add]
      exact congrArg φ (Subtype.ext (by simp [coe_nodeXi, nodeX, xiSeq_zero_mul_xSeq]))
  exchange_xi s := exchanges_evalSeq fun r r' => by
    simp only [← map_mul, ← map_smul, ← map_sub, ← map_add]
    exact congrArg φ (Subtype.ext (by simpa [coe_nodeXi, nodeX] using xiSeq_exchange ρ s i i r r'))
  exchange_x s := exchanges_evalSeq fun r r' => by
    simp only [← map_mul, ← map_smul, ← map_sub, ← map_add]
    exact congrArg φ (Subtype.ext (by simpa [nodeX] using xSeq_exchange ρ s i i r r'))

/-- A series whose poles are the roots of `(X - p) ^ K E` is killed by `E` if `p` is no pole. -/
theorem evalSeq_mul_eq_zero {γ : ℕ → ℂ} {E : ℂ[X]} {K : ℕ} {p : ℂ}
    (h : ∀ f, evalSeq γ (f * ((X - Polynomial.C p) ^ K * E)) = 0)
    (hp : p ∉ RationalSeries.poles γ) (f : ℂ[X]) : evalSeq γ (E * f) = 0 := by
  obtain ⟨G, hG, hGp⟩ : ∃ G : ℂ[X], IsGeneratingPoly G γ ∧ G.eval p ≠ 0 := by
    simpa [RationalSeries.poles] using hp
  obtain ⟨r, s, hrs⟩ : IsCoprime ((X - Polynomial.C p) ^ K) G :=
    ((irreducible_X_sub_C p).coprime_iff_not_dvd.2 fun hd => hGp (dvd_iff_isRoot.1 hd)).pow_left
  rw [show E * f = r * f * ((X - Polynomial.C p) ^ K * E) + s * (E * f) * G by
    linear_combination -(E * f) * hrs, map_add, h, isGeneratingPoly_iff.1 hG, zero_add]

variable [FiniteDimensional ℂ A]

/-- An element which multiplies no other one by a nonzero number is nilpotent. -/
theorem isNilpotent_of_eigenspace {z : A}
    (h : ∀ μ : ℂ, Module.End.eigenspace (LinearMap.mulLeft ℂ z) μ ≠ ⊥ → μ = 0) : IsNilpotent z := by
  set L : Module.End ℂ A := LinearMap.mulLeft ℂ z
  refine ⟨(minpoly ℂ L).roots.card, ?_⟩
  have hmap : ((minpoly ℂ L).roots.map fun μ => X - Polynomial.C μ) =
      Multiset.replicate (minpoly ℂ L).roots.card X := by
    rw [← Multiset.map_const']
    refine Multiset.map_congr rfl fun μ hμ => ?_
    rw [h μ (Module.End.hasEigenvalue_iff_isRoot.2 ((Polynomial.mem_roots
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral L))).1 hμ)), map_zero, sub_zero]
  have hz : aeval L (minpoly ℂ L) = 0 := minpoly.aeval ℂ L
  rw [(IsAlgClosed.splits (minpoly ℂ L)).eq_prod_roots, hmap, Multiset.prod_replicate, map_mul,
    (minpoly.monic (Algebra.IsIntegral.isIntegral L)).leadingCoeff, map_one, map_one, one_mul,
    map_pow, aeval_X] at hz
  have := LinearMap.congr_fun hz 1
  rwa [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at this

variable {P : I → Finset ℂ} {K : ℕ}

/-- **A number that is no pole of an eigenvalue of `ξ_i(u)` is no pole of `ξ_i(u)`.** -/
theorem IsPoleBound.notMem_poles_xiSeq (h : IsPoleBound ρ P K) (hħ : ħ ≠ 0) {p : ℂ}
    (hp : ∀ (γ : ℕ → ℂ) (v : A), v ≠ 0 → (∀ r, xiSeq ρ i r * v = γ r • v) →
      p ∉ RationalSeries.poles γ) : p ∉ RationalSeries.poles (xiSeq ρ i) := by
  classical
  by_cases hpS : p ∈ P i
  swap
  · exact fun hm => hpS ((h.xiSeq_adapted i).poles_subset hm)
  set a := shift C ħ i i with ha
  have ha0 : a ≠ 0 := by simpa [sgn] using sgn_mul_shift_ne_zero (C := C) hħ true i
  have hc : (C.pairing i i : ℂ) ≠ 0 := fun h0 => ha0 (by rw [ha, shift, h0, mul_zero, zero_div])
  -- the poles above `p`, the pole `p` and the others
  let Q : Finset ℂ := (P i).filter fun q => ∃ j : ℕ, q = p + (j + 1) * a
  have hQ : ∀ q, q ∈ Q ↔ q ∈ P i ∧ ∃ j : ℕ, q = p + (j + 1) * a := fun q => mem_filter
  have hpQ : p ∉ Q := fun hm => by
    obtain ⟨j, hj⟩ := ((hQ p).1 hm).2
    exact mul_ne_zero (Nat.cast_add_one_ne_zero j) ha0 (by linear_combination -hj)
  have hpT : p ∈ P i \ Q := mem_sdiff.2 ⟨hpS, hpQ⟩
  set F := polesPoly Q K
  set D := (X - Polynomial.C p) ^ K with hD
  set R := polesPoly ((P i \ Q).erase p) K
  have hDR : D * R = polesPoly (P i \ Q) K :=
    mul_prod_erase _ (fun q => (X - Polynomial.C q) ^ K) hpT
  have hFDR : F * (D * R) = polesPoly (P i) K := by
    rw [hDR, mul_comm]
    exact prod_sdiff (filter_subset _ _)
  have hD' : D = polesPoly {p} K := by simp [polesPoly, hD]
  have h₁ : IsCoprime F (D * R) := by
    have := isCoprime_polesPoly_comp (S := Q) (T := P i \ Q) (K := K) (L := K) (e := 0)
      fun q hq r hr hqr => (mem_sdiff.1 hr).2 (by rwa [← hqr, sub_zero])
    rwa [map_zero, add_zero, comp_X, ← hDR] at this
  have h₂ : IsCoprime ((D * R).comp (X + Polynomial.C a)) F := by
    rw [hDR]
    refine isCoprime_polesPoly_comp fun q hq r hr hqr => (mem_sdiff.1 hq).2 ?_
    obtain ⟨j, hj⟩ := ((hQ r).1 hr).2
    exact (hQ q).2 ⟨(mem_sdiff.1 hq).1, j + 1, by push_cast; linear_combination hqr + hj⟩
  have h₃ : IsCoprime (F.comp (X + Polynomial.C (-a))) (D * R) := by
    rw [hDR]
    refine isCoprime_polesPoly_comp fun q hq r hr hqr => (mem_sdiff.1 hr).2 ?_
    obtain ⟨j, hj⟩ := ((hQ q).1 hq).2
    exact (hQ r).2 ⟨(mem_sdiff.1 hr).1, j + 1, by push_cast; linear_combination hj - hqr⟩
  have h₄ : IsCoprime ((D * R).comp (X + Polynomial.C a)) D := by
    rw [hDR, hD']
    refine isCoprime_polesPoly_comp fun q hq r hr hqr => (mem_sdiff.1 hq).2 ?_
    rw [mem_singleton] at hr
    exact (hQ q).2 ⟨(mem_sdiff.1 hq).1, 0, by push_cast; linear_combination hqr + hr⟩
  have hE : ∀ f, f * (D * (F * R)) = f * polesPoly (P i) K := fun f => by
    rw [← hFDR]
    ring
  -- the parts at `p` are nilpotent
  have hnil : ∀ f, IsNilpotent (evalSeq (nodeXi ρ i) (F * R * f)) := fun f => by
    have hA : IsNilpotent (evalSeq (xiSeq ρ i) (F * R * f)) := by
      refine isNilpotent_of_eigenspace fun μ hμ => ?_
      obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector
        (fun r => LinearMap.mulLeft ℂ (xiSeq ρ i r))
        (fun k k' => LinearMap.ext fun x => by simp [← mul_assoc, (xiSeq_commute ρ i i k k').eq])
        _ hμ (fun r w hw => by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          simp only [LinearMap.mulLeft_apply] at hw ⊢
          rw [← mul_assoc, (evalSeq_xiSeq_commute i r _).eq, mul_assoc, hw, mul_smul_comm])
      choose γ hγ using hev
      have hγ' : ∀ r, xiSeq ρ i r * v = γ r • v := hγ
      have hz := evalSeq_mul_eq_zero (E := F * R) (K := K) (fun g => by
        rw [← hD, hE]
        exact smul_left_injective ℂ hv0 (by
          simp only [← evalSeq_mul_of_forall hγ', h.xiSeq_adapted i g, zero_mul, zero_smul]))
        (hp γ v hv0 hγ') f
      have e : evalSeq (xiSeq ρ i) (F * R * f) * v = μ • v := Module.End.mem_eigenspace_iff.1 hv
      rw [evalSeq_mul_of_forall hγ', hz, zero_smul, eq_comm, smul_eq_zero] at e
      exact e.resolve_right hv0
    obtain ⟨n, hn⟩ := hA
    exact ⟨n, Subtype.ext (by rw [SubmonoidClass.coe_pow, coe_evalSeq_nodeXi, hn]; rfl)⟩
  set J := Ring.jacobson (nodeAlgebra ρ i)
  have : IsArtinianRing (nodeAlgebra ρ i) := IsArtinianRing.of_finite ℂ _
  obtain ⟨n, hn⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have hxi : ∀ f, evalSeq (nodeXi ρ i) (F * R * f) ∈ J := fun f => by
    refine Submodule.mem_sInf.2 fun m hm => ?_
    have : IsSimpleModule (nodeAlgebra ρ i) (nodeAlgebra ρ i ⧸ m) :=
      isSimpleModule_iff_isCoatom.2 hm
    have : FiniteDimensional ℂ (nodeAlgebra ρ i ⧸ m) :=
      Module.Finite.of_surjective (m.mkQ.restrictScalars ℂ) m.mkQ_surjective
    let φ : nodeAlgebra ρ i →ₐ[ℂ] Module.End ℂ (nodeAlgebra ρ i ⧸ m) := Algebra.lsmul ℂ ℂ _
    have hφ : ∀ (S : ℕ → nodeAlgebra ρ i) f, evalSeq (fun r => φ (S r)) f = φ (evalSeq S f) :=
      fun S f => (map_evalSeq φ.toLinearMap S f).symm
    have key := (isNodeAction φ).xi_eq_zero hc (fun W hW => ?_) (fun s f => ?_) h₁ h₂ h₃ h₄
      (fun f => ?_) f
    · rw [hφ] at key
      have e : evalSeq (nodeXi ρ i) (F * R * f) • m.mkQ 1 = 0 := LinearMap.congr_fun key (m.mkQ 1)
      rwa [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at e
    · have hst : ∀ b : nodeAlgebra ρ i, ∀ v ∈ W, b • v ∈ W := by
        rintro ⟨b, hb⟩
        induction hb using Algebra.adjoin_induction with
        | mem b hb =>
          obtain ⟨⟨s, r⟩, rfl⟩ := hb
          intro v hv
          have := hW s (X ^ r) v hv
          rwa [evalSeq_X_pow] at this
        | algebraMap r =>
          intro v hv
          have := W.smul_mem r hv
          rwa [← algebraMap_smul (nodeAlgebra ρ i) r v] at this
        | add b b' hb hb' h₁ h₂ =>
          intro v hv
          have := W.add_mem (h₁ v hv) (h₂ v hv)
          rwa [← add_smul] at this
        | mul b b' hb hb' h₁ h₂ =>
          intro v hv
          have := h₁ _ (h₂ v hv)
          rwa [smul_smul] at this
      let W' : Submodule (nodeAlgebra ρ i) (nodeAlgebra ρ i ⧸ m) :=
        { W.toAddSubmonoid with smul_mem' := fun b v hv => hst b v hv }
      refine (IsSimpleOrder.eq_bot_or_eq_top W').imp (fun h0 => ?_) fun h1 => ?_
      · exact (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff W').1 h0 v hv
      · exact Submodule.eq_top_iff'.2 fun v => Submodule.eq_top_iff'.1 h1 v
    · rw [hφ, show evalSeq (nodeX ρ i s) (F * (D * R) * f) = 0 from Subtype.ext (by
        rw [coe_evalSeq_nodeX, hFDR, mul_comm, h s i f]
        rfl), map_zero]
    · rw [hφ]
      exact (hnil f).map φ
  -- so they vanish
  have hRD : IsCoprime R D := by
    have := isCoprime_polesPoly_comp (S := (P i \ Q).erase p) (T := {p}) (K := K) (L := K) (e := 0)
      fun q hq r hr hqr => ne_of_mem_erase hq (by rw [← mem_singleton.1 hr, ← hqr, sub_zero])
    rwa [map_zero, add_zero, comp_X, ← hD'] at this
  obtain ⟨r, r', hr⟩ := h₁.of_mul_right_left.mul_left hRD
  have hcomm : ∀ f, evalSeq (nodeXi ρ i) (F * R * f) =
      evalSeq (nodeX ρ i true) (F * R * f) * evalSeq (nodeX ρ i false) (F * R * r) -
        evalSeq (nodeX ρ i false) (F * R * r) * evalSeq (nodeX ρ i true) (F * R * f) := fun f => by
    let φ : nodeAlgebra ρ i →ₐ[ℂ] Module.End ℂ (nodeAlgebra ρ i) := Algebra.lmul ℂ _
    have hφ : ∀ (S : ℕ → nodeAlgebra ρ i) f, evalSeq (fun r => φ (S r)) f = φ (evalSeq S f) :=
      fun S f => (map_evalSeq φ.toLinearMap S f).symm
    have key := (isNodeAction φ).commutator (F * R * f) (F * R * r)
    simp only [hφ, ← map_mul, ← map_sub] at key
    rw [Algebra.lmul_injective key]
    have h0 : evalSeq (nodeXi ρ i) (F * R * f * (r' * D)) = 0 := Subtype.ext (by
      rw [coe_evalSeq_nodeXi, show F * R * f * (r' * D) = f * r' * (D * (F * R)) by ring, hE,
        h.xiSeq_adapted i]
      rfl)
    rw [← add_zero (evalSeq _ (F * R * f * (F * R * r))), ← h0, ← map_add]
    congr 1
    linear_combination -(F * R * f) * hr
  have hall : ∀ k, ∀ s f, evalSeq (nodeX ρ i s) (F * R * f) ∈ J ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro s f
      rw [Submodule.pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.1 (map_evalSeq_nodeX_eq_zero (Ideal.Quotient.mkₐ ℂ J)
        (Ideal.Quotient.eq_zero_iff_mem.2 (hxi f)) s)
    | succ k ih =>
      intro s f
      have hmul : ∀ x ∈ J ^ (k + 1), ∀ y ∈ J ^ (k + 1), x * y ∈ J ^ (k + 1 + 1) := by
        intro x hx y hy
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul hx (Ideal.pow_le_self (Nat.succ_ne_zero k) hy)
      refine Ideal.Quotient.eq_zero_iff_mem.1 (map_evalSeq_nodeX_eq_zero
        (Ideal.Quotient.mkₐ ℂ (J ^ (k + 1 + 1))) (Ideal.Quotient.eq_zero_iff_mem.2 ?_) s)
      rw [hcomm]
      exact sub_mem (hmul _ (ih true f) _ (ih false r)) (hmul _ (ih false r) _ (ih true f))
  have hzero : ∀ s f, evalSeq (nodeX ρ i s) (F * R * f) = 0 := fun s f => by
    have := Ideal.pow_le_pow_right (Nat.le_succ n) (hall n s f)
    rwa [hn] at this
  intro hpole
  have := hpole (F * R) (isGeneratingPoly_iff.2 fun f => by
    rw [mul_comm, ← coe_evalSeq_nodeXi, hcomm, hzero, zero_mul, mul_zero, sub_zero]
    rfl)
  rw [eval_mul, mul_eq_zero] at this
  have hne : ∀ T : Finset ℂ, p ∉ T → (polesPoly T K).eval p ≠ 0 := fun T hT => by
    rw [polesPoly, eval_prod, prod_ne_zero_iff]
    intro q hq
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 fun hpq => hT (hpq ▸ hq))
  exact this.elim (hne _ hpQ) (hne _ (notMem_erase p _))

end QuantumGroup.GTL

namespace QuantumGroup.Yangian

open GTL

universe u v

/-- **The poles of the eigenvalues of the `ξ_i(u)` are all poles of these functions.**  On a
finite-dimensional module over a Yangian, the poles of the eigenvalues of the `ξ_i(u)` are the poles
of the rational functions `ξ_i(u)` with values in the operators of the module. -/
theorem eigenvaluePoles_eq_iUnion_xiPoles {I : Type u} [Fintype I] (C : CartanDatum I) (ħ : ℂ)
    (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] :
    ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ V = ⋃ i, xiPoles C ħ V i := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, γ, v, hv, hγ, hz⟩
    refine ⟨i, fun g hg => hz g (isGeneratingPoly_iff.2 fun f => ?_)⟩
    have := LinearMap.congr_fun (isGeneratingPoly_iff.1 hg f) v
    rw [← LinearMap.applyₗ_apply_apply, map_evalSeq] at this
    refine (smul_eq_zero_iff_left hv).1 ?_
    rw [← LinearMap.toSpanSingleton_apply, map_evalSeq]
    simpa [hγ, mul_smul] using this
  · rintro ⟨i, hz⟩
    by_cases hħ : ħ = 0
    · exact absurd (hz 1 (isGeneratingPoly_iff.2 fun f => by
        simp [hħ, evalSeq, Polynomial.sum])) (by simp)
    obtain ⟨P, K, h, -⟩ :=
      exists_isPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
    rw [xiPoles, RationalSeries.poles_const_smul hħ] at hz
    by_contra hne
    refine h.notMem_poles_xiSeq hħ (fun γ a ha hγ hp => hne ?_) hz
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ha
    refine ⟨i, γ, a x, hx, fun r => LinearMap.congr_fun (hγ r) x, ?_⟩
    rwa [show (fun r => ħ * γ r) = fun r => ħ • γ r from rfl, RationalSeries.poles_const_smul hħ]

end QuantumGroup.Yangian
