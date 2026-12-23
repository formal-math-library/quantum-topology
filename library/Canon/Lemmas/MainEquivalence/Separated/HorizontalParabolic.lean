import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Nilpotency.Coweight
import Canon.Lemmas.MainEquivalence.Nilpotency.SemisimplePart
import Canon.Lemmas.MainEquivalence.Separated.CocharacterFiltration
import Canon.Lemmas.MainEquivalence.Separated.ConstantCharpoly
import Canon.Lemmas.MainEquivalence.Separated.SpectralPolynomial
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic

/-!
# The parabolic subgroup of a horizontal section

Let `T` be the algebra of a torsor of a semisimple group over `S`, with a derivation over a
derivation of `S` that keeps no ideal.  A horizontal section of the coadjoint bundle that is not
nilpotent at one point has constant eigenvalues, not all zero, so it determines a proper parabolic
subgroup and an ideal of `T`, kept by the derivation, of the points at which the section lies in the
standard parabolic subalgebra.

## Main results

* `HopfAlgebra.IsReductive.exists_parabolic_ideal`.
-/

noncomputable section

universe u

open TensorProduct Matrix WithConv Polynomial SatakeTheory.Parabolic

/-- Polynomials in conjugate elements are conjugate. -/
theorem SemiconjBy.polynomial_aeval {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {w x y : A}
    (h : SemiconjBy w x y) (p : k[X]) : SemiconjBy w (aeval x p) (aeval y p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact (Algebra.commutes a w).symm
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add_right hq
  | monomial n a hp =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval x), map_mul (aeval y), aeval_X, aeval_X]
    exact hp.mul_right h

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T] {ρ : RightComodule k H T} {hρ : ρ.IsAlgebraCoaction}
  {c : PointDerivation k H →ₗ[k] T}
  (hc : ∀ ξ, ρ.coact (c ξ) = c.rTensor H (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact ξ))
  [Algebra.FiniteType k S] [Nontrivial S] (htor : hρ.IsTorsor S) {d : Derivation k S S}
  (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) {δ : Derivation k T T}
  (hδ : ∀ s, δ (algebraMap S T s) = algebraMap S T (d s)) (hδc : ∀ ξ, δ (c ξ) = 0)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (x₀ : T →ₐ[k] Ω)
  {s : Ω ⊗[k] Module.Dual k (PointDerivation k H)} (hs : ∀ ξ, coadjointValue s ξ = x₀ (c ξ))

include hc htor hd hδ hδc hs in
/-- **A horizontal section that is not nilpotent has a parabolic subgroup.** -/
theorem IsReductive.exists_parabolic_ideal [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hG : IsReductive k H) (hnil : ¬ IsNilpotentCoadjoint s) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧ ¬ Function.Injective π ∧ ∃ (I : Ideal T) (x : T →ₐ[k] Ω),
        (∀ a ∈ I, δ a ∈ I) ∧ (∀ a : S, x (algebraMap S T a) = x₀ (algebraMap S T a)) ∧
        ∀ g : WithConv (H →ₐ[k] Ω), (∀ a ∈ I, hρ.act x g a = 0) ↔
          ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H')) := by
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨ι, _, D, b, -, htorus, -, hsurj, -, hev, -⟩ := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v, hv⟩ := hG.exists_tangent_eq (D := D) hV c
  obtain ⟨p, hp, hpM⟩ := hG.exists_map_eq_charpoly (hρ := hρ) hc hv htor hd hδ hδc hV
  obtain ⟨g₀, σ, N, h₀, hN, hσN⟩ :=
    hG.exists_tangentAdjoint_eq_add hsurj V (tangentBaseChange x₀ v)
  rw [← commute_diagonal_iff] at hσN
  -- the semisimple part is not zero
  have hσ : σ ≠ 0 := by
    rintro rfl
    refine hnil ((hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV
      (v := tangentBaseChange x₀ v) fun ξ => (hs ξ).trans (WeightRep.apply_eq_trace hv x₀ ξ)).2 ?_)
    have h := V.isNilpotent_tangentMat_tangentAdjoint (g := g₀⁻¹)
      (v := tangentAdjoint g₀ (tangentBaseChange x₀ v)) (by
        rw [h₀]
        simpa using hN)
    rwa [tangentAdjoint_inv_tangentAdjoint] at h
  -- the point at which the section has the standard form
  let x := hρ.act x₀ (toConv (g₀⁻¹).toAlgHom)
  have hx : tangentBaseChange x v = tangentAdjoint g₀ (tangentBaseChange x₀ v) := by
    rw [hG.tangentBaseChange_act hc hv hV, ofConv_toConv, Points.ofAlgHom_toAlgHom, inv_inv]
  -- the eigenvalues are constant
  have ha (i : Fin n) : ∃ a : k, algebraMap k Ω a = σ (V.χ i) := by
    have h := isRoot_charpoly_add hN hσN i
    have h1 : (V.tangentMat (tangentBaseChange x₀ v)).charpoly = p.map (algebraMap k Ω) := by
      rw [V.map_tangentMat]
      refine (charpoly_map (V.tangentMat v) (x₀ : T →+* Ω)).trans ?_
      rw [← hpM, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun a => x₀.commutes a
    rw [← h₀, V.charpoly_tangentAdjoint, h1] at h
    exact (IsAlgClosed.splits p).mem_range_of_isRoot hp.ne_zero h
  choose a ha using ha
  -- the cocharacter
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨ℓ, l, hl, hℓ⟩ := D.P.exists_coweight_eq hσ
  simp only [hev] at hℓ
  have hal (i j : Fin n) (h : a i = a j) : l (V.χ i) = l (V.χ j) := by
    have h1 := hℓ (V.χ i)
    rw [← ha, h, ha, hℓ] at h1
    exact_mod_cast h1.symm
  simp only [← ha] at h₀ hσN
  choose q hq using fun j : Fin n => exists_aeval_mulVec_eq_zero_iff hN hσN hal (l (V.χ j))
  have hpar : IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction D.torus) l)) :=
    htorus ▸ isParabolic_attractor hG P.toBorelTorus l
  refine ⟨H ⧸ attractorIdeal (innerAction D.torus) l, inferInstance, inferInstance,
    Bialgebra.Quotient.mkBialgHom (R := k) _, hpar, fun hinj => hl ?_,
    Ideal.span (Set.range fun p : Fin n × Fin n => aeval (V.tangentMat v) (q p.2) p.1 p.2), x,
    fun f hf => LanglandsSpectral.derivation_mem_span_of_constants δ ?_ hf,
    fun f => hρ.act_algebraMap htor.isInvariantOver x₀ _ f, fun g => ?_⟩
  · refine V.eq_zero_of_forall_lt hG hsurj hV fun i j hij => hinj
      ((Ideal.Quotient.eq_zero_iff_mem.2 (show V.c i j ∈ attractorIdeal (innerAction D.torus) l from
        Ideal.subset_span ⟨_, by rw [map_sub]; omega, V.c_mem_grading i j⟩)).trans
          (map_zero _).symm)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact derivation_aeval_apply (hG.derivation_tangent hv hV hδc) _ i j
  · let G := Points.ofAlgHom k H g.ofConv
    have h1 (i j : Fin n) : hρ.act x g (aeval (V.tangentMat v) (q j) i j) =
        aeval (V.tangentMat (tangentBaseChange (hρ.act x g) v)) (q j) i j := by
      rw [V.map_tangentMat]
      exact congrFun₂ (aeval_algHom_apply (hρ.act x g).mapMatrix (V.tangentMat v) (q j)) i j |>.symm
    have h2 : SemiconjBy (V.mat G) (V.tangentMat (tangentBaseChange (hρ.act x g) v))
        (diagonal (fun i => algebraMap k Ω (a i)) + N) := by
      rw [SemiconjBy, hG.tangentBaseChange_act hc hv hV, hx, V.tangentMat_tangentAdjoint, h₀,
        inv_inv, ← mul_assoc, ← mul_assoc, V.mat_mul_inv, one_mul]
    have h3 (j : Fin n) : (∀ i, hρ.act x g (aeval (V.tangentMat v) (q j) i j) = 0) ↔
        ∀ i, l (V.χ i) < l (V.χ j) → g.ofConv (V.c i j) = 0 := by
      have h4 := hq j (V.mat G *ᵥ Pi.single j 1)
      rw [mulVec_mulVec, ← (h2.polynomial_aeval (q j)).eq, ← mulVec_mulVec, mulVec_single_one,
        mulVec_single_one] at h4
      refine Iff.trans ⟨fun h => ?_, fun h i => ?_⟩ h4
      · rw [show (aeval (V.tangentMat (tangentBaseChange (hρ.act x g) v)) (q j)).col j = 0 from
          funext fun i => (h1 i j).symm.trans (h i), mulVec_zero]
      · have h5 := congrArg (V.mat G⁻¹ *ᵥ ·) h
        simp only [mulVec_mulVec, V.mat_inv_mul, one_mulVec, mulVec_zero] at h5
        exact (h1 i j).trans (congrFun h5 i)
    have h4 : (∀ f ∈ Ideal.span (Set.range fun p : Fin n × Fin n =>
        aeval (V.tangentMat v) (q p.2) p.1 p.2), hρ.act x g f = 0) ↔
        ∀ j i, hρ.act x g (aeval (V.tangentMat v) (q j) i j) = 0 := by
      refine ⟨fun h j i => h _ (Ideal.subset_span ⟨(i, j), rfl⟩), fun h f hf => ?_⟩
      refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker (hρ.act x g))).2 ?_ hf)
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact h j i
    rw [h4]
    simp only [h3]
    refine Iff.trans ⟨fun h i j => h j i, fun h j i => h i j⟩
      ((V.forall_attractorIdeal_iff hV l g).symm.trans ⟨fun h => ?_, ?_⟩)
    · exact ⟨Ideal.Quotient.liftₐ _ g.ofConv h, WithConv.ofConv_injective (AlgHom.ext fun a => rfl)⟩
    · rintro ⟨w, rfl⟩ f hf
      exact (congrArg w (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero w)

end HopfAlgebra
