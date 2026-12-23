/-
Integral fractions of functions on commuting pairs of points with a regular member.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Joint
import Canon.Lemmas.StatementNotions.GenusOne.AveragedMatrix
import Canon.Lemmas.StatementNotions.GenusOne.CommutingTrace
import Canon.Lemmas.StatementNotions.GenusOne.EquivariantExtension
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues

/-!
# Integral fractions on commuting pairs

Let `f` and `g` be invariant functions of commuting pairs of points of a reductive group, and let a
function `e` of two points satisfy `f e = g` on the commuting pairs of the maximal torus and its
normaliser.  Then some function `e'` satisfies `f e' = g` on all commuting pairs with a regular
member.  The average of `e` over the normaliser is the trace with an equivariant matrix of functions
on the torus, which is integral over the class functions; up to the discriminant this matrix extends
to the group, and the traces of its products are functions on commuting pairs.

## Main results

* `StatementNotions.GenusOne.exists_productMap_eq`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs TensorProduct Polynomial SatakeCategory WithConv
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- A value of a polynomial in a matrix of functions. -/
theorem map_aeval_matrix {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) A) (p : A[X]) :
    (aeval M p).map f = aeval (M.map f) (p.map f) := by
  rw [aeval_def, aeval_def, eval₂_map]
  refine (hom_eval₂ p _ f.mapMatrix M).trans ?_
  congr 1
  ext a i j
  by_cases h : i = j <;> simp [h, Matrix.algebraMap_matrix_apply]

/-- A value of a polynomial at a conjugate element. -/
theorem aeval_mul_mul {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {u v : A} (huv : u * v = 1)
    (hvu : v * u = 1) (a : A) (q : K[X]) : aeval (u * a * v) q = u * aeval a q * v := by
  have h (n : ℕ) : (u * a * v) ^ n = u * a ^ n * v := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, huv]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc v u, hvu, one_mul]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n r => rw [aeval_monomial, aeval_monomial, h, ← Algebra.smul_def, ← Algebra.smul_def,
      mul_smul_comm, smul_mul_assoc]

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- A function of two points is the trace of a product with a matrix of coefficients. -/
theorem exists_productMap_eq_trace (e : H ⊗[ℂ] H) : ∃ (N : ℕ) (c : Fin N → Fin N → H)
    (E : Matrix (Fin N) (Fin N) H), FDComod.IsComatrix (k := ℂ) c ∧ ∀ x y : Points ℂ H ℂ,
      Algebra.TensorProduct.productMap x.hom y.hom e =
        (E.map x.hom * pointMatrix c y).trace := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset e
  obtain ⟨N, c, hc, hs⟩ := exists_comatrix_subset (S.image Prod.snd)
  have h1 (q : S) : ∃ l : Fin N × Fin N → ℂ, ∑ p, l p • c p.1 p.2 = q.1.2 :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs (Finset.mem_image_of_mem _ q.2))
  choose l hl using h1
  refine ⟨N, c, .of fun j i => ∑ q : S, l q (i, j) • q.1.1, hc, fun x y => ?_⟩
  conv_lhs => rw [hS, ← Finset.sum_coe_sort]
  simp only [← hl, map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_smul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rfl

/-- A class function has the same value at conjugate points. -/
theorem hom_conj_of_mem_classFunctions {D : H} (hD : D ∈ classFunctions ℂ H) (x y : Points ℂ H ℂ) :
    (y * x * y⁻¹).hom D = x.hom D := by
  have h : x.hom (pointConjugation y.hom D) = (y * x * y⁻¹).hom D := by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact apply_rightShift (pointInv y.hom) (y * x).hom D
  rw [← h, mem_classFunctions.1 hD]

variable {Λ Y ι : Type} [AddCommGroup Λ] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- A matrix of functions on the torus is integral over the class functions. -/
theorem exists_monic_aeval_eq_zero [Algebra.FiniteType ℂ H] [IsReduced H]
    [IsDomain (AddMonoidAlgebra ℂ Λ)] (hφ : Function.Surjective φ₀) {N : ℕ}
    (β : Matrix (Fin N) (Fin N) (AddMonoidAlgebra ℂ Λ)) :
    ∃ p : (classFunctions ℂ H)[X],
      p.Monic ∧ aeval β (p.map (classRestriction φ₀).toRingHom) = 0 := by
  let _ : Algebra (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    (classRestriction φ₀).toRingHom.toAlgebra
  have : Algebra.IsIntegral (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    ⟨isIntegral_classRestriction φ₀ hφ⟩
  obtain ⟨p, hp, h⟩ := isIntegral_trans (R := classFunctions ℂ H) β β.isIntegral
  exact ⟨p, hp, by rw [aeval_def, eval₂_map]; exact h⟩

variable [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] {R : RootDatum ι Λ Y}

/-- **Integral fractions of functions on commuting pairs** with a regular member. -/
theorem exists_productMap_eq (F : RootDecomposition φ₀ R) {ω : WithConv (H →ₗ[ℂ] ℂ)}
    (h1 : ω.ofConv 1 = 1) (h0 : ∀ a : H, (∀ n ∈ torusNormaliser φ₀, n.hom a = 0) → ω.ofConv a = 0)
    (hω : ∀ n ∈ torusNormaliser φ₀, toConv n.hom.toLinearMap * ω = ω) {D : H}
    (hD : D ∈ classFunctions ℂ H)
    (hDr : ∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hDs : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {f g e : H ⊗[ℂ] H}
    (hf : ∀ h x y : Points ℂ H ℂ, Commute x y →
      Algebra.TensorProduct.productMap (h * x * h⁻¹).hom (h * y * h⁻¹).hom f =
        Algebra.TensorProduct.productMap x.hom y.hom f)
    (hg : ∀ h x y : Points ℂ H ℂ, Commute x y →
      Algebra.TensorProduct.productMap (h * x * h⁻¹).hom (h * y * h⁻¹).hom g =
        Algebra.TensorProduct.productMap x.hom y.hom g)
    (he : ∀ τ, ∀ n ∈ torusNormaliser φ₀, Commute (torusPoints φ₀ τ) n →
      Algebra.TensorProduct.productMap (torusPoints φ₀ τ).hom n.hom (f * e - g) = 0) :
    ∃ e' : H ⊗[ℂ] H, ∀ x y : Points ℂ H ℂ, Commute x y → x.hom D ≠ 0 →
      Algebra.TensorProduct.productMap x.hom y.hom (f * e' - g) = 0 := by
  by_cases hD0 : D = 0
  · exact ⟨0, fun x y _ h => absurd (by rw [hD0, map_zero]) h⟩
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  have : IsDomain H := isDomain_of_connectedSpace ℂ H
  obtain ⟨_, _⟩ := finiteType_connectedSpace_addMonoidAlgebra ℂ Λ
  have : IsDomain (AddMonoidAlgebra ℂ Λ) := isDomain_of_connectedSpace ℂ _
  have hDc := hom_conj_of_mem_classFunctions hD
  obtain ⟨N, c, E, hc, hE⟩ := exists_productMap_eq_trace e
  obtain ⟨β, hβ, hβ'⟩ := exists_averaged_matrix hc h1 h0 hω E
  obtain ⟨k, B, hB, hB'⟩ := exists_equivariant_extension F hc hDc hDr hDs hβ
  obtain ⟨p, hp, hpβ⟩ := exists_monic_aeval_eq_zero F.surjective (β.map φ₀)
  let P : H[X] := p.map (classFunctions ℂ H).val.toRingHom
  have hP : P.Monic := hp.map _
  have hinv (h : Points ℂ H ℂ) : pointMatrix c h⁻¹ * pointMatrix c h = 1 := by
    rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
  have hinv' (h : Points ℂ H ℂ) : pointMatrix c h * pointMatrix c h⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  have h2 : aeval B (P.scaleRoots (D ^ k)) = 0 := by
    ext i j
    refine (mul_eq_zero.1 (eq_zero_of_forall_point (k := ℂ) fun z => ?_)).resolve_left hD0
    rw [map_mul]
    by_cases hz : z D = 0
    · rw [hz, zero_mul]
    obtain ⟨h, τ, hzh⟩ := hDs (.of z) hz
    have h3 := map_aeval_matrix (z : H →+* ℂ) B (P.scaleRoots (D ^ k))
    have h4 : P.map (z : H →+* ℂ) = (p.map (classRestriction φ₀).toRingHom).map
        (τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ) := by
      ext n
      simp only [P, coeff_map]
      refine Eq.trans ?_ (hom_conj_of_mem_classFunctions (p.coeff n).2 (torusPoints φ₀ τ) h)
      rw [← hzh]
      rfl
    have h5 : aeval (β.map (torusPoints φ₀ τ).hom) (P.map (z : H →+* ℂ)) = 0 := by
      have h6 := map_aeval_matrix (τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ) (β.map φ₀)
        (p.map (classRestriction φ₀).toRingHom)
      rw [hpβ, ← h4] at h6
      exact h6.symm.trans (by ext; simp)
    have h7 : B.map z = algebraMap ℂ _ (z (D ^ k)) *
        (pointMatrix c h * β.map (torusPoints φ₀ τ).hom * pointMatrix c h⁻¹) := by
      have h8 := hB' h τ
      rw [← hzh, ← hDc _ h, ← hzh, ← map_pow] at h8
      rw [← Algebra.smul_def]
      exact h8
    have h9 := scaleRoots_aeval_eq_zero (r := z (D ^ k)) (p := P.map (z : H →+* ℂ))
      (a := pointMatrix c h * β.map (torusPoints φ₀ τ).hom * pointMatrix c h⁻¹)
      (by rw [aeval_mul_mul (hinv' h) (hinv h), h5, mul_zero, zero_mul])
    rw [map_scaleRoots _ _ _ (by simp [hP.leadingCoeff])] at h3
    exact mul_eq_zero_of_right _
      (congrFun (congrFun (h3.trans ((congrArg (aeval · _) h7).trans h9)) i) j)
  obtain ⟨e', he'⟩ := exists_trace_eq hc B hB (D := D ^ k)
    (fun x y => by rw [map_pow, map_pow, hDc]) hP h2
  refine ⟨e', fun x y hxy hx => ?_⟩
  obtain ⟨h, τ, rfl⟩ := hDs x hx
  rw [hDc] at hx
  -- the conjugate pair of the torus and its normaliser
  obtain ⟨n, rfl⟩ : ∃ n, y = h * n * h⁻¹ := ⟨h⁻¹ * y * h, by group⟩
  have hn : Commute (torusPoints φ₀ τ) n := (Commute.conj_iff h).1 hxy
  have hnΓ : n ∈ torusNormaliser φ₀ := mem_torusNormaliser F (hDr τ hx)
    (by rw [← hn.eq, mul_inv_cancel_right])
  have h3 : Algebra.TensorProduct.productMap (h * torusPoints φ₀ τ * h⁻¹).hom (h * n * h⁻¹).hom e' =
      (β.map (torusPoints φ₀ τ).hom * pointMatrix c n).trace := by
    have h4 := he' _ _ hxy (by rw [map_pow, hDc]; exact pow_ne_zero k hx)
    rw [map_pow, hDc, hB', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h4
    rw [mul_left_cancel₀ (pow_ne_zero k hx) h4, pointMatrix_mul hc, pointMatrix_mul hc,
      Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (pointMatrix c h⁻¹), hinv, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (pointMatrix c h⁻¹), hinv,
      Matrix.one_mul]
  rw [map_sub, map_mul, h3, hf _ _ _ hn, hg _ _ _ hn, sub_eq_zero]
  refine hβ' (torusPoints φ₀ τ)
    (Algebra.TensorProduct.productMap (torusPoints φ₀ τ).hom n.hom f •
      Matrix.traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (pointMatrix c n)) _ fun m hm => ?_
  obtain ⟨τ', hτ'⟩ := (Subgroup.mem_normalizer_iff''.1 hm (torusPoints φ₀ τ)).1 ⟨τ, rfl⟩
  have h4 := he τ' (m⁻¹ * n * m) (mul_mem (mul_mem (inv_mem hm) hnΓ) hm) (by
    have h5 := (Commute.conj_iff m⁻¹).2 hn
    rwa [inv_inv, ← hτ'] at h5)
  have h5 := hf m⁻¹ _ _ hn
  have h6 := hg m⁻¹ _ _ hn
  rw [inv_inv] at h5 h6
  rw [hτ', map_sub, map_mul, h5, h6, hE, sub_eq_zero] at h4
  rw [← h4]
  change Algebra.TensorProduct.productMap (torusPoints φ₀ τ).hom n.hom f *
    (pointMatrix c m * E.map (m⁻¹ * torusPoints φ₀ τ * m).hom * pointMatrix c m⁻¹ *
      pointMatrix c n).trace = _
  rw [pointMatrix_mul hc (m⁻¹ * n), pointMatrix_mul hc m⁻¹, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (pointMatrix c m)]
  simp only [Matrix.mul_assoc]

end StatementNotions.GenusOne

end
