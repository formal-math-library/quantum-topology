/-
The signature of the invariant classes from a family with nonsingular Gram matrix.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature

/-!
# The invariant part

At the trivial character the eigenspace is that of the fixed vectors.  When some functionals
detect it up to the radical, as many vectors with nonsingular summed Gram matrix give its
signature, so the weight at the trivial character sees the signature of this matrix on the
classes supported in an open set.

## Main results

* `FarTopology.CG.signatureOn_eigenPart_zero_eq_gram`: the fixed vectors.
* `FarTopology.CG.signatureOn_weighted_classesIn_eq_gram_zero`: the classes.
-/

open Module Matrix MonoidAlgebra AlgebraicTopology
open scoped TensorProduct ComplexConjugate
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

variable {G : Type} [CommGroup G] [Fintype G]

/-- A real symmetric matrix has as Hermitian signature that of its form. -/
theorem hermitianSignature_map_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    hermitianSignature (A.map Complex.ofReal) = (Matrix.toBilin' A).signatureOn ⊤ := by
  classical
  have hH : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, map_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg _ (congrFun (congrFun hA i) j)
  have hT : (A.map Complex.ofReal)ᵀ = A.map Complex.ofReal := by rw [← transpose_map, hA]
  set B := realForm (A.map Complex.ofReal)
  have hB : B.IsSymm := realForm_isSymm hH
  let re : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) := (Algebra.linearMap ℝ ℂ).compLeft (Fin n)
  let im : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) := Complex.I • re
  have hre : ∀ x y, B (re x) (re y) = Matrix.toBilin' A x y := fun x y => by
    simp [B, re, realForm_apply, Matrix.toBilin'_apply', dotProduct, mulVec, Complex.re_sum]
  have him : ∀ x y, B (im x) (im y) = Matrix.toBilin' A x y := fun x y => by
    rw [← hre]
    simp [B, im, realForm_apply, Complex.re_sum,
      dotProduct, mulVec, Finset.mul_sum, re]
  have hmix : ∀ x y, B (re x) (im y) = 0 := fun x y => by
    simp [B, im, re, realForm_apply, dotProduct, mulVec, Complex.re_sum, Complex.mul_re,
      Complex.mul_im]
  have hsup : LinearMap.range re ⊔ LinearMap.range im = ⊤ := eq_top_iff.2 fun c _ => by
    rw [show c = re (fun i => (c i).re) + im (fun i => (c i).im) from funext fun i => by
      simp [re, im, mul_comm Complex.I, Complex.re_add_im]]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have hone : ∀ (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ)),
      (∀ x y, B (f x) (f y) = Matrix.toBilin' A x y) →
        B.signatureOn (LinearMap.range f) = (Matrix.toBilin' A).signatureOn ⊤ := fun f hf =>
    LinearMap.BilinForm.signatureOn_eq_of_pullback B _ (p := f) (p' := LinearMap.id) rfl
      LinearMap.range_id fun x => hf x x
  have h := Knot.CassonGordon.signatureOn_realification (B := B) hH hB fun c => by
    simp only [B, realForm_apply, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply,
      RCLike.star_def]
    rw [Finset.sum_comm]
    exact congrArg Complex.re (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [← congrFun (congrFun hT i) j, transpose_apply]; ring)
  rw [← hsup, LinearMap.BilinForm.signatureOn_sup hB (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact hmix x y), hone re hre, hone im him] at h
  omega

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {C : LinearMap.BilinForm ℝ V} {σ : Representation ℝ G V} {ι : Type*} [Fintype ι]
  (χ : G →* Circle)

/-- **The signature of the fixed vectors from a nonsingular Gram matrix.** -/
theorem signatureOn_eigenPart_zero_eq_gram (hC : C.IsSymm)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (L : ι → V →ₗ[ℝ] ℝ)
    (hgen : ∀ v ∈ LinearMap.BilinForm.eigenPart χ σ 0,
      (∀ l g, L l (σ g v) = 0) → v ∈ LinearMap.ker C)
    {n : ℕ} (y : Fin n → V) (hcard : Fintype.card ι ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = ∑ k, C (y i) (σ k (y j))) (hdet : A.det ≠ 0) :
    C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 0) =
      hermitianSignature (A.map Complex.ofReal) := by
  classical
  set E := LinearMap.BilinForm.eigenPart χ σ 0
  set R := E ⊓ LinearMap.ker C
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfix : ∀ h : G, ∀ v ∈ E, σ h v = v := fun h v hv => by
    rw [← asAlgebraHom_of_mem_eigenPart hv, asAlgebraHom_eigenIdempotent_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    rw [map_smul, Equiv.coe_mulLeft, map_mul σ, Module.End.mul_apply, pow_zero, pow_zero]
  let z : Fin n → V := fun i => ∑ g, σ g (y i)
  have hzσ : ∀ h i, σ h (z i) = z i := fun h i => by
    simp only [z, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by
      rw [Equiv.coe_mulLeft, map_mul σ, Module.End.mul_apply]
  let T : (Fin n → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ z
  have hT : ∀ c, T c = ∑ i, c i • z i := fun c => Fintype.linearCombination_apply ℝ z c
  have hTE : LinearMap.range T ≤ E := by
    rintro _ ⟨c, rfl⟩
    refine ⟨T c, ?_⟩
    rw [asAlgebraHom_eigenIdempotent_apply]
    have h1 : ∀ g, σ g (T c) = T c := fun g => by simp [hT, hzσ]
    simp only [h1, pow_zero, Complex.one_re, mul_one, ← Finset.sum_smul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, MonoidAlgebra.eigenMultiplicity_zero, Nat.cast_one]
    rw [mul_one_div_cancel hc, one_smul]
  have hzz : ∀ i j, C (z i) (z j) = (Fintype.card G : ℝ) * A i j := fun i j => by
    calc C (z i) (z j) = ∑ g, C (σ g (y i)) (z j) := by
          show C (∑ g, σ g (y i)) (z j) = _
          rw [map_sum C, LinearMap.sum_apply]
      _ = ∑ g : G, C (σ g (y i)) (σ g (z j)) := by simp only [hzσ]
      _ = ∑ g : G, C (y i) (z j) := by simp only [hσ]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
          simp only [z, map_sum]
  have hval : ∀ c c', C (T c) (T c') = (Fintype.card G : ℝ) * Matrix.toBilin' A c c' :=
    fun c c' => by
    simp only [hT, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hzz,
      Matrix.toBilin'_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinj : ∀ c, T c ∈ LinearMap.ker C → c = 0 := fun c hc' => by
    have h0 : ∀ c', c ⬝ᵥ A *ᵥ c' = 0 := fun c' => by
      have := hval c c'
      rw [LinearMap.mem_ker.1 hc', LinearMap.zero_apply, Matrix.toBilin'_apply'] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hc
    exact Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => by
      have := h0 (Pi.single j 1)
      rwa [dotProduct_mulVec, dotProduct_single, mul_one] at this)
  have hTinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun c hc' =>
    hinj c (by rw [hc']; exact Submodule.zero_mem _)
  have hdisj : Disjoint (LinearMap.range T) R := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hR
    rw [hinj c hR.2, map_zero]
  have hbound : finrank ℝ E ≤ finrank ℝ R + Fintype.card ι := by
    let Λ : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi L
    have hker : (LinearMap.ker (Λ.domRestrict E)).map E.subtype ≤ R := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v.2, hgen _ v.2 fun l g => ?_⟩
      show L l (σ g (v : V)) = 0
      rw [hfix g _ v.2]
      exact congrFun hv l
    have h1 := LinearMap.finrank_range_add_finrank_ker (Λ.domRestrict E)
    have h2 := Submodule.finrank_mono hker
    rw [Submodule.finrank_map_subtype_eq] at h2
    have h3 := Submodule.finrank_le (LinearMap.range (Λ.domRestrict E))
    rw [Module.finrank_fintype_fun_eq_card] at h3
    omega
  have hsup : LinearMap.range T ⊔ R = E := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hTE inf_le_left) ?_
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) R
    rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hTinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hR0 : ∀ x ∈ R, ∀ w, C x w = 0 := fun x hx w => by
    rw [LinearMap.mem_ker.1 hx.2, LinearMap.zero_apply]
  have hAs : Aᵀ = A := by
    ext i j
    rw [transpose_apply, hA, hA]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun k => ?_
    rw [Equiv.inv_apply, ← hσ k (y i) (σ k⁻¹ (y j)), σ.self_inv_apply, hC.eq]
  rw [← hsup, LinearMap.BilinForm.signatureOn_sup hC fun x _ w hw => by
    rw [hC.eq]; exact hR0 w hw x, hermitianSignature_map_ofReal hAs]
  have hRsig : C.signatureOn R = 0 :=
    (LinearMap.BilinForm.signatureOn_eq_of_pullback C (0 : LinearMap.BilinForm ℝ V)
      (p := R.subtype) (p' := 0) (Submodule.range_subtype _) LinearMap.range_zero fun x => by
        simpa using hR0 x x.2 x).trans (LinearMap.BilinForm.signatureOn_bot _)
  rw [hRsig, add_zero]
  refine (LinearMap.BilinForm.signatureOn_eq_of_pullback C
    ((Fintype.card G : ℝ) • Matrix.toBilin' A) (p := T) (p' := LinearMap.id) rfl LinearMap.range_id
      fun c => hval c c).trans (LinearMap.BilinForm.signatureOn_smul_of_pos _ _ ?_)
  exact Nat.cast_pos.2 Fintype.card_pos

end Algebra

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {O : singularChain Y 4 → Y → Prop} [MulAction G Y] [ContinuousConstSMul G Y] {U : Set Y}
  {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The piece lemma at the trivial character.** -/
theorem signatureOn_weighted_classesIn_eq_gram_zero (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (χ : G →* Circle)
    (c : ι → singularChain Y 2) (hc : ∀ l, singularChainBoundary Y 2 (c l) = 0)
    (hgen : ∀ a : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) U →
      (∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
        ∑ g : G, Finsupp.linearCombination ℤ a (translate g 2 z) = 0)
    (hcard : Fintype.card ι ≤ n) {φ : Fin n → singularCochain Y ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles U 2) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : ∀ i j, A i j = ∑ g : G, Oriented.selfPairing hO (k := 2) rfl (cocycleClass (hφ i).2)
      (cohomologyRep G Y 2 g (cocycleClass (hφ j).2)))
    (hdet : A.det ≠ 0) {q₀ : MonoidAlgebra ℚ G} (he₀ : q₀.mapDomain (·⁻¹) = q₀)
    (hq₀ : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₀))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 0)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    (B.weighted (cohomologyRep G Y 2) q₀).signatureOn (classesIn U 2) =
      B.signatureOn (classesIn U 2) - 2 * hermitianSignature (A.map (Rat.cast : ℚ → ℂ)) := by
  intro B
  obtain ⟨σ, C, L, hfin, hCs, hCi, hsig, hker, hCB, -⟩ := exists_eigen_realification hO hg hU hinv
    χ 0 c hc (fun a ha hl z hzU hz => by simpa using hgen a ha hl z hzU hz) he₀ hq₀
  have hd : (A.map (Rat.castHom ℝ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hdet ((map_eq_zero _).1 h)
  rw [hsig, signatureOn_eigenPart_zero_eq_gram χ hCs hCi L hker
    (fun i => 1 ⊗ₜ ⟨_, mk_mem_classesIn (hφ i)⟩) hcard (A := A.map (Rat.castHom ℝ)) (fun i j => ?_)
    hd, Matrix.map_map]
  · congr 3
  · rw [map_apply, hA, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hCB, eq_ratCast]

end FarTopology.CG
