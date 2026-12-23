/-
The periods of dual bases of two Lagrangian subgroups.
-/
import Canon.Lemmas.QuantisationTheory.FrameExponent.Siegel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface

/-!
# Periods of transverse subgroups lie in Siegel's half space

If bases `a`, `b` of two Lagrangian subgroups have `a i · b j = δ i j`, the matrix of the periods
over `b` of the forms normalised on `a` is symmetric with positive definite imaginary part.  So
the frame exponent of two such subgroups is the logarithm of `det (Z / i)` of
`QuantisationTheory.frameExponent_eq_of_continuousOn`.

## Main results

* `QuantisationTheory.mul_inv_mem_siegel`: the statement for frames in `ℂⁿ`.
* `QuantisationTheory.periodRatio_mem_siegel`: the statement on a curve.
-/

noncomputable section

open Complex AlgebraicTopology BordismB
open scoped Matrix

namespace QuantisationTheory

open FarTopology.ConformalBlocks FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- The ratio of two Lagrangian frames of `ℂⁿ` that are dual for `Im (v̄ · w)` lies in Siegel's
half space. -/
theorem mul_inv_mem_siegel {P Q : Matrix (Fin n) (Fin n) ℂ} (hP0 : P.det ≠ 0)
    (hP : ∀ i j, imForm n (P i) (P j) = 0) (hQ : ∀ i j, imForm n (Q i) (Q j) = 0)
    (hPQ : ∀ i j, imForm n (P i) (Q j) = if i = j then 1 else 0) :
    Q * P⁻¹ ∈ siegelHalfSpace n := by
  have hval : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) i j,
      ((A.map (starRingEnd ℂ) * Bᵀ) i j).im = imForm n (A i) (B j) := fun A B i j => rfl
  set G := P.map (starRingEnd ℂ) * Pᵀ with hG
  set H := P.map (starRingEnd ℂ) * Qᵀ with hH
  set K := Q.map (starRingEnd ℂ) * Qᵀ with hK
  -- The Gram matrix of `P` is real, symmetric and positive definite.
  set g := G.map Complex.re with hg
  have hGg : G = g.map Complex.ofReal := by
    ext i j
    exact Complex.ext (by simp [hg]) (by simpa [hg] using (hval P P i j).trans (hP i j))
  have hsymm : ∀ (A : Matrix (Fin n) (Fin n) ℂ) i j,
      (A.map (starRingEnd ℂ) * Aᵀ) j i = starRingEnd ℂ ((A.map (starRingEnd ℂ) * Aᵀ) i j) := by
    intro A i j
    simp [Matrix.mul_apply, mul_comm]
  have hgpos : g.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
      fun {x} hx => ?_
    · simp only [hg, star_trivial, Matrix.map_apply, hG, hsymm P i j, Complex.conj_re]
    · have e : star x ⬝ᵥ g *ᵥ x =
          ∑ l, Complex.normSq (((fun k => (x k : ℂ)) ᵥ* P) l) := by
        have e' : star (fun k => (x k : ℂ)) ⬝ᵥ G *ᵥ (fun k => (x k : ℂ)) =
            star ((fun k => (x k : ℂ)) ᵥ* P) ⬝ᵥ ((fun k => (x k : ℂ)) ᵥ* P) := by
          rw [hG, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
          congr 1
          ext l
          simp [Matrix.vecMul, dotProduct]
        have h := congrArg Complex.re e'
        simpa [hGg, dotProduct, Matrix.mulVec, Complex.normSq_apply] using h
      rw [e]
      have hne : ((fun k => (x k : ℂ)) ᵥ* P) ≠ 0 := fun h => hx (funext fun k => by
        have := congrArg (fun v => (v ᵥ* P⁻¹) k) h
        simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP0.isUnit] using this)
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hne
      exact Finset.sum_pos' (fun l _ => Complex.normSq_nonneg _)
        ⟨l, Finset.mem_univ l, Complex.normSq_pos.2 hl⟩
  set k := g⁻¹.map Complex.ofReal with hk
  have hkG : k * G = 1 := by
    rw [hk, hGg]
    change (g⁻¹.map Complex.ofRealHom) * g.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hgpos.det_pos.ne'.isUnit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hk_symm : kᵀ = k := by
    ext i j
    simpa [hk] using hgpos.inv.isHermitian.apply i j
  -- The ratio in the two orders.
  set Z := (Q * P⁻¹)ᵀ with hZ
  have hQT : Qᵀ = Pᵀ * Z := by
    rw [hZ, ← Matrix.transpose_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP0.isUnit,
      Matrix.mul_one]
  have hZH : Z = k * H := by
    rw [hH, hQT, ← Matrix.mul_assoc (P.map _), ← hG, ← Matrix.mul_assoc, hkG, Matrix.one_mul]
  have hHim : H.map (starRingEnd ℂ) = H - ((2 : ℂ) * Complex.I) • 1 := by
    ext i j
    have h : (H i j).im = if i = j then 1 else 0 := (hval P Q i j).trans (hPQ i j)
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j <;> simp only [hij, if_true, if_false] at h ⊢ <;> apply Complex.ext <;>
      simp [h]
    ring
  have hKsymm : Kᵀ = K := by
    ext i j
    rw [Matrix.transpose_apply, hK, hsymm Q i j]
    exact Complex.conj_eq_iff_im.2 ((hval Q Q i j).trans (hQ i j))
  have hQconj : Q.map (starRingEnd ℂ) = (H.map (starRingEnd ℂ))ᵀ * k * P.map (starRingEnd ℂ) := by
    have h : Qᵀ = Pᵀ * (k * H) := hZH ▸ hQT
    have h' := congrArg (fun M => Matrix.map (Matrix.transpose M) (starRingEnd ℂ)) h
    have hkc : k.map (starRingEnd ℂ) = k := by ext i j; simp [hk]
    simpa [Matrix.transpose_mul, Matrix.map_mul, hk_symm, hkc, Matrix.transpose_map] using h'
  have hKeq : K = Hᵀ * k * H - ((2 : ℂ) * Complex.I) • (k * H) := by
    rw [hK, hQT, hQconj, hHim, hZH]
    have : P.map (starRingEnd ℂ) * (Pᵀ * (k * H)) = H := by
      rw [← Matrix.mul_assoc, ← hG, ← Matrix.mul_assoc, mul_eq_one_comm.1 hkG, Matrix.one_mul]
    rw [Matrix.mul_assoc ((H - _)ᵀ * k), this, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.sub_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul,
      smul_mul_assoc]
  have hZsymm : Zᵀ = Z := by
    have h := hKsymm
    rw [hKeq, Matrix.transpose_sub, Matrix.transpose_smul] at h
    simp only [Matrix.transpose_mul, hk_symm, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      sub_right_inj] at h
    rw [hZH, Matrix.transpose_mul, hk_symm]
    exact smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h
  have hZim : Z.map Complex.im = g⁻¹ := by
    ext i j
    rw [hZH, Matrix.map_apply, Matrix.mul_apply, Complex.im_sum]
    refine Eq.trans ?_ (congrFun (congrFun (Matrix.mul_one g⁻¹) i) j)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.one_apply, ← hPQ l j, ← hval P Q l j]
    simp [hk, hH]
  rw [show Q * P⁻¹ = Z from by rw [← hZsymm, hZ, Matrix.transpose_transpose]]
  exact ⟨hZsymm, hZim ▸ hgpos.inv⟩

variable {S : MarkedSurface} (C : ComplexStructure S.surface)

/-- **On a curve the periods of dual bases lie in Siegel's half space**: if `a i · b j = δ i j`,
the periods over `b` of the forms normalised on `a` form a symmetric matrix with positive definite
imaginary part. -/
theorem periodRatio_mem_siegel
    {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B)
    {a b : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    {γ δ : Fin n → ℝ → S.surface.carrier} {ω : Fin n → CovectorField S.surface.carrier}
    (hAB : ∀ i j, S.cupForm (a i) (b j) = if i = j then 1 else 0)
    (hsa : Submodule.span ℤ (Set.range a) = A)
    (hsb : Submodule.span ℤ (Set.range b) = B)
    (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i) ∧ IsDualLoop S.surface (b i) (δ i))
    (hω : letI := C.chartedSpace; ∀ j, ω j ∈ holomorphicForms S.surface.carrier)
    (hnorm : ∀ i j, pathIntegral (ω j) (γ i) = if i = j then 1 else 0) :
    (Matrix.of fun i j => pathIntegral (ω j) (δ i)) ∈ siegelHalfSpace n := by
  let := C.chartedSpace
  obtain ⟨g, per, hper⟩ := exists_isPeriodMap C
  have hn : n = g := by
    have h := (hper.isLagrangianB_span hA).two_mul_finrank isAlt_imForm nondegenerate_imForm
    obtain ⟨η, hη⟩ : ∃ η : Fin n → Fin g → ℂ, ∀ j i,
        pathIntegral (ω j) (γ i) = η j ⬝ᵥ per (a i) := by
      choose w hw using fun j => hper.exists_dotProduct (ω j) (hω j)
      exact ⟨w, fun j i => hw j _ _ (hγ i).1⟩
    have hPW : periodMatrix per a * (Matrix.of η)ᵀ = 1 := by
      ext i j
      rw [Matrix.one_apply, ← hnorm i j, hη j i, Matrix.mul_apply]
      simp [periodMatrix, dotProduct, mul_comm]
    have h1 := Matrix.rank_mul_le_left (periodMatrix per a) (Matrix.of η)ᵀ
    rw [hPW, Matrix.rank_one, Fintype.card_fin] at h1
    have h2 := h1.trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin g).le)
    rw [span_image_eq hsa, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul] at h
    have h3 : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (per ∘ a))) ≤ n :=
      (finrank_range_le_card _).trans (Fintype.card_fin n).le
    omega
  subst hn
  have hiso : ∀ {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
      {c : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}, S.surface.IsCupLagrangian L →
      Submodule.span ℤ (Set.range c) = L → ∀ i j, imForm n (per (c i)) (per (c j)) = 0 :=
    fun hL hc i j => by
      rw [hper.imForm_eq, hL.apply_eq_zero S.isCupPairing_cupForm _ (hc ▸ Submodule.subset_span
        ⟨i, rfl⟩) _ (hc ▸ Submodule.subset_span ⟨j, rfl⟩), Int.cast_zero]
  choose w hw using fun j => hper.exists_dotProduct (ω j) (hω j)
  have hval : ∀ (c : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1)
      (ε : Fin n → ℝ → S.surface.carrier), (∀ i, IsDualLoop S.surface (c i) (ε i)) →
      (Matrix.of fun i j => pathIntegral (ω j) (ε i)) =
        periodMatrix per c * (Matrix.of w)ᵀ := fun c ε hε => by
    ext i j
    rw [Matrix.of_apply, hw j _ _ (hε i), Matrix.mul_apply]
    simp [periodMatrix, dotProduct, mul_comm]
  have hinv : (periodMatrix per a)⁻¹ = (Matrix.of w)ᵀ := by
    refine Matrix.inv_eq_right_inv ((hval a γ fun i => (hγ i).1).symm.trans ?_)
    ext i j
    rw [Matrix.of_apply, hnorm i j, Matrix.one_apply]
  rw [hval b δ fun i => (hγ i).2, ← hinv]
  exact mul_inv_mem_siegel (hper.det_periodMatrix_ne_zero hA hsa) (hiso hA hsa) (hiso hB hsb)
    fun i j => by
      show imForm n (per (a i)) (per (b j)) = _
      rw [hper.imForm_eq, hAB i j]
      split_ifs <;> simp

end QuantisationTheory

end
