/-
The tori of an excision as complex curves of the cylinder.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces

/-!
# The tori of an excision as complex curves

The almost complex structure `J` of auxiliary data is given by its field `J (∂/∂t)`.  This field is
the positive normal of the two tori exactly when `J` makes each `{0} × T` a complex curve with the
given orientation.

## Main results

* `FarTopology.Excision.TorusExcision.tfae_complexTori`: adapted data are those whose `J` turns the
  tangent planes of the tori in the positive sense.
-/

open scoped Manifold ContDiff Matrix
open Set Matrix Module
open InstantonWeb

noncomputable section

namespace FarTopology.Excision

private theorem cons_apply (s : ℝ) (v : Fin 3 → ℝ) :
    (Fin.cons s v : Fin 4 → ℝ) 2 = v 1 ∧ (Fin.cons s v : Fin 4 → ℝ) 3 = v 2 := ⟨rfl, rfl⟩

private theorem dotProduct_productGram (G : Matrix (Fin 3) (Fin 3) ℝ) (s t : ℝ)
    (v w : Fin 3 → ℝ) :
    (Fin.cons s v : Fin 4 → ℝ) ⬝ᵥ productGram G *ᵥ Fin.cons t w = s * t + v ⬝ᵥ G *ᵥ w := by
  simp [productGram, dotProduct, mulVec, Fin.sum_univ_succ, cons_apply]

/-- The field `f = J (∂/∂t)` is the positive normal of the plane where the last of the coordinates
`P v` is zero exactly when `J` turns this plane in the positive sense. -/
private theorem sign_eq_iff {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (h2 : J * J = -1)
    (ho : Jᵀ * productGram G * J = productGram G)
    (hp : ∀ v u, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det)
    (hf : J *ᵥ Pi.single 0 1 = Fin.cons 0 f)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : 0 < P.det) :
    (∀ v, SignType.sign (f ⬝ᵥ G *ᵥ v) = SignType.sign ((P *ᵥ v) 2)) ↔
      ∀ v ≠ 0, (P *ᵥ v) 2 = 0 → ∃ w, J *ᵥ Fin.cons 0 v = Fin.cons 0 w ∧ (P *ᵥ w) 2 = 0 ∧
        0 < (P *ᵥ v) 0 * (P *ᵥ w) 1 - (P *ᵥ v) 1 * (P *ᵥ w) 0 := by
  have he : (Pi.single 0 1 : Fin 4 → ℝ) = Fin.cons 1 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [he] at hf
  have hm (x y : Fin 4 → ℝ) :
      J *ᵥ x ⬝ᵥ productGram G *ᵥ J *ᵥ y = x ⬝ᵥ productGram G *ᵥ y := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ho]
  have hJJ (x : Fin 4 → ℝ) : J *ᵥ J *ᵥ x = -x := by
    rw [mulVec_mulVec, h2, neg_mulVec, one_mulVec]
  have hff : f ⬝ᵥ G *ᵥ f = 1 := by
    have h := hm (Fin.cons 1 0) (Fin.cons 1 0)
    rw [hf, dotProduct_productGram, dotProduct_productGram] at h
    simpa using h
  have hJ (v : Fin 3 → ℝ) : ∃ w, J *ᵥ Fin.cons 0 v = Fin.cons (-(f ⬝ᵥ G *ᵥ v)) w ∧
      f ⬝ᵥ G *ᵥ w = 0 ∧ 0 ≤ (Matrix.of ![f, v, w]).det := by
    obtain ⟨s, w, h⟩ : ∃ s w, J *ᵥ Fin.cons 0 v = (Fin.cons s w : Fin 4 → ℝ) :=
      ⟨_, _, (Fin.cons_self_tail _).symm⟩
    have h1 := hm (Fin.cons 1 0) (J *ᵥ Fin.cons 0 v)
    have h3 := hm (Fin.cons 1 0) (Fin.cons 0 v)
    have h4 := hp (Fin.cons 1 0) (Fin.cons 0 v)
    rw [hJJ, hf, h, mulVec_neg, dotProduct_neg, dotProduct_productGram,
      dotProduct_productGram] at h1
    rw [hf, h, dotProduct_productGram, dotProduct_productGram] at h3
    rw [hf, h] at h4
    refine ⟨w, ?_, by simpa using h3, ?_⟩
    · rw [h]
      congr 1
      simpa using h1.symm
    · rw [det_succ_row_zero] at h4
      simpa [Fin.sum_univ_four, det_fin_three, Fin.succAbove, cons_apply] using h4
  have hdet (v w : Fin 3 → ℝ) (hv : (P *ᵥ v) 2 = 0) (hw : (P *ᵥ w) 2 = 0) :
      (P *ᵥ f) 2 * ((P *ᵥ v) 0 * (P *ᵥ w) 1 - (P *ᵥ v) 1 * (P *ᵥ w) 0) =
        P.det * (Matrix.of ![f, v, w]).det := by
    have h : Matrix.of ![P *ᵥ f, P *ᵥ v, P *ᵥ w] = Matrix.of ![f, v, w] * Pᵀ := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [mul_comm P.det, ← det_transpose P, ← det_mul, ← h, det_fin_three]
    simp [hv, hw]
    ring
  constructor
  · intro h v hv0 hv
    obtain ⟨w, h1, h3, h4⟩ := hJ v
    have h5 : f ⬝ᵥ G *ᵥ v = 0 := by
      have := h v
      rwa [hv, sign_zero, sign_eq_zero_iff] at this
    have h6 : (P *ᵥ w) 2 = 0 := by
      have := h w
      rwa [h3, sign_zero, eq_comm, sign_eq_zero_iff] at this
    have h7 : 0 < (P *ᵥ f) 2 := by
      have := h f
      rwa [hff, sign_one, eq_comm, sign_eq_one_iff] at this
    rw [h5, neg_zero] at h1
    refine ⟨w, h1, h6, lt_of_le_of_ne (nonneg_of_mul_nonneg_right
      ((hdet v w hv h6).symm ▸ mul_nonneg hP.le h4) h7) fun h0 => ?_⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, P *ᵥ w = c • P *ᵥ v := by
      obtain h8 | h8 := eq_or_ne ((P *ᵥ v) 0) 0
      · have h9 : (P *ᵥ v) 1 ≠ 0 := fun h9 => hv0 <| Matrix.eq_zero_of_mulVec_eq_zero hP.ne' <| by
          ext i
          fin_cases i
          exacts [h8, h9, hv]
        have h10 : (P *ᵥ w) 0 = 0 := by simpa [h8, h9] using h0
        refine ⟨(P *ᵥ w) 1 / (P *ᵥ v) 1, funext fun i => ?_⟩
        fin_cases i
        · simp [h8, h10]
        · simp [h9]
        · simp [hv, h6]
      · refine ⟨(P *ᵥ w) 0 / (P *ᵥ v) 0, funext fun i => ?_⟩
        fin_cases i
        · simp [h8]
        · have : (P *ᵥ w) 1 = (P *ᵥ w) 0 / (P *ᵥ v) 0 * (P *ᵥ v) 1 := by
            field_simp
            linarith
          simpa using this
        · simp [hv, h6]
    obtain rfl : w = c • v := sub_eq_zero.1 <| Matrix.eq_zero_of_mulVec_eq_zero hP.ne' <| by
      rw [mulVec_sub, mulVec_smul, hc, sub_self]
    have h9 := hJJ (Fin.cons 0 v)
    have h10 : (Fin.cons 0 (c • v) : Fin 4 → ℝ) = c • Fin.cons 0 v := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [h1, h10, mulVec_smul, h1, h10, smul_smul] at h9
    refine hv0 (funext fun i => ?_)
    have h11 : c * c * v i = -v i := by simpa using congrFun h9 i.succ
    have : (c * c + 1) * v i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left
      (add_pos_of_nonneg_of_pos (mul_self_nonneg c) one_pos).ne'
  · intro h
    let u (i : Fin 3) : Fin 3 → ℝ := P⁻¹ *ᵥ Pi.single i 1
    have hu (i : Fin 3) : P *ᵥ u i = Pi.single i 1 := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hP.ne'.isUnit, one_mulVec]
    have hperp (v : Fin 3 → ℝ) (hv : (P *ᵥ v) 2 = 0) : f ⬝ᵥ G *ᵥ v = 0 := by
      obtain rfl | hv0 := eq_or_ne v 0
      · simp
      obtain ⟨w, h1, -⟩ := h v hv0 hv
      obtain ⟨w', h1', -⟩ := hJ v
      simpa using congrFun (h1'.symm.trans h1) 0
    have hlin (v : Fin 3 → ℝ) : f ⬝ᵥ G *ᵥ v = (P *ᵥ v) 2 * (f ⬝ᵥ G *ᵥ u 2) := by
      have h1 := hperp (v - (P *ᵥ v) 2 • u 2) (by rw [mulVec_sub, mulVec_smul, hu]; simp)
      rwa [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, sub_eq_zero] at h1
    have hv : (P *ᵥ u 0) 2 = 0 := by rw [hu]; simp
    obtain ⟨w, h1, h3, h4⟩ := h (u 0) (fun h0 => by simpa [h0] using congrFun (hu 0) 0) hv
    obtain ⟨w', h1', -, h5⟩ := hJ (u 0)
    obtain rfl : w' = w := (Fin.cons_inj.1 (h1'.symm.trans h1)).2
    have h6 : 0 ≤ (P *ᵥ f) 2 :=
      nonneg_of_mul_nonneg_left ((hdet _ _ hv h3).symm ▸ mul_nonneg hP.le h5) h4
    have h7 := hlin f
    have h8 : 0 < f ⬝ᵥ G *ᵥ u 2 := by
      by_contra h8
      nlinarith [not_lt.1 h8]
    intro v
    rw [hlin v, sign_mul, sign_pos h8, mul_one]

/-- Two positive frames: the coordinates for one are given by those for the other and a matrix of
positive determinant. -/
theorem exists_det_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {o : Orientation ℝ V (Fin (finrank ℝ (Coord 3)))} {L C : Coord 3 →ₗ[ℝ] V}
    (hL : Manifold.frameSign o (fun k => L
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1)
    (hC : Manifold.frameSign o (fun k => C
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, 0 < P.det ∧ ∀ v e : Coord 3, L v = C e ↔ ⇑e = P *ᵥ ⇑v := by
  let σ : Fin (finrank ℝ (Coord 3)) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
  have h {L : Coord 3 →ₗ[ℝ] V} (hL : Manifold.frameSign o (fun k => L
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1) :
      ∃ b : Basis (Fin (finrank ℝ (Coord 3))) ℝ V, b.orientation = o ∧ ∀ v : Coord 3,
        L v = ∑ k, v (σ k) • b k := by
    obtain ⟨b, hb, ho⟩ : ∃ b : Basis (Fin (finrank ℝ (Coord 3))) ℝ V, (⇑b = fun k => L
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) ∧
          b.orientation = o := by
      by_contra h
      rw [Manifold.frameSign, if_neg h] at hL
      norm_num at hL
    refine ⟨b, ho, fun v => ?_⟩
    have hv : v = ∑ k, v (σ k) • EuclideanSpace.single (σ k) (1 : ℝ) := by
      rw [σ.sum_comp fun k => v k • (EuclideanSpace.single k (1 : ℝ) : Coord 3)]
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three]
    refine (congrArg L hv).trans ?_
    rw [map_sum, hb]
    exact Finset.sum_congr rfl fun k _ => map_smul L _ _
  obtain ⟨b₁, ho₁, h₁⟩ := h hL
  obtain ⟨b₂, ho₂, h₂⟩ := h hC
  refine ⟨(b₂.toMatrix b₁).submatrix σ.symm σ.symm, ?_, fun v e => ?_⟩
  · rw [det_submatrix_equiv_self, ← Basis.det_apply, ← Basis.orientation_eq_iff_det_pos, ho₁, ho₂]
  · rw [h₁, h₂, ← b₂.repr.injective.eq_iff, Finsupp.ext_iff, funext_iff, ← σ.forall_congr_right]
    refine forall_congr' fun k => ?_
    have h3 : (b₂.repr (∑ l, v (σ l) • b₁ l)) k =
        ((b₂.toMatrix b₁).submatrix σ.symm σ.symm *ᵥ ⇑v) (σ k) := by
      rw [mulVec, dotProduct, ← σ.sum_comp]
      simp [Basis.toMatrix_apply, mul_comm]
    have h4 : (b₂.repr (∑ l, e (σ l) • b₂ l)) k = e (σ k) := by
      rw [b₂.repr_sum_self fun l => e (σ l)]
    exact ⟨fun h => h4.symm.trans (h.symm.trans h3), fun h => h3.trans (h.symm.trans h4.symm)⟩

/-- The height of a vector in the coordinates of the torus times the line. -/
private theorem mfderiv_torusCoord_snd (q e : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q e).2 = e 2 := by
  have h1 : MDifferentiableAt (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q :=
    isLocalDiffeomorph_torusCoord.mdifferentiable (by simp) q
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.snd ∘ torusCoord) q =
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  rw [mfderiv_comp q mdifferentiableAt_snd h1, mfderiv_snd] at h2
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L e) h2

variable {X X' : TwistedLink}

/-- The matrices `J` are the almost complex structure of the data `a`: that of the cylinder which is
invariant under translation, orthogonal and positive, with `J (∂/∂t)` the field of the data. -/
def TwistedFloerData.IsComplexStructure {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) (J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i, ∀ x ∈ a.atlas.domain i, J i x * J i x = -1 ∧
    (J i x)ᵀ * productGram (a.metric.gram i x) * J i x = productGram (a.metric.gram i x) ∧
    (∀ v u, 0 ≤ (Matrix.of ![v, J i x *ᵥ v, u, J i x *ᵥ u]).det) ∧
    J i x *ᵥ Pi.single 0 1 = Fin.cons 0 (a.field.toFun i x)

/-- **The tori of adapted data are complex curves with their orientations.**  Let `J` be the almost
complex structure of the data.  The data are adapted, and so are data for the excision, exactly when
`J` maps the tangent planes of `{0} × T₁` and `{0} × T₂` to themselves and turns them in the
positive sense, the tori being oriented by their two angles. -/
theorem TorusExcision.tfae_complexTori (D : TorusExcision X X')
    (a : TwistedFloerData X (dualClasses D.tori))
    {J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ : a.IsComplexStructure J) :
    [D.IsAdapted a, ∃ b : D.Data, b.toTwistedFloerData = a,
      ∀ i, ∀ x ∈ a.atlas.domain i, ∀ k (q : Coord 3), q 2 = 0 →
        a.atlas.chart i x = D.collar k (torusCoord q) → ∀ v e : Coord 3, e ≠ 0 → e 2 = 0 →
          mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v =
            mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q e →
          ∃ v' e' : Coord 3, J i x *ᵥ Fin.cons 0 v = Fin.cons 0 v' ∧ e' 2 = 0 ∧
            mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v' =
              mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q e' ∧
            0 < e 0 * e' 1 - e 1 * e' 0].TFAE := by
  tfae_have 1 ↔ 2 := ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, h⟩ => h ▸ b.isPositiveNormal⟩
  suffices h : _ by
    tfae_have 1 ↔ 3 := h
    tfae_finish
  refine forall₃_congr fun i x hx => ?_
  have hpt (k) (q : Coord 3) (hxq : a.atlas.chart i x = D.collar k (torusCoord q)) :
      (∀ (v : Coord 3) (w : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ),
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (torusCoord q) w →
        SignType.sign (∑ μ, a.field.flat i x μ * v μ) = SignType.sign w.2) ↔
      ∀ v e : Coord 3, e ≠ 0 → e 2 = 0 →
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v =
          mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q e →
        ∃ v' e' : Coord 3, J i x *ᵥ Fin.cons 0 v = Fin.cons 0 v' ∧ e' 2 = 0 ∧
          mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v' =
            mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q e' ∧
          0 < e 0 * e' 1 - e 1 * e' 0 := by
    have hreg : a.atlas.IsRegularPoint i x := by
      refine ⟨hx, not_not.1 fun h => ?_⟩
      have h1 := (a.atlas.chart_mem_iff i x hx).2 h
      exact disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨_, hxq.symm⟩ h1
    obtain ⟨P, hP, hLC⟩ := exists_det_pos (a.bifold.isPositive i x hreg)
      (C := (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q :
        Coord 3 →L[ℝ] Coord 3).toLinearMap) (by
          have h := (D.isCollarPair.1 k).2.2.1 q
          rw [← hxq] at h
          exact h)
    obtain ⟨h2, ho, hp, hf⟩ := hJ i x hx
    have htc := isLocalDiffeomorph_torusCoord q
    have hcomp (e : Coord 3) : mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q e =
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (torusCoord q)
          (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q e) := by
      rw [mfderiv_comp q ((D.isCollarPair.1 k).2.1.mdifferentiable (by simp) _)
        (htc.mdifferentiableAt (by simp))]
      rfl
    have hdot (v : Coord 3) : ∑ μ, a.field.flat i x μ * v μ =
        ⇑(a.field.toFun i x) ⬝ᵥ a.metric.gram i x *ᵥ ⇑v := by
      have hs (μ ν) : a.metric.gram i x μ ν = a.metric.gram i x ν μ :=
        congrFun₂ (a.metric.posDef_gram i x hx).isHermitian.eq ν μ
      simp only [OrbifoldField.flat, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hs]
      ring
    refine Iff.trans ⟨fun h v => ?_, fun h v w hvw => ?_⟩
      ((sign_eq_iff h2 ho hp hf hP).trans ⟨fun h v e he he2 hve => ?_, fun h v hv0 hv => ?_⟩)
    · have h1 := (hLC (WithLp.toLp 2 v) (WithLp.toLp 2 (P *ᵥ v))).2 rfl
      have h3 := h (WithLp.toLp 2 v) _ (h1.trans (hcomp _))
      rwa [hdot, mfderiv_torusCoord_snd] at h3
    · obtain ⟨e, rfl⟩ := (htc.mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h1 := (hLC v e).1 (hvw.trans (hcomp e).symm)
      rw [hdot, h, ← h1]
      exact congrArg _ (mfderiv_torusCoord_snd q e).symm
    · have h1 := (hLC v e).1 hve
      obtain ⟨w, h3, h4, h5⟩ := h v (fun h => he (by ext j; simp [h1, h])) (h1 ▸ he2)
      exact ⟨WithLp.toLp 2 w, WithLp.toLp 2 (P *ᵥ w), h3, h4, (hLC _ _).2 rfl,
        by simpa [h1] using h5⟩
    · obtain ⟨w, e, h3, h4, h5, h6⟩ := h (WithLp.toLp 2 v) (WithLp.toLp 2 (P *ᵥ v))
        (fun h => hv0 (Matrix.eq_zero_of_mulVec_eq_zero hP.ne' (congrArg WithLp.ofLp h)))
        hv ((hLC _ _).2 rfl)
      have h7 := (hLC _ _).1 h5
      exact ⟨w, h3, h7 ▸ h4, by simpa [h7] using h6⟩
  constructor
  · intro h k q hq hxq
    have hq' : torusCoord q = ((torusCoord q).1, 0) := Prod.ext rfl hq
    refine (hpt k q hxq).1 fun v w hvw => ?_
    rw [hq'] at hxq hvw
    exact h k _ hxq v w.1 w.2 hvw
  · intro h k θ hxθ v w s hvw
    have hq : torusCoord (WithLp.toLp 2 ![Complex.arg θ.1, Complex.arg θ.2, 0]) = (θ, 0) :=
      Prod.ext (Prod.ext (Circle.exp_arg θ.1) (Circle.exp_arg θ.2)) rfl
    rw [← hq] at hxθ hvw
    exact (hpt k _ hxθ).2 (h k _ rfl hxθ) v (w, s) hvw

end FarTopology.Excision
