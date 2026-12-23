import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalTwist

/-!
# Seifert-framed tubes

A smooth tube about a knot in an oriented 3-manifold can be made orientation preserving by
conjugating its disc factor. In an integral homology sphere its longitude is then homologous in
the complement to a multiple of the meridian, so twisting the disc factor along the knot makes
it Seifert framed.

## Main results

* `Canon.IsOrientedTube.comp_discTwist`
* `Canon.exists_isSeifertFramedTube`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : ManifoldOrientation J M} {K : Set M} {τ : Circle × ℂ → M}

/-- A tube whose coordinate map preserves orientation is oriented. -/
theorem IsOrientedTube.of_preservesOrientationAt (he : IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ)
    (hK : Set.range (fun z : Circle => τ (z, 0)) = K)
    (h : ∀ v, PreservesOrientationAt (standardOrientation 3) o (τ ∘ solidTorusCoord) v) :
    IsOrientedTube o K τ := by
  refine ⟨he, hl, hK, fun v => ?_⟩
  obtain ⟨hd, hv⟩ := h v
  refine ⟨hd.trans finrank_euclideanSpace_fin, (hv fun i =>
    EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)).1 ?_⟩
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

/-- Conjugation of the disc factor of the open solid torus. -/
def discConj : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, Complex.conjCLE p.2)
  invFun p := (p.1, Complex.conjCLE p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun :=
    contMDiff_fst.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    contMDiff_fst.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)

/-- A tube which is a local diffeomorphism is oriented, or becomes oriented when its disc factor is
conjugated. -/
theorem isOrientedTube_or_discConj (he : IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ)
    (hK : Set.range (fun z : Circle => τ (z, 0)) = K) :
    IsOrientedTube o K τ ∨ IsOrientedTube o K (τ ∘ discConj) := by
  have hs := hl.contMDiff
  have hd : ∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) J τ p) :=
    fun p => (bijective_differential (hl p) (by simp)).1
  have e : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
  have h1 : MDifferentiable 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover :=
    SolidTorus.contMDiff_cover.mdifferentiable (by simp)
  have h2 : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv := fun v =>
    (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
      |>.differentiableAt.mdifferentiableAt
  have hcs : ContMDiff (𝓡 3) J ∞ (τ ∘ solidTorusCoord) := by
    rw [e]
    exact (hs.comp SolidTorus.contMDiff_cover).comp
      (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).contMDiff
  have hb : ∀ v, Function.Bijective (differential (𝓡 3) J (τ ∘ solidTorusCoord) v) := by
    intro v
    rw [e, differential_comp ((hs.mdifferentiable (by simp) _).comp _ (h1 _)) (h2 v),
      differential_comp (hs.mdifferentiable (by simp) _) (h1 _), ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_comp]
    refine ((bijective_differential (hl _) (by simp)).comp
      (SolidTorus.bijective_differential_cover _)).comp ?_
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v =
        (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ) from
      (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
        |>.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact UnknotTube.splitEquiv.bijective
  have hall : ∀ (o₁ : ManifoldOrientation J M),
      PreservesOrientationAt (standardOrientation 3) o₁ (τ ∘ solidTorusCoord) 0 →
      ∀ v, PreservesOrientationAt (standardOrientation 3) o₁ (τ ∘ solidTorusCoord) v :=
    fun o₁ h0 v => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hcs y).of_le (by simp)) (fun y _ => hb y) (mem_univ _) h0 (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb 0) with h | h
  · exact .inl (.of_preservesOrientationAt he hl hK (hall o h))
  refine .inr (.of_preservesOrientationAt (he.comp discConj.toHomeomorph.isOpenEmbedding)
    (fun p => (discConj.isLocalDiffeomorph p).comp _ _ (hl _)) ?_ fun v => ?_)
  · rw [← hK]
    exact congrArg Set.range (funext fun z => congrArg τ (Prod.ext rfl (map_zero Complex.conjCLE)))
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight
      (EuclideanSpace.single 2 (1 : ℝ))
  have hc : (τ ∘ discConj) ∘ solidTorusCoord = (τ ∘ solidTorusCoord) ∘ R := funext fun w => by
    show τ (_, _) = τ (_, _)
    refine congrArg τ (Prod.ext ?_ (Complex.ext ?_ ?_))
    · simp [solidTorusCoord, R]
    · simp [solidTorusCoord, R, discConj]
    · simp [solidTorusCoord, R, discConj]; ring
  have hdet : LinearMap.det R.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R]
    norm_num
  have hRd : differential (𝓡 3) (𝓡 3) R v = R := R.hasFDerivAt.hasMFDerivAt.mfderiv
  have hR : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) R v := by
    refine (preservesOrientationAt_or_neg (o := standardOrientation 3)
      (o' := standardOrientation 3) ?_).resolve_left fun hp => ?_
    · rw [hRd]
      exact LinearMap.equivOfDetNeZero R.toLinearMap (by rw [hdet]; norm_num) |>.bijective
    · have hp' : PreservesOrientation R.toLinearMap (euclideanOrientation 3)
          (euclideanOrientation 3) := by
        unfold PreservesOrientationAt at hp
        rw [hRd] at hp
        exact hp
      have := (preservesOrientation_self_iff_det_pos _ _).1 hp'
      rw [hdet] at this
      linarith
  rw [hc]
  exact (preservesOrientationAt_neg_left_iff.2 (hall (-o) h (R v))).comp hR
    (hcs.mdifferentiableAt (by simp)) R.differentiableAt.mdifferentiableAt

/-- A tube composed with the reflection of its disc is a tube for the opposite orientation. -/
theorem IsOrientedTube.comp_discConj (hτ : IsOrientedTube o K τ) :
    IsOrientedTube (-o) K (τ ∘ discConj) :=
  (isOrientedTube_or_discConj (o := -o) hτ.isOpenEmbedding hτ.isLocalDiffeomorph
    hτ.range_core).resolve_left fun h =>
      (hτ.preservesOrientationAt_coord 0).not_neg (h.preservesOrientationAt_coord 0)

end Model

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- A smooth tube is oriented, or becomes oriented when its disc factor is conjugated. -/
theorem exists_isOrientedTube (he : IsOpenEmbedding τ)
    (hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hd : ∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ p))
    (hK : Set.range (fun z : Circle => τ (z, 0)) = K) :
    ∃ τ', IsOrientedTube o K τ' := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := fun p => by
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiffOn he.injective.injOn
      (fun y _ => ⟨hd y, ?_⟩) (mem_univ p)
    let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ y
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).1 (hd y)
  rcases isOrientedTube_or_discConj (o := o) he hl hK with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

/-- A power of the circle coordinate, as a complex number, is smooth. -/
theorem contMDiff_coe_circle_zpow (k : ℤ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × ℂ => ((p.1 ^ k : Circle) : ℂ) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ fun p : Circle × ℂ => p.1 ^ k := by
    have hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ fun p : Circle × ℂ => p.1 :=
      contMDiff_fst
    cases k with
    | ofNat m => simpa using hf.pow m
    | negSucc m => simpa only [zpow_negSucc] using (hf.pow (m + 1)).inv
  exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp h

/-- The full twist of the disc factor along the circle, `k` times. -/
def discTwist (k : ℤ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, ((p.1 ^ k : Circle) : ℂ) * p.2)
  invFun p := (p.1, ((p.1 ^ (-k) : Circle) : ℂ) * p.2)
  left_inv p := Prod.ext rfl (by
    show ((p.1 ^ (-k) : Circle) : ℂ) * (((p.1 ^ k : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_mul])
  right_inv p := Prod.ext rfl (by
    show ((p.1 ^ k : Circle) : ℂ) * (((p.1 ^ (-k) : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul])
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_fst.mul contDiff_snd).contMDiff.comp
      ((contMDiff_coe_circle_zpow k).prodMk_space contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_fst.mul contDiff_snd).contMDiff.comp
      ((contMDiff_coe_circle_zpow (-k)).prodMk_space contMDiff_snd))

/-- The full twist in coordinates. -/
theorem discTwist_apply (k : ℤ) (p : Circle × ℂ) :
    discTwist k p = (p.1, ((p.1 ^ k : Circle) : ℂ) * p.2) := rfl

/-- A tube with its disc factor turned along the circle is a tube about the same knot. -/
theorem IsOrientedTube.comp_discTwist (hτ : IsOrientedTube o K τ) (k : ℤ) :
    IsOrientedTube o K (τ ∘ discTwist k) := by
  let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[v 0, Real.cos ((k : ℝ) * v 0) * v 1 - Real.sin ((k : ℝ) * v 0) * v 2,
      Real.sin ((k : ℝ) * v 0) * v 1 + Real.cos ((k : ℝ) * v 0) * v 2]
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun v => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      !![1, 0, 0;
        (k : ℝ) * (-Real.sin ((k : ℝ) * v 0) * v 1 - Real.cos ((k : ℝ) * v 0) * v 2),
          Real.cos ((k : ℝ) * v 0), -Real.sin ((k : ℝ) * v 0);
        (k : ℝ) * (Real.cos ((k : ℝ) * v 0) * v 1 - Real.sin ((k : ℝ) * v 0) * v 2),
          Real.sin ((k : ℝ) * v 0), Real.cos ((k : ℝ) * v 0)])
  have hLd : ∀ v, HasFDerivAt L (D v) v := fun v => by
    have hp : ∀ i, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => w i) (p i) v :=
      fun i => (p i).hasFDerivAt
    have h0 := (hp 0).const_mul (k : ℝ)
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i <;> simp only [L]
    · refine (hp 0).congr_fderiv ?_
      ext w
      simp [p, D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine ((h0.cos.mul (hp 1)).sub (h0.sin.mul (hp 2))).congr_fderiv ?_
      ext w
      simp [p, D, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      ring
    · refine ((h0.sin.mul (hp 1)).add (h0.cos.mul (hp 2))).congr_fderiv ?_
      ext w
      simp [p, D, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      ring
  have hnew := hτ.reparametrise (discTwist k) L (fun v => (hLd v).differentiableAt)
    (fun v => by
      refine Prod.ext ?_ ?_
      · show Circle.exp (v 0) = Circle.exp (L v 0)
        simp [L]
      show ((Circle.exp (v 0) ^ k : Circle) : ℂ) * (⟨v 1, v 2⟩ : ℂ) = ⟨L v 1, L v 2⟩
      rw [← Circle.exp_zsmul, zsmul_eq_mul, Circle.coe_exp]
      show _ = (⟨(!₂[v 0, Real.cos ((k : ℝ) * v 0) * v 1 - Real.sin ((k : ℝ) * v 0) * v 2,
        Real.sin ((k : ℝ) * v 0) * v 1 + Real.cos ((k : ℝ) * v 0) * v 2] :
          EuclideanSpace ℝ (Fin 3)) 1, (!₂[v 0,
            Real.cos ((k : ℝ) * v 0) * v 1 - Real.sin ((k : ℝ) * v 0) * v 2,
            Real.sin ((k : ℝ) * v 0) * v 1 + Real.cos ((k : ℝ) * v 0) * v 2] :
          EuclideanSpace ℝ (Fin 3)) 2⟩ : ℂ)
      generalize (k : ℝ) * v 0 = θ
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring)
    (fun v => by
      rw [(hLd v).fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, D, Matrix.toLpLin_apply]
      nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * v 0)])
  have hcore : (Set.range fun z : Circle => τ (discTwist k (z, 0))) = K := by
    rw [← hτ.range_core]
    exact congrArg Set.range (funext fun z => congrArg τ (by simp [discTwist_apply]))
  rw [hcore] at hnew
  exact hnew

/-- In an integral homology sphere an oriented tube becomes Seifert framed by a full twist of the
disc factor. -/
theorem IsOrientedTube.exists_isSeifertFramedTube_comp_discTwist (hM : IsIntegralHomologySphere M)
    {T : Circle × ℂ → M} (hT : IsOrientedTube o K T) :
    ∃ k, IsSeifertFramedTube o K (T ∘ discTwist k) := by
  set T' : SolidTorus → M := fun p => T (p.1, p.2)
  have htube : IsTube T' := ⟨T, hT.isOpenEmbedding, fun _ => rfl⟩
  obtain rfl : K = tubeCore T' := hT.tubeCore_eq.symm
  let Hμ := Subgroup.zpowers (Abelianization.of (htube.slopeLoopClass 1 0))
  let χ := (QuotientGroup.mk' Hμ).comp
    (Abelianization.of (G := FundamentalGroup ↥(tubeCore T')ᶜ (htube.torusInCompl (1, 1))))
  have hχ : χ = 1 := htube.eq_one_of_meridian_of_homologySphere hM χ
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))
  obtain ⟨k, hk⟩ := (QuotientGroup.eq_one_iff _).1
    (DFunLike.congr_fun hχ (htube.slopeLoopClass 0 1) :)
  have hnew : IsOrientedTube o (tubeCore T') (T ∘ discTwist (-k)) := hT.comp_discTwist (-k)
  refine ⟨-k, hnew, ?_⟩
  have e : FundamentalGroup.mapOfEq htube.torusInCompl (y := hnew.longitude 1)
      (show htube.torusInCompl 1 = hnew.longitude 1 from
        Subtype.ext (show T (1, ((1 : Circle) : ℂ)) = T (discTwist (-k) (1, 1)) by
          simp [discTwist_apply]))
      (torusBaseClass (-k) 1) = curveClass hnew.longitude :=
    mapOfEq_torusBaseClass htube.torusInCompl hnew.longitude (-k) 1
      (fun z => Subtype.ext (show T (z ^ (1 : ℤ), ((z ^ (-k) : Circle) : ℂ)) =
        T (discTwist (-k) (z, 1)) by simp [discTwist_apply])) _
  show abelianizedClass (curveClass hnew.longitude) = 0
  rw [← e]
  have h0 : abelianizedClass (htube.slopeLoopClass (-k) 1) = 0 := by
    refine congrArg Additive.ofMul (?_ : Abelianization.of _ = 1)
    rw [htube.slopeLoopClass_zpow, map_mul, map_zpow, map_zpow, zpow_one, ← hk, ← zpow_add,
      neg_add_cancel, zpow_zero]
  have key : ∀ y (hy : htube.torusInCompl 1 = y),
      abelianizedClass (FundamentalGroup.mapOfEq htube.torusInCompl hy (torusBaseClass (-k) 1)) =
        0 :=
    fun y hy => by subst hy; exact h0
  exact key _ _

/-- In an integral homology sphere every knot with a smooth tube has a Seifert-framed one. -/
theorem exists_isSeifertFramedTube (hM : IsIntegralHomologySphere M) (he : IsOpenEmbedding τ)
    (hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hd : ∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ p))
    (hK : Set.range (fun z : Circle => τ (z, 0)) = K) :
    ∃ τ', IsSeifertFramedTube o K τ' := by
  obtain ⟨T, hT⟩ := exists_isOrientedTube (o := o) he hs hd hK
  obtain ⟨k, hk⟩ := hT.exists_isSeifertFramedTube_comp_discTwist hM
  exact ⟨_, hk⟩

end Canon

end
