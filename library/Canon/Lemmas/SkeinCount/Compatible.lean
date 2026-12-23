/-
Almost complex structures for which a four-chain starts along rays.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.SkeinCount.TameOrientation

/-!
# Compatible almost complex structures

A four-chain that starts at a Lagrangian along the rays of the covectors `±α` starts along the rays
`±Jv` for every `J` for which the symplectic form makes `α` of `Jv`.

## Main results

* `SymplecticForm.IsLagrangianEmbedding.exists_mfderiv_eq`: a Lagrangian is its own complement.
* `SkeinsOnBranes.StartsAlongCovectors.startsAlongRays`: covectors as rays.
* `SkeinsOnBranes.BraneFamily.isCompatible_iff`: the structures compatible with a brane turn its
  vector field into the dual covector.
-/

open Set Module
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}

/-- A vector that the form pairs to zero with all tangent vectors of a Lagrangian is one of them. -/
theorem SymplecticForm.IsLagrangianEmbedding.exists_mfderiv_eq (hi : σ.IsLagrangianEmbedding IM i)
    (m : M) (u : E)
    (h : ∀ w : TangentSpace IM m, σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w, u] = 0) :
    ∃ w : TangentSpace IM m, mfderiv IM 𝓘(ℝ, E) i m w = u := by
  let β : LinearMap.BilinForm ℝ E := (σ.toFun (i m)).toAlternatingMap.bilinForm
  have hβ : β.IsAlt := (σ.toFun (i m)).toAlternatingMap.isAlt_bilinForm
  have hn : β.Nondegenerate := ⟨fun v hv => σ.nondegenerate (i m) v hv,
    fun v hv => σ.nondegenerate (i m) v fun w =>
      (hβ.neg_eq w v).symm.trans ((congrArg Neg.neg (hv w)).trans neg_zero)⟩
  let D : F →ₗ[ℝ] E := (mfderiv IM 𝓘(ℝ, E) i m).toLinearMap
  have hD : finrank ℝ (LinearMap.range D) = finrank ℝ F :=
    LinearMap.finrank_range_of_inj (hi.1.injective_mfderiv m)
  have hle : LinearMap.range D ≤ β.orthogonal (LinearMap.range D) := by
    rintro _ ⟨w, rfl⟩ _ ⟨v, rfl⟩
    exact hi.2.2 m v w
  have h1 := LinearMap.BilinForm.finrank_orthogonal hn (LinearMap.range D)
  have h2 : LinearMap.range D = β.orthogonal (LinearMap.range D) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, hD, hi.2.1]; omega)
  have h3 : u ∈ β.orthogonal (LinearMap.range D) := by
    rintro _ ⟨v, rfl⟩
    exact h v
  rw [← h2] at h3
  exact h3

/-- The rays of the covectors `±ω(·, Jv)` are rays along `±Jv`. -/
theorem SkeinsOnBranes.StartsAlongCovectors.startsAlongRays {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ} {c : W → X}
    {j : M ⊕ M → W} (h : StartsAlongCovectors σ i α c j) (hi : σ.IsLagrangianEmbedding IM i)
    {v : ∀ m : M, TangentSpace IM m}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hα : ∀ (m : M) (w : TangentSpace IM m), σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m (v m))] = α m w) :
    StartsAlongRays i v c j J := by
  intro m ν hν
  obtain ⟨r, hr, h⟩ := h m ν hν
  let a : E := -(show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) c (j m) ν)
  let b : E := J (i (Sum.elim id id m)) (mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m)
    (v (Sum.elim id id m)))
  have key (f : E [⋀^Fin 2]→L[ℝ] ℝ) (x y z : E) (t : ℝ) :
      f ![x, y - t • z] = f ![x, y] - t * f ![x, z] := by
    have h (v : E) : (![x, v] : Fin 2 → E) = Function.update ![x, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [h, f.map_update_sub, f.map_update_smul, ← h, ← h, smul_eq_mul]
  obtain ⟨w, hw⟩ := hi.exists_mfderiv_eq (Sum.elim id id m)
    (a - (sheetSign m * r) • b) fun w => (key _ _ a b _).trans
      ((congrArg₂ (fun x y => x - sheetSign m * r * y) (h w) (hα _ w)).trans (sub_self _))
  exact ⟨r, w, hr, ((congrArg ((sheetSign m * r) • b + ·) hw).trans
    (add_sub_cancel _ _)).symm⟩

/-- A tame structure `J` is compatible with a brane exactly if it turns the vector field `ξ` into the
dual covector `g(ξ, ·)`, up to positive factors: the form makes `ω(·, Jξ)` of `Jξ`. -/
theorem SkeinsOnBranes.BraneFamily.isCompatible_iff {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M) {s : P}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    B.IsCompatible s J ↔ (σ s).IsTamed J ∧ ∀ m : M, ∃ r : ℝ, 0 < r ∧ ∀ w : TangentSpace IM m,
      (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] =
      r * (B.metric s).inner m (B.vectorField s m) w := by
  refine ⟨fun h => ⟨h.isTamed, fun m => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have key (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c : E) (t : ℝ) :
        f ![a, t • b + c] = t * f ![a, b] + f ![a, c] := by
      have h (v : E) : (![a, v] : Fin 2 → E) = Function.update ![a, 0] 1 v := by
        ext i; fin_cases i <;> rfl
      rw [h, f.map_update_add, f.map_update_smul, ← h, ← h, smul_eq_mul]
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
      (B.isBoundary.2.2.1 ▸ mem_range_self (Sum.inl m) : B.boundaryParam (Sum.inl m) ∈
        (𝓡∂ 4).boundary B.Chain)
    obtain ⟨r, u, hr, hu⟩ := h.startsAlongRays (Sum.inl m) ν hν
    obtain ⟨t, ht, hw⟩ := B.startsAlongCovectors s (Sum.inl m) ν hν
    refine ⟨r⁻¹ * t, mul_pos (inv_pos.2 hr) ht, fun w => ?_⟩
    have h1 := (key ((σ s).toFun (B.map s m)) _ _ _ _).symm.trans ((congrArg (fun v : E =>
      ((σ s).toFun (B.map s m) : E [⋀^Fin 2]→L[ℝ] ℝ)
        ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w, v]) hu).symm.trans (hw w))
    have h2 := (congrArg (_ + ·) ((B.isLagrangian s).2.2 m w u)).symm.trans h1
    rw [add_zero, show sheetSign (Sum.inl m : M ⊕ M) = 1 from rfl, one_mul, one_mul] at h2
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hr.ne']
    exact h2
  · choose r hr h using h.2
    have hJ (m : M) : (show E from J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m
        ((r m)⁻¹ • B.vectorField s m))) = (r m)⁻¹ • (show E from J (B.map s m)
          (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))) :=
      (congrArg (J (B.map s m)) (map_smul _ _ _)).trans (map_smul _ _ _)
    have h1 := (B.startsAlongCovectors s).startsAlongRays (B.isLagrangian s) (J := J)
      (v := fun m => (r m)⁻¹ • B.vectorField s m) fun m w => by
        have key (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) (t : ℝ) : f ![a, t • b] = t * f ![a, b] := by
          have h (v : E) : (![a, v] : Fin 2 → E) = Function.update ![a, 0] 1 v := by
            ext i; fin_cases i <;> rfl
          rw [h, f.map_update_smul, ← h, smul_eq_mul]
        refine (congrArg (fun v : E => ((σ s).toFun (B.map s m) : E [⋀^Fin 2]→L[ℝ] ℝ)
          ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w, v]) (hJ m)).trans ((key _ _ _ _).trans ?_)
        exact (congrArg _ (h m w)).trans (inv_mul_cancel_left₀ (hr m).ne' _)
    intro m ν hν
    obtain ⟨t, w, ht, hw⟩ := h1 m ν hν
    refine ⟨t * (r (Sum.elim id id m))⁻¹, w, mul_pos ht (inv_pos.2 (hr _)), hw.trans ?_⟩
    refine congrArg (· + _) ((congrArg _ (hJ _)).trans ?_)
    rw [smul_smul, mul_assoc]
