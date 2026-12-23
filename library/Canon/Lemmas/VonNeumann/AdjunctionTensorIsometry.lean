/-
The corner of a fusion over a spatial tensor product as an isometry.
-/
import Canon.Lemmas.VonNeumann.AdjunctionTensorCorner
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# The corner over a spatial tensor product

For an adjunction over `M₁ ⊗̄ M₂` the corner of minimal elements of an algebra on the fusion is the
range of an isometry of `L²M₂` that intertwines both actions of `M₂`.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.exists_cornerIsometry`: the isometry.
-/

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Adjunction

variable {H₁ H₂ K : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {N : VonNeumannAlgebra K}
  {S : StandardForm (spatialTensor M₁ M₂)} {T : StandardForm N}
  {X : Bimodule (spatialTensor M₁ M₂) N} {Y : Bimodule N (spatialTensor M₁ M₂)}

/-- The corner of minimal elements of an algebra on the fusion over a spatial tensor product, as
an isometry of the standard space of the second algebra. -/
theorem exists_cornerIsometry (a : Adjunction S T X Y) {S₁ : StandardForm M₁}
    {S₂ : StandardForm M₂} (k : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (hkl : ∀ u v, k (S.rep (leftFactor M₂ u) v) = leftAmp (S₁.rep u) (k v))
    (hkl' : ∀ y v, k (S.rep (rightFactor M₁ y) v) = rightAmp (S₂.rep y) (k v))
    (hkr : ∀ u v, k ((S.right (leftFactor M₂ u)).unop v) = leftAmp (S₁.right u).unop (k v))
    (hkr' : ∀ y v, k ((S.right (rightFactor M₁ y)).unop v) = rightAmp (S₂.right y).unop (k v))
    (hB : ∀ q : X.space →L[ℂ] X.space, (∀ y, q ∘L (X.right y).unop = (X.right y).unop ∘L q) →
      (∀ x, q ∘L X.left (leftFactor M₂ x) = X.left (leftFactor M₂ x) ∘L q) →
        ∃ c, X.left c = q)
    {Q : VonNeumannAlgebra a.fusion.toBimodule.space}
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space))
    (hv : ∀ (m : Q.toStarSubalgebra) t,
      m.1 (ContinuousLinearMap.adjoint a.counit.toCLM (k.symm t)) =
        ContinuousLinearMap.adjoint a.counit.toCLM (k.symm (leftAmp (π m) t)))
    (hπl : ∀ u, ∃ m : Q.toStarSubalgebra,
      π m = S₁.rep u ∧ m.1 = a.fusion.toBimodule.left (leftFactor M₂ u))
    (hπr : ∀ u, ∃ m : Q.toStarSubalgebra,
      π m = (S₁.right u).unop ∧ m.1 = (a.fusion.toBimodule.right (leftFactor M₂ u)).unop)
    (hcomm : ∀ y (m : Q.toStarSubalgebra),
      Commute m.1 (a.fusion.toBimodule.left (rightFactor M₁ y)) ∧
        Commute m.1 (a.fusion.toBimodule.right (rightFactor M₁ y)).unop)
    {n : ℕ} (z₁ : Fin n → M₁.toStarSubalgebra) (z₂ : Fin n → M₂.toStarSubalgebra)
    (hzπ : ∀ i m, S₁.rep (z₁ i) ∘L π m = π m ∘L S₁.rep (z₁ i))
    (hz₁ : ∀ i, z₁ i * z₁ i = z₁ i) (hz : ∑ i, z₂ i = 1)
    (hz₀ : ∀ i j, i ≠ j → z₂ i * z₂ j = 0) (hz₂ : ∀ i, z₂ i * z₂ i = z₂ i)
    (hzX : ∀ i, X.left (leftFactor M₂ (z₁ i)) = X.left (rightFactor M₁ (z₂ i)))
    (hzY : ∀ i c, (∀ y, Commute y c) → (Y.right c).unop = 0 →
      c * (leftFactor M₂ (z₁ i) * rightFactor M₁ (z₂ i)) = 0)
    (e : Fin n → Q.toStarSubalgebra) (v : Fin n → S₁.space) (hv₁ : ∀ i, ‖v i‖ = 1)
    (hvfix : ∀ i, S₁.rep (z₁ i) (v i) = v i)
    (hrank : ∀ i w, π (e i) w = ⟪v i, w⟫_ℂ • v i)
    (horb : ∀ i w, S₁.rep (z₁ i) w = w → ∃ m, π m (v i) = w)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ∃ J : S₂.space →ₗᵢ[ℂ] a.fusion.toBimodule.space,
      (∀ w, (∑ i, e i : Q.toStarSubalgebra).1 w = w ↔ w ∈ Set.range J) ∧
      (∀ y u, J (S₂.rep y u) = a.fusion.toBimodule.left (rightFactor M₁ y) (J u)) ∧
      ∀ y u, J ((S₂.right y).unop u) =
        (a.fusion.toBimodule.right (rightFactor M₁ y)).unop (J u) := by
  let p : a.fusion.toBimodule.space →L[ℂ] a.fusion.toBimodule.space :=
    (∑ i, e i : Q.toStarSubalgebra).1
  let E := LinearMap.eqLocus p.toLinearMap LinearMap.id
  have : CompleteSpace E := (isClosed_eq p.continuous continuous_id).completeSpace_coe
  have hM : spatialTensor M₁ M₂ ≤ generated ((Set.range fun x => (leftFactorHom M₁ M₂ x).1) ∪
      Set.range fun y => (rightFactorHom M₁ M₂ y).1) :=
    generated_le (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [subset_generated _ (Or.inl ⟨⟨x, hx⟩, rfl⟩),
        subset_generated _ (Or.inr ⟨⟨y, hy⟩, rfl⟩)])
  obtain ⟨We, hWl, hWr⟩ := a.exists_unitary_corner (S₁ := S₁) (S₂ := S₂)
    (leftFactorHom M₁ M₂) (rightFactorHom M₁ M₂) hM k hkl hkr hkl' hkr' hB
    Q.toStarSubalgebra.subtype π hπl hπr
    (fun m y => (hcomm y m).1.eq) (fun m y => (hcomm y m).2.eq) hv
    z₁ z₂ hzπ hz₁ hz hz₀ hz₂ hzX hzY e v hv₁ hvfix hrank horb hmin hstar hidem horth
    E.subtypeₗᵢ (fun w => ⟨fun hw => ⟨⟨w, hw⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩)
  exact ⟨E.subtypeₗᵢ.comp We.toLinearIsometry, fun w =>
    ⟨fun hw => ⟨We.symm ⟨w, hw⟩, congrArg E.subtypeₗᵢ (We.apply_symm_apply _)⟩,
      fun ⟨u, hu⟩ => hu ▸ (We u).2⟩, hWl, hWr⟩

end VonNeumannAlgebra.Bimodule.Adjunction
