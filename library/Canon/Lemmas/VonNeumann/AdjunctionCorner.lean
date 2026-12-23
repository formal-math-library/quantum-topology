import Canon.Lemmas.VonNeumann.AdjunctionBoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.MinimalCorner

/-!
# A minimal corner of a fusion with an adjoint

Let `X` and `Y` be adjoint `M`-`N`-bimodules, let a set `B` of `M` have only left actions in its
commutant inside the commutant of `N` on `X`, and let `L²M` be a Hilbert tensor product whose
first factor carries `B` and part of the right action of `M` and whose second factor carries the
rest of the right action. Suppose that these operations on the first factor of `X ⊠ Y` come from
an algebra with a minimal projection `e`, seen in a representation that receives the first factor
of `L²M`. Then every vector of `e (X ⊠ Y)` that is the value of an intertwiner on the second
factor lies in the range of the adjoint of the counit.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.mem_range_of_minimal`: the statement.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

section Extension

variable {L₁ L₂ H U : Type u} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {𝒜 : Type*} [Semiring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- An operator into a minimal corner extends to a Hilbert tensor product, intertwining the
algebra through the first factor and what commutes with the algebra through the second. -/
theorem exists_extension_of_minimal (Φ : 𝒜 →⋆ₐ[ℂ] (U →L[ℂ] U)) (π : 𝒜 →⋆ₐ[ℂ] (H →L[ℂ] H))
    (e : 𝒜) (hmin : ∀ m, ∃ c : ℂ, e * m * e = c • e) (hstar : star e = e) (s : H) (hs : ‖s‖ = 1)
    (hfix : π e s = s) (horb : ∀ h, ∃ m, π m s = h) (I : L₁ →L[ℂ] H) (R : L₂ →L[ℂ] U)
    (hR : ∀ w, Φ e (R w) = R w) :
    ∃ W : HilbertTensor L₁ L₂ →L[ℂ] U,
      (∀ h w, I h = s → W (tensorVector h w) = R w) ∧
      (∀ (l : L₁ →L[ℂ] L₁) m, (∀ v, π m (I v) = I (l v)) →
        ∀ t, W (leftAmp l t) = Φ m (W t)) ∧
      ∀ (r : L₂ →L[ℂ] L₂) (b : U →L[ℂ] U), (∀ m, b ∘L Φ m = Φ m ∘L b) →
        (∀ v, R (r v) = b (R v)) → ∀ t, W (rightAmp r t) = b (W t) := by
  let E : Submodule ℂ U := LinearMap.eqLocus (Φ e).toLinearMap LinearMap.id
  obtain ⟨V, hVm, hVl, hVr⟩ := exists_isometry_of_minimal Φ π e hmin hstar s hs hfix horb
    E.subtypeₗᵢ fun x => x.2
  let R₀ : L₂ →L[ℂ] E := R.codRestrict E hR
  refine ⟨V.toContinuousLinearMap ∘L map I R₀, fun h w hh => ?_, fun l m hm t => ?_,
    fun r b hb hbR t => ?_⟩
  · show V (map I R₀ (tensorVector h w)) = R w
    rw [map_tensorVector, hh]
    refine (congrArg (fun x => V (tensorVector x (R₀ w))) ?_).trans
      ((hVm 1 _).trans (by rw [map_one]; rfl))
    rw [map_one, one_apply_eq_self]
  · show V (map I R₀ (leftAmp l t)) = Φ m (V (map I R₀ t))
    rw [← hVl]
    refine congrArg V (DFunLike.congr_fun (?_ : map I R₀ ∘L leftAmp l =
      leftAmp (π m) ∘L map I R₀) t)
    refine HilbertTensor.ext fun x y => ?_
    simp only [ContinuousLinearMap.comp_apply, leftAmp_eq_map, map_tensorVector, one_apply_eq_self,
      hm]
  · have hbE : ∀ x : E, b x.1 ∈ E := fun x =>
      (DFunLike.congr_fun (hb e) x.1).symm.trans (congrArg b x.2)
    show V (map I R₀ (rightAmp r t)) = b (V (map I R₀ t))
    rw [hVr b ((b ∘L E.subtypeL).codRestrict E hbE) hb fun x => rfl]
    refine congrArg V (DFunLike.congr_fun (?_ : map I R₀ ∘L rightAmp r =
      rightAmp ((b ∘L E.subtypeL).codRestrict E hbE) ∘L map I R₀) t)
    refine HilbertTensor.ext fun x y => ?_
    simp only [ContinuousLinearMap.comp_apply, rightAmp_eq_map, map_tensorVector,
      one_apply_eq_self]
    exact congrArg (tensorVector (I x)) (Subtype.ext (hbR y))

end Extension

end VonNeumannAlgebra

namespace VonNeumannAlgebra.Bimodule.Adjunction

open StandardForm HilbertTensor

variable {H₀ K₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  {M : VonNeumannAlgebra H₀} {N : VonNeumannAlgebra K₀}
  {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
  (a : Adjunction S T X Y)
  {L₁ L₂ H : Type u} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝒜 : Type*} [Semiring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- **A minimal corner lies in the range of the unit.** -/
theorem mem_range_of_minimal (Φ : 𝒜 →⋆ₐ[ℂ] (a.fusion.toBimodule.space →L[ℂ]
      a.fusion.toBimodule.space))
    (π : 𝒜 →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : 𝒜) (hmin : ∀ m, ∃ c : ℂ, e * m * e = c • e)
    (hstar : star e = e) (s : H) (hs : ‖s‖ = 1) (hfix : π e s = s) (horb : ∀ h, ∃ m, π m s = h)
    (k : S.space ≃ₗᵢ[ℂ] HilbertTensor L₁ L₂) (I : L₁ →L[ℂ] H) (hI : ∃ h, I h = s)
    (B : Set M.toStarSubalgebra)
    (hB : ∀ q : X.space →L[ℂ] X.space, (∀ y, q ∘L (X.right y).unop = (X.right y).unop ∘L q) →
      (∀ b ∈ B, q ∘L X.left b = X.left b ∘L q) → ∃ c, X.left c = q)
    (hBπ : ∀ b ∈ B, ∃ (l : L₁ →L[ℂ] L₁) (m : 𝒜), (∀ v, k (S.rep b v) = leftAmp l (k v)) ∧
      (∀ v, π m (I v) = I (l v)) ∧ Φ m = a.fusion.toBimodule.left b)
    (G : Set (H₀ →L[ℂ] H₀)) (hG : M ≤ generated G) (R : L₂ →L[ℂ] a.fusion.toBimodule.space)
    (hR : ∀ w, Φ e (R w) = R w)
    (hgen : ∀ g ∈ G, ∃ y : M.toStarSubalgebra, (y : H₀ →L[ℂ] H₀) = g ∧
      ∀ z ∈ ({y, star y} : Set M.toStarSubalgebra),
        (∃ (r : L₁ →L[ℂ] L₁) (m : 𝒜), (∀ v, k ((S.right z).unop v) = leftAmp r (k v)) ∧
          (∀ v, π m (I v) = I (r v)) ∧ Φ m = (a.fusion.toBimodule.right z).unop) ∨
        ∃ r : L₂ →L[ℂ] L₂, (∀ v, k ((S.right z).unop v) = rightAmp r (k v)) ∧
          (∀ m, (a.fusion.toBimodule.right z).unop ∘L Φ m =
            Φ m ∘L (a.fusion.toBimodule.right z).unop) ∧
          ∀ w, R (r w) = (a.fusion.toBimodule.right z).unop (R w))
    (w : L₂) : R w ∈ Set.range (ContinuousLinearMap.adjoint a.counit.toCLM) := by
  obtain ⟨W, hWR, hWl, hWr⟩ :=
    exists_extension_of_minimal Φ π e hmin hstar s hs hfix horb I R hR
  let j₀ : S.space →L[ℂ] a.fusion.toBimodule.space :=
    W ∘L (k.toContinuousLinearEquiv : S.space →L[ℂ] HilbertTensor L₁ L₂)
  have hj : j₀ ∈ S.boundedVectors a.fusion.toBimodule := by
    refine S.mem_boundedVectors_of_generators hG a.fusion.toBimodule j₀ fun g hg => ?_
    obtain ⟨y, hy, hz⟩ := hgen g hg
    have key : ∀ z ∈ ({y, star y} : Set M.toStarSubalgebra),
        j₀ ∘L (S.right z).unop = (a.fusion.toBimodule.right z).unop ∘L j₀ := by
      intro z hzm
      refine ContinuousLinearMap.ext fun v => ?_
      show W (k ((S.right z).unop v)) = _
      rcases hz z hzm with ⟨r, m, hr, hm, hΦ⟩ | ⟨r, hr, hc, hRr⟩
      · rw [hr, hWl r m hm, hΦ]
        rfl
      · rw [hr, hWr r _ hc hRr]
        rfl
    exact ⟨y, hy, key y (Set.mem_insert _ _), key (star y) (Or.inr rfl)⟩
  obtain ⟨c, hc⟩ := a.exists_eq_comp_rep B hB ⟨j₀, hj⟩ fun b hb => by
    obtain ⟨l, m, hl, hm, hΦ⟩ := hBπ b hb
    refine ContinuousLinearMap.ext fun v => ?_
    show W (k (S.rep b v)) = _
    rw [hl, hWl l m hm, hΦ]
    rfl
  obtain ⟨h, hh⟩ := hI
  refine ⟨S.rep c (k.symm (tensorVector h w)), ?_⟩
  refine ((DFunLike.congr_fun hc _).symm).trans ?_
  show W (k (k.symm (tensorVector h w))) = R w
  rw [k.apply_symm_apply, hWR h w hh]

/-- A vector that the adjoint of the counit kills is killed by every bounded vector of `Y`. -/
theorem boundedVector_apply_eq_zero {v : S.space}
    (hv : ContinuousLinearMap.adjoint a.counit.toCLM v = 0) (η : S.boundedVectors Y) :
    (η : S.space →L[ℂ] Y.space) v = 0 := by
  obtain ⟨Z, -, hZ⟩ := a.triangle' η
  refine (hZ v).symm.trans ?_
  show Z (ContinuousLinearMap.adjoint a.counit.toCLM v) = 0
  rw [hv, map_zero]

end VonNeumannAlgebra.Bimodule.Adjunction
