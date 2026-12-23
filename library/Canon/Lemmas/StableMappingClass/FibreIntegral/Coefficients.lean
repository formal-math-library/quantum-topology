/-
Integration along the fibre and change of coefficients.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic

/-!
# Change of coefficients for integration along the fibre

A homomorphism of coefficient rings carries cocycles to cocycles, transfers to transfers and the
integral of a cocycle to the integral of its image.

## Main definitions and results

* `StableMappingClass.mapCoeff`: the chains of the fibre with other coefficients.
* `StableMappingClass.exists_cocycle_map`: cocycles with other coefficients.
* `StableMappingClass.IsTransfer.mapCoeff`: transfers with other coefficients.
-/

universe u

open Finsupp groupCohomology

noncomputable section

namespace StableMappingClass

variable {k k' G E : Type u} [CommRing k] [CommRing k'] [Group G] [Group E] (φ : k →+* k')
  {p : E →* G}

/-- The cocycle with the images of the values of a cocycle. -/
theorem exists_cocycle_map {n : ℕ} (z : cocycles (Rep.trivial k G k) n) :
    ∃ z' : cocycles (Rep.trivial k' G k') n,
      ∀ x, iCocycles (Rep.trivial k' G k') n z' x = φ (iCocycles (Rep.trivial k G k) n z x) := by
  have h : inhomogeneousCochains.d (Rep.trivial k' G k') n
      (fun x => φ (iCocycles (Rep.trivial k G k) n z x)) = 0 := by
    have h0 := TrivialCup.d_iCocycles z
    funext x
    refine Eq.trans ?_ ((congrArg φ (congrFun h0 x)).trans (map_zero φ))
    rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
    simp [Rep.trivial]
  exact ⟨cocyclesMk (A := Rep.trivial k' G k') _ h, congrFun (iCocycles_mk _ h)⟩

variable (G E) in
/-- The chains of the fibre with other coefficients. -/
def mapCoeff (n : ℕ) : FibreChain k G E n →+ FibreChain k' G E n :=
  mapRange.addMonoidHom φ.toAddMonoidHom

omit [Group G] [Group E] in
@[simp]
theorem mapCoeff_single {n : ℕ} (b : G × (Fin n → E)) (r : k) :
    mapCoeff G E φ n (single b r) = single b (φ r) := by
  simp [mapCoeff]

omit [Group G] [Group E] in
theorem mapCoeff_smul {n : ℕ} (r : k) (c : FibreChain k G E n) :
    mapCoeff G E φ n (r • c) = φ r • mapCoeff G E φ n c := by
  ext b
  simp [mapCoeff]

/-- Change of coefficients commutes with the boundary. -/
theorem fibreBoundary_mapCoeff {n : ℕ} (c : FibreChain k G E (n + 1)) :
    fibreBoundary p n (mapCoeff G E φ (n + 1) c) = mapCoeff G E φ n (fibreBoundary p n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    rw [mapCoeff_single, fibreBoundary_single, fibreBoundary_single, map_add, map_sum]
    simp

omit [Group E] in
/-- Change of coefficients commutes with the translations. -/
theorem translate_mapCoeff {n : ℕ} (h : G) (c : FibreChain k G E n) :
    translate h (mapCoeff G E φ n c) = mapCoeff G E φ n (translate h c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [translate]

omit [Group G] [Group E] in
/-- The value of the image of a cochain on the image of a chain. -/
theorem chainEval_mapCoeff {n : ℕ} (f : (Fin n → E) → k) (c : FibreChain k G E n) :
    chainEval (fun x => φ (f x)) (mapCoeff G E φ n c) = φ (chainEval f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [chainEval_single]

/-- **Transfers with other coefficients.** -/
theorem IsTransfer.mapCoeff {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    (hT : IsTransfer p T) : IsTransfer p fun n x => mapCoeff G E φ (n + 2) (T n x) := by
  refine ⟨fun x => ?_, fun n x => ?_⟩
  · rw [fibreBoundary_mapCoeff, hT.1, map_zero]
  · rw [fibreBoundary_mapCoeff, hT.2, map_add, map_sum, translate_mapCoeff]
    simp [mapCoeff_smul]

end StableMappingClass

end
