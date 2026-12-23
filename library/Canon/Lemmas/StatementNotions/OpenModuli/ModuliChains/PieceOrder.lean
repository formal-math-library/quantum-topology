/-
The order of the pieces of glued surfaces in the category of chains.
-/
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# The order of the pieces of glued surfaces

The determinant line of a glued surface is the tensor product of the graded lines of its pieces, in
either order.  The rescaling of the lines of degree `e` by `(-1)^(e (e - 1) / 2)` carries the
composition and the disjoint union of chains on the moduli spaces of open surfaces to those that the
other order gives.

## Main results

* `StatementNotions.OpenModuli.ModuliChains.exists_rescaling`: the rescaling respects boundaries and
  identities, and reverses the order in composition and disjoint union.
-/

open CategoryTheory ChainFactorization Finsupp Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The sign of the reversal of a product of `e` factors of degree one. -/
def reversalSign (e : ℤ) : ℤˣ := (e * (e - 1) / 2).negOnePow

theorem reversalSign_add (a b : ℤ) :
    reversalSign (a + b) = reversalSign a * reversalSign b * (a * b).negOnePow := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.1 (Int.even_mul_pred_self a)
  obtain ⟨l, hl⟩ := even_iff_two_dvd.1 (Int.even_mul_pred_self b)
  have h : (a + b) * (a + b - 1) = 2 * (k + l + a * b) := by linear_combination hk + hl
  rw [reversalSign, reversalSign, reversalSign, hk, hl, h, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.negOnePow_add, Int.negOnePow_add]

variable {L K : Type u} [CommRing K]

namespace SurfaceChains

variable {α β : OpenClosedBoundary L} (E : LocalSystem K α β) {n : ℕ} {e : ℤ}

/-- The rescaling of the sections of each degree `e` by the sign `(-1)^(e (e - 1) / 2)`. -/
def rescaling : SurfaceChains E →ₗ[K] SurfaceChains E :=
  lift (fun x => reversalSign x.2.1 • surfaceChain x.2.2) (Submodule.span_le.2 (by
    rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
    · simp [surfaceChain_eq_of_isIso h]
    · simp [surfaceChain_degenerate]
    · simp [surfaceChain_smul_add, smul_comm r]))

variable {E}

theorem rescaling_surfaceChain (x : TwistedSimplex E n e) :
    rescaling E (surfaceChain x) = reversalSign e • surfaceChain x :=
  lift_surfaceChain _ x

theorem rescaling_rescaling (x : SurfaceChains E) : rescaling E (rescaling E x) = x :=
  LinearMap.congr_fun (f := rescaling E ∘ₗ rescaling E) (g := .id) (hom_ext fun x => by
    rw [LinearMap.comp_apply, rescaling_surfaceChain, Units.smul_def, map_zsmul, ← Units.smul_def,
      rescaling_surfaceChain, smul_smul, Int.units_mul_self, one_smul, LinearMap.id_apply]) x

theorem boundary_rescaling (x : SurfaceChains E) :
    boundary E (rescaling E x) = rescaling E (boundary E x) :=
  LinearMap.congr_fun (f := boundary E ∘ₗ rescaling E) (g := rescaling E ∘ₗ boundary E)
    (hom_ext fun {n e} x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rescaling_surfaceChain, Units.smul_def,
        map_zsmul, ← Units.smul_def, boundary_surfaceChain]
      cases n with
      | zero => simp [faceSum]
      | succ n =>
        simp [faceSum, rescaling_surfaceChain, Finset.smul_sum, smul_comm (reversalSign e)]) x

theorem surfaceChain_units_smul (X : OpenClosedFamily α β n) (k : ℤˣ)
    (s : E.1.obj (op X.simplex) e) :
    surfaceChain (⟨X, k • s⟩ : TwistedSimplex E n e) = k • surfaceChain ⟨X, s⟩ := by
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K,
    TwistedSimplex.surfaceChain_smul]

end SurfaceChains

open SurfaceChains

/-- **The other order of the pieces.** A rescaled product of chains is the product in which the two
sections are multiplied in the other order. -/
theorem IsProductMap.rescaling {d : ℤ} {α α' β β' γ γ' : OpenBoundary L}
    {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
    {f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d γ γ')} (h : IsProductMap R f) :
    IsProductMap (fun {_ e e'} x y z => R x y ⟨z.1, (e * e').negOnePow • z.2⟩)
      ((f.compl₁₂ (SurfaceChains.rescaling _) (SurfaceChains.rescaling _)).compr₂
        (SurfaceChains.rescaling _)) := by
  intro p q e e' x y z hz
  have hs : reversalSign e * reversalSign e' * (reversalSign (e + e') * (e * e').negOnePow) =
      1 := by
    rw [reversalSign_add, mul_assoc (reversalSign e * _), Int.units_mul_self, mul_one,
      Int.units_mul_self]
  have hS (S : Finset ℕ) : SurfaceChains.rescaling (det K d γ γ')
      (surfaceChain ⟨(z S).1, (e * e').negOnePow • (z S).2⟩) =
        (reversalSign (e + e') * (e * e').negOnePow) • surfaceChain (z S) := by
    rw [rescaling_surfaceChain, surfaceChain_units_smul, smul_smul]
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, rescaling_surfaceChain,
    rescaling_surfaceChain, Units.smul_def, Units.smul_def, map_zsmul, map_zsmul,
    map_zsmul, LinearMap.smul_apply, map_zsmul, ← Units.smul_def, ← Units.smul_def,
    h x y (fun S => ⟨(z S).1, (e * e').negOnePow • (z S).2⟩) hz, map_smul, map_sum]
  simp only [map_smul, hS, smul_comm _ (reversalSign (e + e') * _)]
  rw [← Finset.smul_sum, smul_comm _ (reversalSign (e + e') * _), smul_smul, smul_smul,
    mul_comm (reversalSign e'), hs, one_smul]

/-- If the product is unique, so is the product in the other order, to which the rescaling takes
it. -/
theorem IsProductMap.existsUnique_rescaling {d : ℤ} {α α' β β' γ γ' : OpenBoundary L}
    {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
    (h : ∃! f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d γ γ'), IsProductMap R f) :
    ∃! f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d γ γ'),
        IsProductMap (fun {_ e e'} x y z => R x y ⟨z.1, (e * e').negOnePow • z.2⟩) f ∧
          ∀ x y, SurfaceChains.rescaling _ (h.choose x y) =
            f (SurfaceChains.rescaling _ x) (SurfaceChains.rescaling _ y) := by
  have hf : IsProductMap R h.choose := h.choose_spec.1
  refine ⟨_, ⟨hf.rescaling, fun x y => by simp [rescaling_rescaling]⟩, fun g hg => ?_⟩
  refine LinearMap.ext₂ fun x y => ?_
  have hxy := hg.2 (SurfaceChains.rescaling _ x) (SurfaceChains.rescaling _ y)
  rw [rescaling_rescaling, rescaling_rescaling] at hxy
  exact hxy.symm

namespace ModuliChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

open TwistedSimplex DGSymmetricMonoidalCategory

/-- **The source's order of the pieces.** Each determinant line of degree `e` is rescaled by
`(-1)^(e (e - 1) / 2)`.  This respects boundaries and identities, and takes composition and disjoint
union to the products in which the sections are multiplied in the other order. -/
theorem exists_rescaling : ∃ r : ∀ X Y : ModuliChains K d L, (X ⟶ Y) ≃ₗ[K] (X ⟶ Y),
    (∀ X Y {n e} (x : TwistedSimplex (coefficients X Y) n e),
      r X Y (surfaceChain x) = (e * (e - 1) / 2).negOnePow • surfaceChain x) ∧
    (∀ X Y f, ChainDGCategory.d X Y (r X Y f) = r X Y (ChainDGCategory.d X Y f)) ∧
    (∀ X, r X X (𝟙 X) = 𝟙 X) ∧
    (∀ X Y Z : ModuliChains K d L, ∃! c : (Y ⟶ Z) →ₗ[K] (X ⟶ Y) →ₗ[K] (X ⟶ Z),
      IsProductMap (fun {_ e e'} y x z => IsComposite y x ⟨z.1, (e * e').negOnePow • z.2⟩) c ∧
        ∀ g f, r X Z (f ≫ g) = c (r Y Z g) (r X Y f)) ∧
    ∀ X X' Y Y' : ModuliChains K d L, ∃! c : (X ⟶ X') →ₗ[K] (Y ⟶ Y') →ₗ[K]
        (tensorObj (R := K) X Y ⟶ tensorObj (R := K) X' Y'),
      IsProductMap (fun {_ e e'} x y z => IsUnion x y ⟨z.1, (e * e').negOnePow • z.2⟩) c ∧
        ∀ f g, r _ _ (tensorHom (R := K) f g) = c (r X X' f) (r Y Y' g) := by
  refine ⟨fun X Y => .ofInvolutive (SurfaceChains.rescaling (coefficients X Y)) rescaling_rescaling,
    fun X Y _ _ x => rescaling_surfaceChain x, fun X Y f => boundary_rescaling f, fun X => ?_,
    fun X Y Z => ?_, fun X X' Y Y' => ?_⟩
  · obtain ⟨x, -, h⟩ := (existsUnique_isStrip K d (.refl X.boundary.1)).choose_spec.1
    exact (congrArg _ h.symm).trans ((rescaling_surfaceChain x).trans ((one_smul _ _).trans h))
  · exact IsProductMap.existsUnique_rescaling
      (existsUnique_isProductMap_isComposite K d X.boundary Y.boundary Z.boundary)
  · exact IsProductMap.existsUnique_rescaling
      (existsUnique_isProductMap_isUnion K d X.boundary X'.boundary Y.boundary Y'.boundary)

end ModuliChains

end StatementNotions.OpenModuli
