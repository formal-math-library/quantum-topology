/-
Derivations of the parameters of a family of torsors and their lifts to the charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.MainEquivalence.Connected.Vertical
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality

/-!
# Kodaira-Spencer classes of a family of torsors

Let `h : T₀ → T` be the restriction of a family of torsors on a curve to a point of the parameters
with values in `K`.  A derivation of the parameters with values in `K` lifts to the two charts of
the curve, and over the overlap the lifts differ by a vertical derivation of `T`: this is a cocycle
for the Kodaira-Spencer class.  For a versal family every vertical derivation arises.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily`: first order deformations of the members
  come from the parameters.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsLiftDifference`: the cocycles of a derivation.
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor (IsTorsorDerivation rTensor_smul_param)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] {f : R →ₐ[k] K}
  {T₀ : TwoChartTorsor H C R} {T : TwoChartTorsor H C K}

/-- A family of torsors is versal if every first order deformation of a member over a field is a
pullback of the family. -/
def IsVersalFamily (T₀ : TwoChartTorsor H C R) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] (x : R →ₐ[k] K) (D : TwoChartTorsor H C K) (φ : Hom x T₀ D)
    (E : TwoChartTorsor H C (DualNumber K)) (q : Hom (TrivSqZeroExt.fstHom k K K) E D),
    ∃ (x' : R →ₐ[k] DualNumber K) (φ' : Hom x' T₀ E),
      (TrivSqZeroExt.fstHom k K K).comp x' = x ∧ (q.comp φ').maps = φ.maps

/-- The derivation `δ` of the parameters along a map of families lifts to both charts, and over the
overlap the lifts differ by the vertical derivation `κ`. -/
structure IsLiftDifference (h : Hom f T₀ T) (δ : R →ₗ[k] K) (κ : T.P.vertical) : Prop where
  leibniz : ∀ a b, δ (a * b) = f a * δ b + f b * δ a
  exists_lifts : ∃ (d₀ : T₀.P₀ →ₗ[k] T.P₀) (d₁ : T₀.P₁ →ₗ[k] T.P₁) (d : T₀.P →ₗ[k] T.P),
    IsTorsorDerivation h.hom₀ (δ.rTensor C.A₀) d₀ ∧ IsTorsorDerivation h.hom₁ (δ.rTensor C.A₁) d₁ ∧
    IsTorsorDerivation h.homOverlap (δ.rTensor C.A) d ∧
    (∀ a, d (T₀.ι₀.toAlgHom a) = T.ι₀.toAlgHom (d₀ a)) ∧
    ∀ a, d (T₀.ι₁.toAlgHom a) + κ.1 (T.ι₁.toAlgHom (h.map₁ a)) = T.ι₁.toAlgHom (d₁ a)

namespace IsLiftDifference

variable {h : Hom f T₀ T} {δ δ' : R →ₗ[k] K} {κ κ' : T.P.vertical}

variable (h) in
/-- The cocycle of the zero derivation. -/
theorem zero : IsLiftDifference h 0 0 where
  leibniz a b := by simp
  exists_lifts := ⟨0, 0, 0, by simpa using IsTorsorDerivation.zero h.hom₀,
    by simpa using IsTorsorDerivation.zero h.hom₁,
    by simpa using IsTorsorDerivation.zero h.homOverlap,
    fun a ↦ by simp, fun a ↦ by simp⟩

/-- The cocycles of a sum. -/
theorem add (hκ : IsLiftDifference h δ κ) (hκ' : IsLiftDifference h δ' κ') :
    IsLiftDifference h (δ + δ') (κ + κ') := by
  obtain ⟨hl, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  obtain ⟨hl', d₀', d₁', d', h₀', h₁', h₂', hι₀', hι₁'⟩ := hκ'
  refine ⟨fun a b ↦ ?_, d₀ + d₀', d₁ + d₁', d + d', ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp only [LinearMap.add_apply, hl, hl']
    ring
  · rw [LinearMap.rTensor_add]; exact h₀.add h₀'
  · rw [LinearMap.rTensor_add]; exact h₁.add h₁'
  · rw [LinearMap.rTensor_add]; exact h₂.add h₂'
  · simp only [LinearMap.add_apply, hι₀, hι₀', map_add]
  · simp only [LinearMap.add_apply, map_add, ← hι₁, ← hι₁']
    exact add_add_add_comm _ _ _ _

/-- The cocycles of a multiple. -/
theorem smul (c : K) (hκ : IsLiftDifference h δ κ) :
    IsLiftDifference h (c • δ) ((c ⊗ₜ[k] (1 : C.A)) • κ) := by
  obtain ⟨hl, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  refine ⟨fun a b ↦ ?_, algebraMap (K ⊗[k] C.A₀) T.P₀ (c ⊗ₜ 1) • d₀,
    algebraMap (K ⊗[k] C.A₁) T.P₁ (c ⊗ₜ 1) • d₁, algebraMap (K ⊗[k] C.A) T.P (c ⊗ₜ 1) • d,
    ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hl]
    ring
  · rw [rTensor_smul_param]; exact h₀.smul _
  · rw [rTensor_smul_param]; exact h₁.smul _
  · rw [rTensor_smul_param]; exact h₂.smul _
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hι₀,
      T.ι₀.map_algebraMap]
    simp
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, ← hι₁,
      T.ι₁.map_algebraMap, mul_add]
    refine congrArg₂ (· + ·) (by simp) ?_
    exact (Algebra.smul_def _ _).trans (by simp)

/-- The cocycles of a difference. -/
theorem sub (hκ : IsLiftDifference h δ κ)
    (hκ' : IsLiftDifference h δ' κ') : IsLiftDifference h (δ - δ') (κ - κ') := by
  have h1 : ((-1 : K) ⊗ₜ[k] (1 : C.A)) • κ' = -κ' := by
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def, neg_one_smul]
  have h2 : (-1 : K) • δ' = -δ' := LinearMap.ext fun a ↦ by simp
  simpa only [h1, h2, ← sub_eq_add_neg] using hκ.add (hκ'.smul (-1))

variable {R₁ R₂ : Type u} [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂]

/-- The cocycles along a composite of maps of families. -/
theorem precomp (hκ : IsLiftDifference h δ κ) {e : R₁ →ₐ[k] R} {T₁ : TwoChartTorsor H C R₁}
    (g : Hom e T₁ T₀) : IsLiftDifference (h.comp g) (δ ∘ₗ e.toLinearMap) κ := by
  obtain ⟨hl, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  have hr (A : Type u) [CommRing A] [Algebra k A] : δ.rTensor A ∘ₗ
      (Algebra.TensorProduct.map e (AlgHom.id k A)).toLinearMap =
        (δ ∘ₗ e.toLinearMap).rTensor A := TensorProduct.ext' fun r a ↦ by simp
  refine ⟨fun a b ↦ by simp [hl], d₀ ∘ₗ g.map₀.toLinearMap, d₁ ∘ₗ g.map₁.toLinearMap,
    d ∘ₗ g.map.toLinearMap, ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact hr C.A₀ ▸ h₀.precomp (g := g.hom₀) (e := (h.comp g).hom₀) fun a ↦ rfl
  · exact hr C.A₁ ▸ h₁.precomp (g := g.hom₁) (e := (h.comp g).hom₁) fun a ↦ rfl
  · exact hr C.A ▸ h₂.precomp (g := g.homOverlap) (e := (h.comp g).homOverlap) fun a ↦ rfl
  · exact (congrArg d (DFunLike.congr_fun g.comm₀ a)).trans (hι₀ _)
  · exact (congrArg (d · + _) (DFunLike.congr_fun g.comm₁ a)).trans (hι₁ _)

/-- The cocycles after a base change of the member. -/
theorem postcomp (hκ : IsLiftDifference h δ κ) {e : K →ₐ[k] R₂} {T₂ : TwoChartTorsor H C R₂}
    (g : Hom e T T₂) {κ₂ : T₂.P.vertical} (hκ₂ : ∀ a, κ₂.1 (g.map a) = g.map (κ.1 a)) :
    IsLiftDifference (g.comp h) (e.toLinearMap ∘ₗ δ) κ₂ := by
  obtain ⟨hl, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  have hr (A : Type u) [CommRing A] [Algebra k A] :
      (Algebra.TensorProduct.map e (AlgHom.id k A)).toLinearMap ∘ₗ δ.rTensor A =
        (e.toLinearMap ∘ₗ δ).rTensor A := TensorProduct.ext' fun r a ↦ by simp
  refine ⟨fun a b ↦ by simp [hl], g.map₀.toLinearMap ∘ₗ d₀, g.map₁.toLinearMap ∘ₗ d₁,
    g.map.toLinearMap ∘ₗ d, ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact hr C.A₀ ▸ h₀.postcomp (g' := g.hom₀) (e := (g.comp h).hom₀) fun a ↦ rfl
  · exact hr C.A₁ ▸ h₁.postcomp (g' := g.hom₁) (e := (g.comp h).hom₁) fun a ↦ rfl
  · exact hr C.A ▸ h₂.postcomp (g' := g.homOverlap) (e := (g.comp h).homOverlap) fun a ↦ rfl
  · exact (congrArg g.map (hι₀ a)).trans (DFunLike.congr_fun g.comm₀ _)
  · refine Eq.trans ?_ ((congrArg g.map (hι₁ a)).trans (DFunLike.congr_fun g.comm₁ _))
    rw [map_add]
    refine congrArg (g.map (d (T₀.ι₁.toAlgHom a)) + ·) (Eq.trans ?_ (hκ₂ _))
    exact congrArg κ₂.1 (DFunLike.congr_fun g.comm₁ _).symm

end IsLiftDifference

end ClassicalLanglands.BunG.TwoChartTorsor
