/-
The two halves of the Clifford field on a quotient of the three-sphere.
-/
import Canon.Models.FurtherNotions.LensField.GluedField
import Canon.Models.FurtherNotions.LensField.TurnMap

/-!
# The Clifford field on a quotient of the three-sphere

Let `F` be a local diffeomorphism of the three-sphere onto another manifold whose fibres lie on tori
`|z₁| = const`.  If near each of the two core circles a map that turns the complex coordinates has
the same fibres as `F`, the Clifford field, seen through these two maps, gives a field on the other
manifold.

## Main result

* `FurtherNotions.LensField.exists_isGlued`: the field exists.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold FloerAnalysis FloerAnalysis.CliffordGradient
open FloerAnalysis.SphereVectorField (field)
open Lasagna.SphereSquare (complexCoords)

noncomputable section

namespace FurtherNotions.LensField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The turn `T` folds the part of the sphere where `x₀² + x₁²` lies in `U` onto itself, with the
fibres of `F`. -/
structure IsFold {M : Type*} (F : S3 → M) (U : Set ℝ) (D : Set (ℂ × ℂ)) (T : ℂ × ℂ → ℂ × ℂ) :
    Prop where
  /-- The map turns the complex coordinates. -/
  isTurn : IsTurn D T
  /-- It is defined on the part. -/
  mem : ∀ y : S3, normFst y ∈ U → complexCoords (y : E4) ∈ D
  /-- The fibres are those of `F`. -/
  eq_iff : ∀ y y' : S3, normFst y ∈ U → normFst y' ∈ U → (turnMap T y = turnMap T y' ↔ F y = F y')
  /-- The map is onto the part. -/
  exists_eq : ∀ x : S3, normFst x ∈ U → ∃ y : S3, complexCoords (y : E4) ∈ D ∧ turnMap T y = x

variable {M : Type*} {F : S3 → M} {P : M → ℝ}

namespace IsFold

variable {U : Set ℝ} {D : Set (ℂ × ℂ)} {T : ℂ × ℂ → ℂ × ℂ} (h : IsFold F U D T)

include h

/-- The fold passes to the other manifold. -/
theorem exists_map (hs : Function.Surjective F) (hP : ∀ y : S3, P (F y) = normFst y) :
    ∃ k : M → S3, BijOn k {q | P q ∈ U} {x | normFst x ∈ U} ∧
      (∀ q, P q ∈ U → normFst (k q) = P q) ∧ ∀ y : S3, normFst y ∈ U → k (F y) = turnMap T y := by
  have hk : ∀ y : S3, normFst y ∈ U → turnMap T (Function.surjInv hs (F y)) = turnMap T y :=
    fun y hy => (h.eq_iff _ _ (by rwa [← hP, Function.surjInv_eq hs, hP]) hy).2
      (Function.surjInv_eq hs _)
  refine ⟨fun q => turnMap T (Function.surjInv hs q), ⟨fun q hq => ?_, fun q hq q' hq' he => ?_,
    fun x hx => ?_⟩, fun q hq => ?_, hk⟩
  · obtain ⟨y, rfl⟩ := hs q
    have hy : normFst y ∈ U := hP y ▸ hq
    show normFst (turnMap T (Function.surjInv hs (F y))) ∈ U
    rwa [hk y hy, h.isTurn.normFst_turnMap (h.mem y hy)]
  · obtain ⟨y, rfl⟩ := hs q
    obtain ⟨y', rfl⟩ := hs q'
    have hy : normFst y ∈ U := hP y ▸ hq
    have hy' : normFst y' ∈ U := hP y' ▸ hq'
    exact (h.eq_iff y y' hy hy').1 ((hk y hy).symm.trans (he.trans (hk y' hy')))
  · obtain ⟨y, hyD, rfl⟩ := h.exists_eq x hx
    have hy : normFst y ∈ U := h.isTurn.normFst_turnMap hyD ▸ hx
    exact ⟨F y, mem_preimage.2 (hP y ▸ hy), hk y hy⟩
  · obtain ⟨y, rfl⟩ := hs q
    have hy : normFst y ∈ U := hP y ▸ hq
    beta_reduce
    rw [hk y hy, h.isTurn.normFst_turnMap (h.mem y hy), hP]

variable {k : M → S3} (hk : ∀ y : S3, normFst y ∈ U → k (F y) = turnMap T y) (hU : IsOpen U)

include hk hU

omit h in
private theorem eventually_eq {y : S3} (hy : normFst y ∈ U) :
    ∀ᶠ z in 𝓝 y, k (F z) = turnMap T z := by
  filter_upwards [(contDiff_normFst.continuous.comp continuous_subtype_val).continuousAt.eventually
    (hU.mem_nhds hy)] with z hz
  exact hk z hz

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F)

include hF

/-- The map of the other manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {y : S3} (hy : normFst y ∈ U) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k (F y) :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (hF y) (h.isTurn.isLocalDiffeomorphAt (h.mem y hy))
    (eventually_eq hk hU hy)

/-- The image of the field of the sphere under `F` is the field seen through the fold. -/
theorem mfderiv_field {y : S3} (hy : normFst y ∈ U) (h₁ : normFst y ≤ 11 / 20)
    (h₂ : normSnd y ≤ 11 / 20) : mfderiv (𝓡 3) (𝓡 3) k (F y)
      (mfderiv (𝓡 3) (𝓡 3) F y (field V y)) = field V (k (F y)) := by
  have h3 := mfderiv_comp y ((h.isLocalDiffeomorphAt hk hU hF hy).mdifferentiableAt (by simp))
    ((hF y).mdifferentiableAt (by simp))
  rw [hk y hy, ← h.isTurn.mfderiv_field (h.mem y hy) h₁ h₂,
    ← Filter.EventuallyEq.mfderiv_eq (eventually_eq hk hU hy)]
  exact (DFunLike.congr_fun h3 _).symm

end IsFold

/-- **The two halves of the Clifford field** on a quotient of the three-sphere. -/
theorem exists_isGlued [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D₁ D₂ : Set (ℂ × ℂ)} {T₁ T₂ : ℂ × ℂ → ℂ × ℂ}
    (hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F) (hs : Function.Surjective F)
    (hn : ∀ y y' : S3, F y = F y' → normFst y = normFst y') (h₁ : IsFold F (Iio (11 / 20)) D₁ T₁)
    (h₂ : IsFold F (Ioi (9 / 20)) D₂ T₂) :
    ∃ (P : M → ℝ) (k₁ k₂ : M → S3) (w : ∀ q : M, TangentSpace (𝓡 3) q), IsGlued P k₁ k₂ w ∧
      (∀ y : S3, P (F y) = normFst y) ∧ (∀ y : S3, normFst y < 11 / 20 → k₁ (F y) = turnMap T₁ y) ∧
        ∀ y : S3, 9 / 20 < normFst y → k₂ (F y) = turnMap T₂ y := by
  classical
  let P : M → ℝ := fun q => normFst (Function.surjInv hs q : S3)
  have hP : ∀ y : S3, P (F y) = normFst y := fun y => hn _ _ (Function.surjInv_eq hs _)
  have hPc : Continuous P :=
    (hF.isOpenMap.isQuotientMap hF.contMDiff.continuous hs).continuous_iff.2
      ((contDiff_normFst.continuous.comp continuous_subtype_val).congr fun y => (hP y).symm)
  obtain ⟨k₁, hb₁, hn₁, hk₁⟩ := h₁.exists_map hs hP
  obtain ⟨k₂, hb₂, hn₂, hk₂⟩ := h₂.exists_map hs hP
  have hd₁ : ∀ q, P q < 11 / 20 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k₁ q := fun q hq => by
    obtain ⟨y, rfl⟩ := hs q
    exact h₁.isLocalDiffeomorphAt hk₁ isOpen_Iio hF (hP y ▸ hq)
  have hd₂ : ∀ q, 9 / 20 < P q → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k₂ q := fun q hq => by
    obtain ⟨y, rfl⟩ := hs q
    exact h₂.isLocalDiffeomorphAt hk₂ isOpen_Ioi hF (hP y ▸ hq)
  let w : ∀ q : M, TangentSpace (𝓡 3) q := fun q =>
    if P q < 11 / 20 then VectorField.mpullback (𝓡 3) (𝓡 3) k₁ (field V) q
    else VectorField.mpullback (𝓡 3) (𝓡 3) k₂ (field V) q
  have hw₁ : ∀ q, P q < 11 / 20 → mfderiv (𝓡 3) (𝓡 3) k₁ q (w q) = field V (k₁ q) := fun q hq => by
    rw [show w q = _ from if_pos hq, (hd₁ q hq).mfderiv_mpullback]
  refine ⟨P, k₁, k₂, w, ⟨⟨isOpen_Iio.preimage hPc, hd₁, hw₁⟩, ⟨isOpen_Ioi.preimage hPc, hd₂,
    fun q hq => ?_⟩, hb₁, hb₂, hn₁, hn₂⟩, hP, hk₁, hk₂⟩
  rcases lt_or_ge (P q) (11 / 20) with hq' | hq'
  · obtain ⟨y, rfl⟩ := hs q
    have hy₁ : normFst (y : E4) < 11 / 20 := hP y ▸ hq'
    have hy₂ : 9 / 20 < normFst (y : E4) := hP y ▸ hq
    have hy₃ : normSnd (y : E4) ≤ 11 / 20 := by linarith [normFst_add_normSnd y]
    have h3 : w (F y) = mfderiv (𝓡 3) (𝓡 3) F y (field V y) :=
      ((hd₁ _ hq').mfderivToContinuousLinearEquiv (by simp)).injective ((hw₁ _ hq').trans
        (h₁.mfderiv_field hk₁ isOpen_Iio hF hy₁ hy₁.le hy₃).symm)
    rw [h3]
    exact h₂.mfderiv_field hk₂ isOpen_Ioi hF hy₂ hy₁.le hy₃
  · rw [show w q = _ from if_neg hq'.not_gt, (hd₂ q hq).mfderiv_mpullback]

end FurtherNotions.LensField

end
