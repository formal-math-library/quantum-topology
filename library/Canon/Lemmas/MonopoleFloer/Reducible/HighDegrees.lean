/-
The action on the “to” complex in high degrees.
-/
import Canon.Lemmas.MonopoleFloer.CheckComplex
import Canon.Lemmas.MonopoleFloer.Complex.Triangular
import Canon.Lemmas.MonopoleFloer.Reducible.StableTowers

/-!
# The action in high degrees

In high degrees the “to” complex of a torsion class has boundary stable generators only.  These are
towers above finitely many connections, and the action takes a generator to the next one of its
tower, up to a sign and generators of lower towers.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_notMem`: the generators of high degree.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_bijOn`: the action is bijective in high degrees.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- In high degrees there are neither irreducible nor boundary unstable classes. -/
theorem exists_forall_notMem
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg) :
    ∃ M : ℤ, ∀ x : D.BlownUpClass, M ≤ deg x →
      x ∉ irreducibleClasses D.isLocalFrameOn D.field D.perturbation ∧
        x ∉ unstableClasses _ _ _ := by
  have hO : (irreducibleClasses D.isLocalFrameOn D.field D.perturbation).Finite := by
    refine (finite_criticalClass D.contMDiff_field D.field_ne_zero D.isTame ha.1 0).subset ?_
    rintro x ⟨c, hc, hr⟩
    refine ⟨c, hc, ?_⟩
    rw [(mul_eq_zero.1 (congrArg (fun v => v.2.1) hc.1.2)).resolve_right hr.ne', abs_zero]
  obtain ⟨M, hM⟩ := ((hO.union (hdeg.finite_unstable 0)).image deg).bddAbove
  have h1 {x} (hx : x ∈ irreducibleClasses _ _ _ ∪ {a | a ∈ unstableClasses _ _ _ ∧ 0 ≤ deg a})
      (h : max M 0 + 1 ≤ deg x) : False := by
    have h2 := hM (mem_image_of_mem deg hx)
    omega
  exact ⟨max M 0 + 1, fun x hx => ⟨fun h => h1 (.inl h) hx, fun h => h1 (.inr ⟨h, by omega⟩) hx⟩⟩

/-- **The action is bijective in high degrees.** -/
theorem exists_bijOn (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg) :
    ∃ M : ℤ, ∀ n ≥ M, BijOn (D.checkAction d σ)
      (Finsupp.supported ℤ ℤ {x : D.CheckClass | deg x = n + 2})
      (Finsupp.supported ℤ ℤ {x : D.CheckClass | deg x = n}) := by
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  obtain ⟨Z, ℓ, t, hZ, -, -, ht, hγ⟩ := exists_stableTowers hf ha d σ hdeg
  obtain ⟨M₀, hM₀⟩ := exists_forall_notMem ha hdeg
  have := hZ.to_subtype
  obtain ⟨M₁, hM₁⟩ := (finite_range fun a : Z => deg (t (a, 0))).bddAbove
  let T (z : Z × ℕ) : D.CheckClass := ⟨t z, .inr (t z).2⟩
  have hT : T.Injective := fun x y h =>
    t.injective (Subtype.ext (congrArg (fun z : D.CheckClass => z.1) h))
  have hM {x : D.CheckClass} (hx : max M₀ (M₁ + 1) ≤ deg x) : ∃ a n, T (a, n + 1) = x := by
    obtain ⟨⟨a, n⟩, h⟩ := t.surjective ⟨x, x.2.resolve_left (hM₀ x (by omega)).1⟩
    have h1 : T (a, n) = x := Subtype.ext (show (t (a, n) : D.BlownUpClass) = x by rw [h])
    obtain - | n := n
    · have h2 : deg (t (a, 0)) ≤ M₁ := hM₁ (mem_range_self a)
      rw [← h1] at hx
      have h3 : max M₀ (M₁ + 1) ≤ deg (t (a, 0)) := hx
      omega
    · exact ⟨a, n, h1⟩
  let p₀ := Function.extend T (fun z => T (z.1, z.2 - 1)) id
  have hp (a : Z) (n : ℕ) : p₀ (T (a, n + 1)) = T (a, n) := hT.extend_apply _ _ _
  let L := Function.extend T (fun z => ℓ z.1) 0
  have hL (z : Z × ℕ) : L (T z) = ℓ z.1 := hT.extend_apply _ _ _
  -- the entries in high degrees
  have hv {x y : D.CheckClass} (hx : M₀ + 2 ≤ deg x) (hy : M₀ ≤ deg y) :
      checkMapMatrix _ _ (unstableClasses _ _ _) (integralRigid d) (integralRigidReducible d)
        (integralCut d σ) (integralCutReducible d σ) x y = integralCutReducible d σ x y := by
    have hxO := (hM₀ x (by omega)).1
    have hxS := x.2.resolve_left hxO
    rw [checkMapMatrix, if_neg hxO, if_pos (y.2.resolve_left (hM₀ y hy).1),
      finsum_mem_of_eqOn_zero fun c hc => ?_, sub_zero]
    have h1 : integralRigidReducible d x c = 0 := not_not.1 fun h =>
      (hM₀ c (by have := hn.unstable x c hxS hc h; omega)).2 hc
    have h2 : integralCutReducible d σ x c = 0 := not_not.1 fun h =>
      (hM₀ c (by have := hm.unstable x c hxS hc h; omega)).2 hc
    show integralRigidReducible d x c * integralCut d σ c y +
      integralCutReducible d σ x c * integralRigid d c y = 0
    rw [h1, h2, zero_mul, zero_mul, add_zero]
  refine ⟨max M₀ (M₁ + 1), bijOn_matrixEndomorphism (L := L) (p := p₀) (finite_checkClass hdeg)
    (fun x y h => hn.degree_of_checkMapMatrix_ne_zero hm h) (fun x y hx h => ?_) (fun x hx => ?_)
    fun y hy => ?_⟩
  · have hy := hn.degree_of_checkMapMatrix_ne_zero hm h
    rw [hv (by omega) (by omega)] at h
    obtain ⟨a, k, rfl⟩ := hM (x := x) (by omega)
    obtain ⟨b, l, rfl⟩ := hM (x := y) (by omega)
    obtain ⟨-, γ, h1, h2, -⟩ := nonempty_of_integralCutReducible_ne_zero d h
    rw [hL, hL, hp]
    refine (hγ _ _ γ h1).symm.imp (fun h => ?_) id
    obtain rfl : b = a := h
    have h3 := (ht b (k + 1)).1
    have h4 := (ht b (l + 1)).1
    have h5 : deg (t (b, l + 1)) = deg (t (b, k + 1)) - 2 := hy
    rw [show l + 1 = k by omega]
  · obtain ⟨a, k, rfl⟩ := hM (x := x) (by omega)
    have h1 : deg (t (a, k)) = deg (t (a, k + 1)) - 2 := by
      have h1 := (ht a (k + 1)).1
      have h2 := (ht a k).1
      omega
    rw [hp, hL, hL]
    refine ⟨h1, rfl, ?_⟩
    have h2 : deg (T (a, k)) = deg (T (a, k + 1)) - 2 := h1
    rw [hv (by omega) (by omega)]
    exact (ht a k).2
  · obtain ⟨a, k, rfl⟩ := hM hy
    refine ⟨T (a, k + 2), ⟨?_, hp a (k + 1)⟩, fun x ⟨hx, hxy⟩ => ?_⟩
    · have h1 := (ht a (k + 2)).1
      have h2 := (ht a (k + 1)).1
      show deg (t (a, k + 2)) = deg (t (a, k + 1)) + 2
      omega
    · obtain ⟨b, l, rfl⟩ := hM (x := x) (by omega)
      rw [hp] at hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hT hxy)
      rfl

end FurtherProofs.MonopoleKnot.SliceDatum
