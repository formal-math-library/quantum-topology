/-
The invariant of a pair of a 3-manifold and a 4-manifold, and the surgery invariant.
-/
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.GaussSum
import Canon.ReshetikhinTuraev.PairInvariant
import Canon.ReshetikhinTuraev.SurgeryInvariant

/-!
# The invariant of a pair and the surgery invariant of its boundary

For a modular category the invariant of a pair `(M, W)` with `M` connected is the surgery invariant
of `M` times a power, with the signature of `W` as exponent.  The base is the Gauss sum of the
category divided by the chosen square root of its dimension, so the two invariants carry the same
information once the signature of `W` is known.

## Main results

* `SharedLemmasB.PairSurgery.isPairInvariant_iff_exists`
* `SharedLemmasB.PairSurgery.isPairInvariant_iff_isSurgeryInvariant`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat ReshetikhinTuraev
open ReshetikhinTuraev.braidClosureValue
open scoped Manifold

namespace SharedLemmasB.PairSurgery

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [ConnectedSpace M] {oM : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W] {oW : Manifold.Orientation J W} {j : M → W} {z : k}

/-- For a modular category, the surgery invariant of a connected manifold is its
Reshetikhin–Turaev invariant. -/
theorem isSurgeryInvariant_iff_isInvariant (hθ : IsModular k θ) :
    IsSurgeryInvariant k θ D M oM z ↔ IsInvariant k θ D M oM z :=
  ⟨fun h => h.2.resolve_right fun h' => h'.1 hθ, fun h => ⟨‹_›, Or.inl h⟩⟩

/-- For a modular category, the invariants of a pair with a connected 3-manifold are the surgery
invariants of the 3-manifold times the weight of a signature of the 4-manifold. -/
theorem isPairInvariant_iff_exists (hθ : IsModular k θ) :
    IsPairInvariant k θ D oM j oW z ↔
      oM.IsBoundary j oW ∧ ∃ (s : ℤ) (τ : k) (_ : Fintype (SimpleClass C)),
        Manifold.IsSignature 1 oW s ∧ IsSurgeryInvariant k θ D M oM τ ∧
          z = signatureWeight k θ (fun a : SimpleClass C => a.out) D s * τ := by
  simp only [IsPairInvariant, isSurgeryInvariant_iff_isInvariant hθ]

/-- For a modular category over an algebraically closed field, let a connected 3-manifold be the
oriented boundary of a 4-manifold with the signature `s` and no other.  Then a scalar is the surgery
invariant of the 3-manifold if and only if its product with the power `s` of the Gauss sum divided
by `D` is the invariant of the pair. -/
theorem isPairInvariant_iff_isSurgeryInvariant [IsAlgClosed k] (hθ : IsModular k θ)
    (hj : oM.IsBoundary j oW) {s : ℤ} (hs : ∀ t, Manifold.IsSignature 1 oW t ↔ t = s) :
    IsPairInvariant k θ D oM j oW ((gaussSum k θ 1 / D) ^ s * z) ↔
      IsSurgeryInvariant k θ D M oM z := by
  have := hθ.2.1
  have hfin := Fintype.ofFinite (SimpleClass C)
  rw [isSurgeryInvariant_iff_isInvariant hθ]
  have hprod := hθ.gaussSum_mul_gaussSum k
  have hne := hθ.premodularDim_ne_zero k
  have hg : gaussSum k θ 1 ≠ 0 := left_ne_zero_of_mul (hprod ▸ hne)
  have hg' : gaussSum k θ (-1) ≠ 0 := right_ne_zero_of_mul (hprod ▸ hne)
  have hw (hD : D ^ 2 = premodularDim k θ) :
      signatureWeight k θ (fun a : SimpleClass C => a.out) D s = (gaussSum k θ 1 / D) ^ s ∧
        (gaussSum k θ 1 / D) ^ s ≠ 0 := by
    have hD0 : D ≠ 0 := fun h => hne (by rw [← hD, h]; simp)
    have hΔ : gaussSumInv k θ (fun a : SimpleClass C => a.out) = gaussSum k θ (-1) := by
      rw [hθ.1.gaussSum_eq_sum k]
      simp [gaussSumInv]
    refine ⟨?_, zpow_ne_zero _ (div_ne_zero hg hD0)⟩
    rw [signatureWeight, hΔ]
    congr 1
    rw [← hD] at hprod
    field_simp
    rw [← hprod]
    ring
  constructor
  · rintro ⟨-, t, τ, i, ht, hτ, h⟩
    obtain rfl := (hs t).1 ht
    obtain ⟨h1, h2⟩ := hw hτ.2.1
    obtain rfl : i = hfin := Subsingleton.elim _ _
    rw [h1] at h
    rwa [mul_left_cancel₀ h2 h]
  · intro h
    exact ⟨hj, s, z, hfin, (hs s).2 rfl, h, by rw [(hw h.2.1).1]⟩

end SharedLemmasB.PairSurgery
