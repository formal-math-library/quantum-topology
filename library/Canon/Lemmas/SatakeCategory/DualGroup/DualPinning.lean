/-
The pinning of the Tannakian group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.RootDatum.SimpleRootsDetermine
import Canon.Lemmas.SatakeCategory.DualGroup.RootData

/-!
# The pinned group with given weights

Let `Spec H` have a root decomposition for the maximal torus `φ`, let the highest weights of
its representations be the dominant characters of a based root datum `(R', b')` on the same
lattice, all other weights lower, and let a non-zero vector `e i` be given in the weight space of
each simple root of `R'`. Then the group, with the Borel subgroup of the roots that are sums of
these and with the vectors `e i`, is pinned with based root datum `(R', b')`.

## Main results

* `SatakeCategory.exists_pinning_hasBasedRootDatum`: the pinning.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing Set

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  {ι' : Type w} [Finite ι'] {Y' : Type u} [AddCommGroup Y'] {R' : RootDatum ι' X Y'}
  [R'.IsReduced] (b' : R'.Base) {L : X → FDComod k H}

/-- A group whose weights are those of a based root datum, with vectors in the simple root
spaces, is pinned with that based root datum. -/
theorem exists_pinning_hasBasedRootDatum (F : RootDecomposition φ R)
    (hT : Minimal (IsOppositeBorelPair.IsTorus k)
      (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)))
    (htop : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ AddSubmonoid.closure (R'.root '' b'.support))
    (hsimple : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z →
      ∃ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) ∧ Nonempty (Z ≅ L μ))
    (e : b'.support → PointDerivation k H) (he0 : ∀ i, e i ≠ 0)
    (he : ∀ i l, ⁅torusLie φ l, e i⁆ = l (R'.root i) • e i) :
    ∃ Q : Pinning k H X, Q.torus = φ ∧ Q.HasBasedRootDatum R' b' ∧
      ∀ i : b'.support, Q.rootVector (R'.root i) = e i := by
  classical
  have := Fintype.ofFinite ι'
  rw [image_eq_range] at hle
  obtain ⟨b, -, σ, hσ, hσ'⟩ := exists_base_equiv (L := L) (α := fun i : b'.support => R'.root i)
    (c := fun i => R'.coroot' i) F b'.linearIndepOn_root
    (b'.linearIndepOn_coroot.linearIndependent.map' R'.flip.toLinearMap
      (LinearMap.ker_eq_bot.2 R'.flip.toPerfPair.injective))
    (fun i => (R'.root_coroot'_eq_pairing _ _).trans (R'.pairing_same i))
    (fun i j hij => by
      rw [R'.root_coroot'_eq_pairing]
      simpa [← R'.algebraMap_pairingIn ℤ] using
        b'.pairingIn_le_zero_of_ne (fun h => hij (Subtype.ext h).symm) j.2 i.2)
    htop hle hsimple hall (fun i => ⟨e i, he0 i, he i⟩)
  let B : BorelTorus k H X := F.toBorelTorus hT b
  have hR : B.HasBasedRootDatum R b :=
    (show RootDecomposition B.torus R from F).hasBasedRootDatum rfl
  have hsimp : ∀ x, x ∈ B.simpleRoots ↔ ∃ i : b'.support, R'.root i = x := fun x => by
    rw [← hR.image_support]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ.symm ⟨j, hj⟩, by rw [← hσ, σ.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, (σ i).2, hσ i⟩
  let vec : X → PointDerivation k H := fun x =>
    if h : ∃ i : b'.support, R'.root i = x then e h.choose else 0
  have hvec : ∀ i : b'.support, vec (R'.root i) = e i := fun i => by
    have h : ∃ j : b'.support, R'.root j = R'.root i := ⟨i, rfl⟩
    simp only [vec, dif_pos h]
    exact congrArg e (Subtype.ext (R'.root.injective h.choose_spec))
  let Q : Pinning k H X :=
    { toBorelTorus := B
      rootVector := vec
      rootVector_mem := fun x => by
        by_cases h : ∃ i : b'.support, R'.root i = x
        · obtain ⟨i, rfl⟩ := h
          rw [hvec]
          exact B.mem_weightSpace_iff_forall_lie.2 (he i)
        · simp only [vec, dif_neg h]
          exact zero_mem _
      rootVector_ne_zero_iff := fun x => by
        rw [hsimp]
        refine ⟨fun h0 => ?_, ?_⟩
        · by_contra h
          exact h0 (dif_neg h)
        · rintro ⟨i, rfl⟩
          rw [hvec]
          exact he0 i }
  refine ⟨Q, rfl, ⟨?_, fun i => ?_, ?_⟩, hvec⟩
  · rw [← b'.range_root_eq_of_support (b' := b) σ hσ hσ']
    exact hR.range_root
  · obtain ⟨j, hj, hj'⟩ := b'.exists_root_eq_of_support (P' := R)
      (fun i hi => ⟨σ ⟨i, hi⟩, hσ _, hσ' _⟩) i
    have h := hR.isCoroot j
    rw [hj] at h
    rwa [show R'.toLinearMap.flip (R'.coroot i) = R.toLinearMap.flip (R.coroot j) from hj'.symm]
  · ext x
    rw [hsimp]
    simp

end SatakeCategory
