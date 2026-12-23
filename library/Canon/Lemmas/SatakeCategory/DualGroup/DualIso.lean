/-
The recognised group is the dual pinned group, by a unique isomorphism.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.SatakeCategory.DualGroup.PinnedEndomorphism
import Canon.Lemmas.SatakeCategory.DualGroup.PinnedGroup

/-!
# Comparison with a pinned group

Let `(Spec B, P)` be a pinned connected reductive group with based root datum `(R, b)`. A Hopf
algebra `H` with semisimple comodules and the highest weights of `(R, b)`, with vectors in the
simple root spaces, is isomorphic to `B` compatibly with the tori and the vectors, and an
endomorphism of `B` that respects the torus and the sum of the pinning vectors is the identity.
These are the group theoretic halves of existence and uniqueness in Zhu's Theorem 5.3.14.

## Main results

* `SatakeCategory.exists_bialgEquiv_of_highestWeights`: the isomorphism.
* `SatakeCategory.eq_id_of_map_sum_rootVector`: rigidity of the pinned group.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing Set

universe u w

namespace SatakeCategory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {B : Type u} [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : Pinning k B X} {ι : Type w} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} {b : R.Base}

omit [Finite ι] in
/-- The torus of a pinned connected reductive group has a root decomposition, and all based root
data of the pinned group are reduced. -/
theorem exists_rootDecomposition_pinning (hB : IsReductive k B) (hR : P.HasBasedRootDatum R b) :
    R.IsReduced ∧ ∃ (ι₀ : Type u) (_ : Finite ι₀) (R₀ : RootDatum ι₀ X (Module.Dual ℤ X)),
      R₀.IsReduced ∧ Nonempty (RootDecomposition P.torus R₀) := by
  obtain ⟨ι₀, _, R₀, -, hred, ⟨F⟩⟩ := hB.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hB hξ
  obtain ⟨b₀, -, hb₀⟩ := F.exists_hasBasedRootDatum
  exact ⟨hb₀.isReduced hR hred, ι₀, inferInstance, R₀, hred, ⟨F⟩⟩

/-- An endomorphism that fixes the torus and the sum of the vectors of a pinning is the
identity. -/
theorem eq_id_of_map_sum_rootVector [Fintype b.support] (hB : IsReductive k B)
    (hR : P.HasBasedRootDatum R b) (a : B →ₐc[k] B) (ha : ∀ f, P.torus (a f) = P.torus f)
    (he : PointDerivation.map a (∑ i : b.support, P.rootVector (R.root i)) =
      ∑ i : b.support, P.rootVector (R.root i)) : a = BialgHom.id k B := by
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := exists_rootDecomposition_pinning hB hR
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F₀ hR
  exact eq_id_of_frame T a ha (by rw [hT]; exact he)

/-- A semisimple category of comodules with the highest weights of the based root datum of a
pinned group is that of this group, by an isomorphism respecting the torus and the vectors. -/
theorem exists_bialgEquiv_of_highestWeights (hB : IsReductive k B)
    (hR : P.HasBasedRootDatum R b) {H : Type u} [CommRing H] [HopfAlgebra k H]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {L : X → FDComod k H}
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hsimple : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z →
      ∃ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) ∧ Nonempty (Z ≅ L μ))
    (hzero : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1})
    (hadd : ∀ μ ν, (∀ i : b.support, 0 ≤ R.coroot' i μ) →
      (∀ i : b.support, 0 ≤ R.coroot' i ν) →
      ∃ f : L (μ + ν) ⟶ FDComod.tensorObj (L μ) (L ν),
        Function.Injective (FDComod.Hom.toLinearMap f))
    (htop : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ AddSubmonoid.closure (R.root '' b.support))
    (e : b.support → PointDerivation k H) (he0 : ∀ i, e i ≠ 0)
    (he : ∀ i l, ⁅torusLie φ l, e i⁆ = l (R.root i) • e i) :
    ∃ Φ : B ≃ₐc[k] H, (∀ f, φ (Φ f) = P.torus f) ∧ ∀ i : b.support,
      PointDerivation.map (Φ : B →ₐc[k] H) (e i) = P.rootVector (R.root i) := by
  obtain ⟨hred, ι₀, _, R₀, _, ⟨F₀⟩⟩ := exists_rootDecomposition_pinning hB hR
  obtain ⟨hft, hconn, hH, Q, rfl, hQ, hQe⟩ :=
    exists_pinnedGroup_of_highestWeights b hss hsimple hall hzero hadd htop hle e he0 he
  obtain ⟨-, ι₁, _, R₁, _, ⟨F₁⟩⟩ := exists_rootDecomposition_pinning hH hQ
  obtain ⟨Φ, hΦ, -⟩ := Pinning.existsUnique_isMappedBy hH hB Q P hQ hR F₁ F₀
    (RootPairing.Equiv.id R) fun i => Iff.rfl
  refine ⟨Φ, fun f => ?_, fun i => PointDerivation.ext fun f => ?_⟩
  · rw [hΦ.torus_apply]
    induction P.torus f using AddMonoidAlgebra.induction_linear with
    | zero => exact map_zero _
    | add p q hp hq => rw [map_add, hp, hq]
    | single x c => simp
  · rw [PointDerivation.toForm_map, ← hΦ.rootVector_apply, ← hQe i]
    rfl

end SatakeCategory
