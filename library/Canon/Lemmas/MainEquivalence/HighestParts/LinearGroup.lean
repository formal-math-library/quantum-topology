import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinear
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit
import Canon.Lemmas.MainEquivalence.HighestParts.FaithfulPart
import Canon.Lemmas.MainEquivalence.HighestParts.Twists
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Levi subgroups in general linear groups

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group. Then `M` is a
closed subgroup of a general linear group, by a representation which is a highest part of a
representation of the group.

## Main results

* `HopfAlgebra.BorelTorus.isDominant_of_forall_simpleRoots`: dominant cocharacters.
* `MainEquivalence.HighestPart.exists_surjective_bialgHom`: the general linear group.
-/

noncomputable section

universe u

open HopfAlgebra FDComod

/-- A cocharacter is dominant if it is not negative at the simple roots. -/
theorem HopfAlgebra.BorelTorus.isDominant_of_forall_simpleRoots {k H Λ : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) (B : BorelTorus k H Λ) {l : Λ →+ ℤ} (h : ∀ β ∈ B.simpleRoots, 0 ≤ l β) :
    B.IsDominant l := by
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have h' (i) (hi : i ∈ b.support) : 0 ≤ l (R.root i) :=
    h _ (F.simpleRoots_eq hb ▸ Set.mem_image_of_mem _ hi)
  intro β hβ
  obtain ⟨j, hj, rfl⟩ := F.positiveRoots_eq hb ▸ hβ
  refine RootPairing.Base.IsPos.induction_on_add hj h' fun j m n e hj hm => ?_
  rw [e, map_add]
  exact add_nonneg hj (h' m hm)

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  (hH : IsReductive k H) (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hl hD

/-- **A Levi subgroup is a closed subgroup of a general linear group**, by a representation which is
a highest part of a representation of the group. -/
theorem exists_surjective_bialgHom :
    ∃ (V : _) (n : ℕ) (b : Module.Basis (Fin n) k (D.functor.obj V)) (C : Type u) (_ : CommRing C)
      (_ : HopfAlgebra k C) (u : Fin n → Fin n → C) (φ : C →ₐc[k] L), IsGeneralLinear (k := k) u ∧
        Algebra.FiniteType k C ∧ ConnectedSpace (PrimeSpectrum C) ∧ IsReductive k C ∧
          Function.Surjective φ ∧ ∀ i j, coeff (D.functor.obj V) b i j = φ (u i j) := by
  obtain ⟨g, hg, hg₀, hg'⟩ := D.exists_character hH hl hD
  obtain ⟨V, d, n, b, hdet, htop⟩ := exists_faithful hH hD D hg hg₀ hg'
  obtain ⟨C, _, _, u, hu, hC, hC', hC''⟩ := exists_isGeneralLinear (k := k) d
  obtain ⟨φ, hφ⟩ := hu.exists_bialgHom (isComatrix_coeff (D.functor.obj V) b)
  refine ⟨V, d, b, C, _, _, u, φ, hu, hC, hC', hC'',
    (AlgHom.range_eq_top (φ : C →ₐ[k] L)).1 (top_le_iff.1 ?_), fun i j => (hφ i j).symm⟩
  rw [← htop, Algebra.adjoin_le_iff, Set.insert_subset_iff]
  have h : φ (Matrix.of u).det = g ^ n := by
    rw [← hdet]
    exact (AlgHom.map_det (φ : C →ₐ[k] L) _).trans (congrArg _ (Matrix.ext hφ))
  refine ⟨⟨antipode k (Matrix.of u).det, ?_⟩, ?_⟩
  · rw [← h]
    exact LanglandsSpectral.map_antipode φ _
  · rintro _ ⟨p, rfl⟩
    exact ⟨u p.1 p.2, hφ _ _⟩

end MainEquivalence.HighestPart

end
