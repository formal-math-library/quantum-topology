import Canon.Lemmas.MainEquivalence.CentralCharacters.CellDatum
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeClasses
import Canon.Lemmas.MainEquivalence.CurveClasses.Degrees
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreesAlong
import Canon.Lemmas.MainEquivalence.CurveClasses.LiftedBundles
import Canon.Lemmas.MainEquivalence.Groups.Frame
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights

/-!
# Degrees of the bundles that are induced along an isogeny

An isogeny of connected reductive groups gives a map between the cocharacters of their tori, and its
image contains the coroots of the second group.  A bundle on a curve under the second group is
induced from the first one if and only if its degrees lie in this image.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_eq_of_mem_closure`: sums of coroots lie in the image.
* `SatakeTheory.MainEquivalence.IsDegree.exists_torsorMapAlong_iff`: the bundles that are induced.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra Opposite
open LanglandsSpectral (TorsorMapAlong)
open LanglandsStatement (hopfGroup)
open _root_.MainEquivalence (IsIsogeny exists_isCoroot exists_rootVectors)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  (h : IsIsogeny P₁ P₂ φ f) {ι : Type u} {D : CellDatum k H₂ ι Λ₂ (Λ₂ →+ ℤ)} {b : D.P.Base}
  (hD : IsCellDatumOf P₂.toBorelTorus D b)

include h₁ h₂ h hD

/-- **Sums of coroots** come from cocharacters of the first group. -/
theorem exists_comp_eq_of_mem_closure {d : Λ₂ →+ ℤ}
    (hd : d ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)) :
    ∃ l : Λ₁ →+ ℤ, l.comp f = d := by
  let F : (Λ₁ →+ ℤ) →+ Λ₂ →+ ℤ := AddMonoidHom.compHom.flip f
  refine (AddSubgroup.closure_le F.range).2 ?_ hd
  rintro _ ⟨i, rfl⟩
  have hi : D.P.root i ∈ P₂.roots := hD.hasBasedRootDatum.range_root ▸ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := exists_isCoroot h₁ ((h.mem_roots_iff h₁ h₂).2 hi)
  exact ⟨c, BorelTorus.IsCoroot.unique _ (h.isCoroot_comp hi hc) (hD.hasBasedRootDatum.isCoroot i)⟩

/-- **A bundle is induced along an isogeny** if and only if its degree comes from a cocharacter of
the first group. -/
theorem IsDegree.exists_torsorMapAlong_iff [Finite ι]
    {T : SchemeTorsor (hopfGroup k H₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {d : Λ₂ →+ ℤ}
    (hT : IsDegree b T d) :
    (∃ T₁ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      Nonempty (TorsorMapAlong φ T₁ T)) ↔ ∃ l : Λ₁ →+ ℤ, l.comp f = d := by
  have := h₂.1
  have := hD.isReduced
  have := h.finite_quotient
  constructor
  · rintro ⟨T₁, ⟨w⟩⟩
    obtain ⟨J, _, C, c, hC⟩ := exists_isCellDatumOf h₁ P₁.toBorelTorus
    have := hC.isReduced
    obtain ⟨e, he⟩ := exists_isDegree T₁ c h₁
    obtain ⟨-, F, -⟩ := exists_rootVectors h₂ hD.hasBasedRootDatum
    have he' : IsDegree b T (e.comp f) := he.along (hD.torus_eq ▸ F) hD.mem_lpos_iff
      (fun a ↦ by rw [hD.torus_eq, hC.torus_eq]; exact h.torus_apply a)
      (fun i hi ↦ hC.positiveRoots_eq.le ((h.image_positiveRoots h₁ h₂).le
        ⟨_, hD.positiveRoots_eq.ge ⟨i, hi, rfl⟩, rfl⟩)) w
    obtain ⟨l, hl⟩ := exists_comp_eq_of_mem_closure h₁ h₂ h hD
      (hT.sub_mem (hD.torus_eq ▸ P₂.torus_surjective) he')
    exact ⟨l + e, by rw [AddMonoidHom.add_comp, hl, sub_add_cancel]⟩
  · rintro ⟨l, rfl⟩
    exact hT.exists_torsorMapAlong (h.bijective_map h₁ h₂)
      (fun a ↦ (h.torus_apply a).trans (by rw [hD.torus_eq])) h.injective

end SatakeTheory.MainEquivalence

end
