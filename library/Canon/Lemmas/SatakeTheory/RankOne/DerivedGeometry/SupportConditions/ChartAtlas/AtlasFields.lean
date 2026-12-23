import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci

/-!
# Atlases seen from field-valued points

A family of points is jointly surjective as soon as every field-valued point has an edge to a
field-valued point under a member.  An atlas of a smooth stack by one affine gives one by a point
over a discrete algebra, under which all field-valued points come after extending the field.

## Main results

* `DerivedGeometry.exists_field_point`: the field-valued point of a prime.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map to a field with given kernel, up to an isomorphism, pulls every prime back to it. -/
private theorem comap_eq_of_ker {A B K : CommAlgCat.{u} k} (hK : IsField K) {m : A ⟶ B}
    (κ : B ≅ K) {φ : A ⟶ K} (h : m ≫ κ.hom = φ) {p : PrimeSpectrum A}
    (hp : RingHom.ker φ.hom = p.asIdeal) (Q : PrimeSpectrum B) :
    PrimeSpectrum.comap m.hom.toRingHom Q = p := by
  subst h
  let := hK.toField
  refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
  rw [← hp]
  have hinj : Function.Injective κ.hom.hom := (ConcreteCategory.bijective_of_isIso κ.hom).1
  refine ⟨fun ha ↦ RingHom.mem_ker.2 (by_contra fun hne ↦ ?_), fun ha ↦ ?_⟩
  · exact Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
      ((isUnit_hom_iff κ _).1 (isUnit_iff_ne_zero.2 hne)))
  · have h0 : m.hom a = 0 := hinj ((RingHom.mem_ker.1 ha).trans (map_zero _).symm)
    exact (show m.hom a ∈ Q.asIdeal from h0.symm ▸ Q.asIdeal.zero_mem)

/-- Every prime is the kernel of a map to a field. -/
theorem exists_map_field {A : CommAlgCat.{u} k} (r : PrimeSpectrum A) :
    ∃ (K : CommAlgCat.{u} k) (φ : A ⟶ K), IsField K ∧ RingHom.ker φ.hom = r.asIdeal :=
  ⟨CommAlgCat.of k r.asIdeal.ResidueField,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A r.asIdeal.ResidueField),
    Field.toIsField r.asIdeal.ResidueField,
    Ideal.ext fun _ ↦ Ideal.algebraMap_residueField_eq_zero⟩

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- **The field-valued point of a prime.** -/
theorem exists_field_point (hp : leftFibrations p) (y : P _⦋0⦌)
    (r : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p y)) :
    ∃ (z : DiscretePoint p) (e : Edge y z.pt), IsField z.R ∧
      ∀ Q, PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom Q = r := by
  obtain ⟨K, φ, hK, hφ⟩ := exists_map_field r
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint hp y φ
  exact ⟨⟨z, _, hz⟩, e, hK, fun Q ↦
    comap_eq_of_ker hK (DiscretePoint.ringIso ⟨z, _, hz⟩) he hφ Q⟩

end SatakeTheory.RankOne.DerivedGeometry
