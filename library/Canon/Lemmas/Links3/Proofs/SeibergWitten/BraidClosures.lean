import Canon.Lemmas.Links3.Knot.MultilinkClass
import Canon.Lemmas.Links3.Proofs.SeibergWitten.PeripheralClasses
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Signs
import Canon.Published3.Knot.MultilinkClass

/-!
# Closed braids with tubes

The comparison with the torsion uses closures of braids together with tubes of their images in the
three-sphere, the class one on every meridian of the exterior, and the meridional closing of a link
complement.

## Main results

* `exists_equiv_closureTube`, `isClosure_iff`: the closures of a braid with tubes, and their links.
* `isMultilinkClass_iff`: the class one on every meridian is the class of the multilink with all
  multiplicities one.
* `isDehnSurgery_ofTube`: the meridional closing is the surgery with the coefficients `1/0`.
-/

open scoped Manifold ContDiff
open Knot Braid Manifold3 SeibergWitten.TorsionSide

noncomputable section

namespace Published3.Links.BraidClosures

/-- **The closures of a braid with tubes.**  The records of the proofs are exactly the closures, each
with a tube of its image in the three-sphere that preserves orientation.  `BraidClosure x` is the
type of these records for the braid `x`, where the braid on no strand is read as that on one. -/
theorem exists_equiv_closureTube {n : ℕ} (β : BraidGroup n) :
    ∃ e : ClosureTube β ≃ {C : Σ (m : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m), Tube L.toSphere //
          IsClosure β C.2.1 ∧ C.2.2.PreservesOrientation (Manifold.sphereOrientation 3)},
      ∀ C, (e C).1 = ⟨C.numComponents, C.link, C.tube⟩ :=
  ⟨⟨fun C => ⟨⟨C.numComponents, C.link, C.tube⟩, C.isClosure, C.preservesOrientation⟩,
    fun C => ⟨C.1.1, C.1.2.1, C.2.1, C.1.2.2, C.2.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- **The closures of a braid** on at least one strand are the links of its closures with tubes. -/
theorem isClosure_iff {x : Σ n, BraidGroup n} (hx : 0 < x.1) {m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    IsClosure x.2 L ↔ ∃ C : BraidClosure x,
      (⟨C.numComponents, C.link⟩ :
        Σ m, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) = ⟨m, L⟩ := by
  obtain ⟨_ | n, β⟩ := x
  · exact absurd hx (lt_irrefl _)
  constructor
  · intro h
    obtain ⟨T, hT, -⟩ :=
      Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toSphere fun _ => 0
    exact ⟨⟨m, L, h, T, hT⟩, rfl⟩
  · rintro ⟨⟨m', L', h, T, hT⟩, hC⟩
    cases hC
    exact h

/-- **The class one on every meridian** is the class of the multilink with multiplicities one: it is
the only homomorphism on the homology of the exterior that gives this class. -/
theorem isMultilinkClass_iff (d : Σ x, BraidClosure x) (c : (BraidClosure.exterior d).H →+ ℤ) :
    IsMultilinkClass (Manifold.sphereOrientation 3) d.2.link.toSphere (fun _ => 1)
      (c.comp (BraidClosure.exterior d).classMap) ↔ c = BraidClosure.meridianClass d := by
  have h (i : Fin d.2.numComponents) : d.2.tube.pieceMeridian i =
      (BraidClosure.exterior d).classMap (peripheralClass d.2.tube i 1 0) :=
    (d.2.tube.pieceMeridian_eq i).trans (linkMeridian_eq_peripheralClass _ _ i)
  refine ⟨fun hc => (d.2.tube.existsUnique_hom_pieceMeridian fun _ => 1).unique (fun i => ?_)
    (BraidClosure.meridianClass_pieceMeridian d), ?_⟩
  · exact (congrArg c (h i)).trans (hc d.2.tube d.2.preservesOrientation i)
  · rintro rfl T hT i
    rw [Multilink.meridian_eq T d.2.tube hT d.2.preservesOrientation i]
    exact (congrArg (BraidClosure.meridianClass d) (h i).symm).trans
      (BraidClosure.meridianClass_pieceMeridian d i)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The meridional closing** of a link complement is the surgery with the coefficients `1/0`. -/
theorem isDehnSurgery_ofTube (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    IsDehnSurgery T (fun _ => 1) (fun _ => 0) (TorusManifold.Closing.ofTube T o).space.carrier :=
  isDehnSurgery_one_zero T

end Published3.Links.BraidClosures
