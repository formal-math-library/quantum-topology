import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Knot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The abelianised group of a knot

The group of a knot in the three-sphere, made commutative, is infinite cyclic: for any diagram its
Wirtinger group has an element of degree one whose class generates.
-/

noncomputable section

namespace Canon.Knot

variable (K : Knot)

/-- The abelianised group of a knot is infinite cyclic. -/
theorem nonempty_abelianization_mulEquiv (x : ↥(K.1.sphereImage)ᶜ) :
    Nonempty (Abelianization (knotGroup K.1.sphereImage x) ≃* Multiplicative ℤ) := by
  obtain ⟨C, hC⟩ := exists_isConwayInvariant
  have hK : K.1.numComponents ≠ 0 := by
    rw [show K.1.numComponents = 1 from K.2]; exact one_ne_zero
  obtain ⟨D, hD⟩ := K.1.exists_represents
  obtain ⟨t, -, hdeg, hgen, -⟩ := LinkDiagram.exists_generator_conway hC K hK hD
  obtain ⟨e⟩ := hD.nonempty_wirtingerGroup_mulEquiv x
  let f := Abelianization.lift D.wirtingerDegree
  have hf : f (Abelianization.of t) = Multiplicative.ofAdd 1 := by simpa [f] using hdeg
  have hb : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun n => ?_⟩
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen ▸ Subgroup.mem_top a)
      rw [map_zpow, hf, ← ofAdd_zsmul, zsmul_one] at ha
      rw [show i = 0 by simpa using congrArg Multiplicative.toAdd ha, zpow_zero]
    · exact ⟨Abelianization.of t ^ n.toAdd, by
        rw [map_zpow, hf, ← ofAdd_zsmul, zsmul_one]; simp⟩
  exact ⟨e.abelianizationCongr.trans (MulEquiv.ofBijective f hb)⟩

end Canon.Knot

end
