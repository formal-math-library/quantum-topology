import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.WFoam.Classify.FromSolution
import Canon.Lemmas.WFoam.Wen.FromSolution

/-!
# Arrow diagrams are the associated graded structure of the w-tangled foams

Bar-Natan and Dancso take the powers `Iᵐ` of the augmentation ideal of the w-tangled foams and
describe the associated graded structure, with the pieces `Iᵐ / Iᵐ⁺¹`, by arrow diagrams modulo
relations. Over a field of characteristic zero homomorphic expansions exist, so this description is
right: the arrow diagrams with `m` arrows on a skeleton are the piece `Iᵐ / Iᵐ⁺¹`, an arrow being
the difference of a positive crossing and no crossing.

## Main results

* `AlgStructure.IsAExpansion.exists_equiv`: a candidate for the associated graded structure in which
  an expansion takes its values is the associated graded structure.
* `WFoamB.exists_asw_equiv_gradPiece`: arrow diagrams and the w-tangled foams.
* `WFoamB.exists_aswo_equiv_gradPiece`: arrow diagrams and the orientable w-tangled foams.
-/

namespace AlgStructure

universe u w x y

/-- A candidate for the associated graded structure with an expansion in it is the associated
graded structure: its projection is an isomorphism and makes the expansion one with values in the
associated graded structure. -/
theorem IsAExpansion.exists_equiv {S : AlgSignature.{u}} {O : AlgStructure.{u, w} S} {k : Type x}
    [CommRing k] {A : ℕ → S.Kind → Type y} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module k (A m α)]
    {π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α} {Z : ∀ α, O.Obj α → ∀ m, A m α}
    (h : IsAExpansion O k π Z) :
    ∃ e : ∀ m α, A m α ≃ₗ[k] O.GradPiece k m α,
      (∀ m α a, e m α a = π m α a) ∧ O.IsExpansion k fun α a m => e m α (Z α a m) := by
  have hext (m α) (f : O.Obj α →₀ k) :
      O.extend k (fun α a m => π m α (Z α a m)) α f m = π m α (O.extend k Z α f m) := by
    simp only [extend, Finsupp.sum, map_sum, map_smul]
  refine ⟨fun m α => LinearEquiv.ofBijective (π m α)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, h.1 m α⟩, fun _ _ _ => rfl, fun m α f =>
      ⟨fun j hj => (hext j α f).trans (by rw [(h.2 m α f).1 j hj, map_zero]), ?_⟩⟩
  · exact ((h.2 m α 0).2 a (ha.trans (map_zero _).symm)).symm.trans Finsupp.sum_zero_index
  · obtain ⟨a, ha⟩ := h.1 m α (O.gradMk k m α f)
    exact (hext m α f).trans (by rw [(h.2 m α f).2 a ha, ha])

end AlgStructure

namespace WFoamB

open IsHomomorphicExpansion

variable (K : Type*) [Field K] [CharZero K]

/-- **The arrow diagrams are the associated graded structure of the w-tangled foams.** An arrow
diagram goes to the class of its combination of foams, in which each arrow becomes a positive
crossing minus no crossing, and some expansion, read in arrow diagrams, commutes with all the
operations. -/
theorem exists_asw_equiv_gradPiece :
    ∃ e : ∀ m α, ArrowSpace K false α m ≃ₗ[K] wTF.GradPiece K m α,
      (∀ m α (g : ArrowGen WRel foamAux foamGen m α.1)
        (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
        ∃ h, e m α ⟨ArrowSpace.of K false g.1, hg⟩ =
          wTF.gradMk K m α ⟨resolution WRel foamAux foamGen K m α.1 g, h⟩) ∧
      ∃ Z : ∀ α, wTF.Obj α → ∀ m, ArrowSpace K false α m,
        wTF.IsHom (Asw K) Z ∧ wTF.IsExpansion K fun α a m => e m α (Z α a m) := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := KV.exists_isSolution_even K
  obtain ⟨Z, hZ, -⟩ := exists_corresponds_of_evalNegHom_eq hL ha heven
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨e, he, hZe⟩ := hπ.exists_equiv
  exact ⟨e, fun m α g hg => (he m α _).symm ▸ hgen m α g hg, Z, hZ.2.1, hZe⟩

/-- **The arrow diagrams are the associated graded structure of the orientable w-tangled foams**, in
the same way. -/
theorem exists_aswo_equiv_gradPiece :
    ∃ e : ∀ m α, ArrowSpace K true α m ≃ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h, e m α ⟨ArrowSpace.of K true g.1, hg⟩ = wTFo.gradMk K m α
          ⟨resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K m α.1 g, h⟩) ∧
      ∃ Z : ∀ α, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        wTFo.IsHom (Aswo K) Z ∧ wTFo.IsExpansion K fun α a m => e m α (Z α a m) := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := KV.exists_isSolution_even K
  obtain ⟨Z, hZ, -⟩ := exists_isHomomorphicExpansionO_of_evalNegHom_eq hL ha heven
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨e, he, hZe⟩ := hπ.exists_equiv
  exact ⟨e, fun m α g hg => (he m α _).symm ▸ hgen m α g hg, Z, hZ.2, hZe⟩

end WFoamB
