/-
The A2 spider presents the invariant theory of U_q(sl_3).
-/
import Canon.Lemmas.Skein.Spider.A2.Invariant
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Skein.Spider.A2Invariant

/-!
# Kuperberg's theorem on the A2 spider

At a parameter of a field that is not a root of unity the quantum state sum is an equivalence of
the spider with the tensor products of `V` and `V*`.

## Main results

* `Skein.A2Layers.full_and_faithful_interpretation`,
  `Skein.A2Layers.essImage_interpretation`: the equivalence.
* `Skein.A2Layers.linearIndependent_invariant`, `Skein.A2Layers.span_invariant`: the invariant
  tensors of the non-elliptic webs are a basis.
-/

namespace Skein.A2Layers

open CategoryTheory MonoidalCategory QuantumGroup

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The interpretation is full and faithful. -/
theorem full_and_faithful_interpretation :
    (interpretation q).functor.Full ∧ (interpretation q).functor.Faithful :=
  PlanarWebCategory.full_and_faithful_of_bijective_map (interpretation q).functor
    fun t => bijective_map_empty q ⟨t⟩

/-- The image of an interpretation consists of the tensor products of `V` and `V*`. -/
theorem essImage_interpretation :
    (interpretation q).functor.essImage = isTensorWord (A2.strandRep q) :=
  PlanarWebCategory.essImage_eq_isTensorWord _ (interpretation q).strandIso

/-- The passage from the values of the functor to invariant tensors. -/
noncomputable def invariantEquiv (s : List A2.signature.Colour) :
    (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
        tensorWord (realization q).obj s) ≃ₗ[K]
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
        tensorWord (A2.strandRep q) s) :=
  Linear.homCongr K (Functor.Monoidal.εIso (interpretation q).functor).symm
    (PlanarWebCategory.wordIso (interpretation q).functor (interpretation q).strandIso s)

/-- The invariant of a basis web. -/
theorem invariant_eq {s : List A2.signature.Colour}
    (c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}) :
    (interpretation q).invariant (A2.basisWeb q c) = invariantEquiv q s (mapLin q s
      (PlanarWebCategory.ofWebClass (rel := A2.relations q) (s := ⟨[]⟩) (t := ⟨s⟩) c.1)) :=
  (Category.assoc _ _ _).symm

/-- The invariant tensors of the non-elliptic webs are independent. -/
theorem linearIndependent_invariant (s : List A2.signature.Colour) :
    LinearIndependent K fun c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} =>
      (interpretation q).invariant (A2.basisWeb q c) := by
  simp only [invariant_eq]
  exact (linearIndependent_map_basisWeb q s).map' (invariantEquiv q s).toLinearMap
    (invariantEquiv q s).ker

/-- The invariant tensors of the non-elliptic webs span all invariants. -/
theorem span_invariant (s : List A2.signature.Colour) :
    Submodule.span K (Set.range fun c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} =>
      (interpretation q).invariant (A2.basisWeb q c)) = ⊤ := by
  simp only [invariant_eq]
  erw [Set.range_comp' (invariantEquiv q s)]
  refine (Submodule.span_image (invariantEquiv q s).toLinearMap).trans ?_
  erw [span_map_basisWeb]
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.2 (invariantEquiv q s).surjective

end Skein.A2Layers
