import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# Sheaves are direct summands of their pushforwards from torsors

Let `v : Y ⟶ BG` be a map to the classifying stack of a connected reductive group, and `q : P ⟶ Y`
the torsor that it gives.  The pushforward of the structure sheaf of `P` is the pullback of the
regular representation, of which the trivial one is a direct summand.  So by the projection formula
every sheaf on `Y` is a direct summand of `q_* q^*` of it, naturally.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Theorem 2.4;
Theorem 2.3(1); Gille, Introduction to reductive group schemes over rings, 6.6.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.torsor`: the torsor.
* `SatakeTheory.CoarseFunctor.exists_torsor_adjunction`: its pushforward and the projection formula.
* `SatakeTheory.CoarseFunctor.nonempty_retract_torsor`: the direct summand.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {Y B : Prestack k}
  (η : classifyingPoints k H ⟶ B.obj) (v : Y ⟶ B)

/-- The torsor of a map to the classifying stack. -/
abbrev torsor : Prestack k :=
  strictPullback v (pointSlice.toBase B (η.left.app _ (trivialTorsor k H)))
    (pointSlice.leftFibrations_points B _)

/-- The projection of the torsor. -/
abbrev torsor.proj : torsor η v ⟶ Y :=
  strictPullback.fst v (pointSlice.toBase B (η.left.app _ (trivialTorsor k H)))
    (pointSlice.leftFibrations_points B _)

variable [CharZero k] [Algebra.FiniteType k H] {η} (hη : IsClassifyingStack k H η)
include hη

/-- The torsor is an affine left fibration. -/
theorem isAffineMorphism_torsor_proj : leftFibrations (Hom.points (torsor.proj η v)) ∧
    IsAffineMorphism (Hom.points (torsor.proj η v)) := by
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  have hsq := (strictPullback.isPullback_points v _ hp).flip
  exact ⟨MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp,
    (isAffineMorphism_trivialTorsor hη).1.of_isPullback_over hp B.property
      (by rw [Hom.points_proj v]; exact Y.property) hsq⟩

/-- **Pushforward from the torsor satisfies the projection formula.** -/
theorem exists_torsor_adjunction : ∃ (Γ : sheafColours (torsor η v) ⥤ sheafColours Y)
    (adj : colourPullback (torsor.proj η v) ⊣ Γ), ∀ M N, IsIso (adj.projectionMap M N) :=
  have := quasicategory_dgAlgebra k
  have h := isAffineMorphism_torsor_proj v hη
  exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k) _ h.1 h.2

/-- **Every sheaf is a direct summand of its pushforward from a torsor** of a connected reductive
group, naturally. -/
theorem nonempty_retract_torsor [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {Γ : sheafColours (torsor η v) ⥤ sheafColours Y}
    (adj : colourPullback (torsor.proj η v) ⊣ Γ) :
    Nonempty (Retract (𝟭 _) (colourPullback (torsor.proj η v) ⋙ Γ)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  have ha := (isAffineMorphism_trivialTorsor hη).1
  have h := isAffineMorphism_torsor_proj v hη
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm _ hp ha
  obtain ⟨r⟩ := nonempty_retract_trivialTorsor hH hη adjS
  obtain ⟨Γ', adj', ⟨e⟩⟩ := exists_iso_tensorRight_of_affine hm _ h.1 h.2
  obtain ⟨i⟩ := nonempty_pullback_pushforward_iso _ hp ha adjS v
    (strictPullback.condition v _ hp).symm (strictPullback.isPullback_points v _ hp).flip adj'
  let s : Retract (𝟙_ _) (Γ'.obj (𝟙_ _)) :=
    (Retract.ofIso (Functor.Monoidal.εIso (colourPullback v))).trans
      ((r.map (colourPullback v)).trans (.ofIso i))
  exact ⟨(Retract.ofIso (rightUnitorNatIso _).symm).trans ((s.map (tensoringRight _)).trans
    (.ofIso (e.symm ≪≫ Functor.isoWhiskerLeft _ (adj'.rightAdjointUniq adj))))⟩

end SatakeTheory.CoarseFunctor

end
