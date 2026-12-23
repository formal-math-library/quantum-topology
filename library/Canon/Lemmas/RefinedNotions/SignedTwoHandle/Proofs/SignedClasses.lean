/-
Elements of Floer homology over the integers up to sign as classes.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ZeroMorphisms
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NaturalReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassTheory

/-!
# Elements up to sign as classes

The elements up to sign of the Floer homology of a `Spin^c` structure over the integers have values
in pairs of handlebodies, at each side with these handlebodies: in a natural reading of the groups,
the value is the homomorphism of the integers to the group of the pair, up to sign.  So they are the
classes of a theory of classes, with the exchanges of any relation that has natural morphisms.

## Main definition

* `RefinedNotions.SignedNaturality.signedClasses`: the theory of classes.

## Main result

* `RefinedNotions.SignedNaturality.point_eq_of_isNatural`: values over one side are equal.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions.SignedNaturality

/-- The readings of zero. -/
theorem SignedGroup.point_zero {A : Type} [AddCommGroup A] : point (0 : A) = 0 := by
  have h : zmultiplesHom A 0 = 0 := AddMonoidHom.ext fun k => by simp
  exact (congrArg map h).trans (homMk_zero _)

/-- The zero of the set of elements up to sign. -/
instance {Y : BasedThreeManifold} (s : Y.SpinClass) : Zero (SignedFloerLimit Y s) :=
  let n := (nonempty_floerVertex Y .hat s FloerTheory.GenericPaths.nonempty_genericPaths).some
  ⟨SignedFloerLimit.of n (absoluteSystem n.diagram) 0⟩

/-- All zeros are equal. -/
theorem signedFloerLimit_of_zero {Y : BasedThreeManifold} {s : Y.SpinClass}
    (n : FloerVertex Y .hat s) (o : n.diagram.Orientations) : SignedFloerLimit.of n o 0 = 0 :=
  Quot.sound (.inr ⟨fun _ => rfl, fun _ => rfl⟩)

variable {M : ModelTheory signedPairs SignedGroup.{0}}

/-- Only zero has the reading zero. -/
theorem PlainReading.point_eq_zero_iff {Y : BasedThreeManifold} {s : Y.SpinClass}
    {G : PlainReading s M} {n : FloerVertex Y .hat s} {o : n.diagram.Orientations}
    {ho : IsAbsoluteFor s o} {F : BasedSurface} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {P : SignedPair F} {h : IsUnsignedPair s n.diagram d P} {x : integralGroup n o} :
    G.point ho h x = 0 ↔ x = 0 := by
  have h0 : G.point ho h 0 = 0 := (eq_whisker SignedGroup.point_zero _).trans Limits.zero_comp
  exact ⟨fun h1 => (point_eq_iff.1 (h1.trans h0.symm)).elim Eq.symm fun h => neg_eq_zero.1 h.symm,
    fun h => h ▸ h0⟩

/-- **Readings of one element** over one side are equal. -/
theorem point_eq_of_isNatural {Y : BasedThreeManifold} {s : Y.SpinClass}
    {G : PlainReading s M} (hG : G.IsNatural) {n n' : FloerVertex Y .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {ho : IsAbsoluteFor s o}
    {ho' : IsAbsoluteFor s o'} {F : BasedSurface}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {P : BodyPair F} (h : IsDiagramPair s n.diagram d P) (h' : IsDiagramPair s n'.diagram d' P)
    (hn : n.side = n'.side)
    (hd : ∀ y, n'.diagram.inclusion (d'.symm y) = n.diagram.inclusion (d.symm y))
    {x : integralGroup n o} {x' : integralGroup n' o'}
    (hx : SignedFloerLimit.of n o x = SignedFloerLimit.of n' o' x') :
    G.point ho (P := .ofBodyPair P) ⟨h, rfl⟩ x = G.point ho' (P := .ofBodyPair P) ⟨h', rfl⟩ x' := by
  have hP : M.toBendTheory.move (.refl F) (.ofBodyPair P) = .ofBodyPair P := SignedPair.move_refl _
  have e := hG (.carry (i := ⟨n, F, d, P, h⟩) (j := ⟨n', F, d', P, h'⟩)
    (BasedDiffeomorphism.isIsotopicToId_id Y) ((image_id _).trans (congrArg BasedSide.carrier hn))
      (g := .refl F) hd hP) ho ho' hx
  have e' := M.toBendTheory.map_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) hP
  exact (Category.comp_id _).symm.trans ((whisker_eq _ (congrArg Iso.hom e')).symm.trans e)

/-- Only zero is the zero of the set of elements up to sign. -/
theorem eq_zero_of_signedFloerLimit {Y : BasedThreeManifold} {s : Y.SpinClass}
    {G : PlainReading s M} (hG : G.IsNatural) {n : FloerVertex Y .hat s}
    (hn : 0 < n.diagram.genus + 1 - 1) {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {x : integralGroup n o} (h : SignedFloerLimit.of n o x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨v⟩ := nonempty_vertexReading hn (nonempty_of_ne_zero hx n)
  have h1 := point_eq_of_isNatural hG v.isDiagramPair v.isDiagramPair rfl (fun _ => rfl)
    (h.trans (signedFloerLimit_of_zero n o).symm) (ho := ho) (ho' := ho)
  exact hx (PlainReading.point_eq_zero_iff.1 (h1.trans (PlainReading.point_eq_zero_iff.2 rfl)))

/-- The elements up to sign of Floer homology over the integers as classes, read in a model of a
theory of bends.  Their exchanges are those of a relation with natural morphisms. -/
def signedClasses (G : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), PlainReading s M)
    (hG : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), (G s).IsNatural)
    (hof : ∀ {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}
      {o : n.diagram.Orientations}, IsAbsoluteFor s o → Surjective (SignedFloerLimit.of n o))
    {Rel : ∀ ⦃F : BasedSurface⦄, SignedPair F → SignedPair F → Prop}
    (N : BendHoms M.toBendTheory Rel) (hR : ∀ {F : BasedSurface} {P Q : BodyPair F},
      Rel (.ofBodyPair P) (.ofBodyPair Q) → Q.lower = P.lower) :
    ClassTheory where
  Class {Y} s := SignedFloerLimit Y s
  Value P := SignedGroup.ofGroup ℤ ⟶ M.toBendTheory.obj (.ofBodyPair P)
  IsReading {Y s F} V i P a z := ∃ (n : FloerVertex Y .hat s) (o : n.diagram.Orientations)
    (ho : IsAbsoluteFor s o) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (h : IsDiagramPair s n.diagram d P) (x : integralGroup n o), n.side = V ∧
      (∀ y, i (d y) = n.diagram.inclusion y) ∧ SignedFloerLimit.of n o x = a ∧
        (G s).point ho (P := .ofBodyPair P) ⟨h, rfl⟩ x = z
  exists_vertex := fun ⟨n, _, _, d, h, _, hn, hd, _⟩ => ⟨n, d, h, hn, hd⟩
  exists_isReading {Y s F n d P} h i hi a := by
    obtain ⟨x, rfl⟩ := hof (n := n) (isAbsoluteFor_absoluteSystem s) a
    exact ⟨_, n, _, isAbsoluteFor_absoluteSystem s, d, h, x, rfl, hi, rfl, rfl⟩
  unique {Y s F V i P a z z'} := by
    rintro ⟨n, o, ho, d, h, x, hn, hd, hx, rfl⟩ ⟨n', o', ho', d', h', x', hn', hd', hx', rfl⟩
    exact point_eq_of_isNatural (hG s) h h' (hn.trans hn'.symm) (fun y => ((hd' _).symm.trans
      (congrArg i (d'.apply_symm_apply y))).trans ((hd _).symm.trans
        (congrArg i (d.apply_symm_apply y))).symm) (hx.trans hx'.symm)
  eq_zero_iff {Y s F V i P a z} h := by
    obtain ⟨n, o, ho, d, h, x, hn, hd, rfl, rfl⟩ := h
    refine ⟨fun hz => ?_, fun ha => ?_⟩
    · rw [PlainReading.point_eq_zero_iff.1 hz, signedFloerLimit_of_zero]
    · exact (point_eq_of_isNatural (hG s) h h rfl (fun _ => rfl) (ha.trans
        (signedFloerLimit_of_zero n o).symm) (ho' := ho)).trans
          (PlainReading.point_eq_zero_iff.2 rfl)
  eq_zero {Y s n} hn a := by
    obtain ⟨⟨⟨n', o'⟩, x⟩⟩ := a
    have hx : x = 0 := by_contra fun hx => hn (nonempty_of_ne_zero hx n)
    exact hx ▸ signedFloerLimit_of_zero n' o'
  Exchange P Q := Rel (.ofBodyPair P) (.ofBodyPair Q)
  lower_eq h := hR h
  map h z := z ≫ N.hom h
  map_zero h := Limits.zero_comp

end RefinedNotions.SignedNaturality
