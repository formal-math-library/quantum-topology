/-
Properties of framed links shared by the links of every skein triple.
-/
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.Homotopy.Relation
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.GroupTheory.SquareCharacters
import Canon.Lemmas.Skein.LinkingSign.CoreEngine

/-!
# Properties of framed links shared by the links of every skein triple

Let `M` be a connected oriented three-manifold and `P` a property of framed links in `M` which
is invariant under isotopy, holds for all three links of a skein triple as soon as it holds for
one of them, and is not affected by a trivial component.  Then `P` depends only on the class of
the link in the first homology of `M` with coefficients modulo two: two framed links on whose
core classes every homomorphism `π₁(M, x) →* ℤˣ` has the same product both have `P` or both
fail it (`Skein.FramedLink.iff_of_forall_monoidHom_units`).

The property gives a linear form on the skein module over the field with three elements at `A = -1`.
In that module the class of a link does not depend on its framing, so
`Skein.FramedLink.iff_of_forall_isFraming` applies.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A property shared by the links of every skein triple depends only on the class modulo
two.**  Let `M` be a connected oriented three-manifold and `P` a property of framed links in `M`
such that isotopic links both have `P` or both fail it, and likewise the three links of a skein
triple, and a link and its union with a trivial framed knot.  If every homomorphism from
`π₁(M, x)` to the signs `ℤˣ` has the same product over the core classes of the framed links `L`
and `L'`, then `L` has `P` if and only if `L'` has `P`. -/
theorem FramedLink.iff_of_forall_monoidHom_units [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (P : FramedLink I M → Prop)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → (P L ↔ P L'))
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (P Lp ↔ P L0) ∧ (P Lp ↔ P Li))
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → (P L ↔ P L'))
    {L L' : FramedLink I M} {s s' : Multiset (FundamentalGroup M x)}
    (hs : L.HasCoreClasses x s) (hs' : L'.HasCoreClasses x s')
    (h : ∀ α : FundamentalGroup M x →* ℤˣ, (s.map α).prod = (s'.map α).prod) :
    P L ↔ P L' := by
  obtain ⟨T, -, hT⟩ := exists_linearForm o P hiso hskein htriv
  exact iff_of_forall_isFraming o hE x P hiso hskein htriv (fun hK hK' => (hT _ _).1
    (congrArg T (Homotopy.mk_eq_of_isFraming o hE _ hK hK'))) hs hs' h

end Skein
