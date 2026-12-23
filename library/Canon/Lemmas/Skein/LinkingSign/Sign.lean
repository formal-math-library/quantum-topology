/-
A sign of the framed links of a three-manifold which changes when a crossing is smoothed.
-/
import Canon.Lemmas.Skein.LinkingSign.ClassTransport
import Canon.Lemmas.Skein.LinkingSign.Descent
import Canon.Lemmas.Skein.LinkingSign.DoubleSign
import Canon.Lemmas.Skein.LinkingSign.Union

/-!
# A sign of framed links which changes when a crossing is smoothed

In a connected oriented three-manifold there is a sign `s` of framed links, with the values
`1` and `-1`, which is invariant under isotopy, changes when a crossing is replaced by either
of its smoothings, does not change when a trivial framed knot is added and is multiplicative for
disjoint unions (`Skein.exists_sign_framedLink`).  With such a sign, `[L] ↦ s L • [L]` is an
isomorphism of the Kauffman bracket skein modules with the parameters `A` and `-A`.

The sign comes from two invariants of a framed link `L`:

* its class modulo two, the product of the classes of its core curves in the group of the
  characters of the fundamental group with values in the signs (`Skein.FramedLink.modTwoClass`),
  which is `1` exactly if `L` is null-homologous modulo two
  (`Skein.FramedLink.modTwoClass_eq_one_iff_isNull`);
* the push-off sign of a null-homologous framed link (`Skein.FramedLink.pushOffSign`), the
  parity of the linking number of the link with its push-off along the bands.  On the
  null-homologous links it is invariant under isotopy, changes when a crossing is smoothed, does
  not change when a trivial framed knot is added, is multiplicative for disjoint unions, and it
  is `1` on doubles.

A sign of the framed links of class `1` with these five properties extends to all framed links
(`Skein.exists_sign_of_linkingSign`).
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [IsManifold I ∞ M]

/- As in `Canon.Skein.CharacterRing.Proofs`: the priority of these instances is lowered so that
`Disjoint (L : Set M) L'` elaborates as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- **A sign of framed links which changes when a crossing is smoothed.**  In a connected
oriented second countable Hausdorff three-manifold there is a sign `s` of framed links which is
invariant under isotopy, changes when a crossing is replaced by either of its smoothings, does
not change when a trivial framed knot is added and is multiplicative for disjoint unions.  It
extends the push-off sign of the framed links which are null-homologous modulo two. -/
theorem exists_sign_framedLink (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    ∃ s : FramedLink I M → ℤˣ,
      (∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L') ∧
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → s L0 = -s Lp ∧ s Li = -s Lp) ∧
      (∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L) ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → s L'' = s L * s L' := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  -- a second countable manifold of finite dimension is sigma-compact
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hnull : ∀ L : FramedLink I M, L.modTwoClass x = 1 → L.IsNull :=
    fun L => (FramedLink.modTwoClass_eq_one_iff_isNull x L).1
  exact exists_sign_of_linkingSign o hE ModTwoClass.mul_self (FramedLink.modTwoClass x)
    (fun _ _ h => FramedLink.modTwoClass_eq_of_isotopic h x)
    (fun _ _ _ h => FramedLink.modTwoClass_skeinTriple h x)
    (fun _ _ h => FramedLink.modTwoClass_trivialUnion h x)
    (fun _ _ _ hd hu => FramedLink.modTwoClass_union hd hu x)
    (fun v => FramedLink.exists_band_modTwoClass_eq hE x v) FramedLink.pushOffSign
    (fun L _ h hL => h.pushOffSign_eq o hE (hnull L hL))
    (fun Lp _ _ h hL => h.pushOffSign_eq hE (hnull Lp hL))
    (fun L _ h hL => h.pushOffSign_eq hE (hnull L hL))
    (fun L L' _ hd hu hL hL' => FramedLink.pushOffSign_union o hE hd hu (hnull L hL)
      (hnull L' hL'))
    (fun _ _ hb _ hD _ => FramedLink.pushOffSign_double o hE hb hD)

end Skein
