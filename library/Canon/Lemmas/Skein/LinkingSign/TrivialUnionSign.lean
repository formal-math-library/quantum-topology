/-
The push-off sign of a null-homologous framed link does not change under a trivial union.
-/
import Canon.Lemmas.Skein.LinkingSign.Linkable
import Canon.Lemmas.Skein.LinkingSign.WellDefined

/-!
# The push-off sign of a trivial union

Adding a trivial framed knot, inside a chart ball which misses the link, to a framed link which
is null-homologous modulo two in a connected oriented Hausdorff three-manifold does not change
its push-off sign.

* `Skein.IsTrivialUnion.pushOffSign_eq`: if `L'` is the union of `L` and a trivial framed knot
  and `L` is null-homologous modulo two, then `L'.pushOffSign = L.pushOffSign`.

The proof puts together three facts about null-homologous framed links: such a link has a
family of bands with a linking transport (`Skein.FramedLink.IsNull.exists_isLinkingTransport`),
its push-off sign is read on every such family (`Skein.FramedLink.pushOffSign_eq`), and a
linking transport of a family extends, with the same push-off sign, to the family with the band
of the trivial knot added (`Skein.IsTrivialUnion.pushOffSign_eq_of_forall`).
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The push-off sign of a trivial union.**  Let `L` be a framed link in a connected oriented
Hausdorff three-manifold which is null-homologous modulo two, and let `L'` be the union of `L`
and a trivial framed knot in a chart ball which misses `L`.  Then `L'` and `L` have the same
push-off sign. -/
theorem IsTrivialUnion.pushOffSign_eq [ConnectedSpace M] (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {L L' : FramedLink I M} (h : IsTrivialUnion o L L')
    (hL : L.IsNull) : L'.pushOffSign = L.pushOffSign :=
  h.pushOffSign_eq_of_forall
    (fun _ hK _ _ hb hKb _ hτ => FramedLink.pushOffSign_eq o hE hK hb hKb hτ)
    (fun _ hK => hK.exists_isLinkingTransport o hE) hL

end Skein
