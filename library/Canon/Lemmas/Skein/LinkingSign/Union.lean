/-
The push-off sign of the union of two disjoint null-homologous framed links.
-/
import Canon.Lemmas.Skein.LinkingSign.MeridianBand
import Canon.Lemmas.Skein.LinkingSign.MeridianClass
import Canon.Lemmas.Skein.LinkingSign.SkeinTriple
import Canon.Lemmas.Skein.LinkingSign.TrivialUnionSign
import Canon.Lemmas.Skein.LinkingSign.UnionEngine

/-!
# The push-off sign is multiplicative on disjoint null-homologous links

Let `L` and `L'` be disjoint framed links of a connected oriented Hausdorff three-manifold which
are null-homologous modulo two.  The push-off sign of their union is the product of their
push-off signs (`Skein.FramedLink.pushOffSign_union`): modulo two, the linking number of the
union with its push-off is the sum of those of `L` and of `L'` and of twice the linking number
of `L` and `L'`.

No linking number of two links is computed.  The theorem is
`Skein.FramedLink.apply_union_eq_mul_of_meridians` for the push-off sign, which on the
null-homologous links is invariant under isotopy (`Skein.FramedLink.IsotopicB.pushOffSign_eq`),
changes when a crossing is smoothed (`Skein.IsSkeinTriple.pushOffSign_eq`) and does not change
when a trivial framed knot is added (`Skein.IsTrivialUnion.pushOffSign_eq`).  For a family of
bands `c` sweeping out `L'`, its two other hypotheses are:

* a cycle in the complement of the centre lines of `c` which is null-homologous in the manifold
  has there the class of a sum of meridians of `c`
  (`Skein.IsBandFamily.exists_finset_prod_meridianSign`);
* every centre line of `c` has small meridian circles whose addition to a null-homologous link
  does not change the push-off sign (`Skein.IsBandFamily.exists_meridian_band`).
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [ConnectedSpace M] [IsManifold I ∞ M]

/- As in `Canon.Skein.CharacterRing.Proofs`: the priority of these instances is lowered so that
`Disjoint (L : Set M) L'` elaborates as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- **The push-off sign is multiplicative on disjoint null-homologous framed links.**  Let `L`
and `L'` be disjoint framed links of a connected oriented Hausdorff three-manifold, both
null-homologous modulo two, and `L''` their union.  Then the push-off sign of `L''` is the
product of the push-off signs of `L` and `L'`. -/
theorem FramedLink.pushOffSign_union (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {L L' L'' : FramedLink I M} (hd : Disjoint (L : Set M) L')
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) (hL : L.IsNull) (hL' : L'.IsNull) :
    L''.pushOffSign = L.pushOffSign * L'.pushOffSign := by
  obtain ⟨m, c, hc, hL'c⟩ := L'.exists_bands
  refine FramedLink.apply_union_eq_mul_of_meridians o hE FramedLink.pushOffSign
    FramedLink.pushOffSign_empty (fun _ _ h hK => h.pushOffSign_eq o hE hK)
    (fun _ _ _ h hK => h.pushOffSign_eq hE hK) (fun _ _ h hK => h.pushOffSign_eq hE hK)
    hc ?_ ?_ hL'c hd hu hL hL'
  · -- the class of a null-homologous cycle off the centre lines, read on the meridian signs
    intro k y g hnull
    obtain ⟨S, hS⟩ := hc.exists_finset_prod_meridianSign o hE g hnull
    refine ⟨S, fun τ ε hε => (hS τ).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rcases Int.units_eq_one_or (ε j) with h1 | h1
    · rw [h1, meridianSign_eq_one_iff]
      by_contra hne
      have h2 := (hε j).2 hne
      rw [h1] at h2
      exact absurd h2 (by decide)
    · rw [h1, meridianSign_eq_neg_one_iff]
      exact (hε j).1 h1
  · -- the meridian circles: those which miss the compact set `Y`
    intro j Y hYc _
    obtain ⟨μ, hμ, hμY, hμc, htriv, hval, w₀, hw₀, hadd⟩ :=
      hc.exists_meridian_band o hE j (Y : Set M) Y.isCompact_coe hYc
    exact ⟨μ, hμ, hμY, hμc, fun Y₁ h => htriv Y Y₁ subset_rfl h, hval, w₀, hw₀,
      fun w hw hww Z Z₁ hdY hZ hZ₁ hZnull => hadd w hw hww Y Z Z₁ subset_rfl hdY hZ hZ₁ hZnull⟩

end Skein
