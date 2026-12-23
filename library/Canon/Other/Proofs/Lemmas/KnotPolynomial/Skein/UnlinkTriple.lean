import Canon.Other.Proofs.KnotPolynomial.Skein
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.SplitCurl

/-!
# The skein triple of trivial links

A curl beside circles gives a skein triple of trivial links of `n + 1`, `n + 1` and `n + 2`
components, from which a skein invariant gets its values on all trivial links.
-/

noncomputable section

namespace Canon.Link

open KnotExample

/-- The mirror image of a curl beside circles is a diagram of a trivial link. -/
theorem unlink_isIsotopic_mirror_curlBesideUnlink (n : ℕ) :
    (unlink (n + 1)).IsIsotopic (curlBesideUnlink n).mirror := by
  refine IsIsotopic.trans (L' := (unlink (n + 1)).mirror) ⟨Equiv.refl _, .refl,
    fun _ => .id, fun i t => ?_⟩ (unlink_isIsotopic_curlBesideUnlink n).mirror
  ext j
  fin_cases j <;> simp [unlink, unitCircleAt, mirror, zReflection, AmbientIsotopy.refl,
    CircleReparam.id] <;> rfl

/-- Switching the crossing of the mirror image of a curl beside circles gives back that curl. -/
theorem mirror_curlBesideCircles_switchCrossing_isIso (n : ℕ) :
    ((curlBesideCircles n).mirror.switchCrossing (⟨0, Nat.zero_lt_one⟩ : Fin 1)).IsIso
      (curlBesideCircles n) := by
  have h : ((curlBesideCircles 0).mirror.switchCrossing
      (⟨0, Nat.zero_lt_one⟩ : Fin 1)).IsIso (curlBesideCircles 0) :=
    ⟨rfl, Equiv.refl _, fun c => by revert c; decide, fun x => by revert x; decide⟩
  exact ⟨rfl, h.2⟩

/-- Switching the curl and smoothing it relate trivial links. -/
theorem isSkeinTriple_unlink (n : ℕ) :
    (unlink (n + 1)).IsSkeinTriple (unlink (n + 1)) (unlink (n + 2)) := by
  let c : Fin (curlBesideCircles n).mirror.numCrossings := (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have hsw : ((curlBesideCircles n).mirror.switchCrossing c).IsIso (curlBesideCircles n) :=
    mirror_curlBesideCircles_switchCrossing_isIso n
  have hsm : ((curlBesideCircles n).mirror.smooth c).IsIso (LinkDiagram.circles (n + 2)) := by
    refine ⟨?_, Equiv.refl _, fun i => i.elim0, fun x => x.1.elim0⟩
    show n + (curlBesideCircles 0).mirror.toUnorientedDiagram.loopsAt (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      (!(curlBesideCircles 0).mirror.isPositive (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = n + 2
    rw [show (curlBesideCircles 0).mirror.toUnorientedDiagram.loopsAt (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      (!(curlBesideCircles 0).mirror.isPositive (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = 2 by decide]
  have hp : (curlBesideCircles n).mirror.Represents (unlink (n + 1)) :=
    ⟨(curlBesideUnlink n).mirror, unlink_isIsotopic_mirror_curlBesideUnlink n,
      (curlBesideCircles_isProjectionOf n).mirror⟩
  have hm : ((curlBesideCircles n).mirror.switchCrossing c).Represents (unlink (n + 1)) :=
    LinkDiagram.Represents.of_isIso (D := curlBesideCircles n)
      ⟨curlBesideUnlink n, unlink_isIsotopic_curlBesideUnlink n, curlBesideCircles_isProjectionOf n⟩
      hsw.symm
  have h₀ : ((curlBesideCircles n).mirror.smooth c).Represents (unlink (n + 2)) :=
    (circles_isProjectionOf_unlink (n + 2)).represents.of_isIso hsm.symm
  exact ⟨_, _, _, ⟨c, rfl, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _⟩, hp, hm, h₀⟩

end Canon.Link
