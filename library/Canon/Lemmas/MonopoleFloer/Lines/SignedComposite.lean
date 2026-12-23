/-
The signs of composites of the maps of lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Composite
import Canon.Lemmas.MonopoleFloer.Signs.ComplexComposites
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits
import Canon.Lemmas.MonopoleFloer.Signs.ComplexTransport

/-!
# The signs of composites of the maps of lines

The map of a joined line is the composite of the maps of its parts, up to a homotopy and a sign.  If
the complex structure of pairs is smooth on both parts, then the sign is the product of the complex
signs of the joined line and of its parts.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.areHomotopic_comp_of_isComplexSign`
-/

open scoped Manifold ContDiff
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints

open InstantonKnot
open SpincBundle.Continuation (IsComplexSign IsMapOf exists_isComplexSign
  signsMultiply_of_isComplexSign)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {N N' N'' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
  {V' : N'.Line N''.toSliceDatum f' f''} {E : Set (N.CriticalClass × N''.CriticalClass)}
  {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
  {B B' : Set (ℝ × Y → PairSpace)} {r : ℝ}

/-- **The map of a joint** is the composite of the maps of the lines up to homotopy and the complex
signs of the lines. -/
theorem areHomotopic_comp_of_isComplexSign (h : V.KeepsJoints V' E hc B B' r 42) (hr : 21 ≤ r)
    (hB : V.bundle.IsFormRange V.core B) (hB' : V'.bundle.IsFormRange V'.core B') (J : V.Joint V')
    (hJ : r ≤ J.radius)
    (hI : ∀ u, V.bundle.pairs.IsSmooth u → V.bundle.pairs.IsSmooth fun x => pairI (u x))
    (hI' : ∀ u, V'.bundle.pairs.IsSmooth u → V'.bundle.pairs.IsSmooth fun x => pairI (u x))
    {e e' e'' : ℤˣ} (he : IsComplexSign V.ends e)
    (he' : IsComplexSign V'.ends e')
    (he'' : IsComplexSign J.line.ends e'') {F G g}
    (hF : IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F)
    (hG : IsMapOf V'.ends (V'.equation 1) {η | (2 : ℝ) • η ∈ B'} G)
    (hg : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') g) :
    CountedDatum.AreHomotopic E g ((e'' * (e * e')) • G ∘ₗ F) := by
  obtain ⟨K, T, θ, rfl, hr', hK, hT, hT', hTg⟩ := exists_joints h hr hB hB' J hJ
  have hIK (n) (u) (hu : (K n).line.bundle.pairs.IsSmooth u) :
      (K n).line.bundle.pairs.IsSmooth fun x => pairI (u x) :=
    (K n).neck.isSmooth_apply
      (SpincBundle.isIdentification_pairs (K n).isNeckOf.isIdentification_plus_left)
      (SpincBundle.isIdentification_pairs (K n).isNeckOf.isIdentification_plus_right) hI hI' hu
  choose ε hε using fun n => exists_isComplexSign (K n).line.ends (hIK n)
  have hs : ∀ n, IsComplexSign (K n).line.ends (Function.update ε 0 e'' n) :=
    (Function.forall_update_iff ε (p := fun n a => IsComplexSign (K n).line.ends a)).2
      ⟨he'', fun n _ => hε n⟩
  obtain ⟨n, h1⟩ := exists_isMapOf_comp h hB hB' hK hr' hF hG (signsMultiply_of_isComplexSign hK
    (fun n => (K n).isNeckOf) (fun n => (K n).hasOuterEnds) hI hI' he he' hs)
  have h2 := hTg (fun n => (hT n).hasSign_of_isComplexSign (hT' n ▸ SpinTurn.isSlight_one) (hIK n)
    (hIK (n + 1)) (hs n) (hs (n + 1))) hg h1
  rwa [Function.update_self, smul_smul, mul_assoc, ← mul_assoc (Function.update ε 0 e'' n),
    Int.units_mul_self, one_mul] at h2

end FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints
