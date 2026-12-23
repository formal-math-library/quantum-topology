import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.LinkingReflection

/-!
# The positively twisted circle

Reflecting the once twisted framing of the round circle in its plane gives framing number `1`.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.CircleFraming

/-- The mirror image of the once twisted framing of the circle. -/
def untwistedField (t : ℝ) : EuclideanSpace ℝ (Fin 3) := Link.zReflection (twistField t)

/-- The horizontal circle with framing number `1`. -/
def plusUnknot : SpatialFramedLink where
  toLink := Link.unlink 1
  framing _ := untwistedField
  isFraming i := by
    rw [curve_unlink_one]
    exact
      { smooth := contDiff_euclidean.2 fun j => by
          fin_cases j <;> simp [untwistedField, Link.zReflection, twistField] <;>
            fun_prop
        periodic := fun t => by
          show Link.zReflection _ = Link.zReflection _
          rw [isFraming_twistField.periodic t]
        ne_smul_deriv := fun t c h => isFraming_twistField.ne_smul_deriv t c <| by
          have hd : Link.zReflection (c • deriv HopfPair.horizontalCircle t) =
              c • deriv HopfPair.horizontalCircle t := by
            rw [HopfPair.deriv_horizontalCircle]
            ext j; fin_cases j <;> simp [Link.zReflection]
          rw [← Link.zReflection_zReflection (twistField t), ← hd]
          exact congrArg Link.zReflection h }

/-- The framing number of the positively twisted circle is `1`. -/
theorem framingNumber_plusUnknot (i : Fin plusUnknot.numComponents) :
    plusUnknot.framingNumber i = 1 := by
  refine plusUnknot.framingNumber_eq_of_hasPushOffLinking i ?_
  have e : plusUnknot.curve i = HopfPair.horizontalCircle := curve_unlink_one i
  rw [e]
  filter_upwards [hasPushOffLinking_twistField] with ε hε
  have hH : ∀ t, Link.zReflection (HopfPair.horizontalCircle t) = HopfPair.horizontalCircle t :=
    fun t => by ext j; fin_cases j <;> simp [Link.zReflection, HopfPair.horizontalCircle]
  have hd := HopfPair.contDiff_horizontalCircle.differentiable one_ne_zero
  have key := gaussLinkingIntegral_zReflection hd
    (hd.add ((isFraming_twistField.smooth.differentiable (by simp)).const_smul ε))
  obtain ⟨R, hR⟩ := Link.zReflection_eq_linear
  simp only [Pi.add_apply, Pi.smul_apply, ← hR, map_add, map_smul] at key
  simp only [hR, hH] at key
  rw [Pi.add_def] at key
  simpa [plusUnknot, untwistedField, hε, Pi.smul_def] using key

end Canon.CircleFraming

end
