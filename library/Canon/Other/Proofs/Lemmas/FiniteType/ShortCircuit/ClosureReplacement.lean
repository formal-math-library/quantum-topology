import Canon.Other.Proofs.FiniteType.Goussarov.GammaEquiv
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeCk
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.VassilievSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.DiagramValue
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.SnakeProjection
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Tripling
import Canon.Other.Proofs.Lemmas.Skein.KinkValue

/-!
# Short-circuit closures and braids put into a ball

The short-circuit closure of a pure braid is the knot through its strands. So two closures whose
braids differ by an element of the lower central series differ by this element put into a ball in
the place of straight strands, which is the equivalence of Habiro.

## Main results

* `Canon.BraidWord.Snake.type_eq_of_isKnotShortCircuitClosure`: a closure is the knot through
  the strands.
* `Canon.GammaEquiv.exists_isPkPrimeEquivalent`: `γₙ`-equivalent knots are `P'ₙ`-equivalent
  links in space.
* `Canon.GammaEquiv.eqvGen_replacement`: so they are joined by replacements of tree braids.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology

namespace Canon

namespace BraidWord.Snake

open BraidGroup (ofWord toPerm IsKnotShortCircuitClosure pureBraidGroup)

variable {k : ℕ}

/-- The short-circuit closure of a braid is the knot through the strands of any of its words. -/
theorem type_eq_of_isKnotShortCircuitClosure {w : BraidWord (2 * k + 1)} (hne : w ≠ [])
    (hw : toPerm (ofWord w) = 1) {K : Knot} (h : IsKnotShortCircuitClosure (ofWord w) K) :
    K.type = (knot w hw).type := by
  obtain ⟨v, hv, hK⟩ := (BraidGroup.isKnotShortCircuitClosure_iff h.1).1 h
  obtain ⟨u, hu, i⟩ := BraidGroup.exists_hasValue_knotShortCircuitDiagram h.1
  exact Knot.type_eq_iff.2 (hK.isIsotopic
    (Knot.hasWord_of_hasValue (represents_knot w hw hne) hu i)
    (SlicedTangle.plainIsotopic_closeLong
      (SlicedTangle.plainIsotopic_shortCircuitWord_congr (hv.symm ▸ h.1) hv)))

/-- The link of the knot through straight strands sees straight strands in the box. -/
theorem seesBraidIn_knot :
    SeesBraidIn id ([] : BraidWord (2 * k + 1))
      (knot ([] : BraidWord (2 * k + 1)) (by simp [ofWord])).toProperLink where
  isOpenEmbedding := IsOpenEmbedding.id
  contMDiff := contMDiff_id
  bijective := Skein.Closure.isPositiveEmbedding_identity.bijective_mfderiv
  isPure := by simp [ofWord]
  inter_box := by
    rw [image_id, image_id]
    refine Eq.trans ?_ (range_inter_box ([] : BraidWord (2 * k + 1)) (by simp [ofWord]))
    congr 1
    simp only [ProperLink.image, iUnion_of_empty, union_empty]
    exact iUnion_const (ι := Fin 1) (range (loop ([] : BraidWord (2 * k + 1))))

/-- The strands of a word put into the straight strands give the curve through its strands. -/
theorem relink_loop (w : BraidWord (2 * k + 1)) (hw : toPerm (ofWord w) = 1) (t : ℝ) :
    relink id (strand ([] : BraidWord (2 * k + 1))) (strand w)
      (loop ([] : BraidWord (2 * k + 1)) t) = loop w t := by
  obtain ⟨h₀, h₁⟩ := time_mem k t
  have hnil : toPerm (ofWord ([] : BraidWord (2 * k + 1))) = 1 := by simp [ofWord]
  rcases point_cases [] hnil h₀ h₁ with ⟨p, hT, hz, e⟩ | ⟨e, hn, -⟩
  · rw [loop, loop, e, point_pass w hT.le]
    exact seesBraidIn_knot.relink_strand (strand w) p hz
  · rw [loop, loop, SeesBraidIn.relink_of_notMem (e := id) (w := ([] : BraidWord (2 * k + 1))) _
      (by rwa [image_id])]
    rcases point_cases w hw h₀ h₁ with ⟨p, hT, hz, -⟩ | ⟨e', -, -⟩
    · exact absurd (point_pass [] hT.le ▸ strand_mem [] p hz) hn
    · rw [e, e']

/-- The strands of a word in the box of straight strands give the knot through them. -/
theorem knotType_relinkClass {w : BraidWord (2 * k + 1)} (hw : toPerm (ofWord w) = 1) :
    ProperLinkType.knotType (seesBraidIn_knot.relinkClass (strand w)) = (knot w hw).type := by
  rw [seesBraidIn_knot.relinkClass_eq (isStrands_strand_of_toPerm hw)]
  exact ProperLinkType.knotType_type (funext fun t => (relink_loop w hw t).symm)

open Layer in
/-- Closures of braids are joined by the quotient of the braids put into a ball. -/
theorem exists_replacesBraid {u v : BraidWord (2 * k + 1)} (hu : toPerm (ofWord u) = 1)
    (hv : toPerm (ofWord v) = 1) (hune : u ≠ []) :
    ∃ (L L' : ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0)
      (huv : toPerm (ofWord (u ++ v : BraidWord (2 * k + 1))) = 1),
      ProperLinkType.knotType L.type = (knot (u ++ v) huv).type ∧
        ProperLinkType.knotType L'.type = (knot v hv).type ∧
        L.ReplacesBraid (standardOrientation 3) u L' := by
  have huv : toPerm (ofWord (u ++ v : BraidWord (2 * k + 1))) = 1 := by
    rw [BraidGroup.ofWord_append, map_mul, hu, hv, one_mul]
  have hwid : widen le_rfl u ++ Layer.ofWord v = Layer.ofWord (u ++ v : BraidWord (2 * k + 1)) := by
    simp [widen, Layer.ofWord]
  have hsv : IsSigned (Layer.ofWord v) := isSigned_ofWord v
  have hbv : bottom (Layer.ofWord v) = 1 := by rw [bottom_ofWord, hv, inv_one]
  have h₁ : IsStrands (Layer.strands ([] ++ widen le_rfl u ++ Layer.ofWord v)) := by
    rw [List.nil_append, hwid, strand_eq_strands]
    exact isStrands_strand_of_toPerm huv
  have h₀ : IsStrands (Layer.strands ([] ++ List.replicate u.length none ++ Layer.ofWord v)) :=
    isStrands_strands _ (by rw [List.nil_append, bottom_append, bottom_replicate, hbv, one_mul])
      ((isSigned_replicate _).append hsv)
  refine ⟨seesBraidIn_knot.relinkLink h₁, seesBraidIn_knot.relinkLink h₀, huv, ?_, ?_,
    seesBraidIn_knot.replacesBraid_block Skein.Closure.isPositiveEmbedding_identity le_rfl hu hune
        []
      (Layer.ofWord v) h₁ h₀⟩
  · rw [← seesBraidIn_knot.relinkClass_eq h₁, List.nil_append, hwid, strand_eq_strands,
      knotType_relinkClass huv]
  · rw [← seesBraidIn_knot.relinkClass_eq h₀, List.nil_append,
      seesBraidIn_knot.relinkClass_replicate_append hbv hsv, strand_eq_strands,
      knotType_relinkClass hv]

end BraidWord.Snake

namespace GammaEquiv

open BraidGroup BraidWord

/-- Every braid on at least two strands has a word that is not empty. -/
theorem exists_ne_nil_ofWord_eq {m : ℕ} (β : BraidGroup m) (i : Fin (m - 1)) :
    ∃ w : BraidWord m, w ≠ [] ∧ ofWord w = β := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  exact ⟨(i, true) :: (i, false) :: w, List.cons_ne_nil _ _, by simp [ofWord_cons]⟩

/-- Knots that are `γₙ`-equivalent give links in space related by the `n`-th term of the lower
central series put into a ball. -/
theorem exists_isPkPrimeEquivalent {n : ℕ} {K K' : Knot} (h : GammaEquiv n K K') :
    K.type = K'.type ∨ ∃ L L' : ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0,
      ProperLinkType.knotType L.type = K.type ∧ ProperLinkType.knotType L'.type = K'.type ∧
        L.IsPkPrimeEquivalent (standardOrientation 3) n L' := by
  obtain ⟨k, ⟨x, hx⟩, ⟨y, hy⟩, hK, hK', hd⟩ := h
  rcases k.eq_zero_or_pos with rfl | hk
  · have : IsEmpty (Fin (2 * 0 + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    obtain ⟨u, rfl, hu⟩ := (isKnotShortCircuitClosure_iff hx).1 hK
    obtain ⟨v, rfl, hv⟩ := (isKnotShortCircuitClosure_iff hy).1 hK'
    obtain rfl : u = v := Subsingleton.elim _ _
    exact Or.inl (Knot.type_eq_iff.2 (hu.isIsotopic hv (hu.plainIsotopic hu K.1.isIsotopic_refl)))
  obtain ⟨v, hvne, rfl⟩ := exists_ne_nil_ofWord_eq y ⟨0, by omega⟩
  obtain ⟨u, hune, hu⟩ := exists_ne_nil_ofWord_eq (x * (ofWord v)⁻¹) ⟨0, by omega⟩
  have hup : ofWord u ∈ pureBraidGroup (2 * k + 1) := hu ▸ mul_mem hx (inv_mem hy)
  obtain ⟨L, L', huv, hL, hL', hr⟩ := Snake.exists_replacesBraid (MonoidHom.mem_ker.1 hup)
    (MonoidHom.mem_ker.1 hy) hune
  have hxw : x = ofWord (u ++ v : BraidWord (2 * k + 1)) := by
    rw [ofWord_append, hu, inv_mul_cancel_right]
  refine Or.inr ⟨L, L', hL.trans (Snake.type_eq_of_isKnotShortCircuitClosure ?_ huv
    (hxw ▸ hK)).symm, hL'.trans (Snake.type_eq_of_isKnotShortCircuitClosure hvne _ hK').symm,
    ProperLink.IsPkPrimeEquivalent.symm ⟨L', L, .refl _, .refl _, _, u, hup, ?_, hr⟩⟩
  · simp [hune]
  · convert hd using 1
    exact Subtype.ext hu

/-- Knots that are `γₙ₊₁`-equivalent are joined by replacements of the braids of trees of degree
`n + 1` in the box. -/
theorem eqvGen_replacement {n : ℕ} {K K' : Knot} (h : GammaEquiv (n + 1) K K') :
    Relation.EqvGen
      (fun s s' => ∃ w, BraidWord.IsTreeWord n w ∧ BraidWord.Replacement w s s')
      K.type K'.type := by
  rcases exists_isPkPrimeEquivalent h with e | ⟨L, L', hL, hL', hP⟩
  · exact e ▸ .refl _
  · exact hL ▸ hL' ▸ hP.isCkEquivalent.eqvGen_replacement

end GammaEquiv

end Canon
