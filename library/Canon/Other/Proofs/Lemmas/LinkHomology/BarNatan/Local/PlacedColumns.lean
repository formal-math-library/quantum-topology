import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.PlacedCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionExists
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# The column of a cobordism supported over a disc

A cobordism supported over a disc whose rim the first picture crosses transversally has the disc
as a column during the whole time, and so has every surface moved by a small enough shift. Pairs
of cuts of these columns are filled by any drawn tangles over the disc at the two ends, and their
motions fix what lies outside.

## Main results

* `Canon.LinkCobordism.IsSupportedOver.exists_placedCut`.
-/

noncomputable section

open Set Function

namespace Canon

open BarNatan

/-- A rim with a numbering is crossed transversally, and at no crossing. -/
theorem Link.IsRimList.radialSpeed_ne_zero_and_simple {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ}
    {e : Fin k → PictureEnd} (he : L.IsRimList c r e) (hr : 0 < r) (i : Fin L.numComponents)
    (s : ℝ) (hs : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2) :
    L.radialSpeed c i s ≠ 0 ∧
      ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t := by
  obtain ⟨j₀, hj₀⟩ := he.2.1 i s hs
  refine ⟨?_, fun j t hst => ?_⟩
  · obtain ⟨i', s', heq, hne, -⟩ := he.1 j₀
    rw [hj₀] at heq
    have hd : deriv (L.curve i') s' = deriv (L.curve i) s := by
      rw [← L.velocityAt_curve, ← L.velocityAt_curve, heq]
    have hsh : L.shadow i' s' = L.shadow i s := congrArg (fun x => (x 0, x 1)) heq
    rwa [show L.radialSpeed c i s = L.radialSpeed c i' s' by
      simp only [Link.radialSpeed, L.deriv_shadow, hd, hsh]]
  · obtain ⟨j₁, hj₁⟩ := he.2.1 j t (hst ▸ hs)
    obtain rfl : j₀ = j₁ := he.injective_shadow hr (by
      show ((e j₀).1 0, (e j₀).1 1) = ((e j₁).1 0, (e j₁).1 1)
      rw [hj₀, hj₁]
      exact hst)
    exact hj₀.symm.trans hj₁

namespace LinkCobordism

variable {X Y : DrawnDiagram} {S : LinkCobordism X.link Y.link} {c : ℝ × ℝ} {r : ℝ} {b : ℕ}
  {W W' : DrawnTangle b}

/-- **The column of a supported cobordism and of the surfaces near it**, with a pair of cuts
filled by given tangles over the disc and with a motion that fixes what is outside. -/
theorem IsSupportedOver.exists_placedCut (hS : S.IsSupportedOver c r)
    (hW : W.IsOver X.link c r) (hW' : W'.IsOver Y.link c r) (hrim : W'.rim = W.rim) :
    ∃ ε > 0, ∀ v, IsSmallShift ε v → ∀ G : LinkCobordism X.link Y.link, S.IsShifted v G →
      ∃ (_ : G.IsColumn c r 0 1) (K : G.ColumnCut c r 0 1 X.drawing Y.drawing),
        ((∀ x, K.motion.planeMap (K.outside x) = K.outside x) ∧
          (∀ i j, K.motion.spaceMap (K.hole i j).1 = (K.hole i j).1) ∧
          ∀ j, K.motion.spaceMap '' K.circle j = K.circle j) ∧
        HEq (K.hole K.discHole) W.rim ∧
        (K.placedFilling K.discHole).Same (W.holeFilling hW) ∧
        (K.placedFilling' K.discHole).Same (W'.holeFilling hW') := by
  obtain ⟨a, ⟨ha₀, har⟩, hout⟩ := hS
  have hr : 0 < r := ha₀.trans har
  have hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ openRoundDisc c a →
      ((x, t) ∈ S.carrier ↔ x ∈ X.link.image) := fun t ht x hx =>
    (hout (x, t) hx).trans (and_iff_right ht)
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ S.carrier ↔ x ∈ X.link.image) := fun t ht x hx =>
    hrest t ht x fun hmem => hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha₀.le har.le 2))
  have hX : S.IsSliceAt 0 X.link := S.slice_zero
  have hY : S.IsSliceAt 1 Y.link := S.slice_one
  have hcol : S.IsColumn c r 0 1 := isColumn_of_resting hr zero_lt_one subset_rfl
    (K := roundDisc c a) (isClosed_le (by fun_prop) continuous_const)
    (fun P hP => lt_of_le_of_lt hP (pow_lt_pow_left₀ har ha₀.le two_ne_zero))
    (fun t ht x hx => hrest t ht x fun hmem => hx (le_of_lt (α := ℝ) hmem))
    X.drawing.generic (hX.isGenericOver_univ X.drawing.generic)
    (hY.isGenericOver_univ Y.drawing.generic)
    fun i s => hW.isPiece.isRimList.radialSpeed_ne_zero_and_simple hr i s
  obtain ⟨K₀, -, hn, hhole⟩ := hcol.exists_columnCut_of_rim hX hY X.drawing
    Y.drawing 0 hW.isPiece.isRimList
  have he : HEq W.rim (K₀.hole K₀.discHole) :=
    Function.hfunext (congrArg Fin hn) fun j j' hj => heq_of_eq (by
      obtain rfl : j' = Fin.cast hn j := Fin.ext ((Fin.heq_ext_iff hn).1 hj).symm
      exact (hhole j).symm)
  obtain ⟨hp, hs, hc⟩ := K₀.motion_rigid hcol hrest'
  have he₀ : HEq W.rim (K₀.holeAt 0 K₀.discHole) := by rwa [K₀.holeAt_start]
  have he₁ : HEq W'.rim (K₀.holeAt 1 K₀.discHole) := by
    rw [hrim, show K₀.holeAt 1 K₀.discHole = K₀.hole K₀.discHole from
      funext fun j => Prod.ext (hs _ j) rfl]
    exact he
  obtain ⟨F₀, hF₀⟩ := Link.HoleFilling.Same.exists_filling (W.holeFilling hW) hn he₀
  obtain ⟨F₁, hF₁⟩ := Link.HoleFilling.Same.exists_filling (W'.holeFilling hW') hn he₁
  obtain ⟨S₀, hS₀⟩ := K₀.exists_section_filled hcol hX (left_mem_Icc.2 zero_le_one)
    hX hcol.generic_start F₀
  obtain ⟨S₁, hS₁⟩ := K₀.exists_section_filled hcol hX (right_mem_Icc.2 zero_le_one)
    hY hcol.generic_end F₁
  subst hS₀ hS₁
  let K := S₀.columnCut S₁ hcol hX zero_lt_one
  obtain ⟨hp', hs', hc'⟩ := K.motion_rigid hcol hrest'
  obtain ⟨ε, hε, hnear⟩ := K.exists_nearby_motion hcol hrest'
  refine ⟨ε, hε, fun v hv G hG => ?_⟩
  obtain ⟨hGcol, M, hMp, hMs, hMc⟩ := hnear v hv G hG.carrier_eq fun t ht z => by
    rcases ht with rfl | rfl
    · exact (Set.ext_iff.1 G.slice_zero.1 z).trans (Set.ext_iff.1 S.slice_zero.1 z).symm
    · exact (Set.ext_iff.1 G.slice_one.1 z).trans (Set.ext_iff.1 S.slice_one.1 z).symm
  refine ⟨hGcol, K.withMotion M hMp hMs hMc, ⟨fun x => (hMp x).trans (hp' x),
    fun i j => (hMs i j).trans (hs' i j), fun j => (hMc j).trans (hc' j)⟩, ?_, ?_, ?_⟩
  · show HEq (K₀.holeAt 0 K₀.discHole) W.rim
    exact he₀.symm
  · exact ⟨hn.symm, hF₀.symm.2⟩
  · exact ⟨hn.symm, hF₁.symm.2⟩

end LinkCobordism

end Canon

end
