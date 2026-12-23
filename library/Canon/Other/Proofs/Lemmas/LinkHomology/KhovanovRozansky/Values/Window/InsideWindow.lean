import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.WindowMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.BoundaryScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Value

/-!
# The pieces over the disc of a column inside a window

Let the time of a column lie in that of a layered Morse window of its disc. The ends over the rim
of two sections with the critical point between them go along the surface to the ends at the
times of the window, so their pieces over the disc have a generator of its degree. About a saddle
the piece of the earlier one has no free circle, all strands reach the rim and the scalars are
not null.

## Main results

* `LinkCobordism.ColumnCut.Section.hasGenerator_of_isInKindWindow`;
* `LinkCobordism.ColumnCut.Section.rim_and_hasNonNullScalars_of_isInKindWindow`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut.Section

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {n : ℕ} {d : ℤ}
  {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r s t X.drawing Y.drawing} {u v : ℝ}

/-- The carried ends of two sections correspond along the surface over the rim. -/
private theorem isRimMotion (hX : T.IsSliceAt s X.link) (hst : s ≤ t) (S : K.Section u W)
    (S' : K.Section v W') :
    T.IsRimMotion c r u v (K.holeAt u K.discHole) (K.holeAt v K.discHole) := fun j => by
  refine ⟨rfl, fun τ => K.motion.spaceAt τ (K.hole _ j).1,
    (K.motion.continuous_spaceAt _).continuousOn, rfl, rfl, fun τ hτ => ?_⟩
  have hτ' : τ ∈ Icc s t := ⟨S.time_mem.1.trans hτ.1, hτ.2.trans S'.time_mem.2⟩
  obtain ⟨hmem, hout⟩ := K.motion.spaceAt_mem hX hst (K.hole_mem _ j).1 (K.hole_mem _ j).2 hτ'
  have he := K.isPiece.isHoleList K.discHole
  rw [show K.region.hole K.discHole = .disc c r from K.region_hole_disc] at he
  refine ⟨hmem, le_antisymm ?_ (not_lt.1 hout)⟩
  show ((_, _) : ℝ × ℝ) ∈ roundDisc c r
  rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_roundDisc_iff]
  exact Link.IsRimList.mem_roundDisc he j

variable (hn : 0 < n) (hT : T.IsFine) (hX : T.IsSliceAt s X.link)
  (hwin : IsInKindWindow T c r s t) (hdeg : HasCriticalDegree T d c r s t)

include hn hT hX hwin hdeg

/-- **Pieces about the critical point have a generator**: for sections of a column inside a window
with a critical point over the disc between them. -/
theorem hasGenerator_of_isInKindWindow (S : K.Section u W) (S' : K.Section v W') {p : SpaceTime}
    (hp : p ∈ T.columnPiece c r u v) (hpc : T.IsCriticalPoint p) :
    HasGenerator n (S.tangle K.discHole) (S'.tangle K.discHole) d := by
  obtain ⟨a, b, has, htb, hga, hgb, hkind⟩ := hwin
  have hsub : Icc u v ⊆ Icc s t := Icc_subset_Icc S.time_mem.1 S'.time_mem.2
  have hp' : p ∈ T.columnPiece c r a b :=
    ⟨hp.1, hp.2.1, Icc_subset_Icc has htb (hsub hp.2.2)⟩
  rcases hkind with hI | hM
  · exact absurd hpc (hI.regular p hp')
  obtain ⟨p₀, -, -, honly, -⟩ := hM.exists_critical
  obtain rfl := honly p hp' hpc
  have hw := hM.toIsWindow
  have hau : a ≤ u := has.trans S.time_mem.1
  have hvb : v ≤ b := S'.time_mem.2.trans htb
  have huv : u ≤ v := hp.2.2.1.trans hp.2.2.2
  have hlt : u < p.2 ∧ p.2 < v :=
    ⟨hp.2.2.1.lt_of_ne fun h => (S.isGenericOver.1 p ⟨hp.1, h.symm, mem_univ _⟩).1 hpc,
      hp.2.2.2.lt_of_ne fun h => (S'.isGenericOver.1 p ⟨hp.1, h, mem_univ _⟩).1 hpc⟩
  obtain ⟨-, U, hU, -⟩ := T.exists_drawing_of_isGenericOver
    (hw.subset (left_mem_Icc.2 hw.lt.le)) hga
  obtain ⟨-, V, hV, -⟩ := T.exists_drawing_of_isGenericOver
    (hw.subset (right_mem_Icc.2 hw.lt.le)) hgb
  obtain ⟨e, he, hme, hfe⟩ := hw.exists_rimMotion_to hT le_rfl hau (huv.trans hvb) hga
    S.isGenericOver (fun q hq hc => hlt.1.not_ge
      (honly q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans (huv.trans hvb)⟩ hc ▸ hq.2.2.2))
    hU S.isSliceAt S.discFilling.isTangleIn.isPiece.isRimList
  obtain ⟨e', he', hme', hfe'⟩ := hw.exists_rimMotion_from hT (hau.trans huv) hvb le_rfl
    S'.isGenericOver hgb (fun q hq hc => hlt.2.not_ge
      (honly q ⟨hq.1, hq.2.1, hau.trans (huv.trans hq.2.2.1), hq.2.2.2⟩ hc ▸ hq.2.2.1))
    S'.isSliceAt hV S'.discFilling.isTangleIn.isPiece.isRimList
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hga)
    (fun _ _ h => (PictureHole.disc.inj h).2 ▸ hw.radius_pos) he
  obtain ⟨F'⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hV.isGeneric hgb)
    (fun _ _ h => (PictureHole.disc.inj h).2 ▸ hw.radius_pos) he'
  exact (hasLayeredGenerators hn T c r a b hM d
    (fun q hq hc => honly q hq hc ▸ hdeg p ⟨hp.1, hp.2.1, hsub hp.2.2⟩ hpc) hU hga hV hgb F F'
    ((hme.trans (isRimMotion hX (S.time_mem.1.trans S.time_mem.2) S S') hau huv).trans hme'
      (hau.trans huv) hvb)).moveEquiv hn (hfe F S.discFilling) (.symm _ _ (hfe' S'.discFilling F'))

omit hX in
/-- **The piece before a saddle**: no free circle, every strand reaches the rim, and non-null
scalars, for a section of a column inside a window with a saddle over the disc after it. -/
theorem rim_and_hasNonNullScalars_of_isInKindWindow (hd : d = -1) (S : K.Section u W)
    {p : SpaceTime} (hp : p ∈ T.columnPiece c r u t) (hpc : T.IsCriticalPoint p) :
    IsEmpty (Fin (S.tangle K.discHole).numFreeCircles) ∧
      (∀ z, ∃ o, generatedSetoid (S.tangle K.discHole).edge (S.tangle K.discHole).opposite z
        (Sum.inr o)) ∧
      HasNonNullScalars n (S.tangle K.discHole) := by
  obtain ⟨a, b, has, htb, hga, -, hkind⟩ := hwin
  have hpst : p ∈ T.columnPiece c r s t := ⟨hp.1, hp.2.1, S.time_mem.1.trans hp.2.2.1, hp.2.2.2⟩
  have hp' : p ∈ T.columnPiece c r a b := ⟨hp.1, hp.2.1, Icc_subset_Icc has htb hpst.2.2⟩
  rcases hkind with hI | hM
  · exact absurd hpc (hI.regular p hp')
  obtain ⟨p₀, -, -, honly, hcases⟩ := hM.exists_critical
  obtain rfl := honly p hp' hpc
  obtain ⟨hmin, hmax⟩ := ((hdeg p hpst hpc).resolve_left (by simp [hd])).2
  obtain ⟨-, -, hdesc, -⟩ :=
    (hcases.resolve_left fun h => hmin h.1).resolve_left fun h => hmax h.1
  have hw := hM.toIsWindow
  have hau : a ≤ u := has.trans S.time_mem.1
  have hub : u ≤ b := S.time_mem.2.trans htb
  have hlt : u < p.2 :=
    hp.2.2.1.lt_of_ne fun h => (S.isGenericOver.1 p ⟨hp.1, h.symm, mem_univ _⟩).1 hpc
  have hreg : ∀ q ∈ T.columnPiece c r a u, ¬ T.IsCriticalPoint q := fun q hq hc =>
    hlt.not_ge (honly q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hub⟩ hc ▸ hq.2.2.2)
  obtain ⟨-, U, hU, -⟩ := T.exists_drawing_of_isGenericOver
    (hw.subset (left_mem_Icc.2 hw.lt.le)) hga
  obtain ⟨m, ⟨A⟩⟩ := hdesc.exists_descendingArcs hU hw.radius_pos
    (fun q hq hqt => hw.rim_transverse q hq (hqt.symm ▸ left_mem_Icc.2 hw.lt.le))
    (fun q hq q' hq' hqt => hw.rim_injective q hq q' hq' (hqt.symm ▸ left_mem_Icc.2 hw.lt.le))
  have hesc := hw.exists_notMem_of_regular hT le_rfl hau hub hga S.isGenericOver hreg hU
    S.isSliceAt A.exists_notMem
  obtain ⟨e, he, -, hfe⟩ := hw.exists_rimMotion_to hT le_rfl hau hub hga S.isGenericOver hreg hU
    S.isSliceAt S.discFilling.isTangleIn.isPiece.isRimList
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hga)
    (fun _ _ h => (PictureHole.disc.inj h).2 ▸ hw.radius_pos) he
  exact ⟨S.discFilling.isTangleIn.isFilling.isEmpty_freeCircles hesc,
    S.discFilling.isTangleIn.isFilling.exists_rim hesc,
    (hasNonNullScalars_descendingArcs hn A (hU.isGeneric hga) F.isTangleIn).moveEquiv hn
      (hfe F S.discFilling)⟩

end Canon.LinkCobordism.ColumnCut.Section

end
