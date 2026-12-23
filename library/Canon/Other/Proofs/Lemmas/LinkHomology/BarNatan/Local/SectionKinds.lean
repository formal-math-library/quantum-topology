import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SimpleColumns

/-!
# The kinds of maps between sections

Between sections of a pair of cuts whose column has at most one critical point in its time, the
maps over the disc of composites of renumberings and of simple columns inside are invertible as
long as no critical point is passed and primitive once one is, of the degree of the change of the
signs and in the second case of the critical point besides.

## Main definitions

* `LinkCobordism.ColumnCut.Section.IsKindMap`.

## Main results

* `LinkCobordism.ColumnCut.Section.IsKindMap.comp`,
  `LinkCobordism.ColumnCut.Section.isKindMap_renumber`,
  `LinkCobordism.ColumnCut.Section.isKindMap_step`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t u : ℝ} {W W' W'' : DrawnDiagram} {d : ℤ}

namespace Section

/-- A map over the disc between two sections that is invertible if no critical point takes place
between their times, and primitive of `d` more if one does. -/
def IsKindMap (d : ℤ) (S : K.Section s W) (S' : K.Section t W')
    (f : S.discBracket ⟶ S'.discBracket) : Prop :=
  ((∀ p ∈ T.carrier, p.2 ∈ Icc s t → ¬ T.IsCriticalPoint p) →
    IsInvertibleMap ((S.tangle K.discHole).signSum - (S'.tangle K.discHole).signSum) f) ∧
  ((∃ p, T.IsCriticalPoint p ∧ p.2 ∈ Icc s t) →
    IsPrimitiveMap (d + ((S.tangle K.discHole).signSum - (S'.tangle K.discHole).signSum)) f)

variable {S : K.Section s W} {S' : K.Section t W'} {S'' : K.Section u W''}

/-- Such maps compose where only one critical point is passed. -/
theorem IsKindMap.comp
    (hone : ∀ p q, T.IsCriticalPoint p → T.IsCriticalPoint q → p.2 ∈ Icc a b → q.2 ∈ Icc a b →
      p = q)
    {f : S.discBracket ⟶ S'.discBracket} {g : S'.discBracket ⟶ S''.discBracket} (hst : s ≤ t)
    (htu : t ≤ u) (hf : IsKindMap d S S' f) (hg : IsKindMap d S' S'' g) :
    IsKindMap d S S'' (f ≫ g) := by
  refine ⟨fun hreg => ?_, fun ⟨p, hp, hpu⟩ => ?_⟩
  · have := (hf.1 fun p hpT hpt => hreg p hpT ⟨hpt.1, hpt.2.trans htu⟩).comp
      (hg.1 fun p hpT hpt => hreg p hpT ⟨hst.trans hpt.1, hpt.2⟩)
    rwa [sub_add_sub_cancel] at this
  have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc S.time_mem.1 S''.time_mem.2
  have hne : p.2 ≠ t := fun e => (S'.isGenericOver.1 p ⟨hp.1, e, mem_univ _⟩).1 hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (hf.2 ⟨p, hp, hpu.1, hlt.le⟩).comp_isInvertibleMap
      (hg.1 fun q _ hqt hq => by
        obtain rfl := hone q p hq hp (hsub ⟨hst.trans hqt.1, hqt.2⟩) (hsub hpu)
        exact hqt.1.not_gt hlt)
    rwa [add_assoc, sub_add_sub_cancel] at this
  · have := (hf.1 fun q _ hqt hq => by
        obtain rfl := hone q p hq hp (hsub ⟨hqt.1, hqt.2.trans htu⟩) (hsub hpu)
        exact hqt.2.not_gt hgt).comp_isPrimitiveMap (hg.2 ⟨p, hp, hgt.le, hpu.2⟩)
    rwa [add_left_comm, sub_add_sub_cancel] at this

/-- A renumbering map during a time of general position is one. -/
theorem isKindMap_renumber {f : S.discBracket ⟶ S'.discBracket}
    (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ)
    (hf : VirtualTangleDiagram.IsRenumberingMap f) : IsKindMap d S S' f := by
  refine ⟨fun _ => ?_, fun ⟨p, hp, hpt⟩ => ?_⟩
  · rw [hf.signSum_eq, sub_self]
    exact hf.isInvertibleMap
  · exact absurd hp ((hgen _ hpt).1 p ⟨hp.1, rfl, mem_univ _⟩).1

/-- A generator over the disc of a column without critical points is invertible, read at the
number of its hole. -/
private theorem isInvertibleMap_at (hT : T.IsFine) {c' : ℝ × ℝ} {r' s' t' : ℝ}
    {V V' : DrawnDiagram} (K' : T.ColumnCut c' r' s' t' V.drawing V'.drawing)
    (hcol : T.IsColumn c' r' s' t') (hV : T.IsSliceAt s' V.link) (hV' : T.IsSliceAt t' V'.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc s' t' → ¬ T.IsCriticalPoint p)
    {i : Fin (1 + K'.numOutside)} (hi : i = K'.discHole)
    {g : (K'.tangle i).bracket ℤ (K'.isPlanar i) ⟶ (K'.tangle' i).bracket ℤ (K'.isPlanar' i)}
    (hg : IsDegreeGenerator K'.signShift g) :
    IsInvertibleMap ((K'.tangle i).signSum - (K'.tangle' i).signSum) g := by
  subst hi
  exact K'.isInvertibleMap_of_regular hT hcol hV hV' hreg hg

/-- A generator of an elementary simple column inside, put into cuts over the disc, is one. -/
theorem isKindMap_step (hT : T.IsFine)
    (hdeg : ∀ {c' : ℝ × ℝ} {r' s' t' : ℝ} {d' : ℤ} {p : SpaceTime},
      T.IsElementaryColumn c' r' s' t' d' → T.IsCriticalPoint p → p.2 ∈ Icc s' t' →
        p.2 ∈ Icc a b → d' = d)
    {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} (hsimple : T.IsSimpleColumn c' r' s t)
    (hel : T.IsElementaryColumn c' r' s t d')
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {m : ℕ}
    {ρ : Fin (m + 1) → Fin (1 + K'.numOutside)} (hρ : ρ 0 = K'.discHole)
    {E : ArcCode (fun i => K'.numEnds (ρ i)) (K.numEnds K.discHole)}
    (cE : BarNatan.Cut E (fun i => K'.tangle (ρ i)) (S.tangle K.discHole))
    (cE' : BarNatan.Cut E (fun i => K'.tangle' (ρ i)) (S'.tangle K.discHole))
    (hsame : ∀ i, i ≠ 0 → K'.tangle (ρ i) = K'.tangle' (ρ i))
    (hdir : E.IsDirected (fun i => (K'.tangle (ρ i)).isInward) (S.tangle K.discHole).isInward)
    {f : (K'.tangle (ρ 0)).bracket ℤ (K'.isPlanar _) ⟶
      (K'.tangle' (ρ 0)).bracket ℤ (K'.isPlanar' _)}
    (hf : IsDegreeGenerator (d' + K'.signShift) f) :
    IsKindMap d S S' (cE.map cE' (S.isPlanar _) (S'.isPlanar _)
      (slotFamily (hT := fun i => K'.isPlanar (ρ i)) (hT' := fun i => K'.isPlanar' (ρ i))
        0 f)) := by
  have hshift : (S.tangle K.discHole).signSum - (S'.tangle K.discHole).signSum =
      (K'.tangle (ρ 0)).signSum - (K'.tangle' (ρ 0)).signSum :=
    cE.signSum_sub_eq cE' hsame
  refine ⟨fun hreg => ?_, fun ⟨p, hp, hpt⟩ => ?_⟩
  · rw [hel.degree_eq_zero hreg, zero_add] at hf
    rw [hshift]
    exact cE.isInvertibleMap_map_slot cE' _ _ hsame
      (isInvertibleMap_at hT K' hel.toIsColumn S.isSliceAt S'.isSliceAt hreg hρ hf)
  obtain rfl := hdeg hel hp hpt (Icc_subset_Icc S.time_mem.1 S'.time_mem.2 hpt)
  obtain ⟨h₀, h₁, F, hF, hFd⟩ :=
    hsimple.resolve_left (fun h => h p hp.1 hpt hp) hel S.isSliceAt S'.isSliceAt K'
  have h0 : K'.signShift = 0 := sub_eq_zero.2 (by simp [VirtualTangleDiagram.signSum,
    VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
    Finset.eq_empty_of_isEmpty])
  rw [h0, add_zero] at hf
  have key : ∀ {i} (hi : i = K'.discHole), ∃ (_ : IsEmpty (Fin (K'.tangle i).numCrossings))
      (_ : IsEmpty (Fin (K'.tangle' i).numCrossings))
      (F : Cobordism (UnorientedVirtualTangleDiagram.stateSmoothing (K'.isPlanar i) ∅)
        (UnorientedVirtualTangleDiagram.stateSmoothing (K'.isPlanar' i) ∅)),
        F.IsDiscs ∧ F.degree = d' ∧ (K'.tangle i).signSum - (K'.tangle' i).signSum = 0 := by
    rintro i rfl
    exact ⟨h₀, h₁, F, hF, hFd, h0⟩
  obtain ⟨_, _, F', hF', hFd', h0'⟩ := key hρ
  rw [hshift, h0', add_zero, ← hFd']
  rw [← hFd'] at hf
  exact cE.isPrimitiveMap_map_slot cE' _ _ hdir hsame (K'.isInward_tangle' _) F' hF' hf

end Section

end Canon.LinkCobordism.ColumnCut

end
