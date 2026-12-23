import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SectionKinds

/-!
# The kinds of maps over the disc of a window

A value over a column on the disc of a window with at most one critical point is the map of the
column given by a map over the disc that is invertible if no critical point is passed and
primitive if one is, in the degree of the change of the signs and, in the second case, of the
critical point besides. Such maps compose along the window.

## Main definitions

* `LinkCobordism.IsWindowKindMap`.

## Main results

* `LinkCobordism.IsWindowKindMap.comp`, `LinkCobordism.isWindowKindMap_renumber`,
  `LinkCobordism.IsWindowKindMap.isDegreeGenerator`;
* `LinkCobordism.HasValueWithin.exists_windowKindMap`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A map between codes for the disc at two times, invertible if no critical point over the disc
takes place between them, and primitive of `d` more if one does. -/
def IsWindowKindMap (d : ℤ) (c : ℝ × ℝ) (r u v : ℝ) {n : ℕ} {W W' : VirtualTangleDiagram n}
    {hW : W.IsPlanar} {hW' : W'.IsPlanar} (f : W.bracket ℤ hW ⟶ W'.bracket ℤ hW') : Prop :=
  ((∀ p ∈ T.columnPiece c r u v, ¬ T.IsCriticalPoint p) →
    IsInvertibleMap (W.signSum - W'.signSum) f) ∧
  ((∃ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p) →
    IsPrimitiveMap (d + (W.signSum - W'.signSum)) f)

variable {T} {c : ℝ × ℝ} {r a b u v w : ℝ} {d : ℤ} {n : ℕ} {W W' W'' : VirtualTangleDiagram n}
  {hW : W.IsPlanar} {hW' : W'.IsPlanar} {hW'' : W''.IsPlanar}

/-- Such maps compose where at most one critical point is passed and none at the middle time. -/
theorem IsWindowKindMap.comp {f : W.bracket ℤ hW ⟶ W'.bracket ℤ hW'}
    {g : W'.bracket ℤ hW' ⟶ W''.bracket ℤ hW''} (hf : T.IsWindowKindMap d c r u v f)
    (hg : T.IsWindowKindMap d c r v w g)
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    T.IsWindowKindMap d c r u w (f ≫ g) := by
  have hleft : ∀ {p}, p ∈ T.columnPiece c r u v → p ∈ T.columnPiece c r u w := fun hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hvw⟩
  have hright : ∀ {p}, p ∈ T.columnPiece c r v w → p ∈ T.columnPiece c r u w := fun hp =>
    ⟨hp.1, hp.2.1, huv.trans hp.2.2.1, hp.2.2.2⟩
  have hall : ∀ {p}, p ∈ T.columnPiece c r u w → p ∈ T.columnPiece c r a b := fun hp =>
    ⟨hp.1, hp.2.1, hau.trans hp.2.2.1, hp.2.2.2.trans hwb⟩
  refine ⟨fun hreg => ?_, fun ⟨p, hp, hpc⟩ => ?_⟩
  · have := (hf.1 fun p hp => hreg p (hleft hp)).comp (hg.1 fun p hp => hreg p (hright hp))
    rwa [sub_add_sub_cancel] at this
  rcases lt_or_gt_of_ne (hmid p (hall hp) hpc) with hlt | hgt
  · have := (hf.2 ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hlt.le⟩, hpc⟩).comp_isInvertibleMap
      (hg.1 fun q hq hqc => by
        obtain rfl := hone q (hall (hright hq)) p (hall hp) hqc hpc
        exact hq.2.2.1.not_gt hlt)
    rwa [add_assoc, sub_add_sub_cancel] at this
  · have := (hf.1 fun q hq hqc => by
        obtain rfl := hone q (hall (hleft hq)) p (hall hp) hqc hpc
        exact hq.2.2.2.not_gt hgt).comp_isPrimitiveMap
      (hg.2 ⟨p, ⟨hp.1, hp.2.1, hgt.le, hp.2.2.2⟩, hpc⟩)
    rwa [add_left_comm, sub_add_sub_cancel] at this

/-- A renumbering map while nothing critical takes place over the disc is one. -/
theorem isWindowKindMap_renumber {f : W.bracket ℤ hW ⟶ W'.bracket ℤ hW'}
    (hreg : ∀ p ∈ T.columnPiece c r u v, ¬ T.IsCriticalPoint p)
    (hf : VirtualTangleDiagram.IsRenumberingMap f) : T.IsWindowKindMap d c r u v f := by
  refine ⟨fun _ => ?_, fun ⟨p, hp, hpc⟩ => absurd hpc (hreg p hp)⟩
  rw [hf.signSum_eq, sub_self]
  exact hf.isInvertibleMap

/-- Where the maps of its degree have a generator such a map generates them, so that two such maps
of one degree are homotopic up to sign. -/
theorem IsWindowKindMap.isDegreeGenerator {f : W.bracket ℤ hW ⟶ W'.bracket ℤ hW'}
    (hf : T.IsWindowKindMap d c r u v f) {e : ℤ}
    (he : (∀ p ∈ T.columnPiece c r u v, ¬ T.IsCriticalPoint p) ∧ e = 0 ∨
      (∃ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p) ∧ e = d)
    {g : W.bracket ℤ hW ⟶ W'.bracket ℤ hW'}
    (hg : IsDegreeGenerator (e + (W.signSum - W'.signSum)) g) :
    IsDegreeGenerator (e + (W.signSum - W'.signSum)) f := by
  rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [zero_add] at hg ⊢
    exact (hf.1 h).isDegreeGenerator hg
  · exact (hf.2 h).isDegreeGenerator hg

/-- **Values over a column on the disc of a window** are maps of the column given by maps of the
kind. The number `d` is the degree of the critical point, if there is one. -/
theorem HasValueWithin.exists_windowKindMap {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {X Y : DrawnDiagram}
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (hψ : T.HasValueWithin P u X v Y ψ)
        (hT : T.IsFine)
    (hE : T.HasSmallValues) (hL : T.ColumnsAbsorb) (hcol : T.IsColumn c r u v)
    (hX : T.IsSliceAt u X.link) (hY : T.IsSliceAt v Y.link)
    (hone : ∀ p ∈ T.columnPiece c r u v, ∀ q ∈ T.columnPiece c r u v, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hdeg : ∀ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    (K : T.ColumnCut c r u v X.drawing Y.drawing) :
    ∃ f, T.IsWindowKindMap d c r u v f ∧ ψ = K.map f := by
  obtain ⟨δ₁, hδ₁, hinner⟩ := hcol.exists_small_inner hT
  obtain ⟨δ₂, hδ₂, hsimple⟩ := hT.exists_small_simple
  set δ := min δ₁ δ₂
  obtain ⟨φ, hφ⟩ := hE δ 0 (lt_min hδ₁ hδ₂) u v X Y hcol.lt.le (fun _ => hcol.subset) hX hY
  obtain rfl : φ = ψ := hφ.unique isLawful_formalKhTheory hE hL hψ
  have hmem : ∀ {p}, T.IsCriticalPoint p → p.2 ∈ Icc u v → p ∈ T.columnPiece c r u v :=
    fun hp hpt => hcol.mem_columnPiece hp hpt
  have hdeg' : ∀ {c' : ℝ × ℝ} {r' s' t' : ℝ} {d' : ℤ} {p : SpaceTime},
      T.IsElementaryColumn c' r' s' t' d' → T.IsCriticalPoint p → p.2 ∈ Icc s' t' →
        p.2 ∈ Icc u v → d' = d := fun {c' r' s' t' d' p} hel hp hpt hpt' => by
    rcases hel.kind with ⟨-, hI⟩ | ⟨-, hkind⟩
    · exact absurd hp (hI.regular p (hel.toIsColumn.mem_columnPiece hp hpt))
    rcases hkind p (hel.toIsColumn.mem_columnPiece hp hpt) hp with ⟨rfl, h₁⟩ | ⟨rfl, h₁, h₁'⟩ <;>
      rcases hdeg p (hmem hp hpt') hp with ⟨rfl, h₂⟩ | ⟨rfl, h₂, h₂'⟩
    exacts [rfl, (h₁.elim h₂ h₂').elim, (h₂.elim h₁ h₁').elim, rfl]
  obtain ⟨f, hf, rfl⟩ := K.exists_disc_map (P := T.IsSmallColumn δ 0) hcol hX hY
    (fun S S' f => ColumnCut.Section.IsKindMap d S S' f)
    (fun S S' S'' f g => ColumnCut.Section.IsKindMap.comp
      (fun p q hp hq hpt hqt => hone p (hmem hp hpt) q (hmem hq hqt) hp hq))
    (fun S S' f _ hgen => ColumnCut.Section.isKindMap_renumber hgen)
    (fun S S' hP hel _ K' _ ρ hρ _ cE cE' hsame hdir f hf =>
      ColumnCut.Section.isKindMap_step hT hdeg'
        (hsimple (IsSmallColumn.mono (min_le_right δ₁ δ₂) le_rfl hP)) hel K' hρ cE cE' hsame hdir
        hf)
    (fun hP hr' has htb =>
      hinner (IsSmallColumn.mono (min_le_left δ₁ δ₂) le_rfl hP) hr' has htb) hφ
  refine ⟨f, ⟨fun hreg => ?_, fun ⟨p, hp, hpc⟩ => ?_⟩, rfl⟩
  · exact hf.1 fun p hp hpt hpc => hreg p (hmem hpc hpt) hpc
  · exact hf.2 ⟨p, hpc, hp.2.2⟩

end Canon.LinkCobordism

end
