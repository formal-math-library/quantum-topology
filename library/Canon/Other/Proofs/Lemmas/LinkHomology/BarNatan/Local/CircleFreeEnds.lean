import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ThroughRuns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseKind
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn

/-!
# Elementary columns inside one are circle-free at one side

A non-degenerate critical point is not both a minimum and a maximum of the time. So, as an
elementary column has at most one critical point in its time, either no elementary column during
that time begins with a circle over its disc or none ends with one.

## Main results

* `LinkCobordism.IsNondegenerateCriticalPoint.not_isLocalMinOn_and_isLocalMaxOn`;
* `LinkCobordism.IsElementaryColumn.descending_start_or_end`;
* `LinkCobordism.ColumnCut.exists_rim_of_descending_start`,
  `LinkCobordism.ColumnCut.exists_rim_of_descending_end`: the piece at such a side has no free
  circle and all its strands reach the rim.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- Each component of a link with descending arcs over a disc leaves it. -/
theorem Link.DescendingArcs.exists_notMem {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
    (A : L.DescendingArcs c r m) (i : Fin L.numComponents) :
    ∃ u, L.shadow i u ∉ roundDisc c r := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  obtain ⟨j, rfl, -⟩ := A.cover i 0 (hne 0)
  have hd := (hasDerivAt_iff_tendsto_slope.1
    (L.hasDerivAt_sqDist_self c (A.comp j) (A.hi j))).mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨u, hu, hlt⟩ :=
    ((hd.eventually_const_lt (mul_pos two_pos (A.speed_hi j))).and self_mem_nhdsWithin).exists
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 (show A.hi j < u from hlt))] at hu
  have hdisc : L.sqDist c (A.comp j) u ≤ r ^ 2 := hne u
  linarith [A.sqDist_hi j]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}

/-- The time has not both extrema at a non-degenerate critical point. -/
theorem IsNondegenerateCriticalPoint.not_isLocalMinOn_and_isLocalMaxOn
    (hp : T.IsNondegenerateCriticalPoint p) :
    ¬ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
      IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) := by
  obtain ⟨D⟩ := T.nonempty_morseData hp
  rintro ⟨hmin, hmax⟩
  have hlim : Tendsto (fun s : ℝ => D.point (s, 0)) (𝓝[≠] 0) (𝓝[T.carrier] p) := by
    have h0 : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
      (show Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) by fun_prop).tendsto' 0 0 rfl
        |>.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (h0.eventually D.local_spec).mono fun s hs => hs.1⟩
    have hc : ContinuousAt D.point 0 :=
      D.smooth.self_of_nhds.continuousAt.prodMk (by fun_prop)
    have hz : D.point 0 = p := Prod.ext D.map_apply_zero (by simp [MorseData.point])
    have h : Tendsto (fun s : ℝ => D.point (s, 0)) (𝓝[≠] 0) (𝓝 (D.point 0)) :=
      hc.tendsto.comp h0
    rwa [hz] at h
  obtain ⟨s, ⟨hs, hs'⟩, hne⟩ :=
    (((hlim.eventually hmin).and (hlim.eventually hmax)).and self_mem_nhdsWithin).exists
  have hpos : 0 < s ^ 2 := pow_two_pos_of_ne_zero hne
  simp only [MorseData.point] at hs hs'
  rcases D.sign_σ with e | e <;> simp [e] at hs hs' <;> nlinarith

/-- During the time of an elementary column either all elementary columns begin with arcs alone
over their discs or all end with arcs alone. -/
theorem IsElementaryColumn.descending_start_or_end (h : T.IsElementaryColumn c r a b d) :
    (∀ c' r' s t d', T.IsElementaryColumn c' r' s t d' → Icc s t ⊆ Icc a b →
        T.IsSteadilyDescendingOver s c' r' 0) ∨
      ∀ c' r' s t d', T.IsElementaryColumn c' r' s t d' → Icc s t ⊆ Icc a b →
        T.IsSteadilyDescendingOver t c' r' 0 := by
  by_contra hne
  simp only [not_or, not_forall] at hne
  obtain ⟨⟨c₁, r₁, s₁, t₁, d₁, h₁, hsub₁, hs₁⟩, c₂, r₂, s₂, t₂, d₂, h₂, hsub₂, ht₂⟩ := hne
  obtain ⟨p, hp, hnd, hmax⟩ : ∃ p ∈ T.columnPiece c₁ r₁ s₁ t₁, T.IsNondegenerateCriticalPoint p ∧
      IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
    rcases h₁.kind with ⟨-, hI⟩ | ⟨hM, -⟩
    · exact absurd hI.descending_start hs₁
    obtain ⟨p, hp, hnd, -, ⟨-, h0, -⟩ | ⟨hmax, -, -⟩ | ⟨-, -, h0, -⟩⟩ := hM.exists_critical
    exacts [absurd h0 hs₁, ⟨p, hp, hnd, hmax⟩, absurd h0 hs₁]
  obtain ⟨q, hq, hndq, hmin⟩ : ∃ q ∈ T.columnPiece c₂ r₂ s₂ t₂, T.IsNondegenerateCriticalPoint q ∧
      IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier q := by
    rcases h₂.kind with ⟨-, hI⟩ | ⟨hM, -⟩
    · exact absurd hI.descending_end ht₂
    obtain ⟨q, hq, hnd, -, ⟨hmin, -, -⟩ | ⟨-, -, h0⟩ | ⟨-, -, -, h0⟩⟩ := hM.exists_critical
    exacts [⟨q, hq, hnd, hmin⟩, absurd h0 ht₂, absurd h0 ht₂]
  obtain rfl := h.critical_unique hnd.1 (hsub₁ hp.2.2) hndq.1 (hsub₂ hq.2.2)
  exact hnd.not_isLocalMinOn_and_isLocalMaxOn ⟨hmin, hmax⟩

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Over a disc that begins with descending arcs the first piece has no free circle and each of
its strands reaches the rim. -/
theorem exists_rim_of_descending_start (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (h : T.IsSteadilyDescendingOver a c r 0) :
    IsEmpty (Fin (K.tangle K.discHole).numFreeCircles) ∧
      ∀ x, ∃ o, generatedSetoid (K.tangle K.discHole).edge (K.tangle K.discHole).opposite x
        (Sum.inr o) := by
  obtain ⟨m, ⟨A⟩⟩ := h.exists_descendingArcs hX hcol.radius_pos
    (fun p hp hpt => hcol.rim_transverse p hp (hpt.symm ▸ left_mem_Icc.2 hcol.lt.le))
    (fun p hp q hq hpt => hcol.rim_injective p hp q hq (hpt.symm ▸ left_mem_Icc.2 hcol.lt.le))
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  exact ⟨hfill.isEmpty_freeCircles A.exists_notMem, hfill.exists_rim A.exists_notMem⟩

/-- Over a disc that ends with descending arcs the second piece has no free circle and each of
its strands reaches the rim. -/
theorem exists_rim_of_descending_end (hcol : T.IsColumn c r a b) (hY : T.IsSliceAt b Y.link)
    (h : T.IsSteadilyDescendingOver b c r 0) :
    IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles) ∧
      ∀ x, ∃ o, generatedSetoid (K.tangle' K.discHole).edge (K.tangle' K.discHole).opposite x
        (Sum.inr o) := by
  obtain ⟨m, ⟨A⟩⟩ := h.exists_descendingArcs hY hcol.radius_pos
    (fun p hp hpt => hcol.rim_transverse p hp (hpt.symm ▸ right_mem_Icc.2 hcol.lt.le))
    (fun p hp q hq hpt => hcol.rim_injective p hp q hq (hpt.symm ▸ right_mem_Icc.2 hcol.lt.le))
  have hfill := K.isFilling' K.discHole
  rw [K.hole_discHole.1] at hfill
  simp only [PictureHole.map] at hfill
  exact ⟨hfill.isEmpty_freeCircles A.exists_notMem, hfill.exists_rim A.exists_notMem⟩

end ColumnCut

end LinkCobordism

end Canon

end
