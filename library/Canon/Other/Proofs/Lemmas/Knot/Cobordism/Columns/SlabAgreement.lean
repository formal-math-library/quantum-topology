import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Collar
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Motion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SubFamily

/-!
# Surfaces that agree in an open slab of time

Cobordisms with the same positive frames at all times of an open interval have there the same
tangent planes and general position, and so the same columns, windows of each kind, motions and
events.

## Main results

* `LinkCobordism.IsColumn.congr`, `LinkCobordism.IsIsotopyWindow.congr`,
  `LinkCobordism.IsMorseWindow.congr`;
* `LinkCobordism.ColumnMotion.congr`: the motion of one as a motion of the other;
* `LinkCobordism.IsEventTime.congr`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁} {l l' : ℝ}
  (h : ∀ p u v, p.2 ∈ Ioo l l' → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v))
include h

/-- The same points. -/
theorem mem_carrier_iff_of_slab {p : SpaceTime} (hp : p.2 ∈ Ioo l l') :
    p ∈ T'.carrier ↔ p ∈ T.carrier := by
  simp [mem_carrier_iff_exists_frame, h p _ _ hp]

/-- The same neighbourhoods within the surfaces. -/
theorem nhdsWithin_eq_of_slab {p : SpaceTime} (hp : p.2 ∈ Ioo l l') :
    𝓝[T'.carrier] p = 𝓝[T.carrier] p :=
  nhdsWithin_eq_iff_eventuallyEq.2 <| eventuallyEq_set.2 <|
    eventually_of_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp) fun _ hz =>
      mem_carrier_iff_of_slab h hz

/-- The same tangent planes. -/
theorem tangentSpan_eq_of_slab {p : SpaceTime} (hp : p.2 ∈ Ioo l l') :
    tangentSpan T'.carrier p = tangentSpan T.carrier p :=
  tangentSpan_congr (nhdsWithin_eq_of_slab h hp)

/-- The same general position. -/
theorem isGenericOver_of_slab {t : ℝ} {U : Set (ℝ × ℝ)} (ht : t ∈ Ioo l l')
    (hg : T.IsGenericOver t U) : T'.IsGenericOver t U :=
  hg.congr_of_isOpen (isOpen_Ioo.preimage continuous_snd)
    (fun z hz _ => show z.2 ∈ Ioo l l' from hz ▸ ht) fun _ hz => mem_carrier_iff_of_slab h hz

theorem isCriticalPoint_iff_of_slab {p : SpaceTime} (hp : p.2 ∈ Ioo l l') :
    T'.IsCriticalPoint p ↔ T.IsCriticalPoint p := by
  rw [IsCriticalPoint, IsCriticalPoint, tangentSpan_eq_of_slab h hp,
    mem_carrier_iff_of_slab h hp]

theorem IsNondegenerateCriticalPoint.congr {p : SpaceTime} (hp : p.2 ∈ Ioo l l')
    (hc : T.IsNondegenerateCriticalPoint p) : T'.IsNondegenerateCriticalPoint p := by
  obtain ⟨hcrit, hin, f, hf, hf0, hinj, hmem, hhess⟩ := hc
  refine ⟨(isCriticalPoint_iff_of_slab h hp).2 hcrit, hin, f, hf, hf0, hinj, ?_, hhess⟩
  filter_upwards [hmem, hf.continuousAt.preimage_mem_nhds
    (hf0.symm ▸ (isOpen_Ioo.preimage continuous_snd).mem_nhds hp)] with y hy hy'
  exact (mem_carrier_iff_of_slab h hy').2 hy

variable {c : ℝ × ℝ} {r a b : ℝ}

theorem IsSteadilyDescendingOver.congr {t : ℝ} {n : ℕ} (ht : t ∈ Ioo l l')
    (hd : T.IsSteadilyDescendingOver t c r n) : T'.IsSteadilyDescendingOver t c r n := by
  obtain ⟨m, closed, γ, hn, hγ, hs⟩ := hd
  refine ⟨m, closed, γ, hn, { hγ with cover := ?_ }, fun i s hs' => ?_⟩
  · rw [← hγ.cover]
    exact Set.ext fun x => and_congr_left fun _ => mem_carrier_iff_of_slab h (p := (x, t)) ht
  · rw [HasNoVerticalTangent, HasNoLevelTangent, tangentSpan_eq_of_slab h (p := (γ i s, t)) ht]
    exact hs i s hs'

/-- The same events. -/
theorem IsEventTime.congr {t : ℝ} (ht : t ∈ Ioo l l') (he : T.IsEventTime t) :
    T'.IsEventTime t := by
  rcases he with ⟨p, rfl, hp, hv, hone, hg⟩ | ⟨a, b, F, s, hF, hs, rfl, hev⟩
  · refine .inl ⟨p, rfl, hp.congr h ht, ?_, fun q hq hqt => hone q ?_ hqt,
      isGenericOver_of_slab h ht hg⟩
    · rw [HasNoVerticalTangent, tangentSpan_eq_of_slab h ht]
      exact hv
    · exact (mem_carrier_iff_of_slab h (hqt ▸ ht)).1 hq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (((show Continuous fun x : ℝ => a + x * (b - a)
    by fun_prop).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)))
  set η := min (δ / 2) (min s (1 - s))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min hs.1 (sub_pos.2 hs.2))
  have h₁ := (min_le_right (δ / 2) (min s (1 - s))).trans (min_le_left s (1 - s))
  have h₂ := (min_le_right (δ / 2) (min s (1 - s))).trans (min_le_right s (1 - s))
  have hα : s - η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
  have hβ : s + η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
  have hne : s - η ≠ s + η := by linarith
  have e : s - η + 1 / 2 * (s + η - (s - η)) = s := by ring
  have hsub := hF.subFamily hα hβ (by linarith)
  refine .inr ⟨_, _, F.subFamily hα hβ, 1 / 2, ⟨hsub.1, fun σ hσ => ?_⟩, by norm_num, by ring,
    ?_⟩
  · refine (isSliceAt_congr (fun p u v hp => h p u v ?_) ⟨le_rfl, le_rfl⟩).1 (hsub.2 σ hσ)
    rw [le_antisymm hp.2 hp.1, show a + (s - η) * (b - a) + σ * (a + (s + η) * (b - a) -
      (a + (s - η) * (b - a))) = a + (s + (2 * σ - 1) * η) * (b - a) by ring]
    refine hball (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hσ.1, hσ.2, min_le_left (δ / 2) (min s (1 - s))]
  · rcases hev with ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, y, z, hx⟩
    exacts [.inl ⟨x, CurveFamily.IsCuspAt.subFamily hα hβ hne (e.symm ▸ hx)⟩,
      .inr (.inl ⟨x, y, CurveFamily.IsTangencyAt.subFamily hα hβ hne (e.symm ▸ hx)⟩),
      .inr (.inr ⟨x, y, z, CurveFamily.IsTripleAt.subFamily hα hβ hne (e.symm ▸ hx)⟩)]

variable (hI : Icc a b ⊆ Ioo l l')
include hI

theorem columnPiece_eq_of_slab : T'.columnPiece c r a b = T.columnPiece c r a b :=
  Set.ext fun _ => and_congr_left fun hp => mem_carrier_iff_of_slab h (hI hp.2)

/-- The same columns. -/
theorem IsColumn.congr (hcol : T.IsColumn c r a b) : T'.IsColumn c r a b where
  radius_pos := hcol.radius_pos
  lt := hcol.lt
  subset := hcol.subset
  generic_start := isGenericOver_of_slab h (hI (left_mem_Icc.2 hcol.lt.le)) hcol.generic_start
  generic_end := isGenericOver_of_slab h (hI (right_mem_Icc.2 hcol.lt.le)) hcol.generic_end
  generic_outside τ hτ := isGenericOver_of_slab h (hI hτ) (hcol.generic_outside τ hτ)
  rim_transverse p hp hpt hr v hv := hcol.rim_transverse p
    ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) hpt hr v (tangentSpan_eq_of_slab h (hI hpt) ▸ hv)
  rim_injective p hp q hq hpt hr ht := hcol.rim_injective p
    ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) q
    ((mem_carrier_iff_of_slab h (hI (ht ▸ hpt))).1 hq) hpt hr ht

theorem IsWindow.congr (hw : T.IsWindow c r a b) : T'.IsWindow c r a b where
  radius_pos := hw.radius_pos
  lt := hw.lt
  subset := hw.subset
  regular_start p hp hpt hd hc := by
    have ht : p.2 ∈ Ioo l l' := hpt ▸ hI (left_mem_Icc.2 hw.lt.le)
    exact hw.regular_start p ((mem_carrier_iff_of_slab h ht).1 hp) hpt hd
      ((isCriticalPoint_iff_of_slab h ht).1 hc)
  regular_end p hp hpt hd hc := by
    have ht : p.2 ∈ Ioo l l' := hpt ▸ hI (right_mem_Icc.2 hw.lt.le)
    exact hw.regular_end p ((mem_carrier_iff_of_slab h ht).1 hp) hpt hd
      ((isCriticalPoint_iff_of_slab h ht).1 hc)
  rim_transverse p hp hpt hr v hv := hw.rim_transverse p
    ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) hpt hr v (tangentSpan_eq_of_slab h (hI hpt) ▸ hv)
  rim_injective p hp q hq hpt hr ht := hw.rim_injective p
    ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) q
    ((mem_carrier_iff_of_slab h (hI (ht ▸ hpt))).1 hq) hpt hr ht

/-- The same isotopy windows. -/
theorem IsIsotopyWindow.congr (hw : T.IsIsotopyWindow c r a b) : T'.IsIsotopyWindow c r a b where
  toIsWindow := hw.toIsWindow.congr h hI
  regular p hp hc := hw.regular p (columnPiece_eq_of_slab h hI ▸ hp)
    ((isCriticalPoint_iff_of_slab h (hI hp.2.2)).1 hc)
  descending_start := hw.descending_start.congr h (hI (left_mem_Icc.2 hw.lt.le))
  descending_end := hw.descending_end.congr h (hI (right_mem_Icc.2 hw.lt.le))

/-- The same Morse windows. -/
theorem IsMorseWindow.congr (hw : T.IsMorseWindow c r a b) : T'.IsMorseWindow c r a b where
  toIsWindow := hw.toIsWindow.congr h hI
  exists_critical := by
    obtain ⟨p, hp, hnd, huniq, hkind⟩ := hw.exists_critical
    have ha := hI (left_mem_Icc.2 hw.lt.le)
    have hb := hI (right_mem_Icc.2 hw.lt.le)
    refine ⟨p, columnPiece_eq_of_slab h hI ▸ hp, hnd.congr h (hI hp.2.2), fun q hq hc => ?_, ?_⟩
    · exact huniq q (columnPiece_eq_of_slab h hI ▸ hq)
        ((isCriticalPoint_iff_of_slab h (hI hq.2.2)).1 hc)
    · simp only [IsLocalMinOn, IsLocalMaxOn, nhdsWithin_eq_of_slab h (hI hp.2.2)]
      rcases hkind with ⟨hm, h₁, h₂⟩ | ⟨hm, h₁, h₂⟩ | ⟨hm, hm', h₁, h₂⟩
      exacts [.inl ⟨hm, h₁.congr h ha, h₂.congr h hb⟩,
        .inr (.inl ⟨hm, h₁.congr h ha, h₂.congr h hb⟩),
        .inr (.inr ⟨hm, hm', h₁.congr h ha, h₂.congr h hb⟩)]

/-- The motion of one of the surfaces as a motion of the other. -/
def ColumnMotion.congr {c₀ : ℝ × ℝ} {ρ : ℝ} (M : T.ColumnMotion c r c₀ ρ a b) :
    T'.ColumnMotion c r c₀ ρ a b :=
  have hmov : ∀ {P}, T'.IsMovingPart c r a b P → T.IsMovingPart c r a b P := fun hP =>
    hP.imp_right fun hg τ hτ =>
      isGenericOver_of_slab (fun p u v hp => (h p u v hp).symm) (hI hτ) (hg τ hτ)
  { M with
    field_mem := fun p hp hpt hP =>
      tangentSpan_eq_of_slab h (hI hpt) ▸
        M.field_mem p ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) hpt (hmov hP)
    eventually_flow_mem := fun p hp hpt hP => by
      filter_upwards [M.eventually_flow_mem p ((mem_carrier_iff_of_slab h (hI hpt)).1 hp) hpt
        (hmov hP)] with q hq hq' hqt σ hσ
      refine (mem_carrier_iff_of_slab h ?_).2
        (hq ((mem_carrier_iff_of_slab h (hI hqt)).1 hq') hqt σ hσ)
      rw [M.flow_time, add_sub_cancel]
      exact hI hσ }

end Canon.LinkCobordism

end
