/-
One monopole at each time of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryLimits
import Canon.Lemmas.MonopoleFloer.Stable.MovingMetric
import Canon.Lemmas.MonopoleFloer.Stable.MovingUniqueness
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Clusters

/-!
# One monopole at each time

The frame of a three-manifold and the perturbation of the monopole equations move along a path of
data.  A set of pairs is given whose monopoles are non-degenerate at each time and do not leave it.
If there is one monopole in it at the time zero, up to gauge transformations, then there is one at
each time, and these monopoles form a continuous path.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_monopole_path`
-/

open Filter MonopoleFloer Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- The pair `y` is a gauge transform of the pair `x` at the time `t`. -/
private def IsTransform (t : ℝ) (x y : MonopoleFloer.Field Y) : Prop :=
  ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn t) (P.datum t).field g x = y

/-- The pairs `v a` converge to `x` in all norms. -/
private def TendsTo {α : Type*} (l : Filter α) (v : α → MonopoleFloer.Field Y)
    (x : MonopoleFloer.Field Y) : Prop :=
  ∀ k, Tendsto (fun a => fieldNorm (P.datum 0).frame k (v a - x)) l (𝓝 0)

variable {P} {t₀ : ℝ} {x y w : MonopoleFloer.Field Y}

private theorem IsTransform.symm (h : P.IsTransform t₀ x y) : P.IsTransform t₀ y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (P.datum t₀).field_ne_zero hg x⟩

private theorem IsTransform.trans (h : P.IsTransform t₀ x y) (h' : P.IsTransform t₀ y w) :
    P.IsTransform t₀ x w := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := h'
  exact ⟨_, mul_mem_gaugeGroup hg hk,
    (gaugeField_gaugeField (P.datum t₀).field_ne_zero hk hg x).symm⟩

private theorem TendsTo.congr {α : Type*} {l : Filter α} {v v' : α → MonopoleFloer.Field Y}
    (h : P.TendsTo l v x) (hv : v' =ᶠ[l] v) (hxy : y = x) : P.TendsTo l v' y := fun k =>
  hxy ▸ (h k).congr' (hv.mono fun _ ha =>
    congrArg (fun w : MonopoleFloer.Field Y => fieldNorm (P.datum 0).frame k (w - x)) ha.symm)

/-- Pairs which converge are carried to pairs which converge. -/
private theorem TendsTo.transfer {α : Type*} {l : Filter α} {s t : α → ℝ} {s₀ : ℝ}
    (hs : Tendsto s l (𝓝 s₀)) (ht : Tendsto t l (𝓝 t₀)) {v : α → MonopoleFloer.Field Y}
    (hv : ∀ a, IsSmoothField (v a)) (hx : IsSmoothField x) (h : P.TendsTo l v x) :
    P.TendsTo l (fun a => P.transfer (s a) (t a) (v a)) (P.transfer s₀ t₀ x) :=
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  P.tendsto_fieldNorm_transfer (P.isLocalFrameOn 0) hs ht hv hx h

/-- Gauge transformations at converging times keep convergence. -/
private theorem TendsTo.gaugeField {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 t₀)) {v : α → MonopoleFloer.Field Y} (hv : ∀ a, IsSmoothField (v a))
    (hx : IsSmoothField x) (h : P.TendsTo l v x) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    P.TendsTo l (fun a => MonopoleFloer.gaugeField (P.isLocalFrameOn (t a)) (P.datum (t a)).field g
      (v a)) (MonopoleFloer.gaugeField (P.isLocalFrameOn t₀) (P.datum t₀).field g x) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have h0 := TendsTo.transfer (t := fun _ => 0) (t₀ := 0) ht tendsto_const_nhds hv hx h
  have h1 := TendsTo.transfer (P := P) (s := fun _ => 0) tendsto_const_nhds ht
    (fun a => isSmoothField_gaugeField hn hg (isSmoothField_transfer (hv a)))
    (isSmoothField_gaugeField hn hg (isSmoothField_transfer hx))
    fun k => tendsto_fieldNorm_gaugeField (he := P.isLocalFrameOn 0) (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero hg (fun a => isSmoothField_transfer (hv a))
        (isSmoothField_transfer hx) k (h0 k)
  simpa only [transfer_gaugeField, transfer_transfer, transfer_self] using h1

/-- **Limits of gauge transforms** at converging times are gauge transforms. -/
private theorem isTransform_of_tendsTo {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    {v v' : ℕ → MonopoleFloer.Field Y} (hv : ∀ n, IsSmoothField (v n))
    (hv' : ∀ n, IsSmoothField (v' n)) (hx : IsSmoothField x) (hy : IsSmoothField y)
    (h : P.TendsTo atTop v x) (h' : P.TendsTo atTop v' y)
    (hvv' : ∃ᶠ n in atTop, P.IsTransform (t n) (v n) (v' n)) : P.IsTransform t₀ x y := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 := TendsTo.transfer (t := fun _ => 0) ht tendsto_const_nhds hv hx h 0
  have h2 := TendsTo.transfer (t := fun _ => 0) ht tendsto_const_nhds hv' hy h' 0
  have hx' : IsSmoothField (P.transfer t₀ 0 x) := isSmoothField_transfer hx
  have hy' : IsSmoothField (P.transfer t₀ 0 y) := isSmoothField_transfer hy
  obtain ⟨g, hg, h3⟩ := exists_gaugeField_eq_of_forall_isNearPair (he := P.isLocalFrameOn 0)
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero hx' hy' fun ρ hρ => by
      obtain ⟨n, ⟨g, hg, h3⟩, h4, h5⟩ := (hvv'.and_eventually
        ((h1.eventually_le_const (half_pos hρ)).and (h2.eventually_le_const (half_pos hρ)))).exists
      have h6 : IsNearPair (P.isLocalFrameOn 0) (P.datum 0).field 0 (ρ / 2)
          (P.transfer (t n) 0 (v n)) (P.transfer t₀ 0 x) :=
        ⟨fun _ => 1, const_mem_gaugeGroup norm_one, (congrArg (fun v =>
          fieldNorm (P.frame 0) 0 (v - P.transfer t₀ 0 x)) (gaugeField_one _)).trans_le h4⟩
      have h7 : IsNearPair (P.isLocalFrameOn 0) (P.datum 0).field 0 (ρ / 2)
          (P.transfer (t n) 0 (v n)) (P.transfer t₀ 0 y) :=
        ⟨g, hg, (congrArg (fun v => fieldNorm (P.frame 0) 0 (v - P.transfer t₀ 0 y))
          ((transfer_gaugeField g).symm.trans (congrArg (P.transfer (t n) 0) h3))).trans_le h5⟩
      exact (IsNearPair.trans (he := P.isLocalFrameOn 0) (P.datum 0).contMDiff_field
        (P.datum 0).field_ne_zero h6 h7 (isSmoothField_transfer (hv n)) hx' hy').mono le_rfl
          (add_halves ρ).le
  refine ⟨g, hg, ?_⟩
  have h4 := congrArg (P.transfer 0 t₀) h3
  rwa [transfer_gaugeField, transfer_transfer, transfer_transfer, transfer_self, transfer_self]
    at h4

variable (P) in
/-- The set `L` is open and invariant under gauge transformations, the stationary pairs in it are
closed, and they are nondegenerate. -/
private structure IsBlock (L : Set (MonopoleFloer.Field Y)) : Prop where
  isOpen : ∀ x ∈ L, IsSmoothField x → ∃ k, ∃ r > 0, ∀ y, IsSmoothField y →
    fieldNorm (P.datum 0).frame k (y - x) < r → y ∈ L
  gauge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ gaugeGroup Y, ∀ x ∈ L, IsSmoothField x →
    gaugeField (P.isLocalFrameOn t) (P.datum t).field g x ∈ L
  closed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x →
      (∀ k, ∀ r > 0, ∃ y ∈ L, IsSmoothField y ∧ fieldNorm (P.datum 0).frame k (y - x) < r) → x ∈ L
  nondegenerate : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L,
    IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x →
      (P.datum t).IsNondegenerate x

variable (P) in
/-- The pair `x` in `L` is stationary at the time `t`. -/
private def IsIn (L : Set (MonopoleFloer.Field Y)) (t : ℝ) (x : MonopoleFloer.Field Y) : Prop :=
  x ∈ L ∧ IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x

variable (P) in
/-- There is one stationary pair in `L` at the time `t`, up to gauge transformations. -/
private def IsOne (L : Set (MonopoleFloer.Field Y)) (t : ℝ) : Prop :=
  ∃ x, P.IsIn L t x ∧ ∀ y, P.IsIn L t y → P.IsTransform t x y

variable (P) in
/-- The pairs `z t` at the times in `S` are stationary, belong to `L` and depend continuously on the
time. -/
private def IsPath (L : Set (MonopoleFloer.Field Y)) (S : Set ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    Prop :=
  ∀ t ∈ S, P.IsIn L t (z t) ∧ P.TendsTo (𝓝[S] t) z (z t)

variable {L : Set (MonopoleFloer.Field Y)}

private theorem IsIn.gaugeField (hL : P.IsBlock L) (ht : t₀ ∈ Icc (0 : ℝ) 1) (hx : P.IsIn L t₀ x)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    P.IsIn L t₀ (gaugeField (P.isLocalFrameOn t₀) (P.datum t₀).field g x) :=
  ⟨hL.gauge t₀ ht g hg x hx.1 hx.2.smooth, hx.2.gaugeField (P.datum t₀).isTame
    (P.datum t₀).field_ne_zero (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t₀)
      (P.datum t₀).field (P.datum t₀).contMDiff_field (P.datum t₀).field_ne_zero) hg⟩

/-- Each stationary pair in `L` belongs to a path near its time. -/
private theorem IsIn.exists_near (hL : P.IsBlock L) (ht : t₀ ∈ Icc (0 : ℝ) 1)
    (hx : P.IsIn L t₀ x) : ∃ z : ℝ → MonopoleFloer.Field Y, z t₀ = x ∧ (∀ t, IsSmoothField (z t)) ∧
      ∀ᶠ t in 𝓝 t₀, P.IsIn L t (z t) ∧ P.TendsTo (𝓝 t) z (z t) := by
  classical
  obtain ⟨w, rfl, hw⟩ := P.exists_monopole_near (hL.nondegenerate t₀ ht x hx.1 hx.2)
  let z (t : ℝ) : MonopoleFloer.Field Y := if IsSmoothField (w t) then w t else w t₀
  have hz : ∀ᶠ t in 𝓝 t₀, z t = w t := hw.mono fun t h => if_pos h.1.1.smooth
  refine ⟨z, if_pos hx.2.smooth, fun t => ?_, ?_⟩
  · dsimp only [z]
    split_ifs with h
    exacts [h, hx.2.smooth]
  · obtain ⟨k, r, hr, h1⟩ := hL.isOpen _ hx.1 hx.2.smooth
    filter_upwards [hw, hz.eventually_nhds, (hw.self_of_nhds.2 k).eventually_lt_const hr]
      with t h2 h3 h4
    exact ⟨h3.self_of_nhds.symm ▸ ⟨h1 _ h2.1.1.smooth h4, h2.1.1.toIsStationary⟩,
      TendsTo.congr h2.2 h3 h3.self_of_nhds⟩

/-- Stationary pairs in `L` subconverge up to gauge transformations. -/
private theorem exists_subseq_isIn (hL : P.IsBlock L) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (ht' : ∀ n, t n ∈ Icc (0 : ℝ) 1) {v : ℕ → MonopoleFloer.Field Y}
    (hv : ∀ n, P.IsIn L (t n) (v n)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v' : ℕ → MonopoleFloer.Field Y,
      (∀ n, P.IsTransform (t (φ n)) (v (φ n)) (v' n)) ∧ (∀ n, P.IsIn L (t (φ n)) (v' n)) ∧
        ∃ x, P.IsIn L t₀ x ∧ P.TendsTo atTop v' x := by
  obtain ⟨φ, hφ, g, hg, x, hx, h⟩ := P.exists_subseq_isStationary ht fun n => (hv n).2
  have h1 (n : ℕ) := (hv (φ n)).gaugeField hL (ht' _) (hg n)
  refine ⟨φ, hφ, _, fun n => ⟨g n, hg n, rfl⟩, h1, x,
    ⟨hL.closed t₀ (isClosed_Icc.mem_of_tendsto ht (.of_forall ht')) x hx fun k r hr => ?_, hx⟩, h⟩
  obtain ⟨n, h2⟩ := ((h k).eventually_lt_const hr).exists
  exact ⟨_, (h1 n).1, (h1 n).2.smooth, h2⟩

/-- The times with one stationary pair are open. -/
private theorem IsOne.eventually (hL : P.IsBlock L) (ht : t₀ ∈ Icc (0 : ℝ) 1) (h : P.IsOne L t₀) :
    ∀ᶠ t in 𝓝[Icc 0 1] t₀, P.IsOne L t := by
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨z, rfl, hz, h1⟩ := hx.exists_near hL ht
  by_contra h2
  obtain ⟨t, h3, h4⟩ := exists_seq_forall_of_frequently ((not_eventually.1 h2).and_eventually
    ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))
  have h5 (n : ℕ) : ∃ y, P.IsIn L (t n) y ∧ ¬ P.IsTransform (t n) (z (t n)) y := by
    have h6 := (h4 n).1
    contrapose! h6
    exact ⟨_, (h4 n).2.1.1, h6⟩
  choose y h6 h7 using h5
  have h8 := h3.mono_right nhdsWithin_le_nhds
  obtain ⟨φ, hφ, v, h9, h10, x, h11, h12⟩ := exists_subseq_isIn hL h8 (fun n => (h4 n).2.2) h6
  obtain ⟨g, hg, rfl⟩ := hu x h11
  have h13 : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) := h8.comp hφ.tendsto_atTop
  obtain ⟨n, h14⟩ := (P.eventually_exists_gaugeField_eq (hL.nondegenerate t₀ ht _ h11.1 h11.2) h13
    (fun n => ((h4 (φ n)).2.1.1.gaugeField hL (h4 (φ n)).2.2 hg).2) (fun n => (h10 n).2)
      (TendsTo.gaugeField h13 (fun n => hz _) (hz t₀)
        (fun k => (h1.self_of_nhds.2 k).comp h13) hg) h12).exists
  exact h7 (φ n) ((IsTransform.trans ⟨g, hg, rfl⟩ h14).trans (h9 n).symm)

/-- The times with one stationary pair are closed. -/
private theorem IsOne.of_frequently (hL : P.IsBlock L) (ht : t₀ ∈ Icc (0 : ℝ) 1)
    (h : ∃ᶠ t in 𝓝[Icc 0 1] t₀, P.IsOne L t) : P.IsOne L t₀ := by
  obtain ⟨t, h1, h2⟩ := exists_seq_forall_of_frequently (h.and_eventually self_mem_nhdsWithin)
  choose v hv hu using fun n => (h2 n).1
  have h3 := h1.mono_right nhdsWithin_le_nhds
  obtain ⟨φ, hφ, v', h4, h5, x, hx, h6⟩ := exists_subseq_isIn hL h3 (fun n => (h2 n).2) hv
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨z, rfl, hz, h7⟩ := hy.exists_near hL ht
  have h8 : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) := h3.comp hφ.tendsto_atTop
  exact isTransform_of_tendsTo h8 (fun n => (h5 n).2.smooth) (fun n => hz _) hx.2.smooth (hz t₀) h6
    (fun k => (h7.self_of_nhds.2 k).comp h8)
      ((h8.eventually h7).mono fun n h9 => (h4 n).symm.trans (hu _ _ h9.1)).frequently

/-- If there is one stationary pair at the time zero, then there is one at each time. -/
private theorem IsOne.forall (hL : P.IsBlock L) (h : P.IsOne L 0) (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    P.IsOne L t₀ :=
  isPreconnected_Icc.induction₂' (fun s t => P.IsOne L s → P.IsOne L t) (fun t h1 => by
    by_cases h2 : P.IsOne L t
    · exact (h2.eventually hL h1).mono fun s h3 => ⟨fun _ => h3, fun _ => h2⟩
    · exact (not_frequently.1 (mt (IsOne.of_frequently hL h1) h2)).mono fun s h3 =>
        ⟨fun h4 => (h2 h4).elim, fun h4 => (h3 h4).elim⟩)
    (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) (left_mem_Icc.2 zero_le_one) ht h

/-- Two paths on closed sets of times which agree on both sets are one path. -/
private theorem IsPath.union {S S' : Set ℝ} (hS : IsClosed S) (hS' : IsClosed S')
    {z z₁ z₂ : ℝ → MonopoleFloer.Field Y} (h₁ : P.IsPath L S z₁) (h₂ : P.IsPath L S' z₂)
    (hz₁ : EqOn z z₁ S) (hz₂ : EqOn z z₂ S') : P.IsPath L (S ∪ S') z := by
  have key {S : Set ℝ} (hS : IsClosed S) {w : ℝ → MonopoleFloer.Field Y} (h : P.IsPath L S w)
      (hw : EqOn z w S) (t : ℝ) : P.TendsTo (𝓝[S] t) z (z t) := by
    by_cases ht : t ∈ S
    · exact (h t ht).2.congr (eventually_nhdsWithin_of_forall fun s hs => hw hs) (hw ht)
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (hS.closure_eq.symm ▸ ht)]
      exact fun k => tendsto_bot
  refine fun t ht => ⟨ht.elim (fun h => hz₁ h ▸ (h₁ t h).1) fun h => hz₂ h ▸ (h₂ t h).1,
    fun k => ?_⟩
  rw [nhdsWithin_union]
  exact (key hS h₁ hz₁ t k).sup (key hS' h₂ hz₂ t k)

/-- A path up to the time `a` extends to the times which are near a time near `a`. -/
private theorem eventually_exists_isPath (hL : P.IsBlock L) (h : ∀ t ∈ Icc (0 : ℝ) 1, P.IsOne L t)
    (ht : t₀ ∈ Icc (0 : ℝ) 1) : ∀ᶠ b in 𝓝[Icc 0 1] t₀, ∀ s ∈ uIcc t₀ b, ∀ t ∈ uIcc t₀ b,
      (∃ z, z 0 = x ∧ P.IsPath L (Icc 0 s) z) → ∃ z, z 0 = x ∧ P.IsPath L (Icc 0 t) z := by
  classical
  obtain ⟨w₀, hw₀, -⟩ := h t₀ ht
  obtain ⟨w, rfl, hw, h1⟩ := hw₀.exists_near hL ht
  filter_upwards [nhdsWithin_le_nhds ((tendsto_const_nhds.uIcc tendsto_id).eventually
    h1.smallSets), self_mem_nhdsWithin] with b h2 hb s hs t ht' ⟨z, hz0, hz⟩
  have hsub : uIcc t₀ b ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset ht hb
  obtain h3 | h3 := le_total t s
  · exact ⟨z, hz0, fun r hr => ⟨(hz r ⟨hr.1, hr.2.trans h3⟩).1, fun k =>
      ((hz r ⟨hr.1, hr.2.trans h3⟩).2 k).mono_left (nhdsWithin_mono _ (Icc_subset_Icc_right h3))⟩⟩
  have hsI := hsub hs
  obtain ⟨v, hv, hu⟩ := h s hsI
  obtain ⟨g, hg, h4⟩ := (hu _ (h2 s hs).1).symm.trans (hu _ (hz s ⟨hsI.1, le_rfl⟩).1)
  refine ⟨fun r => if r ≤ s then z r else gaugeField (P.isLocalFrameOn r) (P.datum r).field g (w r),
    (if_pos hsI.1).trans hz0, ?_⟩
  rw [← Icc_union_Icc_eq_Icc hsI.1 h3]
  have h5 : Icc s t ⊆ uIcc t₀ b := ordConnected_uIcc.out hs ht'
  refine IsPath.union isClosed_Icc isClosed_Icc hz (fun r hr => ⟨(h2 r (h5 hr)).1.gaugeField hL
    (hsub (h5 hr)) hg, TendsTo.gaugeField (tendsto_id.mono_left nhdsWithin_le_nhds) hw (hw r)
      (fun k => ((h2 r (h5 hr)).2 k).mono_left nhdsWithin_le_nhds) hg⟩)
    (fun r hr => if_pos hr.2) fun r hr => ?_
  obtain h6 | h6 := hr.1.eq_or_lt
  · subst h6
    exact (if_pos le_rfl).trans h4.symm
  · exact if_neg h6.not_ge

variable (P)

/-- **One monopole at each time.** The set `L` of pairs is open and invariant under gauge
transformations, the stationary pairs in `L` at the times in `[0, 1]` are closed, and they are
nondegenerate.  If they are gauge equivalent at the time zero, then they are so at each time, and
there is a continuous path of them. -/
theorem exists_monopole_path
    (hL : ∀ x ∈ L, IsSmoothField x → ∃ k, ∃ r > 0, ∀ y, IsSmoothField y →
      fieldNorm (P.datum 0).frame k (y - x) < r → y ∈ L)
    (hgauge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ gaugeGroup Y, ∀ x ∈ L, IsSmoothField x →
      gaugeField (P.isLocalFrameOn t) (P.datum t).field g x ∈ L)
    (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x →
        (∀ k, ∀ r > 0, ∃ y ∈ L, IsSmoothField y ∧ fieldNorm (P.datum 0).frame k (y - x) < r) →
          x ∈ L)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L,
      IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x →
        (P.datum t).IsNondegenerate x)
    {x₀ : MonopoleFloer.Field Y} (hx₀ : x₀ ∈ L)
    (h₀ : IsStationary (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation x₀)
    (hu : ∀ y ∈ L, IsStationary (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation y →
      ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn 0) (P.datum 0).field g x₀ = y) :
    ∃ z : ℝ → MonopoleFloer.Field Y, z 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ L ∧ (P.datum t).IsNondegenerate (z t) ∧ ∀ y ∈ L,
        IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation y →
          ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn t) (P.datum t).field g (z t) = y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
        Tendsto (fun s => fieldNorm (P.datum 0).frame k (z s - z t)) (𝓝[Icc 0 1] t) (𝓝 0) := by
  have hL' : P.IsBlock L := ⟨hL, hgauge, hclosed, hnd⟩
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P.IsOne L t :=
    IsOne.forall hL' ⟨x₀, ⟨hx₀, h₀⟩, fun y hy => hu y hy.1 hy.2⟩ ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w, hw, -, h1⟩ := IsIn.exists_near hL' h0 ⟨hx₀, h₀⟩
  let D (t : ℝ) : Prop := ∃ z, z 0 = x₀ ∧ P.IsPath L (Icc 0 t) z
  obtain ⟨z, hz0, hz⟩ := isPreconnected_Icc.induction₂' (fun s t => D s → D t)
    (fun t ht => (eventually_exists_isPath hL' h ht).mono fun b h2 =>
      ⟨h2 _ left_mem_uIcc _ right_mem_uIcc, h2 _ right_mem_uIcc _ left_mem_uIcc⟩)
    (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) h0 (right_mem_Icc.2 zero_le_one)
    ⟨w, hw, fun t ht => by
      obtain rfl : t = 0 := ht.2.antisymm ht.1
      exact ⟨h1.self_of_nhds.1, fun k => (h1.self_of_nhds.2 k).mono_left nhdsWithin_le_nhds⟩⟩
  refine ⟨z, hz0, fun t ht => ⟨(hz t ht).1.1, hnd t ht _ (hz t ht).1.1 (hz t ht).1.2,
    fun y hy hy' => ?_⟩, fun t ht => (hz t ht).2⟩
  obtain ⟨x, -, hx⟩ := h t ht
  exact (hx _ (hz t ht).1).symm.trans (hx y ⟨hy, hy'⟩)

end FurtherProofs.MonopoleKnot.DataPath
