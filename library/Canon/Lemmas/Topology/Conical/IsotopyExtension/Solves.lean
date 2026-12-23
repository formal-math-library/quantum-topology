/-
Extending isotopies to moves: formal properties.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.PartialFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extensions of isotopies by moves

A move is a partial family defined everywhere.  An isotopy over `E` is a partial family over
`ℝ × E` which starts at the identity.  A move solves an isotopy on `C` inside `W`, fixing `A`, if
it is the end of the isotopy near `C`, the identity outside `W` and near `A`, and trivial on the
fibres where the isotopy is.  A flow does so at every time in the unit interval.  Solutions of
parts glue: the second part is solved for the isotopy left over by a flow of the first, fixing
the first part as well.

## Main definitions

* `Topology.PartialFamily.IsMove`, `StartsAtId`, `FixedNear`, `TrivialAt`, `TracksIn`.
* `Topology.PartialFamily.clamp H`: the isotopy `H` with the time bent into the unit interval.
* `Topology.PartialFamily.Solves`, `Topology.PartialFamily.Flows`.
* `Topology.IsotopyExtensionIn Y O`: all isotopies with tracks inside open sets over `O` extend.

## Main results

* `Topology.IsotopyExtensionIn.exists_flows`: extensions can be made at all times at once.
* `Topology.PartialFamily.Solves.union`: solutions of two parts glue.
-/

open Set Filter

noncomputable section

namespace Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Y : ConicallySmoothStratifiedSpace}

namespace PartialFamily

/-- A move is a family of automorphisms: it is defined everywhere and onto. -/
def IsMove (Ψ : PartialFamily E Y) : Prop :=
  Ψ.source = univ ∧ Ψ.target = univ

theorem isMove_refl : (PartialFamily.refl E Y).IsMove := ⟨rfl, rfl⟩

namespace IsMove

variable {Φ Ψ : PartialFamily E Y}

theorem mem_source (h : Ψ.IsMove) (z : E × Y.carrier) : z ∈ Ψ.source := h.1 ▸ mem_univ z

theorem mem_target (h : Ψ.IsMove) (z : E × Y.carrier) : z ∈ Ψ.target := h.2 ▸ mem_univ z

protected theorem symm (h : Ψ.IsMove) : Ψ.symm.IsMove := ⟨h.2, h.1⟩

protected theorem trans (hΦ : Φ.IsMove) (hΨ : Ψ.IsMove) : (Φ.trans Ψ).IsMove :=
  ⟨eq_univ_of_forall fun z => mem_trans_source.2 ⟨hΦ.mem_source z, hΨ.mem_source _⟩,
    eq_univ_of_forall fun z =>
      (mem_trans_source (G := Ψ.symm) (H := Φ.symm)).2 ⟨hΨ.mem_target z, hΦ.mem_target _⟩⟩

protected theorem pullback (h : Ψ.IsMove) {A : E' → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    (Ψ.pullback A hA).IsMove :=
  ⟨eq_univ_of_forall fun _ => h.mem_source _, eq_univ_of_forall fun _ => h.mem_target _⟩

theorem symm_fn_fn (h : Ψ.IsMove) (z : E × Y.carrier) : Ψ.symm.fn (z.1, Ψ.fn z) = z.2 :=
  Ψ.symm_fn_fn (h.mem_source z)

theorem fn_symm_fn (h : Ψ.IsMove) (z : E × Y.carrier) : Ψ.fn (z.1, Ψ.symm.fn z) = z.2 :=
  Ψ.fn_symm_fn (h.mem_target z)

theorem symm_fn_eq_self (h : Ψ.IsMove) {z : E × Y.carrier} (hz : Ψ.fn z = z.2) :
    Ψ.symm.fn z = z.2 := by
  conv_lhs => rw [show z = (z.1, Ψ.fn z) from Prod.ext rfl hz.symm]
  exact h.symm_fn_fn z

theorem continuous_fn (h : Ψ.IsMove) : Continuous Ψ.fn :=
  continuousOn_univ.1 (h.1 ▸ Ψ.continuousOn_fn)

/-- A move which is the identity outside a set keeps the set. -/
theorem mk_fn_mem_iff (h : Ψ.IsMove) {W : Set (E × Y.carrier)}
    (hW : ∀ z, z ∉ W → Ψ.fn z = z.2) (z : E × Y.carrier) : (z.1, Ψ.fn z) ∈ W ↔ z ∈ W := by
  constructor
  · intro h1
    by_contra h2
    exact h2 (by rwa [hW z h2] at h1)
  · intro h1
    by_contra h2
    have h3 := hW _ h2
    have h4 := Ψ.eq_of_fn_eq (h.mem_source (z.1, Ψ.fn z)) (h.mem_source (z.1, z.2)) h3
    exact h2 (by rw [h4]; exact h1)

end IsMove

/-- The family over `ℝ × E` starts at the identity. -/
def StartsAtId (H : PartialFamily (ℝ × E) Y) : Prop :=
  ∀ e y, ((0, e), y) ∈ H.source → H.fn ((0, e), y) = y

/-- The isotopy is defined and stands still at all times near the points of `A`. -/
def FixedNear (H : PartialFamily (ℝ × E) Y) (A : Set (E × Y.carrier)) : Prop :=
  ∀ z ∈ A, ∀ᶠ w in 𝓝 z, ∀ τ : ℝ, ((τ, w.1), w.2) ∈ H.source ∧ H.fn ((τ, w.1), w.2) = w.2

/-- The isotopy does not move the fibre over `e`, at any time. -/
def TrivialAt (H : PartialFamily (ℝ × E) Y) (e : E) : Prop :=
  ∀ (τ : ℝ) (y : Y.carrier), ((τ, e), y) ∈ H.source → H.fn ((τ, e), y) = y

/-- Up to time one the tracks of the points of `C` are defined and stay in `W`. -/
def TracksIn (H : PartialFamily (ℝ × E) Y) (C W : Set (E × Y.carrier)) : Prop :=
  ∀ z ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((τ, z.1), z.2) ∈ H.source ∧ (z.1, H.fn ((τ, z.1), z.2)) ∈ W

theorem FixedNear.mono {H : PartialFamily (ℝ × E) Y} {A A' : Set (E × Y.carrier)}
    (h : H.FixedNear A) (hA : A' ⊆ A) : H.FixedNear A' :=
  fun z hz => h z (hA hz)

theorem fixedNear_empty (H : PartialFamily (ℝ × E) Y) : H.FixedNear ∅ := fun _ hz => hz.elim

/-- The move `Ψ` solves the isotopy `H` on `C` inside `W`, fixing `A`: it is the end of `H` near
`C`, the identity outside `W` and near `A`, and keeps the fibres which the isotopy does not
move. -/
structure Solves (H : PartialFamily (ℝ × E) Y) (Ψ : PartialFamily E Y)
    (C W A : Set (E × Y.carrier)) : Prop where
  isMove : Ψ.IsMove
  exact_near : ∀ z ∈ C, ∀ᶠ w in 𝓝 z,
    ((1, w.1), w.2) ∈ H.source ∧ Ψ.fn w = H.fn ((1, w.1), w.2)
  eq_self : ∀ z, z ∉ W → Ψ.fn z = z.2
  fixed : ∀ z ∈ A, ∀ᶠ w in 𝓝 z, Ψ.fn w = w.2
  trivial : ∀ e, H.TrivialAt e → ∀ y, Ψ.fn (e, y) = y

/-- The move `Φ` over `ℝ × E` solves the isotopy `H` on `C` inside `W`, fixing `A`, at all times
in the unit interval, starting from the identity. -/
structure Flows (H Φ : PartialFamily (ℝ × E) Y) (C W A : Set (E × Y.carrier)) : Prop where
  isMove : Φ.IsMove
  startsAtId : Φ.StartsAtId
  exact_near : ∀ z ∈ C, ∀ᶠ w in 𝓝 z, ∀ σ ∈ Icc (0 : ℝ) 1,
    ((σ, w.1), w.2) ∈ H.source ∧ Φ.fn ((σ, w.1), w.2) = H.fn ((σ, w.1), w.2)
  eq_self : ∀ (σ : ℝ) z, z ∉ W → Φ.fn ((σ, z.1), z.2) = z.2
  fixed : ∀ (σ : ℝ), ∀ z ∈ A, ∀ᶠ p in 𝓝 ((σ, z.1), z.2), Φ.fn p = p.2
  trivial : ∀ e, H.TrivialAt e → Φ.TrivialAt e

theorem Solves.mono {H : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C C' W W' A A' : Set (E × Y.carrier)} (h : H.Solves Ψ C W A) (hC : C' ⊆ C) (hW : W ⊆ W')
    (hA : A' ⊆ A) : H.Solves Ψ C' W' A' :=
  ⟨h.isMove, fun z hz => h.exact_near z (hC hz), fun z hz => h.eq_self z fun h' => hz (hW h'),
    fun z hz => h.fixed z (hA hz), h.trivial⟩

/-- Solutions exist for the empty set. -/
theorem solves_empty (H : PartialFamily (ℝ × E) Y) (W A : Set (E × Y.carrier)) :
    H.Solves (PartialFamily.refl E Y) ∅ W A :=
  ⟨isMove_refl, fun _ h => h.elim, fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ _ => rfl⟩

/-- The inclusion of a time. -/
theorem contDiff_atTime (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun e : E => (σ, e) :=
  contDiff_const.prodMk contDiff_id

/-- The map which multiplies the outer and the inner time. -/
theorem contDiff_mulTime : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × E => (p.1 * p.2.1, p.2.2) :=
  (contDiff_fst.mul contDiff_snd.fst).prodMk contDiff_snd.snd

theorem Flows.solves {H Φ : PartialFamily (ℝ × E) Y} {C W A : Set (E × Y.carrier)}
    (h : H.Flows Φ C W A) :
    H.Solves (Φ.pullback (fun e => (1, e)) (contDiff_atTime 1)) C W A where
  isMove := h.isMove.pullback _
  exact_near z hz := (h.exact_near z hz).mono fun _ hw => hw 1 (right_mem_Icc.2 zero_le_one)
  eq_self := h.eq_self 1
  fixed z hz := ((by fun_prop : Continuous fun w : E × Y.carrier => (((1 : ℝ), w.1), w.2)).tendsto'
    z ((1, z.1), z.2) rfl).eventually (h.fixed 1 z hz)
  trivial e he y := h.trivial e he 1 y (h.isMove.mem_source _)

/-- The isotopy with the time bent into the unit interval, keeping the times zero and one. -/
def clamp (H : PartialFamily (ℝ × E) Y) : PartialFamily (ℝ × E) Y :=
  H.pullback (fun p => (Real.smoothTransition p.1, p.2))
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

@[simp] theorem clamp_fn (H : PartialFamily (ℝ × E) Y) (w : (ℝ × E) × Y.carrier) :
    H.clamp.fn w = H.fn ((Real.smoothTransition w.1.1, w.1.2), w.2) := rfl

@[simp] theorem mem_clamp_source (H : PartialFamily (ℝ × E) Y) {w : (ℝ × E) × Y.carrier} :
    w ∈ H.clamp.source ↔ ((Real.smoothTransition w.1.1, w.1.2), w.2) ∈ H.source := Iff.rfl

theorem StartsAtId.clamp {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) :
    H.clamp.StartsAtId := fun e y hy => by
  simp only [mem_clamp_source, clamp_fn, Real.smoothTransition.zero] at hy ⊢
  exact hH e y hy

theorem TrivialAt.clamp {H : PartialFamily (ℝ × E) Y} {e : E} (h : H.TrivialAt e) :
    H.clamp.TrivialAt e := fun _ y hy => h _ y hy

/-- The isotopy left over by a flow. -/
theorem StartsAtId.trans_symm {H Φ : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId)
    (hΦ : Φ.StartsAtId) (hm : Φ.IsMove) : (H.trans Φ.symm).StartsAtId := fun e y hy => by
  have hy' := (mem_trans_source.1 hy).1
  rw [fn_trans hy', hH e y hy']
  exact hm.symm_fn_eq_self (z := ((0, e), y)) (hΦ e y (hm.mem_source _))

/-- The isotopy left over by a flow, with bent time, stands still near where the flow is exact
and where both stand still. -/
theorem Flows.fixedNear_remainder {H Φ : PartialFamily (ℝ × E) Y} {C W A : Set (E × Y.carrier)}
    (h : H.Flows Φ C W A) (hA : H.FixedNear A) : (H.trans Φ.symm).clamp.FixedNear (A ∪ C) := by
  intro z hz
  suffices hev : ∀ᶠ w in 𝓝 z, ∀ σ ∈ Icc (0 : ℝ) 1,
      ((σ, w.1), w.2) ∈ H.source ∧ Φ.fn ((σ, w.1), w.2) = H.fn ((σ, w.1), w.2) by
    refine hev.mono fun w hw τ => ?_
    obtain ⟨hs, he⟩ := hw _ ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    refine ⟨mem_trans_source.2 ⟨hs, h.isMove.mem_target _⟩, ?_⟩
    rw [clamp_fn, fn_trans hs, ← he]
    exact h.isMove.symm_fn_fn ((Real.smoothTransition τ, w.1), w.2)
  rcases hz with hz | hz
  · refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
    have hc : Tendsto (fun q : (E × Y.carrier) × ℝ => ((q.2, q.1.1), q.1.2)) (𝓝 (z, σ))
        (𝓝 ((σ, z.1), z.2)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    filter_upwards [hc.eventually (h.fixed σ z hz),
      (continuous_fst.tendsto (z, σ)).eventually (hA z hz)] with q hq hq'
    exact ⟨(hq' q.2).1, hq.trans (hq' q.2).2.symm⟩
  · exact h.exact_near z hz

/-- Solving only depends on the end of the isotopy and on the fibres which it moves. -/
theorem Solves.of_endTime {G H : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C W A : Set (E × Y.carrier)} (h : G.Solves Ψ C W A)
    (hs : ∀ w : E × Y.carrier, ((1, w.1), w.2) ∈ G.source → ((1, w.1), w.2) ∈ H.source ∧
      H.fn ((1, w.1), w.2) = G.fn ((1, w.1), w.2))
    (ht : ∀ e, H.TrivialAt e → G.TrivialAt e) : H.Solves Ψ C W A where
  isMove := h.isMove
  exact_near z hz := (h.exact_near z hz).mono fun w hw =>
    ⟨(hs w hw.1).1, hw.2.trans (hs w hw.1).2.symm⟩
  eq_self := h.eq_self
  fixed := h.fixed
  trivial e he := h.trivial e (ht e he)

/-- **Solutions of two parts glue**: the second part is solved for the isotopy left over by a
flow of the first, fixing the first part as well. -/
theorem Solves.union {H Φ : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C₁ C₂ W A : Set (E × Y.carrier)} (h₁ : H.Flows Φ C₁ W A)
    (h₂ : (H.trans Φ.symm).Solves Ψ C₂ W (A ∪ C₁)) :
    H.Solves (Ψ.trans (Φ.pullback (fun e => (1, e)) (contDiff_atTime 1))) (C₁ ∪ C₂) W A := by
  have hfn : ∀ w : E × Y.carrier,
      (Ψ.trans (Φ.pullback (fun e => (1, e)) (contDiff_atTime 1))).fn w =
        Φ.fn ((1, w.1), Ψ.fn w) :=
    fun w => (fn_trans (h₂.isMove.mem_source w)).trans rfl
  refine ⟨h₂.isMove.trans (h₁.isMove.pullback _), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun e he y => ?_⟩
  · rcases hz with hz | hz
    · filter_upwards [h₁.exact_near z hz, h₂.fixed z (Or.inr hz)] with w hw hw'
      rw [hfn, hw']
      exact hw 1 (right_mem_Icc.2 zero_le_one)
    · filter_upwards [h₂.exact_near z hz] with w ⟨hs, he⟩
      have hs' := (mem_trans_source.1 hs).1
      refine ⟨hs', ?_⟩
      rw [hfn, he, fn_trans hs']
      exact h₁.isMove.fn_symm_fn ((1, w.1), H.fn ((1, w.1), w.2))
  · rw [hfn, h₂.eq_self z hz]
    exact h₁.eq_self 1 z hz
  · filter_upwards [h₂.fixed z (Or.inl hz), h₁.solves.fixed z hz] with w hw hw'
    rw [hfn, hw]
    exact hw'
  · have hT : (H.trans Φ.symm).TrivialAt e := fun τ y hy => by
      have hy' := (mem_trans_source.1 hy).1
      rw [fn_trans hy', he τ y hy']
      exact h₁.isMove.symm_fn_eq_self (z := ((τ, e), y))
        (h₁.trivial e he τ y (h₁.isMove.mem_source _))
    rw [hfn, h₂.trivial e hT y]
    exact h₁.trivial e he 1 y (h₁.isMove.mem_source _)

end PartialFamily

open PartialFamily

/-- All isotopies with tracks in open sets over `O` extend to moves supported in those sets,
which fix any closed set near which the isotopy stands still. -/
def IsotopyExtensionIn (Y : ConicallySmoothStratifiedSpace) (O : Set Y.carrier) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : PartialFamily (ℝ × E) Y) (C W A : Set (E × Y.carrier)),
    H.StartsAtId → IsCompact C → IsOpen W → W ⊆ univ ×ˢ O → IsClosed A → H.FixedNear A →
      H.TracksIn C W → ∃ Ψ, H.Solves Ψ C W A

theorem isotopyExtensionIn_empty : IsotopyExtensionIn Y ∅ := by
  intro E _ _ _ H C W A _ _ _ hW _ _ htr
  refine ⟨_, (solves_empty H W A).mono (fun z hz => ?_) subset_rfl subset_rfl⟩
  exact ((hW (htr z hz 0 (left_mem_Icc.2 zero_le_one)).2).2).elim

/-- The set of points in the source of an isotopy at time zero. -/
abbrev PartialFamily.sourceAtZero (H : PartialFamily (ℝ × E) Y) : Set (E × Y.carrier) :=
  (fun z => ((0, z.1), z.2)) ⁻¹' H.source

theorem PartialFamily.isOpen_sourceAtZero (H : PartialFamily (ℝ × E) Y) :
    IsOpen H.sourceAtZero :=
  H.open_source.preimage (by fun_prop)

/-- The isotopy with the outer time multiplied by an inner one, which becomes a parameter. -/
def PartialFamily.mulTime (H : PartialFamily (ℝ × E) Y) : PartialFamily (ℝ × ℝ × E) Y :=
  H.pullback (fun p => (p.1 * p.2.1, p.2.2)) contDiff_mulTime

/-- A set of points repeated at every time in the unit interval. -/
def timeProd (C : Set (E × Y.carrier)) : Set ((ℝ × E) × Y.carrier) :=
  (fun q : ℝ × (E × Y.carrier) => ((q.1, q.2.1), q.2.2)) '' Icc (0 : ℝ) 1 ×ˢ C

theorem isCompact_timeProd {C : Set (E × Y.carrier)} (hC : IsCompact C) :
    IsCompact (timeProd C) :=
  (isCompact_Icc.prod hC).image (by fun_prop)

theorem PartialFamily.StartsAtId.mulTime {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) :
    H.mulTime.StartsAtId := fun p y hy => by
  simp only [PartialFamily.mulTime, mem_pullback_source, pullback_fn, zero_mul] at hy ⊢
  exact hH _ _ hy

theorem PartialFamily.FixedNear.mulTime {H : PartialFamily (ℝ × E) Y} {A : Set (E × Y.carrier)}
    (h : H.FixedNear A) : H.mulTime.FixedNear ((fun w => (w.1.2, w.2)) ⁻¹' A) := fun z hz =>
  (((by fun_prop : Continuous fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)).tendsto z).eventually
    (h _ hz)).mono fun w hw τ => hw (τ * w.1.1)

/-- A solution with the inner time as a parameter gives a flow. -/
theorem PartialFamily.Solves.flows {H Φ : PartialFamily (ℝ × E) Y}
    {C W A : Set (E × Y.carrier)} (hH : H.StartsAtId)
    (hΦ : H.mulTime.Solves Φ (timeProd C) ((fun w => (w.1.2, w.2)) ⁻¹' W)
      ((fun w => (w.1.2, w.2)) ⁻¹' A)) :
    H.Flows Φ C W A := by
  refine ⟨hΦ.isMove, fun e y _ => hΦ.trivial (0, e) (fun τ y hy => ?_) y, fun z hz => ?_,
    fun σ z hz => hΦ.eq_self ((σ, z.1), z.2) hz, fun σ z hz => hΦ.fixed ((σ, z.1), z.2) hz,
    fun e he τ y _ => hΦ.trivial (τ, e) (fun τ' y' hy' => he _ _ hy') y⟩
  · simp only [PartialFamily.mulTime, mem_pullback_source, pullback_fn, mul_zero] at hy ⊢
    exact hH _ _ hy
  · refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => ?_
    have hc : Tendsto (fun q : (E × Y.carrier) × ℝ => ((q.2, q.1.1), q.1.2)) (𝓝 (z, σ))
        (𝓝 ((σ, z.1), z.2)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    refine (hc.eventually (hΦ.exact_near _ ⟨(σ, z), ⟨hσ, hz⟩, rfl⟩)).mono fun q hq => ?_
    simpa [PartialFamily.mulTime, mem_pullback_source] using hq

/-- Extensions can be made at all times at once. -/
theorem IsotopyExtensionIn.exists_flows [FiniteDimensional ℝ E] {O : Set Y.carrier}
    (hO : IsotopyExtensionIn Y O) {H : PartialFamily (ℝ × E) Y} {C W A : Set (E × Y.carrier)}
    (hH : H.StartsAtId) (hC : IsCompact C) (hW : IsOpen W) (hWO : W ⊆ univ ×ˢ O)
    (hA : IsClosed A) (hHA : H.FixedNear A) (htr : H.TracksIn C W) :
    ∃ Φ, H.Flows Φ C W A := by
  obtain ⟨Φ, hΦ⟩ := hO (ℝ × E) H.mulTime (timeProd C) ((fun w => (w.1.2, w.2)) ⁻¹' W)
    ((fun w => (w.1.2, w.2)) ⁻¹' A)
    hH.mulTime (isCompact_timeProd hC) (hW.preimage (by fun_prop))
    (fun w hw => ⟨trivial, (hWO hw).2⟩) (hA.preimage (by fun_prop)) hHA.mulTime (by
      rintro _ ⟨⟨σ, z⟩, ⟨hσ, hz⟩, rfl⟩ τ hτ
      exact htr z hz _ ⟨mul_nonneg hτ.1 hσ.1, mul_le_one₀ hτ.2 hσ.1 hσ.2⟩)
  exact ⟨Φ, hΦ.flows hH⟩

end Topology
