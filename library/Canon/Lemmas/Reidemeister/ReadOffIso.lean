/-
Signed Gauss data read off curves: change of parameter and independence of the labels.
-/
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Reidemeister.GaussCodePD
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Canon.Lemmas.Reidemeister.ReadOffPresents

/-!
# Read-off data: change of parameter and independence of the labels

The relation `Reidemeister.GaussReadOff` between closed curves in space and signed Gauss data is
stated with explicit parameters, periods and names of the crossings.  This file shows that the
data, and the oriented diagram code they give, do not depend on these choices.

## Change of parameter

An orientation preserving affine change of the parameter of every curve does not change the data
read off: `Reidemeister.GaussReadOff.comp_affine`, and, with the same change `x ↦ a + x * η` on
every curve, `Reidemeister.GaussReadOff.comp_add_mul`.  It is used to pass between a piecewise
linear curve parametrised over a grid of mesh `η` and the same curve parametrised with one unit
of parameter for each edge.

## Names of the crossings

Gauss data can be transported along a bijection of the crossings
(`Reidemeister.GaussReadOff.relabel`).  The relabellings between diagram codes that arise from
signed Gauss codes carry the directions of the strands (`Diagram.PD.IsoCarrying`), so that they
are steps of the oriented Reidemeister equivalence.

* `Reidemeister.GaussCode.isoCarrying_toPD_of_equiv`: a bijection of the crossings that respects
  signs, successors and the number of circles without passages relabels the oriented diagram
  codes;
* `Reidemeister.GaussCode.toPD_map_isoCarrying`: in particular renaming the crossings does;
* `Reidemeister.isoCarrying_toPD_gaussOfPD`: an oriented code is, with its directions, the diagram
  code of its signed Gauss code;
* `Reidemeister.GaussReadOff.isoCarrying_toPD`: two sets of Gauss data read off the same curves
  give the same oriented diagram code up to relabelling;
* `Reidemeister.exists_gaussReadOff_isoCarrying_of_presents`: every oriented code of a projection
  of a link is, with its directions, the diagram code of a Gauss code read off the link.
-/

open scoped Manifold

namespace Reidemeister

open Diagram

/-! ### Change of parameter and renaming of the crossings -/

section Transport

variable {κ : Type*}

/-- The velocity of a curve after an affine change of parameter. -/
theorem deriv_comp_mul_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (α β x : ℝ) : deriv (fun x => f (α * x + β)) x = α • deriv f (α * x + β) := by
  have h1 : (fun x => f (α * x + β)) = fun x => (fun y => f (y + β)) (α * x) := rfl
  rw [h1, deriv_comp_mul_left α (fun y => f (y + β)) x, deriv_comp_add_const]

namespace GaussReadOff

variable {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {C : Type*}
  {pt : C → Bool → κ × ℝ} {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}

/-- **Change of parameter.**  If signed Gauss data are read off the curves `γ i`, the same data
are read off the curves `x ↦ γ i (α i * x + β i)` with `α i > 0`, of periods `T i / α i`, the
parameter points of the passages being moved accordingly. -/
theorem comp_affine (h : GaussReadOff T γ pt sgn nxt loops) (α β : κ → ℝ) (hα : ∀ i, 0 < α i) :
    GaussReadOff (fun i => T i / α i) (fun i x => γ i (α i * x + β i))
      (fun c b => ((pt c b).1, ((pt c b).2 - β (pt c b).1) / α (pt c b).1)) sgn nxt loops := by
  have hval : ∀ c b, α (pt c b).1 * (((pt c b).2 - β (pt c b).1) / α (pt c b).1) + β (pt c b).1 =
      (pt c b).2 := by
    intro c b
    have := (hα (pt c b).1).ne'
    field_simp
    ring
  -- same point before and after the change of parameter
  have hsame : ∀ x y : κ × ℝ, SamePoint (fun i => T i / α i) x y ↔
      SamePoint T (x.1, α x.1 * x.2 + β x.1) (y.1, α y.1 * y.2 + β y.1) := by
    intro x y
    constructor
    · rintro ⟨h1, k, hk⟩
      refine ⟨h1, k, ?_⟩
      have := (hα x.1).ne'
      show α y.1 * y.2 + β y.1 = α x.1 * x.2 + β x.1 + k * T x.1
      rw [← h1, hk]
      field_simp
      ring
    · rintro ⟨h1, k, hk⟩
      have h1' : x.1 = y.1 := h1
      refine ⟨h1', k, ?_⟩
      have := (hα x.1).ne'
      have hk' : α x.1 * y.2 + β x.1 = α x.1 * x.2 + β x.1 + k * T x.1 := by
        rw [h1'] at hk ⊢
        exact hk
      show y.2 = x.2 + k * (T x.1 / α x.1)
      field_simp
      linarith
  have hsame' : ∀ c b c' b', SamePoint (fun i => T i / α i)
      ((pt c b).1, ((pt c b).2 - β (pt c b).1) / α (pt c b).1)
      ((pt c' b').1, ((pt c' b').2 - β (pt c' b').1) / α (pt c' b').1) ↔
      SamePoint T (pt c b) (pt c' b') := by
    intro c b c' b'
    rw [hsame]
    simp only [hval]
  have hturn : ∀ c, turn (fun i x => γ i (α i * x + β i))
      ((pt c true).1, ((pt c true).2 - β (pt c true).1) / α (pt c true).1)
      ((pt c false).1, ((pt c false).2 - β (pt c false).1) / α (pt c false).1) =
      α (pt c true).1 * α (pt c false).1 * turn γ (pt c true) (pt c false) := by
    intro c
    simp only [turn, deriv_comp_mul_add, hval, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun c => ?_, fun c => ?_, fun c b c' b' hs => h.inj c b c' b' ((hsame' c b c' b').1 hs),
    fun x y hxy hne => ?_, fun c => ?_, fun c => ?_, fun q => ?_, h.loops_eq⟩
  · have := h.shadow c
    simpa only [SameShadowAt, hval] using this
  · have := h.height c
    simpa only [hval] using this
  · obtain ⟨c, b, h1, h2⟩ := h.complete (x.1, α x.1 * x.2 + β x.1) (y.1, α y.1 * y.2 + β y.1)
      hxy (fun hs => hne ((hsame x y).2 hs))
    refine ⟨c, b, ?_, ?_⟩
    · rw [hsame]
      simpa only [hval] using h1
    · rw [hsame]
      simpa only [hval] using h2
  · rw [hturn]
    exact mul_ne_zero (mul_ne_zero (hα _).ne' (hα _).ne') (h.turn_ne c)
  · rw [hturn, h.sgn_iff c]
    have hpos : 0 < α (pt c true).1 * α (pt c false).1 := mul_pos (hα _) (hα _)
    exact (mul_pos_iff_of_pos_left hpos).symm
  · obtain ⟨h1, k, h2, h3, h4⟩ := h.next q
    set i := (pt q.1 q.2).1 with hi
    have hαi := hα i
    have h1' : (pt (nxt q).1 (nxt q).2).1 = i := h1
    refine ⟨h1, k, ?_, ?_, ?_⟩
    · show ((pt q.1 q.2).2 - β i) / α i <
        ((pt (nxt q).1 (nxt q).2).2 - β (pt (nxt q).1 (nxt q).2).1) /
          α (pt (nxt q).1 (nxt q).2).1 + k * (T i / α i)
      rw [h1', div_add' _ _ _ hαi.ne', div_lt_div_iff_of_pos_right hαi]
      have h2' : (pt q.1 q.2).2 < (pt (nxt q).1 (nxt q).2).2 + k * T i := h2
      have : k * (T i / α i) * α i = k * T i := by field_simp
      linarith
    · show ((pt (nxt q).1 (nxt q).2).2 - β (pt (nxt q).1 (nxt q).2).1) /
          α (pt (nxt q).1 (nxt q).2).1 + k * (T i / α i) ≤
        ((pt q.1 q.2).2 - β i) / α i + T i / α i
      rw [h1', div_add' _ _ _ hαi.ne', ← add_div, div_le_div_iff_of_pos_right hαi]
      have h3' : (pt (nxt q).1 (nxt q).2).2 + k * T i ≤ (pt q.1 q.2).2 + T i := h3
      have : k * (T i / α i) * α i = k * T i := by field_simp
      linarith
    · intro c l hc hcon
      have hc' : (pt c.1 c.2).1 = i := hc
      apply h4 c l hc
      have hcon1 : ((pt q.1 q.2).2 - β i) / α i <
          ((pt c.1 c.2).2 - β (pt c.1 c.2).1) / α (pt c.1 c.2).1 + l * (T i / α i) := hcon.1
      have hcon2 : ((pt c.1 c.2).2 - β (pt c.1 c.2).1) / α (pt c.1 c.2).1 + l * (T i / α i) <
          ((pt (nxt q).1 (nxt q).2).2 - β (pt (nxt q).1 (nxt q).2).1) /
            α (pt (nxt q).1 (nxt q).2).1 + k * (T i / α i) := hcon.2
      rw [hc', div_add' _ _ _ hαi.ne', div_lt_div_iff_of_pos_right hαi] at hcon1
      rw [hc', h1', div_add' _ _ _ hαi.ne', div_add' _ _ _ hαi.ne',
        div_lt_div_iff_of_pos_right hαi] at hcon2
      have e1 : l * (T i / α i) * α i = l * T i := by field_simp
      have e2 : k * (T i / α i) * α i = k * T i := by field_simp
      constructor
      · show (pt q.1 q.2).2 < (pt c.1 c.2).2 + l * T i
        linarith
      · show (pt c.1 c.2).2 + l * T i < (pt (nxt q).1 (nxt q).2).2 + k * T i
        linarith

/-- **Change of parameter, uniform form.**  If signed Gauss data are read off curves `γ i` of
period `T`, the same data are read off the curves `x ↦ γ i (a + x * η)` with `η > 0`, of period
`T / η`, the parameter `t` of a passage becoming `(t - a) / η`. -/
theorem comp_add_mul {T : ℝ} (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) (a : ℝ) {η : ℝ}
    (hη : 0 < η) :
    GaussReadOff (fun _ => T / η) (fun i x => γ i (a + x * η))
      (fun c b => ((pt c b).1, ((pt c b).2 - a) / η)) sgn nxt loops := by
  have h1 := h.comp_affine (fun _ => η) (fun _ => a) (fun _ => hη)
  have h2 : (fun (i : κ) (x : ℝ) => γ i (η * x + a)) = fun i x => γ i (a + x * η) := by
    funext i x
    rw [mul_comm, add_comm]
  rwa [h2] at h1

variable {C' : Type*}

/-- Gauss data read off a family of curves can be transported along a bijection of the sets of
crossings. -/
theorem relabel (e : C ≃ C') (h : GaussReadOff T γ pt sgn nxt loops) :
    GaussReadOff T γ (fun c' => pt (e.symm c')) (fun c' => sgn (e.symm c'))
      (fun q => (e (nxt (e.symm q.1, q.2)).1, (nxt (e.symm q.1, q.2)).2)) loops where
  shadow c := h.shadow _
  height c := h.height _
  inj c b c' b' hs := by
    obtain ⟨h1, h2⟩ := h.inj _ _ _ _ hs
    exact ⟨e.symm.injective h1, h2⟩
  complete x y hxy hne := by
    obtain ⟨c, b, h1, h2⟩ := h.complete x y hxy hne
    exact ⟨e c, b, by simpa using h1, by simpa using h2⟩
  turn_ne c := h.turn_ne _
  sgn_iff c := h.sgn_iff _
  next q := by
    obtain ⟨h1, k, h2, h3, h4⟩ := h.next (e.symm q.1, q.2)
    refine ⟨by simpa using h1, k, by simpa using h2, by simpa using h3, fun c l hc => ?_⟩
    have := h4 (e.symm c.1, c.2) l (by simpa using hc)
    simpa using this
  loops_eq := by
    rw [h.loops_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi c b => hi _ b, fun hi c b => ?_⟩)
    have := hi (e c) b
    simpa using this

end GaussReadOff

end Transport

/-! ### Relabellings of Gauss codes carry the directions -/

namespace GaussCode

variable {n n' : ℕ}

/-- A bijection of the crossings of two signed Gauss codes that respects the signs, the successor
maps and the numbers of circles without passages is a relabelling of their diagram codes which
carries the directions of the strands. -/
theorem isoCarrying_toPD_of_equiv (G : GaussCode (Fin n)) [G.Planar] (G' : GaussCode (Fin n'))
    [G'.Planar] (e : Fin n ≃ Fin n') (hs : ∀ c, G'.sgn (e c) = G.sgn c)
    (hn : ∀ q : Fin n × Bool, G'.nxt (e q.1, q.2) = (e (G.nxt q).1, (G.nxt q).2))
    (hl : G'.loops = G.loops) :
    PD.IsoCarrying G.toPD G'.toPD G.orientation.out G'.orientation.out := by
  have hout : ∀ c i, G'.dartOut (e c, i) = G.dartOut (c, i) := fun c i => by
    simp [dartOut, hs]
  have hn' : ∀ q : Fin n × Bool, G'.nxt.symm (e q.1, q.2) =
      (e (G.nxt.symm q).1, (G.nxt.symm q).2) := fun q => by
    rw [Equiv.symm_apply_eq, hn (G.nxt.symm q), Equiv.apply_symm_apply]
  refine ⟨hl.symm, e, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    change G'.edge (e c, i) = (e (G.edge (c, i)).1, (G.edge (c, i)).2)
    unfold edge
    rw [hout]
    cases G.dartOut (c, i)
    · have := hn' (c, slotUpper i)
      simp only [dartPassage, outDart, Bool.false_eq_true, if_false] at this ⊢
      rw [this, hs]
    · have := hn (c, slotUpper i)
      simp only [dartPassage, inDart, if_true] at this ⊢
      rw [this, hs]
  · rw [add_zero]
    exact (G'.toPD_isOver (e c, i)).trans (G.toPD_isOver (c, i)).symm
  · rw [add_zero]
    exact hout c i

/-- Renaming the crossings of a signed Gauss code relabels its diagram code, the directions of
the strands being carried along. -/
theorem toPD_map_isoCarrying (G : GaussCode (Fin n)) [G.Planar] (e : Fin n ≃ Fin n')
    [(G.map e).Planar] :
    PD.IsoCarrying G.toPD (G.map e).toPD G.orientation.out (G.map e).orientation.out :=
  G.isoCarrying_toPD_of_equiv (G.map e) e (fun c => by simp) (fun q => by simp) rfl

end GaussCode

/-- **An oriented diagram code is the diagram code of its signed Gauss code**, up to a rotation
of the labels of the darts at each crossing, with the directions of the strands carried along. -/
theorem isoCarrying_toPD_gaussOfPD (P : PD) (o : P.Orientation) [(gaussOfPD P o).Planar] :
    PD.IsoCarrying P (gaussOfPD P o).toPD o.out (gaussOfPD P o).orientation.out := by
  refine ⟨rfl, Equiv.refl _, slotShift P o, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · exact edge_shiftDart P o (c, i)
  · exact ((gaussOfPD P o).toPD_isOver (shiftDart P o (c, i))).trans
      (congrArg Prod.snd (dartPassage_shiftDart P o (c, i)))
  · exact dartOut_gaussOfPD P o (c, i)

namespace GaussReadOff

variable {κ : Type*} {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {n n' : ℕ}
  {pt : Fin n → Bool → κ × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
  {loops : ℕ} {pt₂ : Fin n' → Bool → κ × ℝ} {sgn₂ : Fin n' → Bool}
  {nxt₂ : Fin n' × Bool → Fin n' × Bool} {loops₂ : ℕ}

/-- Two sets of Gauss data read off the same family of periodic curves give the same diagram
code, with the same directions of the strands, up to relabelling. -/
theorem isoCarrying_toPD (hγ : ∀ i, Function.Periodic (γ i) (T i))
    (h : GaussReadOff T γ pt sgn nxt loops) (h₂ : GaussReadOff T γ pt₂ sgn₂ nxt₂ loops₂)
    [h.toGaussCode.Planar] [h₂.toGaussCode.Planar] :
    PD.IsoCarrying h.toGaussCode.toPD h₂.toGaussCode.toPD h.toGaussCode.orientation.out
      h₂.toGaussCode.orientation.out := by
  obtain ⟨e, -, hs, hn, hl⟩ := h.exists_equiv hγ h₂
  exact h.toGaussCode.isoCarrying_toPD_of_equiv h₂.toGaussCode e hs hn hl

/-- The signed Gauss code of data read off curves with the signs, successors and number of
circles of a given code is that code. -/
theorem toGaussCode_eq {C : Type*} [Finite C] {pt : C → Bool → κ × ℝ} (G : GaussCode C)
    (h : GaussReadOff T γ pt G.sgn G.nxt G.loops) : h.toGaussCode = G :=
  GaussCode.ext (Equiv.ext fun _ => rfl) rfl rfl

end GaussReadOff

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Every oriented code that presents the vertical projection `D` of a link `L` is, up to a
rotation of the labels of its darts which carries the directions of the strands, the diagram code
of a signed Gauss code read off `L`. -/
theorem exists_gaussReadOff_isoCarrying_of_presents (hP : P.Presents o D)
    (hD : D.IsProjectionOf L) :
    ∃ (G : GaussCode P.Crossing) (pt : P.Crossing → Bool → Fin k × ℝ),
      GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => L i) pt G.sgn G.nxt G.loops ∧
        ∀ [G.Planar], PD.IsoCarrying P G.toPD o.out G.orientation.out := by
  obtain ⟨comp, par, h⟩ := hP
  exact ⟨gaussOfPD P o, markPt P comp par, gaussReadOff_of_isMarking h hD,
    isoCarrying_toPD_gaussOfPD P o⟩

end Reidemeister
