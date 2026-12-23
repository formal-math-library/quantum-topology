/-
The datum of a marked surface read backwards.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport

/-!
# Reading a marked surface backwards

When the orientation of a marked surface is reversed its intervals are run backwards, so the free
arcs are run backwards as well and the successor is inverted; components, windows and Euler
characteristics stay.

## Main definitions and results

* `OpenClosedTFT.BoundaryArcs.backwards`: the arc system with first and last points exchanged.
* `OpenClosedTFT.SurfaceDatum.backwards`: the datum with the inverse successor.
* `OpenClosedTFT.MarkedSurface.HasDatum.map_backwards`: transport which reverses the intervals.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

namespace BoundaryArcs

variable {F I : Type*} [TopologicalSpace F] (A : BoundaryArcs F I)

/-- The arcs run backwards. -/
def backwards : BoundaryArcs F I where
  start := A.finish
  finish := A.start
  existsUnique_start i := by simpa only [eq_comm] using A.existsUnique_finish i
  existsUnique_finish j := by simpa only [eq_comm] using A.existsUnique_start j

/-- The successor of the arcs run backwards is the inverse successor. -/
theorem backwards_succ : A.backwards.succ = A.succ.symm := by
  ext i
  rw [succ_eq_iff]
  show ConnectedComponents.mk (A.start i) = ConnectedComponents.mk (A.finish (A.succ.symm i))
  rw [A.mk_finish_eq_mk_start_succ, Equiv.apply_symm_apply]

/-- Running the arcs backwards keeps the windows. -/
def backwardsWindowEquiv : A.Window ≃ A.backwards.Window :=
  (Equiv.refl _).subtypeEquiv fun c => not_congr
    (Iff.of_eq (congrArg (c ∈ ·) A.range_mk_start.symm))

/-- A window stays the same component. -/
theorem backwardsWindowEquiv_coe (w : A.Window) : (A.backwardsWindowEquiv w).1 = w.1 :=
  rfl

end BoundaryArcs

namespace SurfaceDatum

variable {γ α : Type} (d : SurfaceDatum.{0, 0, 0} γ α)

/-- The datum read backwards: the successor is inverted. -/
abbrev backwards : SurfaceDatum.{0, 0, 0} γ α where
  Comp := d.Comp
  circ := d.circ
  intv := d.intv
  succ := d.succ.symm
  intv_succ a := by rw [← d.intv_succ (d.succ.symm a), Equiv.apply_symm_apply]
  windows := d.windows
  genus := d.genus

/-- Reading backwards keeps the Euler characteristics. -/
theorem eulerChar_backwards (p : d.Comp) : d.backwards.eulerChar p = d.eulerChar p := by
  have h : Equiv.Perm.SameCycle.setoid d.succ.symm = Equiv.Perm.SameCycle.setoid d.succ :=
    Setoid.ext fun _ _ => Equiv.Perm.sameCycle_inv
  have hc : ∀ S, cycleCount d.succ.symm S = cycleCount d.succ S := fun S => by
    unfold cycleCount
    rw [h]
  simp only [eulerChar, boundaryCount, backwards, hc]

end SurfaceDatum

namespace MarkedSurface

variable {γ α γ' α' : Type} {M : MarkedSurface γ α}

/-- **Transport with reversal.**  A homeomorphism which respects the boundary, carries marked
circles onto marked circles and marked intervals backwards onto marked intervals carries the
datum to the relabelled datum read backwards. -/
theorem HasDatum.map_backwards [Finite α] {M' : MarkedSurface γ' α'}
    {d : SurfaceDatum.{0, 0, 0} γ α} (h : M.HasDatum d) (ψ : M.carrier ≃ₜ M'.carrier)
    (σ : γ ≃ γ') (τ : α ≃ α') (hb : ∀ x, ψ x ∈ M'.edge ↔ x ∈ M.edge)
    (hcirc : ∀ c, ψ '' range (M.circleEnd c) = range (M'.circleEnd (σ c)))
    (hint : ∀ a s, ψ (M.intervalEnd a s) = M'.intervalEnd (τ a) (BordismB.intervalFlip s)) :
    M'.HasDatum (d.backwards.relabel σ τ) := by
  obtain ⟨e, A, hs, hf, hsucc, hc, hi, hp⟩ := h
  have flip0 : BordismB.intervalFlip 0 = 1 := Subtype.ext (by simp [BordismB.coe_intervalFlip])
  have flip1 : BordismB.intervalFlip 1 = 0 := Subtype.ext (by simp [BordismB.coe_intervalFlip])
  have hflip : ∀ s, BordismB.intervalFlip (BordismB.intervalFlip s) = s := fun s =>
    Subtype.ext (by simp [BordismB.coe_intervalFlip])
  have hopen : ∀ s : Icc (0 : ℝ) 1, (BordismB.intervalFlip s : ℝ) ∈ Ioo (0 : ℝ) 1 ↔
      (s : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s => by
    simp only [BordismB.coe_intervalFlip, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hfree : ∀ x, x ∈ M.free ↔ ψ x ∈ M'.free := fun x => by
    rw [mem_free_iff, mem_free_iff, hb]
    refine and_congr Iff.rfl (and_congr ⟨fun h c' z' hz => ?_, fun h c z hz => ?_⟩
      ⟨fun h a' s hs' hz => ?_, fun h a s hs' hz => ?_⟩)
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      obtain ⟨_, ⟨z, rfl⟩, hzx⟩ := (Set.ext_iff.1 (hcirc c) _).2 ⟨z', hz⟩
      exact h c z (ψ.injective hzx)
    · obtain ⟨z', hz'⟩ := (Set.ext_iff.1 (hcirc c) (ψ x)).1 ⟨_, ⟨z, rfl⟩, congrArg ψ hz⟩
      exact h _ z' hz'
    · obtain ⟨a, rfl⟩ := τ.surjective a'
      refine h a (BordismB.intervalFlip s) ((hopen s).2 hs') (ψ.injective ?_)
      rw [hint, hflip]
      exact hz
    · exact h _ _ ((hopen s).2 hs') ((hint a s).symm.trans (congrArg ψ hz))
  let φ : M.free ≃ₜ M'.free := ψ.subtype hfree
  let E := ψ.connectedComponentsEquiv
  refine ⟨e.trans E, A.backwards.map φ τ, fun a' => ?_, fun a' => ?_, ?_, fun c' z' => ?_,
    fun a' s => ?_, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show ψ (A.finish (τ.symm (τ a))) = _
    rw [τ.symm_apply_apply, hf, hint, flip1]
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show ψ (A.start (τ.symm (τ a))) = _
    rw [τ.symm_apply_apply, hs, hint, flip0]
  · rw [BoundaryArcs.map_succ, BoundaryArcs.backwards_succ, hsucc]
    rfl
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨_, ⟨z, rfl⟩, hzx⟩ :=
      (Set.ext_iff.1 (hcirc c) (M'.circleEnd (σ c) z')).2 ⟨z', rfl⟩
    show _ = E (e (d.circ (σ.symm (σ c))))
    rw [σ.symm_apply_apply, ← hc c z, ← hzx]
    exact (ψ.connectedComponentsEquiv_mk _).symm
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show _ = E (e (d.intv (τ.symm (τ a))))
    rw [τ.symm_apply_apply, ← hi a (BordismB.intervalFlip s), ← hflip s, ← hint, hflip]
    exact (ψ.connectedComponentsEquiv_mk _).symm
  · refine (hp p).1.trans (Nat.card_congr (Equiv.subtypeEquiv
      (A.backwardsWindowEquiv.trans (A.backwards.windowCongr (A.backwards.map φ τ) φ τ fun a => by
        simp [BoundaryArcs.map])) fun w => ?_))
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe w.1
    rw [Equiv.trans_apply, BoundaryArcs.windowCongr_coe, BoundaryArcs.backwardsWindowEquiv_coe, ← hx]
    exact E.injective.eq_iff.symm.trans (Iff.of_eq (congrArg (· = E (e p))
      (ψ.connectedComponentsEquiv_mk _)))
  · refine Eq.trans (Eq.trans ?_ (hp p).2)
      ((d.backwards.eulerChar_relabel σ.symm τ.symm p).trans (d.eulerChar_backwards p)).symm
    refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (ψ.subtype (q := fun y => y ∈ M'.component (E (e p))) fun x => ?_)).symm
    show ConnectedComponents.mk x = e p ↔ ConnectedComponents.mk (ψ x) = E (e p)
    rw [← ψ.connectedComponentsEquiv_mk]
    exact E.injective.eq_iff.symm

end MarkedSurface

end OpenClosedTFT
