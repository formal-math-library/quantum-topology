/-
The surface with a band disc replaced by the plate of its ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Plain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerSurgery
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastFacts

/-!
# The base beside a layer

When the ball over a band disc of a least surface is collapsed into the product above the rest of
the surface, the base of that product is the surface again, with one plate in place of the disc.
So it has the Euler characteristic of the surface, and with it all marks but those inside the
disc, for which the plate has a mark. As the surface is no sphere and, as a disc, crosses the
pattern four times, the base is no sphere and no disc with few marks.

## Main results

* `PatternedComplex.Pattern.IsBandDisc.eulerChar_eq_of_plate`.
* `PatternedComplex.Pattern.IsBandDisc.card_marked_eq`: the marked points outside the disc.
* `PatternedComplex.Pattern.IsBandDisc.eulerChar_of_plate_test`: the test of such a base.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBandDisc

variable (hA : P.IsBandDisc s A)
include hA

/-- **A band disc replaced by a polygon.** A surface with boundary that is the pattern off a band
disc and one polygon, glued where the frontier is and joining its sides at the corners of the disc,
has the Euler characteristic of the pattern. -/
theorem eulerChar_eq_of_plate {Ψ : Type*} [Finite Ψ] {b₀ b₁ b₂ : Perm Ψ}
    (hΨ : IsBorderedSurface b₀ b₁ b₂) {ι : {p // ¬ A p} → Ψ} (hι : Function.Injective ι)
    (hb₀ : ∀ p, ∀ hp : ¬ A (P.arc p.1), b₀ (ι p) = ι ⟨P.arc p.1, hp⟩)
    (hb₁ : ∀ p, ∀ hp : ¬ A (P.flipPoint p.1), b₁ (ι p) = ι ⟨P.flipPoint p.1, hp⟩)
    (hin : ∀ p, ∀ hp : ¬ A (P.gluePoint p.1), b₂ (ι p) = ι ⟨P.gluePoint p.1, hp⟩)
    (hout : ∀ p, A (P.gluePoint p.1) → b₂ (ι p) ∉ Set.range ι)
    (hfree : ∀ z ∉ Set.range ι, b₂ z = z ∨ b₂ z ∈ Set.range ι)
    (hface : ∃ z₀ ∉ Set.range ι, ∀ z ∉ Set.range ι, circleSetoid b₀ b₁ z₀ z)
    (hcorner : ∀ p q, A (P.gluePoint p.1) → A (P.gluePoint q.1) → p ≠ q →
      circleSetoid P.flipPoint (P.pieceGlue fun r => A r ∧ A (P.gluePoint r))
        (P.gluePoint p.1) (P.gluePoint q.1) → b₁ (b₂ (ι p)) = b₂ (ι q))
    (hend : ∀ p, A (P.gluePoint p.1) → ∀ w, A w → C.kind w.1 = .lake →
      circleSetoid P.flipPoint (P.pieceGlue fun r => A r ∧ A (P.gluePoint r))
        (P.gluePoint p.1) w → b₂ (b₁ (b₂ (ι p))) = b₁ (b₂ (ι p))) :
    FlagSurface.eulerChar b₀ b₁ b₂ = P.eulerChar := by
  have h := hA.isCutBandDisc
  have hcirc : ∀ u v, circleSetoid h.pieceFlip h.pieceCross u v ↔
      circleSetoid P.flipPoint (P.pieceGlue fun r => A r ∧ A (P.gluePoint r)) u.1 v.1 :=
    fun u v => by
      rw [show circleSetoid h.pieceFlip h.pieceCross =
        (circleSetoid P.flipPoint (P.pieceGlue fun r => A r ∧ A (P.gluePoint r))).comap
          Subtype.val from FlagMove.circleSetoid_subtypePerm _ h.gluePerm_mem_iff]
      rfl
  refine (IsBorderedSurface.eulerChar_eq_of_polygon P.isBorderedSurface hΨ
    h.isBorderedSurface_piece (fun _ => rfl) (fun _ => rfl)
    (fun x hx => by rw [h.coe_pieceCross, pieceGlue, if_pos ⟨x.2, hx⟩])
    (fun x hx => Subtype.ext (by rw [h.coe_pieceCross, pieceGlue, if_neg fun e => hx e.2]))
    h.eulerChar_piece hι hb₀ hb₁ hin hout hfree hface
    (fun p q hp hq hne e => hcorner p q hp hq hne ((hcirc _ _).1 e))
    fun p hp w e hw => hend p hp w.1 w.2 ?_ ((hcirc _ _).1 e)).trans rfl
  cases hk : C.kind w.1.1 with
  | glued =>
    exact absurd ((P.fst_gluePoint w.1).symm.trans (congrArg Sigma.fst hw))
      ((C.glue_ne_iff _).2 hk)
  | lake => rfl
  | cap =>
    have := P.count_eq_zero_of_cap w.1.1 hk
    have := w.1.2.2
    omega

/-- **The marked points outside a band disc** are all but two for each inner mark. -/
theorem card_marked_eq (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧
      C.kind (C.flip d) = .lake) :
    2 * P.crossings ≤ Nat.card {p // ¬ A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} +
      2 * P.innerMarks A := by
  classical
  have hall : Nat.card {p : Point P.count // C.kind p.1 = .lake ∧ C.mark p.1 = true} =
      2 * P.crossings := by
    rw [P.two_mul_crossings, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun p : Point P.count => C.kind p.1 = .lake ∧ C.mark p.1 = true) =
        (Finset.univ.filter fun d => C.mark d = true ∧ C.kind d = .lake).sigma
          fun _ => Finset.univ by
        ext ⟨d, i⟩
        simp [and_comm]]
    simp
  -- a marked point of the disc is inner
  have hinner : ∀ p : Point P.count, A p → C.mark p.1 = true → P.IsInner A p := by
    intro p hp hm q hq
    have hfix : ∀ r : Point P.count, C.mark r.1 = true → P.gluePoint r = r := fun r hr =>
      P.gluePoint_eq_self (by rw [(hseam _ hr).1]; decide)
    have hmf : ∀ r : Point P.count, C.mark (P.flipPoint r).1 = C.mark r.1 := fun r => by
      rw [fst_flipPoint, C.mark_flip]
    let T : Point P.count → Prop := fun r => A r ∧ C.mark r.1 = true
    have tf : ∀ r, T r → T (P.flipPoint r) := fun r hr =>
      ⟨(hA.flip r).2 hr.1, (hmf r).trans hr.2⟩
    have tg : ∀ r, T r → T (P.gluePoint r) := fun r hr => (hfix r hr.2).symm ▸ hr
    exact (Eq.mp (show T p = T q from circleSetoid_le (r := Setoid.ker T)
      (fun r => propext ⟨tf r, fun h => P.flipPoint_flipPoint r ▸ tf _ h⟩)
      (fun r => propext ⟨tg r, fun h => P.gluePoint_gluePoint r ▸ tg _ h⟩) hq) ⟨hp, hm⟩).1
  have hsplit : Nat.card {p : Point P.count // C.kind p.1 = .lake ∧ C.mark p.1 = true} =
      Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p} +
        Nat.card {p // ¬ A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun p : Point P.count =>
      C.kind p.1 = .lake ∧ C.mark p.1 = true) (p := A), Finset.filter_filter,
      Finset.filter_filter]
    refine congrArg₂ (fun a b : Finset (Point P.count) => a.card + b.card)
      (Finset.filter_congr fun p _ => ?_) (Finset.filter_congr fun p _ => and_comm)
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2, hinner p h.2 h.1.2⟩, fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.1⟩⟩
  have heven : Even (Nat.card
      {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p}) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.even_card_of_involution _ P.flipPoint (fun p hp => ?_)
      (fun p _ => P.flipPoint_flipPoint p) fun p _ => P.flipPoint_ne p
    obtain ⟨-, hA', hk, hm, -⟩ := Finset.mem_filter.1 hp
    have hm' : C.mark (P.flipPoint p).1 = true := by rw [fst_flipPoint, C.mark_flip, hm]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hA.flip p).2 hA', (hseam _ hm').1, hm',
      hinner _ ((hA.flip p).2 hA') hm'⟩
  obtain ⟨n, hn⟩ := heven
  rw [innerMarks]
  omega

/-- **The test of the base with the plate**: with the Euler characteristic of a least surface and
marks for all its crossings it is no sphere and no disc with few marks. -/
theorem eulerChar_of_plate_test (hG : C.IsGoodStage) (hP : P.IsLeastSurface) {χ : ℤ} {m : ℕ}
    (hχ : χ = P.eulerChar)
    (hm : Nat.card {p // ¬ A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} +
      2 * P.innerMarks A ≤ m) : χ ≤ 0 ∨ (χ = 1 ∧ 8 ≤ m) := by
  obtain ⟨p₀, hp₀⟩ := hP.exists_lake_point hG
  have hle : P.eulerChar ≤ 1 := P.isBorderedSurface.eulerChar_le_one hP.isConnected.flags
    (φ₀ := p₀) (P.gluePoint_eq_self (by rw [hp₀]; decide))
  rcases hle.lt_or_eq with hlt | heq
  · exact .inl (by omega)
  have := hP.four_le_crossings_of_isDisc hG ⟨hP.isConnected, heq, p₀, hp₀⟩
  have := hA.card_marked_eq hG.marksOnSeams
  exact .inr ⟨hχ.trans heq, by omega⟩

end IsBandDisc

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
