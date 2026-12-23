/-
The chords of a regluing seen from both tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.RegionPotential
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Pairing
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Order

/-!
# Values on the chords of a regluing

Twins commute with the change of the face.  Values at the points, with equal sums along a chord
and along the same chord seen from the other tetrahedron, give values on the intervals, one on
each chord, with the same differences across the changes of the tetrahedron.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.sheetSeg`: an interval in the other tetrahedron.

## Main results

* `NormalSurfaces.Haken.Naming.twin_sideFlip`: twins in the other face.
* `NormalSurfaces.Haken.Naming.Regluing.exists_chordValue`: the values on the intervals.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- **Twins commute with the change of the face.** -/
theorem twin_sideFlip {φ : CellFlag x} {j : ℕ} (hc : CrossesSide φ N.piece N.point j) :
    CrossesSide (N.twin (φ, j)).1 N.piece N.point (N.twin (φ, j)).2 ∧
      N.twin (φ.sideFlip, traceHeight φ (N.total φ) j) = ((N.twin (φ, j)).1.sideFlip,
        traceHeight (N.twin (φ, j)).1 (N.total (N.twin (φ, j)).1) (N.twin (φ, j)).2) := by
  refine ⟨N.crossesSide_twin (s := 0) (t := 2) hc, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, flagColumn φ = C := ⟨_, rfl⟩
  obtain ⟨k, hk, hp, hst⟩ : ∃ k, ∃ hk : k < edgeCount x C.edge,
      N.columnTrace C k hk j = (φ, j) ∧
        ¬ (j < stackHeight (N.columnNames C 0) k ↔ j < stackHeight (N.columnNames C 2) k) :=
    hC ▸ ⟨φ.index, φ.index_lt_edgeCount, N.columnTrace_flagColumn φ j, hc⟩
  have hcross : ∀ {i c}, Crosses (N.columnNames C 0) (N.columnNames C 2) i c →
      Crosses (N.columnNames C.side 0) (N.columnNames C.side 2) i c := fun h => by
    rwa [(N.columnNames_side C).1, (N.columnNames_side C).2]
  have hp' : (φ.sideFlip, traceHeight φ (N.total φ) j) = N.columnTrace C.side k hk j := by
    rw [N.columnTrace_side hk (N.lt_two_mul_columnTotal hk hst), hp]
  rw [hp', ← hp]
  clear hp hp'
  obtain ⟨c, rfl | rfl⟩ := j.even_or_odd'
  · have hc₁ := crosses_iff_two_mul_lt.2 hst
    obtain ⟨hlt, hcT⟩ := N.lt_edgeCount_of_crosses hk hc₁
    rw [N.twin_columnTrace hk hlt hc₁, N.twin_columnTrace (C := C.side) hk hlt (hcross hc₁)]
    exact N.columnTrace_side hlt (by omega)
  · have hc₁ := crosses_iff_two_mul_succ_lt.2 hst
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      subst h0
      exact not_crosses_of_count_eq (by simp) c hc₁
    have hi : i < edgeCount x C.edge := by omega
    obtain ⟨-, hcT⟩ := N.lt_edgeCount_of_crosses hk.le hc₁
    rw [← N.twin_columnTrace hi hk hc₁, ← N.twin_columnTrace (C := C.side) hi hk (hcross hc₁),
      N.twin_twin (N.isTrace_columnTrace hi (crosses_iff_two_mul_lt.1 hc₁)),
      N.twin_twin (N.isTrace_columnTrace (C := C.side) hi
        (crosses_iff_two_mul_lt.1 (hcross hc₁)))]
    exact N.columnTrace_side hi (by omega)

namespace Regluing

variable {N} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- Along a trace curve a layer has one value on either side. -/
theorem mem_traceSide_congr {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) (ℓ j : Bool) :
    R.mem ℓ (traceSide p j) = R.mem ℓ (traceSide q j) :=
  R.patch ℓ _ _ (N.patchSetoid_traceSide h j)

/-- Along a trace curve a layer is on one side. -/
theorem presentSide_congr {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) (ℓ : Bool) :
    presentSide (R.mem ℓ) p = presentSide (R.mem ℓ) q :=
  R.mem_traceSide_congr h ℓ true

/-- A layer ends along whole trace curves. -/
theorem jumpsIn_congr {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) (ℓ : Bool) :
    jumpsIn (R.mem ℓ) p ↔ jumpsIn (R.mem ℓ) q :=
  Naming.jumpsIn_congr (R.patch ℓ) h

/-- An interval seen from the other tetrahedron. -/
def sheetSeg (a : Bool × CellFlag x × ℕ) : Bool × CellFlag x × ℕ :=
  (a.1, g.sheetFlip hx a.2.1, a.2.2)

/-- A point seen from the other tetrahedron. -/
theorem nodeSeg_sheetPerm (n : R.Node) :
    R.nodeSeg (R.sheetPerm n) = sheetSeg (g := g) (hx := hx) (R.nodeSeg n) :=
  Prod.ext rfl (Prod.ext rfl (N.flagHeight_arc_sheetFlip n.1.2).2)

variable {R} in
/-- A value of the intervals that does not see links has none in the other tetrahedron either. -/
theorem Link.apply_sheetSeg {α : Type*} {f : Bool × CellFlag x × ℕ → α}
    (hf : ∀ a b, R.Link a b → f a = f b) {a b : Bool × CellFlag x × ℕ} (h : R.Link a b) :
    f (sheetSeg (g := g) (hx := hx) a) = f (sheetSeg (g := g) (hx := hx) b) :=
  hf _ _ h.sheetFlip

variable {e : Perm R.Node} {H : Type} [CommGroup H]

/-- **One value on each chord**, with the given differences across the changes of the
tetrahedron at the points. -/
theorem exists_chordValue (he : R.IsPairing e) (hH : ∀ a : H, a * a = 1) {F : R.Node → H}
    (hF : ∀ n, (F (R.sheetPerm n))⁻¹ * F (e (R.sheetPerm n)) = (F n)⁻¹ * F (e n)) :
    ∃ f : Bool × CellFlag x × ℕ → H, (∀ a b, R.Link a b → f a = f b) ∧
      ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n) := by
  classical
  have hi : ∀ a : H, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_right (hH a)
  have hsn : ∀ n, R.sheetPerm (R.sheetPerm n) = n := fun n =>
    Subtype.ext (Prod.ext rfl (g.sheetFlip_sheetFlip hx n.1.2))
  let key : R.Node → Sym2 R.Node := fun n => s(n, R.sheetPerm n)
  have hne : ∀ n, key n ≠ key (e n) := fun n h => by
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact he.ne n h.symm
    · exact g.partner_ne (n.1.2.tetrahedron, n.1.2.face)
        ((congrArg (fun m : R.Node => (m.1.2.tetrahedron, m.1.2.face)) h).trans
          (Prod.ext (he.face_eq R n).1 (he.face_eq R n).2))
  let mark : R.Node → Prop := fun n => WellOrderingRel (key n) (key (e n))
  have hmark : ∀ n, mark (e n) ↔ ¬ mark n := fun n => by
    simp only [mark, he.invol]
    refine ⟨fun h h' => asymm_of WellOrderingRel h h', fun h => ?_⟩
    rcases trichotomous_of WellOrderingRel (key n) (key (e n)) with h' | h' | h'
    exacts [absurd h' h, absurd h' (hne n), h']
  let M : R.Node → H := fun n => if mark n then F n else F (e n)
  have hM : ∀ n, M (e n) = M n := fun n => by
    by_cases h : mark n <;> simp [M, h, hmark, he.invol]
  have hMs : ∀ n, M n * M (R.sheetPerm n) = F n * F (R.sheetPerm n) := fun n => by
    have hks : ∀ m, key (R.sheetPerm m) = key m := fun m => by
      simp only [key, hsn]
      exact Sym2.eq_swap
    have hm : mark (R.sheetPerm n) ↔ mark n := by simp only [mark, he.sheet, hks]
    by_cases h : mark n
    · simp only [M, if_pos h, if_pos (hm.2 h)]
    · simp only [M, if_neg h, if_neg (mt hm.1 h)]
      have h' := hF n
      rw [hi, hi] at h'
      calc F (e n) * F (e (R.sheetPerm n))
          = F n * F (R.sheetPerm n) *
              ((F n * F (e n)) * (F (R.sheetPerm n) * F (e (R.sheetPerm n)))) := by
            rw [mul_mul_mul_comm (F n) (F (e n)), ← mul_assoc, hH, one_mul]
        _ = _ := by rw [h', hH, mul_one]
  let f : Bool × CellFlag x × ℕ → H := fun a =>
    if h : ∃ n, R.chordSetoid a (R.nodeSeg n) then M h.choose else 1
  have hnode : ∀ n, f (R.nodeSeg n) = M n := fun n => by
    have h : ∃ m, R.chordSetoid (R.nodeSeg n) (R.nodeSeg m) := ⟨n, Setoid.refl' _ _⟩
    refine (dif_pos h).trans ?_
    rcases he.eq_or_eq n _ h.choose_spec with e' | e' <;> rw [e']
    exact hM n
  refine ⟨f, fun a b hab => ?_, fun n => by rw [hnode, hnode, hMs]⟩
  have hab : R.chordSetoid a b := .rel _ _ hab
  by_cases h : ∃ n, R.chordSetoid a (R.nodeSeg n)
  · have h' : ∃ n, R.chordSetoid b (R.nodeSeg n) :=
      ⟨_, Setoid.trans' _ (Setoid.symm' _ hab) h.choose_spec⟩
    simp only [f, dif_pos h, dif_pos h']
    rcases he.eq_or_eq _ _ (Setoid.trans' _ (Setoid.symm' _ h.choose_spec)
      (Setoid.trans' _ hab h'.choose_spec)) with e' | e' <;> rw [e']
    exact (hM _).symm
  · have h' : ¬ ∃ n, R.chordSetoid b (R.nodeSeg n) := fun ⟨n, hn⟩ =>
      h ⟨n, Setoid.trans' _ hab hn⟩
    simp only [f, dif_neg h, dif_neg h']

end Regluing

end NormalSurfaces.Haken.Naming
