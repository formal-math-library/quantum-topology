/-
The two surfaces that a naming of normal coordinates describes.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Switched
import Canon.Published3.NormalSurface.Patch
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The surfaces of a naming

A naming of normal coordinates `x` says which sheets of the surface of `x` belong to the first of
two summands.  This surface consists of triangles, one for each flag of a piece, an arc and a point,
and the naming gives heights to their corners.  The lines at the half-integral heights are the
traces, which come in pairs of twins.  When every trace is glued to its twin, the surface of `x`
turns into two surfaces that cross along the traces: the surface of the first summand around the odd
heights and that of the second one around the even heights.

The patches and the crossing curves of the naming are the patches and the trace curves of these two
surfaces.

## Main definition

* `Published3.Links.CrossingSurfaces.summand N j`: the two surfaces.

## Main results

* `Published3.Links.CrossingSurfaces.exists_patchEquiv`: the patches.
* `Published3.Links.CrossingSurfaces.exists_curveEquiv`: the trace curves.
-/

open Set Function

noncomputable section

namespace Published3.Links.CrossingSurfaces

open NormalSurface TetrahedralGluing NormalSurfaces.Haken

section Components

variable {S κ : Type*} [TopologicalSpace S]

/-- The components of a space that is covered by sets with indices, when sets with equivalent
indices lie in one component and the others are apart. -/
theorem exists_injective_connectedComponents {E : Setoid κ} {A : κ → Set S}
    (hA : ∀ x, ∃ k, x ∈ A k) (hE : ∀ k k' x, x ∈ A k → x ∈ A k' → E k k')
    (hcon : ∀ k k', E k k' → ∀ x ∈ A k, ∀ y ∈ A k', (x : ConnectedComponents S) = y)
    (hopen : ∀ k, IsOpen {x | ∃ k', E k k' ∧ x ∈ A k'}) :
    ∃ F : ConnectedComponents S → Quotient E, Injective F ∧
      ∀ k, ∀ x ∈ A k, F x = Quotient.mk E k := by
  choose f hf using hA
  have hloc : IsLocallyConstant fun x => Quotient.mk E (f x) := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun x => ?_
    refine ⟨_, hopen (f x), ⟨f x, E.refl _, hf x⟩, fun y ⟨k, hk, hy⟩ => ?_⟩
    exact Quotient.sound (E.trans (hE _ _ y (hf y) hy) (E.symm hk))
  refine ⟨Quotient.lift (fun x => Quotient.mk E (f x)) fun x y h =>
    hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (connectedComponent_eq_iff_mem.1 h.symm), ?_, fun k x hx => ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact fun h => hcon _ _ (Quotient.exact h) x (hf x) y (hf y)
  · exact Quotient.sound (hE _ _ x (hf x) hx)

/-- Connected sets that are joined in a chain lie in one component. -/
theorem coe_eq_of_eqvGen {A : κ → Set S} {ρ : κ → κ → Prop} (hA : ∀ k, IsPreconnected (A k))
    (hρ : ∀ k k', ρ k k' → (A k).Nonempty ∨ (A k').Nonempty → (A k ∩ A k').Nonempty) {k k' : κ}
    (h : Relation.EqvGen ρ k k') : ((A k).Nonempty ↔ (A k').Nonempty) ∧
      ∀ x ∈ A k, ∀ y ∈ A k', (x : ConnectedComponents S) = y := by
  have key (k : κ) (x) (hx : x ∈ A k) (y) (hy : y ∈ A k) : (x : ConnectedComponents S) = y :=
    ConnectedComponents.coe_eq_coe'.2 ((hA k).subset_connectedComponent hy hx)
  induction h with
  | rel k k' h =>
    refine ⟨⟨fun h' => (hρ k k' h (Or.inl h')).mono inter_subset_right,
      fun h' => (hρ k k' h (Or.inr h')).mono inter_subset_left⟩, fun x hx y hy => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hρ k k' h (Or.inl ⟨x, hx⟩)
    exact (key k x hx z hz).trans (key k' z hz' y hy)
  | refl k => exact ⟨Iff.rfl, key k⟩
  | symm k k' _ ih => exact ⟨ih.1.symm, fun x hx y hy => (ih.2 y hy x hx).symm⟩
  | trans k l m _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun x hx y hy => ?_⟩
    obtain ⟨z, hz⟩ := ih.1.1 ⟨x, hx⟩
    exact (ih.2 x hx z hz).trans (ih'.2 z hz y hy)

end Components

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The points of the triangles of the surface of `x`, one triangle for each flag.  Its corners `0`,
`1` and `2` are the piece, the arc and the point of the flag. -/
abbrev TrianglePoint (x : τ × Fin 10 → ℕ) : Type :=
  Σ _ : CellFlag x, stdSimplex ℝ (Fin 3)

/-- The height of a point, which is affine on each triangle. -/
def height (y : TrianglePoint x) : ℝ :=
  ∑ s, y.2.1 s * flagHeight (N.names s) y.1

variable (g hx) in
/-- The flag whose triangle lies beyond the side opposite to the corner `s`. -/
def across : Fin 3 → CellFlag x → CellFlag x
  | 0 => g.sheetFlip hx
  | 1 => CellFlag.sideFlip
  | 2 => CellFlag.endFlip

/-- The moments of a point about the line between the heights `k.2` and `k.2 + 1`: the coordinates
times the heights of the corners above this line. -/
def moment (k : CellFlag x × ℕ) (p : stdSimplex ℝ (Fin 3)) (s : Fin 3) : ℝ :=
  p.1 s * (flagHeight (N.names s) k.1 - (k.2 + 1 / 2))

/-- Points that are glued: on a common side of two triangles, and on twin traces. -/
inductive Glued : TrianglePoint x → TrianglePoint x → Prop
  /-- The side opposite to the corner `s` is glued to the next triangle. -/
  | side (s : Fin 3) (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3)) (hp : p.1 s = 0) :
    Glued ⟨φ, p⟩ ⟨across g hx s φ, p⟩
  /-- A trace is glued to its twin so that the moments are proportional. -/
  | twin (k : CellFlag x × ℕ) (p q : stdSimplex ℝ (Fin 3)) (c : ℝ)
    (hp : height N ⟨k.1, p⟩ = k.2 + 1 / 2) (hq : moment N (N.twin k) q = c • moment N k p) :
    Glued ⟨k.1, p⟩ ⟨(N.twin k).1, q⟩

/-- The surface of the first summand, for `true`, or of the second: the part of the triangles around
the odd heights, or around the even ones. -/
def summand (j : Bool) : Set (Quot (Glued N)) :=
  {z | ∃ (y : TrianglePoint x) (h : ℕ), Quot.mk _ y = z ∧ |height N y - h| ≤ 1 / 2 ∧
    (Odd h ↔ j = true)}

/-- The moments of a point add up to its height above the line. -/
theorem sum_moment (k : CellFlag x × ℕ) (p : stdSimplex ℝ (Fin 3)) :
    ∑ s, moment N k p s = height N ⟨k.1, p⟩ - (k.2 + 1 / 2) := by
  simp only [moment, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.2.2, one_mul, height]

/-- The height is continuous. -/
theorem continuous_height : Continuous (height N) :=
  continuous_sigma fun φ => continuous_finsetSum _ fun s _ =>
    (((continuous_apply s).comp continuous_subtype_val).mul continuous_const :
      Continuous fun p : stdSimplex ℝ (Fin 3) => p.1 s * (flagHeight (N.names s) φ : ℝ))

variable {N}

/-- A point on the side between two corners has a height between theirs. -/
theorem height_mem_uIcc {φ : CellFlag x} {p : stdSimplex ℝ (Fin 3)} {a b : Fin 3} (hab : a ≠ b)
    (hp : ∀ u, u ≠ a → u ≠ b → p.1 u = 0) :
    height N ⟨φ, p⟩ ∈ uIcc (flagHeight (N.names a) φ : ℝ) (flagHeight (N.names b) φ) := by
  rw [← segment_eq_uIcc]
  refine ⟨p.1 a, p.1 b, p.2.1 a, p.2.1 b, ?_, ?_⟩
  · rw [← p.2.2, Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      fun u _ hu => hp u hu.1 hu.2]
  · rw [height, Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      fun u _ hu => mul_eq_zero_of_left (hp u hu.1 hu.2) _, smul_eq_mul, smul_eq_mul]

/-- On the side between two corners there are all heights between theirs. -/
theorem exists_height_eq {φ : CellFlag x} {a b : Fin 3} (hab : a ≠ b) {r : ℝ}
    (h : r ∈ uIcc (flagHeight (N.names a) φ : ℝ) (flagHeight (N.names b) φ)) :
    ∃ p : stdSimplex ℝ (Fin 3), height N ⟨φ, p⟩ = r ∧ ∀ u, u ≠ a → u ≠ b → p.1 u = 0 := by
  rw [← segment_eq_uIcc] at h
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := h
  let p : Fin 3 → ℝ := Pi.single a c + Pi.single b d
  have ha : p a = c := by simp [p, hab]
  have hb : p b = d := by simp [p, hab.symm]
  have hp (u : Fin 3) (h1 : u ≠ a) (h2 : u ≠ b) : p u = 0 := by simp [p, h1, h2]
  have hs : p ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun u => ?_, ?_⟩
    · by_cases h1 : u = a
      · rwa [h1, ha]
      by_cases h2 : u = b
      · rwa [h2, hb]
      rw [hp u h1 h2]
    · rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
        fun u _ hu => hp u hu.1 hu.2, ha, hb, hcd]
  refine ⟨⟨p, hs⟩, ?_, hp⟩
  rw [height, Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
    fun u _ hu => mul_eq_zero_of_left (hp u hu.1 hu.2) _]
  exact congrArg₂ (· + ·) (congrArg (· * _) ha) (congrArg (· * _) hb)

/-- Integers and half-integers. -/
theorem natCast_le_add_half {m n : ℕ} :
    ((m : ℝ) ≤ n + 1 / 2 ↔ m ≤ n) ∧ ((n + 1 / 2 : ℝ) ≤ m ↔ n < m) := by
  rcases le_or_gt m n with h | h
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact ⟨iff_of_true (by linarith) h, iff_of_false (by linarith) h.not_gt⟩
  · have h' : (n + 1 : ℝ) ≤ m := mod_cast h
    exact ⟨iff_of_false (by linarith) h.not_ge, iff_of_true (by linarith) h⟩

/-- The number of a trace that crosses a side is between the heights of its corners. -/
theorem crossesSide_iff {φ : CellFlag x} {a b : Fin 3} {h : ℕ} :
    CrossesSide φ (N.names a) (N.names b) h ↔
      (h + 1 / 2 : ℝ) ∈ uIcc (flagHeight (N.names a) φ : ℝ) (flagHeight (N.names b) φ) := by
  rw [mem_uIcc, natCast_le_add_half.1, natCast_le_add_half.1, natCast_le_add_half.2,
    natCast_le_add_half.2, CrossesSide]
  omega

/-- The number of a region that meets a side is between the heights of its corners. -/
theorem surrounds_iff {φ : CellFlag x} {a b : Fin 3} {h : ℕ} :
    Naming.Surrounds φ (N.names a) (N.names b) h ↔
      (h : ℝ) ∈ uIcc (flagHeight (N.names a) φ : ℝ) (flagHeight (N.names b) φ) := by
  rw [mem_uIcc, Nat.cast_le, Nat.cast_le, Nat.cast_le, Nat.cast_le, Naming.Surrounds]
  omega

/-- A region that comes near a number between two heights has its number between them. -/
theorem surrounds_of_abs_lt {φ : CellFlag x} {a b : Fin 3} {h : ℕ} {r : ℝ} (hr : |r - h| < 1 / 2)
    (h' : r ∈ uIcc (flagHeight (N.names a) φ : ℝ) (flagHeight (N.names b) φ)) :
    Naming.Surrounds φ (N.names a) (N.names b) h := by
  rw [abs_lt] at hr
  have key (m n : ℕ) (h1 : (m : ℝ) ≤ r) (h2 : r ≤ n) : m ≤ h ∧ h ≤ n := by
    constructor <;> by_contra! h3
    · have : (h + 1 : ℝ) ≤ m := mod_cast h3
      linarith
    · have : (n + 1 : ℝ) ≤ h := mod_cast h3
      linarith
  rw [surrounds_iff, mem_uIcc, Nat.cast_le, Nat.cast_le, Nat.cast_le, Nat.cast_le]
  exact (mem_uIcc.1 h').imp (fun h => key _ _ h.1 h.2) fun h => key _ _ h.1 h.2

/-- The height of a point on the side without the corner `s`. -/
theorem height_eq_of_zero (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3)) :
    (p.1 2 = 0 → height N ⟨φ, p⟩ = p.1 0 * flagHeight N.piece φ + p.1 1 * flagHeight N.arc φ) ∧
    (p.1 0 = 0 → height N ⟨φ, p⟩ = p.1 1 * flagHeight N.arc φ + p.1 2 * flagHeight N.point φ) ∧
    (p.1 1 = 0 → height N ⟨φ, p⟩ =
      p.1 0 * flagHeight N.piece φ + p.1 2 * flagHeight N.point φ) := by
  have h : height N ⟨φ, p⟩ = p.1 0 * flagHeight (N.names 0) φ + p.1 1 * flagHeight (N.names 1) φ +
    p.1 2 * flagHeight (N.names 2) φ := Fin.sum_univ_three _
  have h0 : N.names 0 = N.piece := rfl
  have h1 : N.names 1 = N.arc := rfl
  have h2 : N.names 2 = N.point := rfl
  rw [h0, h1, h2] at h
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;> rw [h, hp] <;> ring

/-- Heights beyond a side. -/
theorem height_across (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3)) :
    (p.1 2 = 0 → height N ⟨φ.endFlip, p⟩ = height N ⟨φ, p⟩) ∧
      (p.1 0 = 0 → height N ⟨g.sheetFlip hx φ, p⟩ = height N ⟨φ, p⟩) ∧
      (p.1 1 = 0 → height N ⟨φ.sideFlip, p⟩ = if φ.sideFlip.corner = φ.corner then height N ⟨φ, p⟩
        else 2 * N.total φ - height N ⟨φ, p⟩) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [(height_eq_of_zero _ p).1 hp, (height_eq_of_zero _ p).1 hp,
      (N.flagHeight_piece_endFlip φ).1, (N.flagHeight_piece_endFlip φ).2]
  · rw [(height_eq_of_zero _ p).2.1 hp, (height_eq_of_zero _ p).2.1 hp,
      (N.flagHeight_arc_sheetFlip φ).1, (N.flagHeight_arc_sheetFlip φ).2]
  · have h1 : flagHeight N.piece φ ≤ _ := N.flagHeight_le 0 φ
    have h2 : flagHeight N.point φ ≤ _ := N.flagHeight_le 2 φ
    have h3 := p.2.2
    rw [Fin.sum_univ_three, hp, add_zero] at h3
    rw [(height_eq_of_zero _ p).2.2 hp, (height_eq_of_zero _ p).2.2 hp,
      (N.flagHeight_piece_sideFlip φ).1, (N.flagHeight_piece_sideFlip φ).2, sideHeight, sideHeight]
    split_ifs
    · rfl
    · rw [Nat.cast_sub h1, Nat.cast_sub h2]
      push_cast
      linear_combination (2 * N.total φ : ℝ) * h3

/-- Going across a side twice leads back. -/
theorem across_across (s : Fin 3) (φ : CellFlag x) : across g hx s (across g hx s φ) = φ := by
  match s with
  | 0 =>
    rw [across]
    exact g.sheetFlip_sheetFlip hx φ
  | 1 =>
    rw [across]
    exact φ.sideFlip_sideFlip
  | 2 =>
    rw [across]
    exact (g.isFlagSurface hx).invol₀ φ

/-- A common side of two triangles is glued both ways. -/
theorem Glued.side_symm (s : Fin 3) (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3)) (hp : p.1 s = 0) :
    Glued N ⟨across g hx s φ, p⟩ ⟨φ, p⟩ := by
  have h := Glued.side (N := N) s (across g hx s φ) p hp
  rwa [across_across] at h

/-- A glued twin lies on its trace. -/
theorem height_twin {k : CellFlag x × ℕ} {p q : stdSimplex ℝ (Fin 3)} {c : ℝ}
    (hp : height N ⟨k.1, p⟩ = k.2 + 1 / 2) (hq : moment N (N.twin k) q = c • moment N k p) :
    height N ⟨(N.twin k).1, q⟩ = (N.twin k).2 + 1 / 2 := by
  have h := sum_moment N (N.twin k) q
  rw [hq] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_moment, hp, sub_self, mul_zero] at h
  linarith

/-- A region goes on across a side. -/
theorem exists_region_across (s : Fin 3) (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3))
    (hp : p.1 s = 0) {n : ℕ} (hn : |height N ⟨φ, p⟩ - n| < 1 / 2) :
    ∃ m : ℕ, |height N ⟨across g hx s φ, p⟩ - m| < 1 / 2 ∧
      N.patchSetoid (φ, n) (across g hx s φ, m) := by
  obtain ⟨h1, h2, h3⟩ := height_across (N := N) φ p
  match s with
  | 0 =>
    refine ⟨n, (h2 hp).symm ▸ hn, Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨?_, rfl⟩))⟩
    exact surrounds_of_abs_lt (a := 1) (b := 2) hn (height_mem_uIcc (by decide) fun u h h' => by
      fin_cases u <;> first | exact hp | contradiction)
  | 1 =>
    have hs := surrounds_of_abs_lt (a := 0) (b := 2) hn
      (height_mem_uIcc (by decide) fun u h h' => by
        fin_cases u <;> first | exact hp | contradiction)
    have hle := (Naming.isRegion_of_surrounds hs).le_total N
    refine ⟨sideHeight φ (N.total φ) n, ?_, Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨hs, rfl⟩))⟩
    rw [across, h3 hp, sideHeight]
    split_ifs
    · exact hn
    · rw [Nat.cast_sub hle, abs_sub_comm]
      push_cast
      rwa [sub_sub_sub_cancel_left]
  | 2 =>
    refine ⟨n, (h1 hp).symm ▸ hn, Relation.EqvGen.rel _ _ (Or.inl ⟨?_, rfl⟩)⟩
    exact surrounds_of_abs_lt (a := 0) (b := 1) hn (height_mem_uIcc (by decide) fun u h h' => by
      fin_cases u <;> first | exact hp | contradiction)

/-- A trace goes on across a side. -/
theorem exists_trace_across (s : Fin 3) (φ : CellFlag x) (p : stdSimplex ℝ (Fin 3))
    (hp : p.1 s = 0) {n : ℕ} (hn : height N ⟨φ, p⟩ = n + 1 / 2) :
    ∃ m : ℕ, height N ⟨across g hx s φ, p⟩ = m + 1 / 2 ∧
      N.TraceStep (φ, n) (across g hx s φ, m) := by
  obtain ⟨h1, h2, h3⟩ := height_across (N := N) φ p
  match s with
  | 0 =>
    refine ⟨n, (h2 hp).trans hn, Or.inr (Or.inr ⟨?_, rfl⟩)⟩
    refine (crossesSide_iff (a := 1) (b := 2)).2 (hn ▸ height_mem_uIcc (by decide) fun u h h' => ?_)
    fin_cases u <;> first | exact hp | contradiction
  | 1 =>
    have hs := (crossesSide_iff (a := 0) (b := 2)).2
      (hn ▸ height_mem_uIcc (by decide) fun u h h' => by
        fin_cases u <;> first | exact hp | contradiction)
    refine ⟨traceHeight φ (N.total φ) n, ?_, Or.inr (Or.inl ⟨hs, rfl⟩)⟩
    have hle : n + 1 ≤ 2 * N.total φ := (Naming.isTrace_of_crossesSide hs).isRegion.2.le_total N
    rw [across, h3 hp, traceHeight]
    split_ifs
    · exact hn
    · rw [Nat.cast_sub hle, hn]
      push_cast
      ring
  | 2 =>
    refine ⟨n, (h1 hp).trans hn, Or.inl ⟨?_, rfl⟩⟩
    refine (crossesSide_iff (a := 0) (b := 1)).2 (hn ▸ height_mem_uIcc (by decide) fun u h h' => ?_)
    fin_cases u <;> first | exact hp | contradiction

/-- Classes of numbered flags that are preserved by the gluing. -/
theorem exists_of_mk_eq {C : TrianglePoint x → ℕ → Prop} {E : Setoid (CellFlag x × ℕ)}
    (hC : ∀ y y', Glued N y y' → (∀ n, C y n → ∃ m, C y' m ∧ E (y.1, n) (y'.1, m)) ∧
      ∀ n, C y' n → ∃ m, C y m ∧ E (y'.1, n) (y.1, m)) {y y' : TrianglePoint x}
    (h : Quot.mk (Glued N) y = Quot.mk _ y') {n : ℕ} (hn : C y n) :
    ∃ m, C y' m ∧ E (y.1, n) (y'.1, m) := by
  suffices (∀ n, C y n → ∃ m, C y' m ∧ E (y.1, n) (y'.1, m)) ∧
      ∀ n, C y' n → ∃ m, C y m ∧ E (y'.1, n) (y.1, m) from this.1 n hn
  clear hn n
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel y y' h => exact hC y y' h
  | refl y => exact ⟨fun n hn => ⟨n, hn, E.refl _⟩, fun n hn => ⟨n, hn, E.refl _⟩⟩
  | symm y y' _ ih => exact ih.symm
  | trans y z w _ _ ih ih' =>
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · obtain ⟨m, hm, h⟩ := ih.1 n hn
      obtain ⟨l, hl, h'⟩ := ih'.1 m hm
      exact ⟨l, hl, E.trans h h'⟩
    · obtain ⟨m, hm, h⟩ := ih'.2 n hn
      obtain ⟨l, hl, h'⟩ := ih.2 m hm
      exact ⟨l, hl, E.trans h h'⟩

/-- Bounds for the heights of the corners bound the height. -/
theorem height_mem_Icc {φ : CellFlag x} {a b : ℝ}
    (h : ∀ s, (flagHeight (N.names s) φ : ℝ) ∈ Icc a b) (p : stdSimplex ℝ (Fin 3)) :
    height N ⟨φ, p⟩ ∈ Icc a b :=
  (convex_Icc a b).sum_mem (fun s _ => p.2.1 s) p.2.2 fun s _ => h s

/-- A flag has the regions that its points are in. -/
theorem isRegion_of_height {y : TrianglePoint x} {n : ℕ} (hn : |height N y - n| < 1 / 2) :
    N.IsRegion y.1 n := by
  rw [abs_lt] at hn
  constructor <;> by_contra! h
  · have := (height_mem_Icc (N := N) (φ := y.1) (a := n + 1) (b := 2 * N.total y.1)
      (fun s => ⟨mod_cast h s, mod_cast N.flagHeight_le s y.1⟩) y.2).1
    linarith
  · have := (height_mem_Icc (N := N) (φ := y.1) (a := 0) (b := n - 1)
      (fun s => ⟨Nat.cast_nonneg _, by
        have : (flagHeight (N.names s) y.1 + 1 : ℝ) ≤ n := mod_cast h s
        linarith⟩) y.2).2
    linarith

/-- A flag has the traces that its points are on. -/
theorem isTrace_of_height {y : TrianglePoint x} {n : ℕ} (hn : height N y = n + 1 / 2) :
    N.IsTrace y.1 n := by
  constructor <;> by_contra! h
  · have := (height_mem_Icc (N := N) (φ := y.1) (a := n + 1) (b := 2 * N.total y.1)
      (fun s => ⟨mod_cast h s, mod_cast N.flagHeight_le s y.1⟩) y.2).1
    linarith
  · have := (height_mem_Icc (N := N) (φ := y.1) (a := 0) (b := n)
      (fun s => ⟨Nat.cast_nonneg _, mod_cast h s⟩) y.2).2
    linarith

/-- A point of the glued surfaces lies in one patch. -/
theorem exists_region_of_mk_eq {y y' : TrianglePoint x}
    (h : Quot.mk (Glued N) y = Quot.mk _ y') {n : ℕ} (hn : |height N y - n| < 1 / 2) :
    ∃ m : ℕ, |height N y' - m| < 1 / 2 ∧ N.patchSetoid (y.1, n) (y'.1, m) := by
  refine exists_of_mk_eq (C := fun y (n : ℕ) => |height N y - n| < 1 / 2) (fun y y' h => ?_) h hn
  have key {r : ℝ} {n m : ℕ} (h : r = n + 1 / 2) : ¬ |r - m| < 1 / 2 := by
    rw [abs_lt, h]
    rintro ⟨h1, h2⟩
    have h3 : (m : ℝ) < n + 1 := by linarith
    have h4 : (n : ℝ) < m := by linarith
    norm_cast at h3 h4
    omega
  obtain ⟨s, φ, p, hp⟩ | ⟨k, p, q, c, hp, hq⟩ := h
  · refine ⟨fun n hn => exists_region_across s φ p hp hn, fun n hn => ?_⟩
    have := exists_region_across s (across g hx s φ) p hp hn
    rwa [across_across] at this
  · exact ⟨fun n hn => (key hp hn).elim, fun n hn => (key (height_twin hp hq) hn).elim⟩

/-- A crossing point of the glued surfaces lies on one curve. -/
theorem exists_trace_of_mk_eq {y y' : TrianglePoint x}
    (h : Quot.mk (Glued N) y = Quot.mk _ y') {n : ℕ} (hn : height N y = n + 1 / 2) :
    ∃ m : ℕ, height N y' = m + 1 / 2 ∧ N.curveSetoid (y.1, n) (y'.1, m) := by
  refine exists_of_mk_eq (C := fun y (n : ℕ) => height N y = n + 1 / 2) (fun y y' h => ?_) h hn
  have key (s φ p) (hp : p.1 s = 0) (n : ℕ) (hn : height N ⟨φ, p⟩ = n + 1 / 2) :
      ∃ m : ℕ, height N ⟨across g hx s φ, p⟩ = m + 1 / 2 ∧
        N.curveSetoid (φ, n) (across g hx s φ, m) :=
    let ⟨m, hm, h⟩ := exists_trace_across s φ p hp hn
    ⟨m, hm, Relation.EqvGen.rel _ _ (Or.inl h)⟩
  obtain ⟨s, φ, p, hp⟩ | ⟨k, p, q, c, hp, hq⟩ := h
  · refine ⟨key s φ p hp, fun n hn => ?_⟩
    have := key s (across g hx s φ) p hp n hn
    rwa [across_across] at this
  · have hk : N.curveSetoid k (N.twin k) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨isTrace_of_height (y := ⟨k.1, p⟩) hp, rfl⟩)
    have hq' := height_twin hp hq
    refine ⟨fun n hn => ⟨(N.twin k).2, hq', ?_⟩, fun n hn => ⟨k.2, hp, ?_⟩⟩
    · obtain rfl : k.2 = n := by
        have := hp.symm.trans hn
        exact_mod_cast add_right_cancel this
      exact hk
    · obtain rfl : (N.twin k).2 = n := by
        have := hq'.symm.trans hn
        exact_mod_cast add_right_cancel this
      exact N.curveSetoid.symm hk

/-- Inside a region a point belongs to one summand. -/
theorem mk_mem_summand_iff {y : TrianglePoint x} {n : ℕ} (hn : |height N y - n| < 1 / 2)
    (j : Bool) : Quot.mk _ y ∈ summand N j ↔ (Odd n ↔ j = true) := by
  refine ⟨?_, fun h => ⟨y, n, rfl, hn.le, h⟩⟩
  rintro ⟨y', m, e, hm, h⟩
  obtain ⟨l, hl, h'⟩ := exists_region_of_mk_eq e.symm hn
  obtain rfl : l = m := by
    rw [abs_lt] at hl
    rw [abs_le] at hm
    have h1 : (l : ℝ) < m + 1 := by linarith
    have h2 : (m : ℝ) < l + 1 := by linarith
    norm_cast at h1 h2
    omega
  exact (N.odd_iff_of_patch h').trans h

/-- The traces belong to both summands. -/
theorem mk_mem_summand {y : TrianglePoint x} {n : ℕ} (hn : height N y = n + 1 / 2) (j : Bool) :
    Quot.mk _ y ∈ summand N j := by
  by_cases h : Odd n ↔ j = true
  · exact ⟨y, n, rfl, by rw [hn]; norm_num, h⟩
  · refine ⟨y, n + 1, rfl, by rw [hn]; push_cast; norm_num [abs_le], ?_⟩
    rw [Nat.odd_add_one]
    tauto

/-- A point of a summand lies inside a region or on a trace. -/
theorem exists_of_mem_summand {j : Bool} {z : Quot (Glued N)} (hz : z ∈ summand N j) :
    (∃ (y : TrianglePoint x) (n : ℕ), Quot.mk _ y = z ∧ |height N y - n| < 1 / 2 ∧
      (Odd n ↔ j = true)) ∨ ∃ (y : TrianglePoint x) (n : ℕ), Quot.mk _ y = z ∧
        height N y = n + 1 / 2 := by
  obtain ⟨y, n, rfl, hn, hj⟩ := hz
  refine hn.lt_or_eq.imp (fun h => ⟨y, n, rfl, h, hj⟩) fun h => ?_
  have h0 := (height_mem_Icc (N := N) (φ := y.1) (a := 0) (b := 2 * N.total y.1)
      (fun s => ⟨Nat.cast_nonneg _, mod_cast N.flagHeight_le s y.1⟩) y.2).1
  rcases eq_or_eq_neg_of_abs_eq h with h | h
  · exact ⟨y, n, rfl, by linarith⟩
  · cases n with
    | zero =>
      push_cast at h
      linarith
    | succ n =>
      push_cast at h
      exact ⟨y, n, rfl, by linarith⟩

/-- The twin of a trace crosses the same sides. -/
theorem crossesSide_twin {k : CellFlag x × ℕ} {a b : Fin 3}
    (h : CrossesSide k.1 (N.names a) (N.names b) k.2) :
    CrossesSide (N.twin k).1 (N.names a) (N.names b) (N.twin k).2 := by
  obtain ⟨φ, v⟩ := k
  have hk : φ.index < edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
  have hp : N.columnTrace (flagColumn φ) φ.index hk v = (φ, v) := N.columnTrace_flagColumn φ v
  change ¬ (v < stackHeight (N.columnNames (flagColumn φ) a) φ.index ↔
    v < stackHeight (N.columnNames (flagColumn φ) b) φ.index) at h
  obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
  · have hc := crosses_iff_two_mul_lt.2 h
    have hlt := (N.lt_edgeCount_of_crosses hk hc).1
    rw [← hp, N.twin_columnTrace hk hlt hc]
    exact N.crossesSide_columnTrace hlt (crosses_iff_two_mul_succ_lt.1 hc)
  · have hc := crosses_iff_two_mul_succ_lt.2 h
    obtain ⟨i, hi⟩ : ∃ i, φ.index = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at hc
      exact not_crosses_of_count_eq (by simp) c hc
    have hi' : i < edgeCount x (flagColumn φ).edge := by omega
    have hc' : Crosses (N.columnNames (flagColumn φ) a) (N.columnNames (flagColumn φ) b) (i + 1)
      c := hi ▸ hc
    have htw := N.twin_columnTrace hi' (hi ▸ hk) hc'
    have hp' : N.columnTrace (flagColumn φ) (i + 1) (hi ▸ hk) (2 * c + 1) = (φ, 2 * c + 1) := by
      simp only [← hi]
      exact hp
    rw [← hp', ← htw, N.twin_twin (N.isTrace_columnTrace hi' (crosses_iff_two_mul_lt.1 hc'))]
    exact N.crossesSide_columnTrace hi' (crosses_iff_two_mul_lt.1 hc')

/-- Twin traces have points that are glued. -/
theorem exists_glued_twin {k : CellFlag x × ℕ} (hk : N.IsTrace k.1 k.2) :
    ∃ p q, height N ⟨k.1, p⟩ = k.2 + 1 / 2 ∧ height N ⟨(N.twin k).1, q⟩ = (N.twin k).2 + 1 / 2 ∧
      Glued N ⟨k.1, p⟩ ⟨(N.twin k).1, q⟩ := by
  obtain ⟨a, b, hab⟩ := (N.isTrace_iff _ _).1 hk
  have hne : a ≠ b := fun h => hab (h ▸ Iff.rfl)
  obtain ⟨p, hp, hp'⟩ := exists_height_eq hne (crossesSide_iff.1 hab)
  obtain ⟨q, hq, hq'⟩ := exists_height_eq hne (crossesSide_iff.1 (crossesSide_twin hab))
  have hz (k : CellFlag x × ℕ) (p : stdSimplex ℝ (Fin 3)) (hp' : ∀ u, u ≠ a → u ≠ b → p.1 u = 0)
      (u : Fin 3) (ha : u ≠ a) (hb : u ≠ b) : moment N k p u = 0 :=
    mul_eq_zero_of_left (hp' u ha hb) _
  have hsum (k : CellFlag x × ℕ) (p : stdSimplex ℝ (Fin 3)) (hp : height N ⟨k.1, p⟩ = k.2 + 1 / 2)
      (hp' : ∀ u, u ≠ a → u ≠ b → p.1 u = 0) : moment N k p b = - moment N k p a := by
    have h := sum_moment N k p
    rw [hp, sub_self, Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hne
      fun u _ hu => hz k p hp' u hu.1 hu.2] at h
    linarith
  have h0 : moment N k p a ≠ 0 := fun h => by
    have hd (s : Fin 3) : (flagHeight (N.names s) k.1 - (k.2 + 1 / 2) : ℝ) ≠ 0 := fun h => by
      have h1 := natCast_le_add_half.1.1 (sub_eq_zero.1 h).le
      exact absurd (natCast_le_add_half.2.1 (sub_eq_zero.1 h).ge) h1.not_gt
    have ha := (mul_eq_zero.1 h).resolve_right (hd a)
    have hb := (mul_eq_zero.1 ((hsum k p hp hp').trans (by rw [h, neg_zero]))).resolve_right (hd b)
    have h1 := p.2.2
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hne
      fun u _ hu => hp' u hu.1 hu.2, ha, hb] at h1
    norm_num at h1
  refine ⟨p, q, hp, hq, .twin k p q (moment N (N.twin k) q a / moment N k p a) hp
    (funext fun u => ?_)⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hu : u = a
  · rw [hu, div_mul_cancel₀ _ h0]
  by_cases hu' : u = b
  · rw [hu', hsum _ q hq hq', hsum k p hp hp', mul_neg, div_mul_cancel₀ _ h0]
  · rw [hz k p hp' u hu hu', hz _ q hq' u hu hu', mul_zero]

/-- The points of a triangle with heights in an interval form a connected set. -/
theorem isPreconnected_height (φ : CellFlag x) {I : Set ℝ} (hI : Convex ℝ I) :
    IsPreconnected {p : stdSimplex ℝ (Fin 3) | height N ⟨φ, p⟩ ∈ I} := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ s, (flagHeight (N.names s) φ : ℝ) • LinearMap.proj s
  have hf (p : stdSimplex ℝ (Fin 3)) : f p.1 = height N ⟨φ, p⟩ := by
    simp [f, height, mul_comm]
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : Subtype.val '' {p : stdSimplex ℝ (Fin 3) | height N ⟨φ, p⟩ ∈ I} =
      stdSimplex ℝ (Fin 3) ∩ f ⁻¹' I := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, (congrArg (· ∈ I) (hf p)).mpr hp⟩
    · rintro ⟨hv, hv'⟩
      exact ⟨⟨v, hv⟩, (congrArg (· ∈ I) (hf ⟨v, hv⟩)).mp hv', rfl⟩
  rw [h]
  exact ((convex_stdSimplex ℝ (Fin 3)).inter (hI.linear_preimage f)).isPreconnected

/-- The points of a set `U` in the triangle of `φ` with heights in an interval. -/
def strip (U : Set (Quot (Glued N))) (φ : CellFlag x) (I : Set ℝ) : Set U :=
  {z | ∃ p, Quot.mk (Glued N) ⟨φ, p⟩ = z ∧ height N ⟨φ, p⟩ ∈ I}

/-- A strip that lies in `U` or beside it is connected. -/
theorem isPreconnected_strip {U : Set (Quot (Glued N))} {φ : CellFlag x} {I : Set ℝ}
    (hI : Convex ℝ I) (hU : ∀ p p', height N ⟨φ, p⟩ ∈ I → height N ⟨φ, p'⟩ ∈ I →
      Quot.mk (Glued N) ⟨φ, p⟩ ∈ U → Quot.mk (Glued N) ⟨φ, p'⟩ ∈ U) :
    IsPreconnected (strip U φ I) := by
  obtain h | ⟨z, p, hp, hp'⟩ := (strip U φ I).eq_empty_or_nonempty
  · rw [h]
    exact isPreconnected_empty
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : Subtype.val '' strip U φ I =
      (fun p => Quot.mk (Glued N) ⟨φ, p⟩) '' {p | height N ⟨φ, p⟩ ∈ I} := by
    ext w
    constructor
    · rintro ⟨w, ⟨q, hq, hq'⟩, rfl⟩
      exact ⟨q, hq', hq⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨_, hU p q hp' hq (hp ▸ z.2)⟩, ⟨q, rfl, hq⟩, rfl⟩
  rw [h]
  have hc : Continuous fun p => Quot.mk (Glued N) ⟨φ, p⟩ :=
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : CellFlag x => stdSimplex ℝ (Fin 3)))
  exact (isPreconnected_height φ hI).image _ hc.continuousOn

/-- A region contains a point at its number. -/
theorem exists_height_of_isRegion {φ : CellFlag x} {n : ℕ} (h : N.IsRegion φ n) :
    ∃ p, height N ⟨φ, p⟩ = n := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  by_cases hab : a = b
  · subst hab
    obtain ⟨p, hp, -⟩ := exists_height_eq (N := N) (φ := φ) (b := a + 1)
      (show a ≠ a + 1 by simp) left_mem_uIcc
    exact ⟨p, hp.trans (congrArg _ (ha.antisymm hb))⟩
  · obtain ⟨p, hp, -⟩ := exists_height_eq hab
      (mem_uIcc.2 (Or.inl ⟨Nat.cast_le.2 ha, Nat.cast_le.2 hb⟩))
    exact ⟨p, hp⟩

/-- The regions that a step joins have a common point. -/
theorem exists_glued_region {k k' : CellFlag x × ℕ}
    (h : N.EndStep k k' ∨ N.SideStep k k' ∨ N.SheetStep k k') :
    ∃ p p', height N ⟨k.1, p⟩ = k.2 ∧ height N ⟨k'.1, p'⟩ = k'.2 ∧
      Glued N ⟨k.1, p⟩ ⟨k'.1, p'⟩ := by
  obtain ⟨φ, n⟩ := k
  obtain ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ := h
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((surrounds_iff (a := 0) (b := 1)).1 hs)
    have h2 : p.1 2 = 0 := h 2 (by decide) (by decide)
    exact ⟨p, p, hp, ((height_across φ p).1 h2).trans hp, .side 2 φ p h2⟩
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((surrounds_iff (a := 0) (b := 2)).1 hs)
    have h1 : p.1 1 = 0 := h 1 (by decide) (by decide)
    have hg : Glued N ⟨φ, p⟩ ⟨φ.sideFlip, p⟩ := .side 1 φ p h1
    dsimp only
    refine ⟨p, p, hp, ?_, hg⟩
    rw [(height_across φ p).2.2 h1]
    have hle := (Naming.isRegion_of_surrounds (a := 0) (b := 2) hs).le_total N
    rw [hp, sideHeight]
    split_ifs
    · rfl
    · rw [Nat.cast_sub hle]
      push_cast
      rfl
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((surrounds_iff (a := 1) (b := 2)).1 hs)
    have h0 : p.1 0 = 0 := h 0 (by decide) (by decide)
    exact ⟨p, p, hp, ((height_across φ p).2.1 h0).trans hp, .side 0 φ p h0⟩

/-- The traces that a step joins have a common point. -/
theorem exists_glued_trace {k k' : CellFlag x × ℕ} (h : N.TraceStep k k') :
    ∃ p p', height N ⟨k.1, p⟩ = k.2 + 1 / 2 ∧ height N ⟨k'.1, p'⟩ = k'.2 + 1 / 2 ∧
      Glued N ⟨k.1, p⟩ ⟨k'.1, p'⟩ := by
  obtain ⟨φ, n⟩ := k
  obtain ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ := h
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((crossesSide_iff (a := 0) (b := 1)).1 hs)
    have h2 : p.1 2 = 0 := h 2 (by decide) (by decide)
    exact ⟨p, p, hp, ((height_across φ p).1 h2).trans hp, .side 2 φ p h2⟩
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((crossesSide_iff (a := 0) (b := 2)).1 hs)
    have h1 : p.1 1 = 0 := h 1 (by decide) (by decide)
    have hg : Glued N ⟨φ, p⟩ ⟨φ.sideFlip, p⟩ := .side 1 φ p h1
    dsimp only
    refine ⟨p, p, hp, ?_, hg⟩
    rw [(height_across φ p).2.2 h1]
    have hle : n + 1 ≤ 2 * N.total φ :=
      (Naming.isTrace_of_crossesSide (a := 0) (b := 2) hs).isRegion.2.le_total N
    rw [hp, traceHeight]
    split_ifs
    · rfl
    · rw [Nat.cast_sub hle]
      push_cast
      ring
  · obtain ⟨p, hp, h⟩ := exists_height_eq (by decide) ((crossesSide_iff (a := 1) (b := 2)).1 hs)
    have h0 : p.1 0 = 0 := h 0 (by decide) (by decide)
    exact ⟨p, p, hp, ((height_across φ p).2.1 h0).trans hp, .side 0 φ p h0⟩

/-- A set that is given by the heights in the triangles, alike at glued points. -/
theorem mk_preimage_heights {D : CellFlag x → Set ℝ}
    (hs : ∀ y y', Quot.mk (Glued N) y = Quot.mk _ y' → height N y ∈ D y.1 → height N y' ∈ D y'.1) :
    Quot.mk (Glued N) ⁻¹' {w | ∃ y, Quot.mk _ y = w ∧ height N y ∈ D y.1} =
      {y | height N y ∈ D y.1} :=
  Set.ext fun y => ⟨fun ⟨y', h, h'⟩ => hs y' y h h', fun h => ⟨y, rfl, h⟩⟩

/-- Open conditions on the heights give an open set. -/
theorem isOpen_heights {D : CellFlag x → Set ℝ} (hD : ∀ φ, IsOpen (D φ))
    (hs : ∀ y y', Quot.mk (Glued N) y = Quot.mk _ y' → height N y ∈ D y.1 → height N y' ∈ D y'.1) :
    IsOpen {w | ∃ y, Quot.mk (Glued N) y = w ∧ height N y ∈ D y.1} := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, mk_preimage_heights hs, isOpen_sigma_iff]
  exact fun φ => (hD φ).preimage ((continuous_height N).comp continuous_sigmaMk)

/-- Closed conditions on the heights give a closed set. -/
theorem isClosed_heights {D : CellFlag x → Set ℝ} (hD : ∀ φ, IsClosed (D φ))
    (hs : ∀ y y', Quot.mk (Glued N) y = Quot.mk _ y' → height N y ∈ D y.1 → height N y' ∈ D y'.1) :
    IsClosed {w | ∃ y, Quot.mk (Glued N) y = w ∧ height N y ∈ D y.1} := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage, mk_preimage_heights hs, isClosed_sigma_iff]
  exact fun φ => (hD φ).preimage ((continuous_height N).comp continuous_sigmaMk)

/-- The number of a region is unique. -/
theorem eq_of_abs_lt {r : ℝ} {m n : ℕ} (hm : |r - m| < 1 / 2) (hn : |r - n| < 1 / 2) : m = n := by
  rw [abs_lt] at hm hn
  have h1 : (m : ℝ) < n + 1 := by linarith
  have h2 : (n : ℝ) < m + 1 := by linarith
  norm_cast at h1 h2
  omega

/-- The points of one summand outside the other. -/
theorem mk_mem_diff_iff {y : TrianglePoint x} {n : ℕ} (hn : |height N y - n| < 1 / 2) (j : Bool) :
    Quot.mk _ y ∈ summand N j \ summand N !j ↔ (Odd n ↔ j = true) := by
  rw [mem_sdiff, mk_mem_summand_iff hn, mk_mem_summand_iff hn]
  cases j <;> simp

/-- A point of one summand outside the other lies inside a region. -/
theorem exists_of_mem_diff {j : Bool} {z : Quot (Glued N)} (hz : z ∈ summand N j \ summand N !j) :
    ∃ (y : TrianglePoint x) (n : ℕ), Quot.mk _ y = z ∧ |height N y - n| < 1 / 2 := by
  obtain ⟨y, n, hy, hn, -⟩ | ⟨y, n, hy, hn⟩ := exists_of_mem_summand hz.1
  · exact ⟨y, n, hy, hn⟩
  · exact absurd (hy ▸ mk_mem_summand hn !j) hz.2

variable (N) in
/-- The components of one summand outside the other are patches of the naming. -/
theorem exists_injective_patch (j : Bool) :
    ∃ F : ConnectedComponents ↥(summand N j \ summand N !j) → N.PatchClass, Injective F ∧
      ∀ (k : {k : CellFlag x × ℕ // N.IsRegion k.1 k.2}) z,
        z ∈ strip (summand N j \ summand N !j) k.1.1 (Metric.ball k.1.2 (1 / 2)) →
        F z = Quotient.mk _ k := by
  set U := summand N j \ summand N !j
  have hU {y : TrianglePoint x} {n : ℕ} (hn : |height N y - n| < 1 / 2) :
      Quot.mk _ y ∈ U ↔ (Odd n ↔ j = true) := mk_mem_diff_iff hn j
  refine exists_injective_connectedComponents (E := N.regionSetoid)
    (A := fun k => strip U k.1.1 (Metric.ball k.1.2 (1 / 2))) (fun z => ?_) ?_ ?_ ?_
  · obtain ⟨y, n, hy, hn⟩ := exists_of_mem_diff z.2
    exact ⟨⟨(y.1, n), isRegion_of_height hn⟩, y.2, hy, hn⟩
  · rintro k k' z ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    obtain ⟨m, hm, h⟩ := exists_region_of_mk_eq (hp.trans hq.symm) hp'
    obtain rfl := eq_of_abs_lt hm hq'
    exact h
  · intro k k' h
    refine (coe_eq_of_eqvGen (A := fun k : CellFlag x × ℕ => strip U k.1 (Metric.ball k.2 (1 / 2)))
      (fun k => ?_) (fun k k' hk h => ?_) h).2
    · exact isPreconnected_strip (convex_ball _ _) fun p q hp hq h => (hU hq).2 ((hU hp).1 h)
    · obtain ⟨p, q, hp, hq, h'⟩ := exists_glued_region hk
      have hp' : |height N ⟨k.1, p⟩ - k.2| < 1 / 2 := by rw [hp, sub_self, abs_zero]; norm_num
      have hq' : |height N ⟨k'.1, q⟩ - k'.2| < 1 / 2 := by rw [hq, sub_self, abs_zero]; norm_num
      have hmem : Quot.mk (Glued N) ⟨k.1, p⟩ ∈ U := by
        obtain ⟨z, r, hr, hr'⟩ | ⟨z, r, hr, hr'⟩ := h
        · exact (hU hp').2 ((hU hr').1 (hr ▸ z.2))
        · rw [Quot.sound h']
          exact (hU hq').2 ((hU hr').1 (hr ▸ z.2))
      exact ⟨⟨_, hmem⟩, ⟨p, rfl, hp'⟩, ⟨q, (Quot.sound h').symm, hq'⟩⟩
  · intro k
    have h := isOpen_heights (N := N)
      (D := fun φ => ⋃ n ∈ {n : ℕ | N.patchSetoid k.1 (φ, n)}, Metric.ball (n : ℝ) (1 / 2))
      (fun φ => isOpen_biUnion fun n _ => Metric.isOpen_ball) fun y y' h hy => by
        obtain ⟨n, hn, hn'⟩ := mem_iUnion₂.1 hy
        obtain ⟨m, hm, h'⟩ := exists_region_of_mk_eq h hn'
        exact mem_iUnion₂.2 ⟨m, N.patchSetoid.trans hn h', hm⟩
    convert h.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
    ext z
    constructor
    · rintro ⟨k', hk, p, hp, hp'⟩
      exact ⟨⟨_, p⟩, hp, mem_iUnion₂.2 ⟨k'.1.2, hk, hp'⟩⟩
    · rintro ⟨y, hy, hy'⟩
      obtain ⟨n, hn, hn'⟩ := mem_iUnion₂.1 hy'
      exact ⟨⟨(y.1, n), isRegion_of_height hn'⟩, hn, y.2, hy, hn'⟩

variable (N) in
/-- The components of the intersection of the summands are crossing curves of the naming. -/
theorem exists_injective_curve :
    ∃ F : ConnectedComponents ↥(summand N true ∩ summand N false) → N.LineClass, Injective F ∧
      ∀ (k : {k : CellFlag x × ℕ // N.IsTrace k.1 k.2}) z,
        z ∈ strip (summand N true ∩ summand N false) k.1.1 {(k.1.2 : ℝ) + 1 / 2} →
        F z = Quotient.mk _ k := by
  set U := summand N true ∩ summand N false with hUdef
  have hU {y : TrianglePoint x} {n : ℕ} (hn : height N y = n + 1 / 2) : Quot.mk _ y ∈ U :=
    ⟨mk_mem_summand hn true, mk_mem_summand hn false⟩
  have hcov (z : U) : ∃ k : {k : CellFlag x × ℕ // N.IsTrace k.1 k.2},
      z ∈ strip U k.1.1 {(k.1.2 : ℝ) + 1 / 2} := by
    obtain ⟨y, n, hy, hn, h⟩ | ⟨y, n, hy, hn⟩ := exists_of_mem_summand z.2.1
    · have h' := (mk_mem_summand_iff hn false).1 (hy ▸ z.2.2)
      simp [h] at h'
    · exact ⟨⟨(y.1, n), isTrace_of_height hn⟩, y.2, hy, hn⟩
  refine exists_injective_connectedComponents (E := N.lineSetoid)
    (A := fun k => strip U k.1.1 {(k.1.2 : ℝ) + 1 / 2}) hcov ?_ ?_ ?_
  · rintro k k' z ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    obtain ⟨m, hm, h⟩ := exists_trace_of_mk_eq (hp.trans hq.symm) hp'
    obtain rfl : m = k'.1.2 := by
      have := hm.symm.trans hq'
      exact_mod_cast add_right_cancel this
    exact h
  · intro k k' h
    refine (coe_eq_of_eqvGen (A := fun k : CellFlag x × ℕ => strip U k.1 {(k.2 : ℝ) + 1 / 2})
      (fun k => ?_) (fun k k' hk h => ?_) h).2
    · exact isPreconnected_strip (convex_singleton _) fun p q hp hq h => hU hq
    · obtain ⟨p, q, hp, hq, h'⟩ : ∃ p p', height N ⟨k.1, p⟩ = k.2 + 1 / 2 ∧
          height N ⟨k'.1, p'⟩ = k'.2 + 1 / 2 ∧ Glued N ⟨k.1, p⟩ ⟨k'.1, p'⟩ := by
        obtain hk | ⟨hk, rfl⟩ := hk
        exacts [exists_glued_trace hk, exists_glued_twin hk]
      exact ⟨⟨_, hU hp⟩, ⟨p, rfl, hp⟩, ⟨q, (Quot.sound h').symm, hq⟩⟩
  · intro k
    have hcl : Topology.IsClosedEmbedding fun n : ℕ => (n : ℝ) + 1 / 2 :=
      (Homeomorph.addRight (1 / 2 : ℝ)).isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real
    have h := isClosed_heights (N := N)
      (D := fun φ => (fun n : ℕ => (n : ℝ) + 1 / 2) '' {n | ¬ N.curveSetoid k.1 (φ, n)})
      (fun φ => hcl.isClosedMap _ (isClosed_discrete _)) fun y y' h ⟨n, hn, hn'⟩ => by
        obtain ⟨m, hm, h'⟩ := exists_trace_of_mk_eq h hn'.symm
        exact ⟨m, fun h => hn (N.curveSetoid.trans h (N.curveSetoid.symm h')), hm.symm⟩
    rw [← isClosed_compl_iff]
    convert h.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
    ext z
    obtain ⟨k', p, hp, hp'⟩ := hcov z
    constructor
    · exact fun hz => ⟨⟨_, p⟩, hp, k'.1.2, fun h => hz ⟨k', h, p, hp, hp'⟩, hp'.symm⟩
    · rintro ⟨y, hy, n, hn, hn'⟩ ⟨l, hl, q, hq, hq'⟩
      obtain ⟨m, hm, h'⟩ := exists_trace_of_mk_eq (hy.trans hq.symm) hn'.symm
      obtain rfl : m = l.1.2 := by
        have := hm.symm.trans hq'
        exact_mod_cast add_right_cancel this
      exact hn (N.curveSetoid.trans hl (N.curveSetoid.symm h'))

variable (N) in
/-- **Patches.** The patches of a naming are those of its two surfaces: a region belongs to the
patch in which its points lie. -/
theorem exists_patchEquiv :
    ∃ e : Patch (summand N true) (summand N false) ≃ N.PatchClass,
      (∀ (z : ↥(summand N true \ summand N false)) (y : TrianglePoint x) (n : ℕ)
        (hn : |height N y - n| < 1 / 2), Quot.mk _ y = z.1 →
          e (.inl z) = Quotient.mk _ ⟨(y.1, n), isRegion_of_height hn⟩) ∧
      ∀ (z : ↥(summand N false \ summand N true)) (y : TrianglePoint x) (n : ℕ)
        (hn : |height N y - n| < 1 / 2), Quot.mk _ y = z.1 →
          e (.inr z) = Quotient.mk _ ⟨(y.1, n), isRegion_of_height hn⟩ := by
  obtain ⟨F, hF, hF'⟩ := exists_injective_patch N true
  obtain ⟨G, hG, hG'⟩ := exists_injective_patch N false
  refine ⟨Equiv.ofBijective (Sum.elim F G) ⟨hF.sumElim hG ?_, fun P => ?_⟩,
    fun z y n hn hy => hF' ⟨(y.1, n), isRegion_of_height hn⟩ z ⟨y.2, hy, hn⟩,
    fun z y n hn hy => hG' ⟨(y.1, n), isRegion_of_height hn⟩ z ⟨y.2, hy, hn⟩⟩
  · intro a b h
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain ⟨y, n, hy, hn⟩ := exists_of_mem_diff z.2
    obtain ⟨y', m, hy', hm⟩ := exists_of_mem_diff (j := false) w.2
    have h1 := (mk_mem_diff_iff hn true).1 (hy ▸ z.2)
    have h2 := (mk_mem_diff_iff hm false).1 (hy' ▸ w.2)
    rw [hF' ⟨(y.1, n), isRegion_of_height hn⟩ z ⟨y.2, hy, hn⟩,
      hG' ⟨(y'.1, m), isRegion_of_height hm⟩ w ⟨y'.2, hy', hm⟩] at h
    have h3 : Odd n ↔ Odd m := N.odd_iff_of_patch (Quotient.exact (s := N.regionSetoid) h)
    simp_all
  · obtain ⟨⟨⟨φ, n⟩, hk⟩, rfl⟩ := Quotient.exists_rep P
    obtain ⟨p, hp⟩ := exists_height_of_isRegion hk
    have hp' : |height N ⟨φ, p⟩ - n| < 1 / 2 := by rw [hp, sub_self, abs_zero]; norm_num
    by_cases h : Odd n
    · let z : ↥(summand N true \ summand N false) :=
        ⟨Quot.mk _ ⟨φ, p⟩, (mk_mem_diff_iff hp' true).2 (by simp [h])⟩
      exact ⟨.inl z, hF' ⟨(φ, n), hk⟩ z ⟨p, rfl, hp'⟩⟩
    · let z : ↥(summand N false \ summand N true) :=
        ⟨Quot.mk _ ⟨φ, p⟩, (mk_mem_diff_iff hp' false).2 (by simp [h])⟩
      exact ⟨.inr z, hG' ⟨(φ, n), hk⟩ z ⟨p, rfl, hp'⟩⟩

variable (N) in
/-- **Trace curves.** The crossing curves of a naming are the trace curves of its two surfaces: a
trace belongs to the curve on which its points lie. -/
theorem exists_curveEquiv :
    ∃ e : TraceCurve (summand N true) (summand N false) ≃ N.LineClass,
      ∀ (z : ↥(summand N true ∩ summand N false)) (y : TrianglePoint x) (n : ℕ)
        (hn : height N y = n + 1 / 2), Quot.mk _ y = z.1 →
          e (z : ConnectedComponents _) = Quotient.mk _ ⟨(y.1, n), isTrace_of_height hn⟩ := by
  obtain ⟨F, hF, hF'⟩ := exists_injective_curve N
  refine ⟨Equiv.ofBijective F ⟨hF, fun P => ?_⟩,
    fun z y n hn hy => hF' ⟨(y.1, n), isTrace_of_height hn⟩ z ⟨y.2, hy, hn⟩⟩
  obtain ⟨k, rfl⟩ := Quotient.exists_rep P
  obtain ⟨p, -, hp, -⟩ := exists_glued_twin k.2
  let z : ↥(summand N true ∩ summand N false) :=
    ⟨Quot.mk _ ⟨k.1.1, p⟩, mk_mem_summand hp true, mk_mem_summand hp false⟩
  exact ⟨(z : ConnectedComponents _), hF' k z ⟨p, rfl, hp⟩⟩

end Published3.Links.CrossingSurfaces
