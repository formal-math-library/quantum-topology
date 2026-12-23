/-
The invariant staircases of a frame.
-/
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Families
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Frame
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Turns
import Mathlib.Data.ZMod.Basic

/-!
# The staircases of a frame

To `w : κ → ZMod 2` belongs an invariant family of pieces: the prongs `a` with `bdry w a = 1` up to
the transversal, the parts of the transversal below their heights, and at the singular points small
staircases from the prongs with `w a = 1` to the following ones.  At a cusp a prong is cut at the
parameters `len a / 2 ^ k`.  When an even number of prongs are used every point has an even number
of ends, so there is a side function.

* `StandardForms.CurveGraph.Frame.bdry`, `pieces`, `IsClear`.
* `StandardForms.CurveGraph.Frame.isPieces`, `even_ends`, `exists_side`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {κ : Type*}

namespace Frame

variable (Φ : Frame D κ) (τ : Turns D Φ.p)

/-- The prongs used: at a cusp the one chosen, at a singular point those where the choice changes
from a prong to the following one. -/
noncomputable def bdry (w : κ → ZMod 2) (a : κ) : ZMod 2 :=
  open Classical in
  if D.point (τ.star a) = none then w a
  else w a + w ((Equiv.ofBijective τ.next τ.bijective).symm a)

/-- The parameters at which a prong is cut. -/
noncomputable def cut (δ : ℝ) (a : κ) (k : ℕ) : ℝ :=
  open Classical in
  if k = 0 ∨ D.point (τ.star a) = none then Φ.len a / 2 ^ k else δ

/-- The labels of the pieces: pieces of prongs, parts of the transversal, the three steps of a
turn. -/
abbrev Label (κ : Type*) := (κ × ℕ) ⊕ κ ⊕ (κ × Fin 3)

/-- The labels of the ends: the cuts of a prong, the lower end of the transversal, the corners of
a turn. -/
abbrev Corner (κ : Type*) := (κ × ℕ) ⊕ Unit ⊕ (κ × Bool)

/-- The selected pieces. -/
def Selected (w : κ → ZMod 2) : Label κ → Prop
  | .inl (a, k) => Φ.bdry τ w a = 1 ∧ (D.point (τ.star a) ≠ none → k = 0)
  | .inr (.inl a) => Φ.bdry τ w a = 1
  | .inr (.inr (a, _)) => D.point (τ.star a) ≠ none ∧ w a = 1

/-- The three steps of a turn, read in its half disc. -/
noncomputable def step (δ : ℝ) : Fin 3 → ℝ → ℂ
  | 0, u => (δ : ℂ) + u * I
  | 1, u => -(u : ℂ) + ((δ : ℂ) + δ * I)
  | 2, u => -((u : ℂ) * I) + (-(δ : ℂ) + δ * I)

/-- The base pieces. -/
noncomputable def piece (δ : ℝ) : Label κ → ℝ → X
  | .inl (a, k), u => Φ.p a (u + Φ.cut τ δ a (k + 1))
  | .inr (.inl _), u => Φ.F (u * I)
  | .inr (.inr (a, i)), u => D.halfMap (τ.star a) (τ.edge a) (step δ i u)

/-- The lengths of the pieces. -/
noncomputable def pieceLen (δ : ℝ) : Label κ → ℝ
  | .inl (a, k) => Φ.cut τ δ a k - Φ.cut τ δ a (k + 1)
  | .inr (.inl a) => Φ.height a
  | .inr (.inr (_, i)) => if i = 1 then 2 * δ else δ

/-- The invariant family of a choice. -/
noncomputable def pieces (δ : ℝ) (w : κ → ZMod 2) :
    G × {i // Φ.Selected τ w i} → ℝ → X :=
  orbit G fun i => Φ.piece τ δ i.1

/-- The lengths of the invariant family. -/
noncomputable def lengths (δ : ℝ) (w : κ → ZMod 2) (p : G × {i // Φ.Selected τ w i}) : ℝ :=
  Φ.pieceLen τ δ p.2.1

/-- The points of the invariant family. -/
noncomputable def staircase (δ : ℝ) (w : κ → ZMod 2) : Set X :=
  pieceSet (Φ.pieces τ δ w) (Φ.lengths τ δ w)

variable {Φ τ} in
/-- A staircase is invariant. -/
theorem smul_mem_staircase {δ : ℝ} {w : κ → ZMod 2} {γ : G} {x : X} :
    γ • x ∈ Φ.staircase τ δ w ↔ x ∈ Φ.staircase τ δ w :=
  smul_mem_pieceSet_orbit (b := fun i : {i // Φ.Selected τ w i} => Φ.piece τ δ i.1)
    (a := fun i => Φ.pieceLen τ δ i.1)

/-- The prongs used depend additively on the choice. -/
theorem bdry_add (w w' : κ → ZMod 2) (a : κ) :
    Φ.bdry τ (w + w') a = Φ.bdry τ w a + Φ.bdry τ w' a := by
  simp only [bdry, Pi.add_apply]
  split_ifs <;> ring

/-- The turns are small against the stars and the prongs. -/
structure IsClear (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_radius : 3 * δ < D.radius
  lt_len : ∀ a, 2 * δ < Φ.len a

variable {Φ τ} {δ : ℝ} (hδ : Φ.IsClear δ) {w : κ → ZMod 2}
include hδ

/-- The cuts decrease. -/
theorem IsClear.cut_lt (a : κ) (k : ℕ) (h : D.point (τ.star a) ≠ none → k = 0) :
    0 < Φ.cut τ δ a (k + 1) ∧ Φ.cut τ δ a (k + 1) < Φ.cut τ δ a k ∧
      Φ.cut τ δ a k ≤ Φ.len a := by
  have hl := Φ.len_pos a
  by_cases hc : D.point (τ.star a) = none
  · simp only [cut, hc, or_true, if_true]
    refine ⟨by positivity, ?_, div_le_self hl.le (one_le_pow₀ one_le_two)⟩
    rw [pow_succ, ← div_div]
    exact half_lt_self (by positivity)
  · obtain rfl := h hc
    simp only [cut, hc, Nat.zero_add, one_ne_zero, or_self, if_false, true_or, if_true, pow_zero,
      div_one]
    exact ⟨hδ.pos, by linarith [hδ.lt_len a, hδ.pos], le_rfl⟩

/-- The steps of a turn stay in a small half disc. -/
theorem IsClear.step_mem (i : Fin 3) {u : ℝ} (hu : u ∈ Icc 0 (if i = 1 then 2 * δ else δ)) :
    step δ i u ∈ halfDisc D.radius ∧ ‖step δ i u‖ ≤ 2 * δ := by
  have hpos := hδ.pos
  have key : ∀ z : ℂ, z ≠ 0 → 0 ≤ z.im → |z.re| + |z.im| ≤ 2 * δ →
      z ∈ halfDisc D.radius ∧ ‖z‖ ≤ 2 * δ := fun z h0 him hz =>
    have hn := (norm_le_abs_re_add_abs_im z).trans hz
    ⟨⟨him, h0, by linarith [hδ.lt_radius]⟩, hn⟩
  obtain ⟨h0, h1⟩ := hu
  fin_cases i
  · simp at h1
    refine key _ (fun h => hpos.ne' (by simpa [step] using congrArg Complex.re h))
      (by simpa [step] using h0) ?_
    simp [step, abs_of_pos hpos, abs_of_nonneg h0]
    linarith
  · simp at h1
    refine key _ (fun h => hpos.ne' (by simpa [step] using congrArg Complex.im h))
      (by simpa [step] using hpos.le) ?_
    have : |-u + δ| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    simp [step, abs_of_pos hpos]
    linarith
  · simp at h1
    refine key _ (fun h => hpos.ne' (by simpa [step] using congrArg Complex.re h))
      (by simp [step]; linarith) ?_
    have : |-u + δ| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    simp [step, abs_of_pos hpos]
    linarith

/-- A selected piece has positive length. -/
theorem IsClear.pieceLen_pos {i : Label κ} (hi : Φ.Selected τ w i) : 0 < Φ.pieceLen τ δ i := by
  rcases i with ⟨a, k⟩ | a | ⟨a, i⟩
  · exact sub_pos.2 (hδ.cut_lt a k hi.2).2.1
  · exact (Φ.height_mem a).1
  · have := hδ.pos
    show 0 < if i = 1 then 2 * δ else δ
    split_ifs <;> linarith

/-- A selected piece is a segment. -/
theorem IsClear.isSeg {i : Label κ} (hi : Φ.Selected τ w i) :
    D.IsHSeg (Φ.piece τ δ i) (Icc 0 (Φ.pieceLen τ δ i)) ∨
      D.IsVSeg (Φ.piece τ δ i) (Icc 0 (Φ.pieceLen τ δ i)) := by
  rcases i with ⟨a, k⟩ | a | ⟨a, i⟩
  · exact Or.inl ((Φ.basis.1 a).1.comp_add_const _ fun u hu =>
      show 0 < u + Φ.cut τ δ a (k + 1) by linarith [hu.1, (hδ.cut_lt a k hi.2).1])
  · exact Or.inr (Φ.isTransversal.isVSeg.mono (Icc_subset_Icc_right (Φ.height_mem a).2.le))
  · have hnat := D.isNatural_halfMap (τ.star a) (τ.edge a)
    fin_cases i
    · refine Or.inr ?_
      have := isVSeg_comp hnat 1 (δ : ℂ) (s := Icc 0 δ) fun u hu => by
        have := (hδ.step_mem 0 (u := u) (by simpa using hu)).1
        simpa [step, add_comm] using this
      exact this.congr fun u _ => show _ = Φ.piece τ δ (.inr (.inr (a, 0))) u by
        simp [piece, step, add_comm]
    · refine Or.inl ?_
      have := isHSeg_comp hnat (-1) ((δ : ℂ) + δ * I) (s := Icc 0 (2 * δ)) fun u hu => by
        have := (hδ.step_mem 1 (u := u) (by simpa using hu)).1
        simpa [step] using this
      exact this.congr fun u _ => show _ = Φ.piece τ δ (.inr (.inr (a, 1))) u by
        simp [piece, step]
    · refine Or.inr ?_
      have := isVSeg_comp hnat (-1) (-(δ : ℂ) + δ * I) (s := Icc 0 δ) fun u hu => by
        have := (hδ.step_mem 2 (u := u) (by simpa using hu)).1
        simpa [step] using this
      exact this.congr fun u _ => show _ = Φ.piece τ δ (.inr (.inr (a, 2))) u by
        simp [piece, step]

variable [T2Space X] [Finite κ]

/-- **The staircases are families of pieces.** -/
theorem IsClear.isPieces (w : κ → ZMod 2) : D.IsPieces (Φ.pieces τ δ w) (Φ.lengths τ δ w) where
  length_pos p := hδ.pieceLen_pos p.2.2
  isSeg p := (hδ.isSeg p.2.2).imp (fun h => h.smul p.1) fun h => h.smul p.1
  locallyFinite x := by
    classical
    obtain ⟨U, hU, s, hs, hUs⟩ := exists_nhds_notMem_cusp D x
    obtain ⟨C, hC⟩ := (finite_range Φ.len).bddAbove
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / min s D.radius) (one_lt_two (α := ℝ))
    have hsr : 0 < min s D.radius := lt_min hs D.radius_pos
    rw [div_lt_iff₀ hsr] at hN
    -- all but finitely many pieces lie in small stars of cusps
    set B : Set (Label κ) := {i | ∀ a k, i = .inl (a, k) → k ≤ N}
    have hB : B.Finite := by
      refine (((finite_univ (α := κ)).prod (finite_Iic N)).image Sum.inl |>.union
        (finite_range (Sum.inr (α := κ × ℕ) (β := κ ⊕ (κ × Fin 3))))).subset ?_
      rintro (⟨a, k⟩ | i) hi
      · exact Or.inl ⟨(a, k), ⟨trivial, hi a k rfl⟩, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    set S : Set {i // Φ.Selected τ w i} := Subtype.val ⁻¹' B
    have hS : S.Finite := hB.preimage Subtype.val_injective.injOn
    have := hS.to_subtype
    have hcpt : ∀ i : S, IsCompact (Φ.piece τ δ i.1.1 '' Icc 0 (Φ.pieceLen τ δ i.1.1)) :=
      fun i => isCompact_Icc.image_of_continuousOn (continuousOn_of_seg (hδ.isSeg i.1.2))
    obtain ⟨W, hW, hfin⟩ := locallyFinite_smul D hcpt x
    refine ⟨U ∩ W, inter_mem hU hW, (hfin.image fun p => (p.1, p.2.1)).subset ?_⟩
    rintro ⟨γ, ⟨i, hsel⟩⟩ ⟨y, ⟨t, ht, hty⟩, hyU, hyW⟩
    change γ • Φ.piece τ δ i t = y at hty
    change t ∈ Icc 0 (Φ.pieceLen τ δ i) at ht
    by_cases hi : (⟨i, hsel⟩ : {i // Φ.Selected τ w i}) ∈ S
    · exact ⟨(γ, ⟨_, hi⟩), ⟨y, ⟨_, mem_image_of_mem _ ht, hty⟩, hyW⟩, rfl⟩
    exfalso
    rcases i with ⟨a, k⟩ | j
    swap
    · exact hi fun a k h => by simp at h
    have hk : N < k := not_le.1 fun h => hi fun a' k' e => by
      cases e
      exact h
    obtain ⟨-, hint⟩ := hsel
    have hcusp : D.point (τ.star a) = none := by
      by_contra h
      have := hint h
      omega
    obtain ⟨h1, h2, -⟩ := hδ.cut_lt a k hint
    change t ∈ Icc 0 (Φ.cut τ δ a k - Φ.cut τ δ a (k + 1)) at ht
    set v := t + Φ.cut τ δ a (k + 1)
    have hv : v ∈ Ioo 0 (min s D.radius) := by
      refine ⟨by linarith [ht.1], lt_of_le_of_lt (show v ≤ Φ.cut τ δ a k by linarith [ht.2]) ?_⟩
      rw [cut, if_pos (Or.inr hcusp), div_lt_iff₀ (by positivity)]
      calc Φ.len a ≤ C := hC (mem_range_self a)
        _ < 2 ^ N * min s D.radius := hN
        _ ≤ 2 ^ k * min s D.radius :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk.le) hsr.le
        _ = min s D.radius * 2 ^ k := mul_comm _ _
    have hvr : v ∈ Ioo 0 D.radius := ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
    obtain ⟨q', s', -, hp', hq'⟩ := D.smul_quarter γ (τ.star a)
    refine hUs y hyU q' (by rw [hp', hcusp]; rfl) (2 * τ.edge a + s') v
      (ofReal_mem_quarterDisc ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩) ?_
    rw [← hty]
    show _ = γ • Φ.p a v
    rw [τ.prong_eq a v hvr, hq' _ _ (ofReal_mem_quarterDisc hvr)]

omit hδ [T2Space X] [Finite κ] in
/-- The number of selected labels among a few, modulo two. -/
theorem ncard_selected {S : Set {i // Φ.Selected τ w i}} (t : Finset (Label κ))
    (h : ∀ i, i ∈ S ↔ i.1 ∈ t) :
    (S.ncard : ZMod 2) = ∑ i ∈ t, open Classical in if Φ.Selected τ w i then 1 else 0 := by
  classical
  rw [← ncard_image_of_injective S Subtype.val_injective, Finset.sum_boole]
  congr 1
  rw [← ncard_coe_finset]
  congr 1
  ext i
  simp only [mem_image, Finset.coe_filter, mem_ofPred_eq]
  exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨(h j).1 hj, j.2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨i, h2⟩, (h _).2 h1, rfl⟩⟩

/-- **Every point has an even number of ends.** -/
theorem IsClear.even_ends (hw : ∑ a ∈ (finite_univ (α := κ)).toFinset, Φ.bdry τ w a = 0) (x : X) :
    Even (ends (Φ.pieces τ δ w) (Φ.lengths τ δ w) x) := by
  classical
  set e := Equiv.ofBijective τ.next τ.bijective with he
  set pred := e.symm
  have hprednext : ∀ a, τ.next (pred a) = a := fun a => e.apply_symm_apply a
  set pos : Corner κ → X := fun v => match v with
    | .inl (a, k) => Φ.p a (Φ.cut τ δ a k)
    | .inr (.inl ()) => Φ.F 0
    | .inr (.inr (a, c)) => D.halfMap (τ.star a) (τ.edge a) (cond c (-(δ : ℂ)) δ + δ * I)
  set v₀ : Label κ → Corner κ := fun i => match i with
    | .inl (a, k) => .inl (a, k + 1)
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr (a, 0)) => .inl (a, 1)
    | .inr (.inr (a, 1)) => .inr (.inr (a, false))
    | .inr (.inr (a, 2)) => .inr (.inr (a, true))
  set v₁ : Label κ → Corner κ := fun i => match i with
    | .inl (a, k) => .inl (a, k)
    | .inr (.inl a) => .inl (a, 0)
    | .inr (.inr (a, 0)) => .inr (.inr (a, false))
    | .inr (.inr (a, 1)) => .inr (.inr (a, true))
    | .inr (.inr (a, 2)) => .inl (τ.next a, 1)
  set c₁ : Label κ → G := fun i => match i with
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr (a, i)) => if i = 2 then τ.turn a else 1
  have hr : δ ∈ Ioo 0 D.radius := ⟨hδ.pos, by linarith [hδ.lt_radius, hδ.pos]⟩
  have hcut1 : ∀ a, D.point (τ.star a) ≠ none → Φ.cut τ δ a 1 = δ := fun a ha => by
    simp [cut, ha]
  refine even_ends_orbit (b := fun i : {i // Φ.Selected τ w i} => Φ.piece τ δ i.1)
    (a := fun i => Φ.pieceLen τ δ i.1) pos (fun i => v₀ i.1) (fun i => v₁ i.1) (fun _ => 1)
    (fun i => c₁ i.1) (fun i => (hδ.pieceLen_pos i.2).le) ?_ ?_ ?_
    ((hδ.isPieces w).finite_passages x)
  · rintro ⟨⟨a, k⟩ | a | ⟨a, i⟩, hi⟩
    · simp [piece, v₀, pos]
    · simp [piece, v₀, pos]
    · obtain ⟨ha, -⟩ := hi
      fin_cases i
      · simp [piece, v₀, pos, step, hcut1 a ha, τ.prong_eq a δ hr,
          D.halfMap_ofReal _ _ hδ.pos.le]
      · simp [piece, v₀, pos, step]
      · simp [piece, v₀, pos, step]
  · rintro ⟨⟨a, k⟩ | a | ⟨a, i⟩, hi⟩
    · simp [piece, pieceLen, v₁, c₁, pos]
    · have := (Φ.arrive a).self_of_nhdsWithin self_mem_Ici
      simp at this
      simp [piece, pieceLen, v₁, c₁, pos, cut, this]
    · obtain ⟨ha, -⟩ := hi
      fin_cases i
      · simp [piece, pieceLen, v₁, c₁, pos, step]
      · simp [piece, pieceLen, v₁, c₁, pos, step]
        congr 1
        ring
      · have hb : D.point (τ.star (τ.next a)) ≠ none := mt (τ.point_next a).1 ha
        simp [piece, pieceLen, v₁, c₁, pos, step, hcut1 _ hb, τ.next_eq a ha δ hr,
          D.halfMap_neg_ofReal _ _ hδ.pos hr.2]
  intro v
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add]
  have h01 : ∀ z : ZMod 2, (if z = 1 then (1 : ZMod 2) else 0) = z := by decide
  have hadd : ∀ z : ZMod 2, z + z = 0 := by decide
  have sel_stem : ∀ a k, (if Φ.Selected τ w (.inl (a, k)) then (1 : ZMod 2) else 0) =
      if D.point (τ.star a) = none ∨ k = 0 then Φ.bdry τ w a else 0 := fun a k => by
    by_cases hc : D.point (τ.star a) = none ∨ k = 0
    · rw [if_pos hc]
      refine (if_congr ⟨fun h => h.1, fun h => ⟨h, fun hn => hc.resolve_left hn⟩⟩ rfl rfl).trans
        (h01 _)
    · rw [if_neg hc, if_neg fun h => hc ((em _).imp_right fun hn => h.2 hn)]
  have sel_base : ∀ a, (if Φ.Selected τ w (.inr (.inl a)) then (1 : ZMod 2) else 0) =
      Φ.bdry τ w a := fun a => by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Φ.bdry τ w a) with h | h <;>
      simp [Selected, h]
  have sel_turn : ∀ a i, (if Φ.Selected τ w (.inr (.inr (a, i))) then (1 : ZMod 2) else 0) =
      if D.point (τ.star a) = none then 0 else w a := fun a i => by
    by_cases hc : D.point (τ.star a) = none
    · rw [if_pos hc, if_neg fun h => h.1 hc]
    · rw [if_neg hc]
      exact (if_congr ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩ rfl rfl).trans (h01 _)
  rcases v with ⟨a, _ | k⟩ | ⟨⟩ | ⟨a, c⟩
  · rw [ncard_selected ∅, ncard_selected {.inl (a, 0), .inr (.inl a)}]
    · rw [Finset.sum_empty, Finset.sum_pair (by simp), sel_stem, sel_base]
      simp [hadd]
    all_goals
      rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
      all_goals try fin_cases i
      all_goals simp [v₀, v₁]
  · cases k with
    | zero =>
      rw [ncard_selected {.inl (a, 0), .inr (.inr (a, 0))},
        ncard_selected {.inl (a, 1), .inr (.inr (pred a, 2))}]
      · rw [Finset.sum_pair (by simp), Finset.sum_pair (by simp), sel_stem, sel_stem, sel_turn,
          sel_turn]
        by_cases hc : D.point (τ.star a) = none
        · have : D.point (τ.star (pred a)) = none := (τ.point_next (pred a)).1 (by rwa [hprednext])
          simp [hc, this, hadd]
        · have : D.point (τ.star (pred a)) ≠ none := fun h =>
            hc (hprednext a ▸ (τ.point_next (pred a)).2 h)
          simp [hc, this, bdry, pred, e]
          linear_combination hadd (w a) + hadd (w (pred a))
      all_goals
        rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
        all_goals try fin_cases i
        all_goals simp [v₀, v₁]
      exact ⟨fun h => by rw [← h]; exact (e.symm_apply_apply b).symm,
        fun h => by rw [h]; exact hprednext a⟩
    | succ k =>
      rw [ncard_selected {.inl (a, k + 1)}, ncard_selected {.inl (a, k + 2)}]
      · rw [Finset.sum_singleton, Finset.sum_singleton, sel_stem, sel_stem]
        simp [hadd]
      all_goals
        rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
        all_goals try fin_cases i
        all_goals simp [v₀, v₁]
  · rw [ncard_selected ((finite_univ (α := κ)).toFinset.image fun a => .inr (.inl a)),
      ncard_selected ∅]
    · rw [Finset.sum_image fun a _ b _ h => by simpa using h]
      simp [sel_base, hw]
    all_goals
      rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
      all_goals try fin_cases i
      all_goals simp [v₀, v₁]
  · rcases c with _ | _
    · rw [ncard_selected {.inr (.inr (a, 1))}, ncard_selected {.inr (.inr (a, 0))}]
      · rw [Finset.sum_singleton, Finset.sum_singleton, sel_turn, sel_turn]
        simp [hadd]
      all_goals
        rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
        all_goals try fin_cases i
        all_goals simp [v₀, v₁]
    · rw [ncard_selected {.inr (.inr (a, 2))}, ncard_selected {.inr (.inr (a, 1))}]
      · rw [Finset.sum_singleton, Finset.sum_singleton, sel_turn, sel_turn]
        simp [hadd]
      all_goals
        rintro ⟨⟨b, j⟩ | b | ⟨b, i⟩, -⟩
        all_goals try fin_cases i
        all_goals simp [v₀, v₁]

/-- **The side function of a choice.** -/
theorem IsClear.exists_side [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hw : ∑ a ∈ (finite_univ (α := κ)).toFinset, Φ.bdry τ w a = 0) :
    ∃ f, D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ :=
  (hδ.isPieces w).exists_isSide (hδ.even_ends hw)

end Frame

end StandardForms.CurveGraph
