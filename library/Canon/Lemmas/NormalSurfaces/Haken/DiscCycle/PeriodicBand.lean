/-
The regions between two translated lines of traces.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicCover
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceWalk

/-!
# The band between two lines

Two lines of traces in one component of a simply connected lift, both moved along themselves by
one translation, bound regions with finitely many orbits: modulo the translation the walks along
the two lines together cross the sides as finitely many cells do, so the parity of crossings with
the lines differs from a periodic set of finitely many orbits by a constant.

## Main results

* `NormalSurfaces.Haken.Naming.exists_periodicBand`: the band.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- Flags of one component are joined by walks. -/
theorem exists_flipEnd_of_flagSetoid {φ ψ : CellFlag x}
    (h : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ) :
    ∃ l, flipEnd ![endPerm x, sidePerm x, g.sheetPerm hx] φ l = ψ := by
  set L : Fin 3 → Perm (CellFlag x) := ![endPerm x, sidePerm x, g.sheetPerm hx]
  have hback := exists_flipEnd_back (r := L) fun k y => by
    fin_cases k
    exacts [(g.isFlagSurface hx).invol₀ y, (g.isFlagSurface hx).invol₁ y,
      (g.isFlagSurface hx).invol₂ y]
  exact flagSetoid_le (r := ⟨fun y z => ∃ l, flipEnd L y l = z, fun y => ⟨[], rfl⟩,
      fun {y z} ⟨l, hl⟩ => hl ▸ hback y l,
      fun {y z w} ⟨l, hl⟩ ⟨m, hm⟩ => ⟨l ++ m, by rw [flipEnd_append, hl, hm]⟩⟩)
    (fun y => ⟨[0], rfl⟩) (fun y => ⟨[1], rfl⟩) (fun y => ⟨[2], rfl⟩) h

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} {N : Naming g hx}
  {hκ : ∀ f, κ f * κ (g.partner f) = 1}

open scoped Classical in
/-- **The jump between the piece and the arc**: a parity of the crossings of two disjoint shifted
lines changes from the piece to the arc of a flag by the crossings of one period at its orbit. -/
theorem parity_piece_add_arc {q : CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {f f' : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hq : ∀ ψ v, q (ψ, v + 1) =
      q (ψ, v) + if (ψ, v) ∈ Set.range f ∪ Set.range f' then 1 else 0)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hdisj : Disjoint (Set.range f) (Set.range f')) {k : G} {n : ℕ} (hn : 0 < n)
    (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (hshift' : ∀ i, translateRegion k (f' i) = f' (i + n))
    (ψ : CellFlag (liftCoordinates G x)) :
    q (ψ, flagHeight (N.lift hκ).piece ψ) + q (ψ, flagHeight (N.lift hκ).arc ψ) =
      (∑ i ∈ Finset.range n, if Quotient.mk (orbitSetoid k) (f i).1 =
          Quotient.mk (orbitSetoid k) ψ ∧ (N.lift hκ).CrossesKind 0 (f i) then 1 else 0) +
        ∑ i ∈ Finset.range n, if Quotient.mk (orbitSetoid k) (f' i).1 =
          Quotient.mk (orbitSetoid k) ψ ∧ (N.lift hκ).CrossesKind 0 (f' i) then 1 else 0 := by
  have h₀ := (N.lift hκ).flagHeight_le 0 ψ
  have h₁ := (N.lift hκ).flagHeight_le 1 ψ
  have hB : ∀ v, (N.lift hκ).CrossesKind 0 (ψ, v) → v < 2 * (N.lift hκ).total ψ + 1 := fun v h =>
    h.lt
  have hP : ∀ (m : ℤ) p, (N.lift hκ).CrossesKind 0 (translateRegion (k ^ m) p) ↔
      (N.lift hκ).CrossesKind 0 p := fun m p => crossesKind_translate hκ _ 0 p
  rw [Finset.sum_boole, Finset.sum_boole, card_period_at_flag hn hshift hf hP ψ hB,
    card_period_at_flag hn hshift' hf' hP ψ hB, ← Finset.sum_boole, ← Finset.sum_boole,
    ← Finset.sum_add_distrib]
  refine (sum_neighbours_between (fun v => q (ψ, v)) (Nat.le_succ_of_le h₀)
    (Nat.le_succ_of_le h₁)).symm.trans (Finset.sum_congr rfl fun v _ => ?_)
  have hcr : (N.lift hκ).CrossesKind 0 (ψ, v) ↔
      ¬ (v < flagHeight ((N.lift hκ).names 0) ψ ↔ v < flagHeight ((N.lift hκ).names 1) ψ) :=
    Iff.rfl
  have hboth : ¬ ((ψ, v) ∈ Set.range f ∧ (ψ, v) ∈ Set.range f') := fun h =>
    Set.disjoint_left.1 hdisj h.1 h.2
  simp only [hq, Set.mem_union, hcr]
  by_cases h₁ : (ψ, v) ∈ Set.range f <;> by_cases h₂ : (ψ, v) ∈ Set.range f' <;>
    by_cases h₃ : (v < flagHeight ((N.lift hκ).names 0) ψ ↔
      v < flagHeight ((N.lift hκ).names 1) ψ) <;>
    simp_all [← add_assoc, CharTwo.add_self_eq_zero]

/-- **The offset**: where a parity of patches differs between the piece and the arc by weights of
the cells there, its value at the piece plus the weight of the point is kept by the flips. -/
theorem offset_flips {q : CellFlag x × ℕ → ZMod 2} {Q : Naming g hx}
    (hqe : ∀ φ h, Surrounds φ Q.piece Q.arc h → q (φ.endFlip, h) = q (φ, h))
    (hqs : ∀ φ h, Surrounds φ Q.piece Q.point h →
      q (φ.sideFlip, sideHeight φ (Q.total φ) h) = q (φ, h))
    (hqt : ∀ φ h, Surrounds φ Q.arc Q.point h → q (g.sheetFlip hx φ, h) = q (φ, h))
    {w : Fin 3 → CellFlag x → ZMod 2} (hw : ∀ i j φ, j ≠ i → w i (flips g hx j φ) = w i φ)
    (hjump : ∀ φ, q (φ, flagHeight Q.piece φ) + q (φ, flagHeight Q.arc φ) = w 1 φ + w 2 φ)
    (φ : CellFlag x) :
    let D := fun φ => q (φ, flagHeight Q.piece φ) + w 2 φ
    D φ.endFlip = D φ ∧ D φ.sideFlip = D φ ∧ D (g.sheetFlip hx φ) = D φ := by
  have hD1 : ∀ φ, q (φ, flagHeight Q.piece φ) + w 2 φ = q (φ, flagHeight Q.arc φ) + w 1 φ :=
    fun φ => by
    have key : ∀ a b c d : ZMod 2, a + b = c + d → a + d = b + c := by decide
    exact key _ _ _ _ (hjump φ)
  obtain ⟨e₀, e₁, e₂⟩ := flips_apply (g := g) (hx := hx) φ
  refine ⟨?_, ?_, ?_⟩
  · show q _ + w 2 φ.endFlip = _
    rw [← e₀, hw 2 0 φ (by decide), e₀, (Q.flagHeight_piece_endFlip φ).1,
      hqe φ _ (surrounds_self φ _ _).1]
  · show q _ + w 2 φ.sideFlip = _
    rw [← e₁, hw 2 1 φ (by decide), e₁, (Q.flagHeight_piece_sideFlip φ).1,
      hqs φ _ (surrounds_self φ _ _).1]
  · show q _ + w 2 (g.sheetFlip hx φ) = q _ + w 2 φ
    rw [hD1, hD1, ← e₂, hw 1 2 φ (by decide), e₂, (Q.flagHeight_arc_sheetFlip φ).1,
      hqt φ _ (surrounds_self φ _ _).1]

open scoped Classical in
/-- **The weights of the orbits**: two shifted lines in one component cross the sides between
pieces and arcs as finitely many orbits of cells do. -/
theorem exists_orbitWeight
    (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
    {q : CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {f f' : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hq : ∀ ψ v, q (ψ, v + 1) =
      q (ψ, v) + if (ψ, v) ∈ Set.range f ∪ Set.range f' then 1 else 0)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1)))
    (hstep' : ∀ i, (N.lift hκ).TraceStep (f' i) (f' (i + 1)))
    (hdisj : Disjoint (Set.range f) (Set.range f')) {k : G} {n : ℕ} (hn : 0 < n)
    (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (hshift' : ∀ i, translateRegion k (f' i) = f' (i + n))
    (hwall : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 (f' 0).1) :
    ∃ w : Fin 3 → Quotient (orbitSetoid (x := x) k) →₀ ZMod 2,
      (∀ i j ψ, j ≠ i → w i (Quotient.mk _ (flips (liftGluing g κ hκ) (lift_matching hκ hx) j ψ)) =
        w i (Quotient.mk _ ψ)) ∧
      ∀ ψ, q (ψ, flagHeight (N.lift hκ).piece ψ) + q (ψ, flagHeight (N.lift hκ).arc ψ) =
        w 1 (Quotient.mk _ ψ) + w 2 (Quotient.mk _ ψ) := by
  set L : Fin 3 → Perm (CellFlag (liftCoordinates G x)) :=
    ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)]
  let π : CellFlag (liftCoordinates G x) → Quotient (orbitSetoid (x := x) k) :=
    Quotient.mk (orbitSetoid k)
  have hπk : ∀ ψ, π (translate k ψ) = π ψ := fun ψ =>
    (Quotient.sound (s := orbitSetoid k) ⟨1, by rw [zpow_one]⟩).symm
  have hπ : ∀ i ψ, π (L i ψ) = orbitPerm hκ hx k i (π ψ) := fun i ψ => rfl
  have hL : ∀ i, Function.Involutive (L i) := fun i ψ => by
    fin_cases i
    exacts [((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₀ ψ,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₁ ψ,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₂ ψ]
  have hM : ∀ i, Function.Involutive (orbitPerm hκ hx k i) := fun i o => by
    induction o using Quotient.inductionOn with
    | h ψ => exact congrArg π (hL i ψ)
  obtain ⟨l, hl, hcount⟩ := exists_lineWalk hκ hπ hπk hf hstep hshift
  obtain ⟨l', hl', hcount'⟩ := exists_lineWalk hκ hπ hπk hf' hstep' hshift'
  obtain ⟨m, hm⟩ := exists_flipEnd_of_flagSetoid hwall
  have hend : ∀ {f : ℤ → CellFlag (liftCoordinates G x) × ℕ},
      (∀ i, translateRegion k (f i) = f (i + n)) → (f n).1 = translate k (f 0).1 := fun h =>
    congrArg Prod.fst ((congrArg _ (zero_add _).symm).trans (h 0).symm)
  obtain ⟨w, hw, hwc⟩ := exists_cellWeight_of_periodic hL hsc hM hπ (T := translate k)
    (fun i ψ => (flips_translate hκ (hx := hx) k i ψ).symm) hπk (hl.trans (hend hshift))
    (hl'.trans (hend hshift')) hm
  refine ⟨w, fun i j ψ h => show w i (π (L j ψ)) = w i (π ψ) by rw [hπ, hw i j h], fun ψ => ?_⟩
  show _ = w 1 (π ψ) + w 2 (π ψ)
  rw [← Finset.sum_pair (f := fun i => w i (π ψ)) (show (1 : Fin 3) ≠ 2 by decide),
    show ({1, 2} : Finset (Fin 3)) = Finset.univ.erase 0 by decide, ← hwc, Finsupp.add_apply,
    hcount, hcount']
  convert parity_piece_add_arc (N := N) (hκ := hκ) hq hf hf' hdisj hn hshift hshift' ψ using 4

open scoped Classical in
/-- Where the set of crossed traces is kept by a translation, a parity changes by one amount
under it at all the heights of a flag. -/
theorem parity_translate {q : CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {f f' : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hq : ∀ ψ v, q (ψ, v + 1) =
      q (ψ, v) + if (ψ, v) ∈ Set.range f ∪ Set.range f' then 1 else 0)
    {k : G} {n : ℕ} (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (hshift' : ∀ i, translateRegion k (f' i) = f' (i + n))
    (ψ : CellFlag (liftCoordinates G x)) (v : ℕ) :
    q (translate k ψ, v) + q (ψ, v) = q (translate k ψ, 0) + q (ψ, 0) := by
  have hperE : ∀ p, translateRegion k p ∈ Set.range f ∪ Set.range f' ↔
      p ∈ Set.range f ∪ Set.range f' := fun p => by
    have key : ∀ {f : ℤ → CellFlag (liftCoordinates G x) × ℕ},
        (∀ i, translateRegion k (f i) = f (i + n)) →
          (translateRegion k p ∈ Set.range f ↔ p ∈ Set.range f) := fun {f} h =>
      ⟨fun ⟨i, hi⟩ => ⟨i - n, translateRegion_injective k (by rw [h, sub_add_cancel, hi])⟩,
        fun ⟨i, hi⟩ => ⟨i + n, by rw [← h, hi]⟩⟩
    simp only [Set.mem_union, key hshift, key hshift']
  induction v with
  | zero => rfl
  | succ v ih =>
    have e := hperE (ψ, v)
    rw [hq, hq, ← ih]
    simp only [translateRegion] at e
    simp only [e]
    generalize (if (ψ, v) ∈ Set.range f ∪ Set.range f' then (1 : ZMod 2) else 0) = a
    generalize q (translate k ψ, v) = b
    generalize q (ψ, v) = c
    revert a b c
    decide

open scoped Classical in
/-- **The band between two translated lines in one component.** -/
theorem exists_periodicBand
    (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
    (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
    {f f' : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hf : Function.Injective f)
    (hf' : Function.Injective f') (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1)))
    (hstep' : ∀ i, (N.lift hκ).TraceStep (f' i) (f' (i + 1)))
    (hclosed : ∀ p q, (N.lift hκ).TraceStep p q →
      p ∈ Set.range f ∪ Set.range f' → q ∈ Set.range f ∪ Set.range f')
    (hdisj : Disjoint (Set.range f) (Set.range f')) {k : G} {n : ℕ} (hn : 0 < n)
    (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (hshift' : ∀ i, translateRegion k (f' i) = f' (i + n))
    (hwall : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 (f' 0).1) :
    ∃ U, N.IsPeriodicSide hκ k (Set.range f ∪ Set.range f') U := by
  set E := Set.range f ∪ Set.range f' with hE
  obtain ⟨q, hq, hqe, hqs, hqt⟩ :=
    exists_crossingParity (N := N.lift hκ) (C := E) hsurf hclosed
  -- the two walks bound finitely many orbits of cells
  let π : CellFlag (liftCoordinates G x) → Quotient (orbitSetoid (x := x) k) :=
    Quotient.mk (orbitSetoid k)
  have hπk : ∀ ψ, π (translate k ψ) = π ψ := fun ψ =>
    (Quotient.sound (s := orbitSetoid k) ⟨1, by rw [zpow_one]⟩).symm
  obtain ⟨w, hw, hjump⟩ :=
    exists_orbitWeight hsc hq hf hf' hstep hstep' hdisj hn hshift hshift' hwall
  let H : Fin 3 → CellFlag (liftCoordinates G x) → ℕ := fun s ψ =>
    flagHeight ((N.lift hκ).names s) ψ
  let D : CellFlag (liftCoordinates G x) → ZMod 2 := fun ψ => q (ψ, H 0 ψ) + w 2 (π ψ)
  have hD := offset_flips (Q := N.lift hκ) hqe hqs hqt (w := fun i ψ => w i (π ψ)) hw hjump
  -- the parity changes by one amount under the translation
  have hperq := parity_translate hq hshift hshift'
  refine ⟨fun p => decide ((N.lift hκ).IsRegion p.1 p.2 ∧ q p + D p.1 = 1),
    { patch := fun p p' h => ?_, region := fun p hp => (of_decide_eq_true hp).1,
      periodic := fun p => ?_, finite := ?_, jump := fun ψ v hv => ?_ }⟩
  · suffices e : q p + D p.1 = q p' + D p'.1 by
      simp only [(N.lift hκ).isRegion_iff_of_patch h, e]
    induction h with
    | rel p p' h =>
      obtain ⟨ψ, v⟩ := p
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> dsimp only at hs ⊢
      · rw [hqe ψ v hs, show D ψ.endFlip = D ψ from (hD ψ).1]
      · rw [hqs ψ v hs, show D ψ.sideFlip = D ψ from (hD ψ).2.1]
      · rw [hqt ψ v hs,
          show D ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) = D ψ from (hD ψ).2.2]
    | refl p => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨ψ, v⟩ := p
    have hr := N.isRegion_translate hκ k (ψ, v)
    have e : q (translate k ψ, v) + D (translate k ψ) = q (ψ, v) + D ψ := by
      have h := (hperq ψ v).trans (hperq ψ (H 0 ψ)).symm
      simp only [D, H, hπk, N.flagHeight_translate hκ] at h ⊢
      revert h
      generalize q (translate k ψ, v) = a
      generalize q (translate k ψ, flagHeight ((N.lift hκ).names 0) ψ) = b
      generalize q (ψ, v) = c
      generalize q (ψ, flagHeight ((N.lift hκ).names 0) ψ) = d
      generalize w 2 (π ψ) = t
      revert a b c d t
      decide
    simp only [translateRegion] at hr ⊢
    simp only [hr, e]
  · refine ((((Finset.range n).finite_toSet.image fun i : ℕ => π (f i).1).union
      ((Finset.range n).finite_toSet.image fun i : ℕ => π (f' i).1)).union
      (w 2).support.finite_toSet).subset ?_
    rintro _ ⟨_, ⟨⟨ψ, v⟩, hp, rfl⟩, rfl⟩
    obtain ⟨hr, h1⟩ := of_decide_eq_true hp
    by_contra hT
    simp only [Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hT
    have hnot : ∀ v, (ψ, v) ∉ E := fun v hv => by
      have key : ∀ {f : ℤ → CellFlag (liftCoordinates G x) × ℕ},
          (∀ i, translateRegion k (f i) = f (i + n)) → (ψ, v) ∈ Set.range f →
            π ψ ∈ (fun i : ℕ => π (f i).1) '' ↑(Finset.range n) := fun {f} h ⟨i, hi⟩ => by
        obtain ⟨j, hj, e⟩ := exists_mk_period hn h i
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 hj), e.trans (by rw [hi])⟩
      rcases hv with hv | hv
      exacts [hT.1.1 (key hshift hv), hT.1.2 (key hshift' hv)]
    have e : q (ψ, v) = q (ψ, H 0 ψ) :=
      eq_of_forall_trace (fun v => q (ψ, v)) hr ((N.lift hκ).isRegion_flagHeight 0 ψ)
        fun u _ _ _ => by rw [hq, if_neg (hnot u), add_zero]
    have h2 : w 2 (π ψ) = 0 := hT.2
    simp only [D, e] at h1
    rw [h2, add_zero, CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨hr, hr'⟩ := hv.isRegion
    simp only [ne_eq, decide_eq_decide, hr, hr', true_and, hq]
    generalize q (ψ, v) = a
    generalize D ψ = d
    by_cases hC : (ψ, v) ∈ E <;> simp only [hC, if_true, if_false, iff_true, iff_false] <;>
      revert a d <;> decide

end NormalSurfaces.Haken.Naming
