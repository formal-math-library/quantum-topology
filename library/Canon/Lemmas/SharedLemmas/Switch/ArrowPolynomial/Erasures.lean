import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.FaceSums
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Virtual.DiagramMoves

/-!
# The arrow polynomial when crossings are erased

The first and the second move, classical or virtual, erase or add crossings, and so does an isotopy,
which erases none. They act on the writhe and on the arrow polynomial as a number of curls.

## Main definitions

* `Curls`: two diagrams are related as by curls.

## Main results

* `curls_of_isPlanarIsotopic`, `curls_of_addsCurl`, `curls_of_addsClassicalBigon`,
  `curls_zero_of_erases`: isotopy, the classical first and second moves, and virtual crossings.
-/

open Diagram Finset LaurentPolynomial Virtual

namespace SharedLemmas.ArrowPolynomial

/-- The unit `-A ^ 3` and its inverse. -/
theorem neg_unit_T_zpow (b : Bool) :
    (((-(isUnit_T (R := ℤ) 3).unit) ^ (if b then -1 else 1 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      -T (if b then -3 else 3) := by
  cases b
  · simp
  · refine (congrArg Units.val (zpow_neg_one _)).trans (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [Units.val_neg, IsUnit.unit_spec, neg_mul_neg, ← T_add]
    norm_num

/-- The writhe of `Y` is that of `X` plus `n`, and its arrow polynomial is that of `X` times
`(-A ^ 3) ^ n`, as after `n` positive curls. -/
structure Curls (n : ℤ) (X Y : OrientedDiagram) : Prop where
  /-- The writhes. -/
  writhe_eq : Y.writhe = X.writhe + n
  /-- Both diagrams have a component, or neither has. -/
  pos_iff : 0 < X.code.numComponentsB ↔ 0 < Y.code.numComponentsB
  /-- The arrow polynomials. -/
  arrowBracket_eq : 0 < X.code.numComponentsB → Y.arrowBracket =
    MvPolynomial.C (((-(isUnit_T (R := ℤ) 3).unit) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X.arrowBracket

namespace Curls

variable {n : ℤ} {X Y : OrientedDiagram}

/-- The other way round. -/
theorem symm (h : Curls n X Y) : Curls (-n) Y X where
  writhe_eq := by rw [h.writhe_eq, add_neg_cancel_right]
  pos_iff := h.pos_iff.symm
  arrowBracket_eq hY := by
    rw [h.arrowBracket_eq (h.pos_iff.2 hY), ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, map_one, one_mul]

/-- The normalised polynomials are equal. -/
theorem arrowPolynomial_eq (h : Curls n X Y) (hX : 0 < X.code.numComponentsB) :
    X.arrowPolynomial = Y.arrowPolynomial := by
  rw [OrientedDiagram.arrowPolynomial, OrientedDiagram.arrowPolynomial, h.arrowBracket_eq hX,
    OrientedDiagram.writheFactor, OrientedDiagram.writheFactor, h.writhe_eq, ← mul_assoc, ← map_mul,
    ← Units.val_mul, ← zpow_add, neg_add, neg_add_cancel_right]

end Curls

variable {X Y : OrientedDiagram}

/-- The writhe of a diagram with some classical crossings more. -/
theorem writhe_eq_add {f : X.code.Crossing → Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hf : Function.Injective f) (h : X.CarriesMarks Y f r) {k : ℕ} {a : Fin k → Y.code.Crossing}
    (ha : Function.Injective a) (hva : ∀ i, Y.isVirtual (a i) = false) (hfa : ∀ i x, f x ≠ a i)
    (hv : ∀ c, (∀ x, f x ≠ c) → (∀ i, a i ≠ c) → Y.isVirtual c = true) :
    Y.writhe = X.writhe + ∑ i, Y.code.sign Y.orientation (a i) := by
  let φ : X.ClassicalCrossing ⊕ Fin k → Y.ClassicalCrossing :=
    Sum.elim (fun x => ⟨f x, (h.1 x).trans x.2⟩) fun i => ⟨a i, hva i⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (x | i) (y | j) h
      · exact congrArg Sum.inl (Subtype.ext (hf (congrArg Subtype.val h)))
      · exact (hfa j x (congrArg Subtype.val h)).elim
      · exact (hfa i y (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (ha (congrArg Subtype.val h))
    · rintro ⟨c, hc⟩
      by_cases hx : ∃ x, f x = c
      · obtain ⟨x, rfl⟩ := hx
        exact ⟨Sum.inl ⟨x, (h.1 x).symm.trans hc⟩, rfl⟩
      · by_cases hi : ∃ i, a i = c
        · obtain ⟨i, rfl⟩ := hi
          exact ⟨Sum.inr i, rfl⟩
        · exact (Bool.false_ne_true (hc.symm.trans
            (hv c (fun x e => hx ⟨x, e⟩) fun i e => hi ⟨i, e⟩))).elim
  rw [OrientedDiagram.writhe, ← (Equiv.ofBijective φ hφ).sum_comp, Fintype.sum_sum_type]
  refine congrArg (· + _) (sum_congr rfl fun x _ => ?_)
  exact PD.sign_eq_of_dart_eq _ _ _ _ (r x) (fun i => h.2.1 x i x.2) (h.2.2 x)

/-- Erasing crossings, of which those at the corners `a` of a face are classical and the others
virtual. -/
theorem curls_of_erases {cs : List Y.code.Crossing} (hnd : cs.Nodup) (h : Y.Erases cs X) {k : ℕ}
    {a : Fin k → Y.code.Dart} (ha : Function.Injective fun i => (a i).1)
    (hva : ∀ i, Y.isVirtual (a i).1 = false) (hac : ∀ i, (a i).1 ∈ cs)
    (hv : ∀ c ∈ cs, (∀ i, (a i).1 ≠ c) → Y.isVirtual c = true) {n : ℤ}
    (hn : ∑ i, Y.code.sign Y.orientation (a i).1 = n)
    (hsum : ∀ t : Y.code.Crossing → Option Bool, (∀ c ∈ cs, t c = none) →
      ∑ m : Fin k → Bool, stateTerm Y.orientation (corner a t (some ∘ m)) =
        MvPolynomial.C (((-(isUnit_T (R := ℤ) 3).unit) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          stateTerm Y.orientation t) :
    Curls n X Y := by
  obtain ⟨hloops, f, r, hf, hcs, hedge, hmarks⟩ := h
  have hfa : ∀ i x, f x ≠ (a i).1 := fun i => (hcs _).1 (hac i)
  have hv' : ∀ c, (∀ x, f x ≠ c) → (∀ i, (a i).1 ≠ c) → Y.isVirtual c = true := fun c hc =>
    hv c ((hcs c).2 hc)
  have hnone : loopNumbers Y.orientation (fun _ => none) =
      loopNumbers X.orientation fun _ => none :=
    loopNumbers_erase hnd hloops hf hcs hedge (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ h => (h rfl).elim) hmarks.2.2
  have hpos : 0 < X.code.numComponentsB ↔ 0 < Y.code.numComponentsB := by
    rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, Ne, Ne, ← loopNumbers_eq_zero_iff, ← hnone,
      loopNumbers_eq_zero_iff]
  have hterm : ∀ s ∈ partialStates X.isVirtual,
      stateTerm Y.orientation (Function.extend f s fun _ => none) =
        stateTerm X.orientation s := fun s hs => by
    have hext : ∀ x, Function.extend f s (fun _ => none) (f x) = s x := hf.extend_apply s _
    have hext' : ∀ c, (∀ x, f x ≠ c) → Function.extend f s (fun _ => none) c = none := fun c hc =>
      Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hc x hx
    rw [stateTerm, stateTerm, loopNumbers_erase hnd hloops hf hcs hedge
        (fun c hc => hext' c ((hcs c).1 hc)) hext (fun x i hx => hmarks.2.1 x i ?_) hmarks.2.2,
      ← Fintype.sum_of_injective f hf (fun x => spliceExponent (s x)) _ (fun c hc => ?_)
        fun x => congrArg _ (hext x).symm]
    · rw [hext' c fun x hx => hc ⟨x, hx⟩]
      rfl
    · rw [← (mem_filter.1 hs).2 x]
      exact Option.isNone_eq_false_iff.2 (Option.isSome_iff_ne_none.2 hx)
  refine ⟨?_, hpos, fun hX => arrowBracket_eq_C_mul hX (hpos.1 hX) ?_⟩
  · rw [writhe_eq_add hf hmarks ha hva hfa hv', hn]
  · rw [sum_partialStates hf ha hva (w := X.isVirtual) (fun x => ?_) hv', mul_sum]
    · refine sum_congr rfl fun s hs => ?_
      rw [hsum _ fun c hc => Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => (hcs c).1 hc x hx,
        hterm s hs]
    · rw [hmarks.1, or_iff_left]
      exact fun ⟨i, hi⟩ => hfa i x hi.symm

/-- Erasing virtual crossings. -/
theorem curls_zero_of_erases {cs : List Y.code.Crossing} (hnd : cs.Nodup) (h : Y.Erases cs X)
    (hv : ∀ c ∈ cs, Y.isVirtual c = true) : Curls 0 X Y := by
  refine curls_of_erases (k := 0) (a := Fin.elim0) hnd h (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun c hc _ => hv c hc) rfl fun t _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0, zpow_zero, Units.val_one, map_one, one_mul]
  exact congrArg _ (funext fun c => corner_of_ne _ fun i => i.elim0)

/-- Isotopy. -/
theorem curls_of_isPlanarIsotopic (h : X.IsPlanarIsotopic Y) : Curls 0 X Y := by
  obtain ⟨hloops, e, r, hedge, hmarks⟩ := h
  exact curls_zero_of_erases (cs := []) List.nodup_nil ⟨hloops, e, r, e.injective,
    fun b => iff_of_false List.not_mem_nil fun hb => hb (e.symm b) (e.apply_symm_apply b), hedge,
    hmarks⟩ fun _ hc => (List.not_mem_nil hc).elim

/-- The first move. -/
theorem curls_of_addsCurl (h : X.AddsCurl false Y) : Curls 1 X Y ∨ Curls (-1) X Y := by
  obtain ⟨d, hd, hv, he⟩ := h
  have hface : IsFace fun _ : Fin 1 => d :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => by rw [← hd, Y.code.edge_edge]⟩
  have key : Curls (if Y.code.isOver d then -1 else 1) X Y := by
    refine curls_of_erases (List.nodup_singleton _) he hface.injective (fun _ => hv)
      (fun _ => List.mem_singleton_self _)
      (fun c hc hc' => (hc' 0 (List.mem_singleton.1 hc).symm).elim) ?_ fun t ht => ?_
    · rw [Fin.sum_univ_one, Y.code.sign_of_edge_eq_rot _ d hd]
    · rw [hface.sum_curl _ fun _ => ht _ (List.mem_singleton_self _), neg_unit_T_zpow]
  cases h : Y.code.isOver d
  · exact Or.inl (by simpa [h] using key)
  · exact Or.inr (by simpa [h] using key)

/-- The second move. -/
theorem curls_of_addsClassicalBigon (h : X.AddsClassicalBigon Y) : Curls 0 X Y := by
  obtain ⟨a, b, ⟨hab, e₁, e₂⟩, hva, hvb, hq, he⟩ := h
  have hface : IsFace ![a, b] := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | exact (hab h).elim | exact (hab h.symm).elim
    · fin_cases i
      · exact e₁
      · exact e₂
  have hmem : ∀ i, (![a, b] i).1 ∈ [a.1, b.1] := by
    intro i
    fin_cases i <;> simp
  refine curls_of_erases (by simpa using hab) he hface.injective ?_ hmem ?_ ?_ fun t ht => ?_
  · intro i
    fin_cases i
    · exact hva
    · exact hvb
  · intro c hc hc'
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact (hc' 0 rfl).elim
    · exact (hc' 1 rfl).elim
  · rw [Fin.sum_univ_two]
    exact Y.code.sign_add_sign_of_bigon _ a b e₁ e₂ hq
  · rw [hface.sum_bigon _ (fun i => ht _ (hmem i)) hq, zpow_zero, Units.val_one, map_one, one_mul]

end SharedLemmas.ArrowPolynomial
