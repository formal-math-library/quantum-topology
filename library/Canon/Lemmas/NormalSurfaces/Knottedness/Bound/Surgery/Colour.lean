/-
The colours of a negative component of the surface folded at inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FlowFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Classes
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc

/-!
# Colours at the folds

A component of the folded surface of Euler characteristic one or two is simply connected, so its
curves have two colours that change exactly at the folds. A connected surface has a fold in every
component, and a set of whole curves folded at all sides lies over product cells.

## Main results

* `PatternedComplex.Pattern.exists_colour`: the colours.
* `PatternedComplex.Pattern.exists_fold_of_isConnected`: a fold in every component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface FlagMove

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {K : Place P.count → Prop} (h : P.IsSurgeryGaps s K) (hs : P.IsCoorientation s)

/-- The sides at the folds are the ends of the arcs there, and those across the gluing. -/
theorem IsSurgeryGaps.fold_iff (p : Point P.count) :
    ((K (P.upperGap s (P.arc p)) ∧ P.IsStrip (P.upperGap s (P.arc p))) ↔
        (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))) ∧
      ((K (P.upperGap s (P.gluePoint p)) ∧ P.IsStrip (P.upperGap s (P.gluePoint p))) ↔
        (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))) ∧
      ((K (P.upperGap s (surgeryGlue h hs p)) ∧ P.IsStrip (P.upperGap s (surgeryGlue h hs p))) ↔
        (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))) := by
  have ha : ∀ q, (K (P.upperGap s q) ∧ P.IsStrip (P.upperGap s q)) →
      K (P.upperGap s (P.arc q)) ∧ P.IsStrip (P.upperGap s (P.arc q)) := fun q e =>
    ⟨(h.fold_arc hs e.1 e.2).1, (h.fold_arc hs e.1 e.2).2.1⟩
  have hg : ∀ q, (K (P.upperGap s q) ∧ P.IsStrip (P.upperGap s q)) →
      K (P.upperGap s (P.gluePoint q)) ∧ P.IsStrip (P.upperGap s (P.gluePoint q)) := fun q e => by
    refine ⟨(h.mem_gluePoint_iff hs q).2 e.1, ?_⟩
    by_cases hk : C.kind q.1 = .glued
    · rw [upperGap_gluePoint hs hk]
      exact e.2.glueGap (by rw [kind_upperGap, hk])
    · rw [P.gluePoint_eq_self hk]
      exact e.2
  have hgl : (K (P.upperGap s (P.gluePoint p)) ∧ P.IsStrip (P.upperGap s (P.gluePoint p))) ↔
      (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)) :=
    ⟨fun e => P.gluePoint_gluePoint p ▸ hg _ e, hg p⟩
  refine ⟨⟨fun e => P.arc_arc p ▸ ha _ e, ha p⟩, hgl, ?_⟩
  by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  · rw [surgeryGlue_of_fold h hs hp.1 hp.2, (upperMate_spec (h.inward _ hp.1)).1]
  · rw [surgeryGlue_of_not h hs hp]
    exact hgl

include h hs in
/-- The folded surface changes the sign along all its steps. -/
theorem IsSurgeryGaps.sign_glue (p : Point P.count) (hp : surgeryGlue h hs p ≠ p) :
    s (surgeryGlue h hs p) = !s p := by
  by_cases hf : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  · rw [surgeryGlue_of_fold h hs hf.1 hf.2]
    exact (upperMate_spec (h.inward _ hf.1)).2.1
  · rw [surgeryGlue_of_not h hs hf] at hp ⊢
    exact hs.glue p (by_contra fun hk => hp (P.gluePoint_eq_self hk))

/-- **The colours** of a simply connected component of the folded surface: curves have one colour,
which changes exactly at the folds. -/
theorem exists_colour (hA : IsArcSystem P.arc) {x : Point P.count}
    (hχ : 1 ≤ FlagSurface.eulerChar (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)) :
    ∃ κ : Component P.arc P.flipPoint (surgeryGlue h hs) x → Bool,
      (∀ u, κ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u) ∧
      (∀ u, κ (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u) ∧
      ∀ u, κ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) ≠ κ u ↔
        K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1) := by
  classical
  have hF := h.isFolding_surgery hs hA
  have hb : IsBorderedSurface P.arc P.flipPoint (surgeryGlue h hs) :=
    ⟨hF.arc_arc, hF.flip_flip, hF.glue_glue, hF.arc_ne, hF.flip_ne, hF.arc_glue, hF.arc_ne_glue⟩
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  set r₀ := componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₂ := componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
  have hB : IsBorderedSurface r₀ r₁ r₂ := hb.component x
  have hc : FlagSurface.IsConnected r₀ r₁ r₂ := FlagMove.isConnected_component _ _ _ x
  let unit : Bool → ℤˣ := fun t => if t then 1 else -1
  let ψ : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤˣ := fun u =>
    unit (s u.1 ^^ ε u.1.1)
  have hψ : ∀ u, ψ (r₁ u) = ψ u := fun u => congrArg unit (by
    show (s (P.flipPoint u.1) ^^ ε (P.flipPoint u.1).1) = _
    rw [hs.flip, fst_flipPoint, hεf]
    cases s u.1 <;> cases ε u.1.1 <;> rfl)
  have hψ₂ : ∀ u, ψ (r₂ u) =
      if K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1) then -ψ u else ψ u := fun u => by
    show unit (s (surgeryGlue h hs u.1) ^^ ε (surgeryGlue h hs u.1).1) = _
    by_cases hf : K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)
    · obtain ⟨-, h2, -, h4, -, -⟩ := upperMate_spec (h.inward _ hf.1)
      rw [if_pos hf, surgeryGlue_of_fold h hs hf.1 hf.2, h2, h4]
      simp only [ψ, unit]
      cases s u.1 <;> cases ε u.1.1 <;> simp
    · rw [if_neg hf, surgeryGlue_of_not h hs hf]
      by_cases hk : C.kind u.1.1 = .glued
      · rw [hs.glue _ hk, fst_gluePoint, hεg _ ((C.glue_ne_iff _).2 hk)]
        simp only [ψ]
        cases s u.1 <;> cases ε u.1.1 <;> rfl
      · rw [P.gluePoint_eq_self hk]
  have hside : ∀ u, (ψ (r₂ u))⁻¹ * ψ (r₀ (r₂ u)) = (ψ u)⁻¹ * ψ (r₀ u) := fun u => by
    rw [show r₀ (r₂ u) = r₂ (r₀ u) from hB.comm u, hψ₂, hψ₂ (r₀ u)]
    by_cases hf : K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)
    · have hf' : K (P.upperGap s (r₀ u).1) ∧ P.IsStrip (P.upperGap s (r₀ u).1) :=
        (h.fold_iff hs u.1).1.2 hf
      rw [if_pos hf, if_pos hf', inv_neg, neg_mul_neg]
    · have hf' : ¬ (K (P.upperGap s (r₀ u).1) ∧ P.IsStrip (P.upperGap s (r₀ u).1)) :=
        fun e => hf ((h.fold_iff hs u.1).1.1 e)
      rw [if_neg hf, if_neg hf']
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ : ∃ φ : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤˣ,
      (∀ u, φ (r₁ u) = φ u) ∧ (∀ u, φ (r₂ u) = φ u) ∧
        ∀ u, (φ u)⁻¹ * φ (r₀ u) = (ψ u)⁻¹ * ψ (r₀ u) := by
    by_cases hbd : ∃ u, r₂ u = u
    · obtain ⟨u, hu⟩ := hbd
      exact hB.exists_potential hc (le_antisymm (hB.eulerChar_le_one hc hu) hχ) ⟨u, hu⟩ hψ hside
    · push Not at hbd
      have hflag : IsFlagSurface r₀ r₁ r₂ :=
        ⟨hB.invol₀, hB.invol₁, hB.invol₂, hB.ne₀, hB.ne₁, hbd, hB.comm, hB.ne₀₂⟩
      have hev := hflag.even_eulerChar hc (ε := fun u => s u.1) (fun u => hs.arc u.1)
        (fun u => hs.flip u.1) fun u => h.sign_glue hs u.1 fun e => hbd u (Subtype.ext e)
      have hle := hflag.eulerChar_le_two hc
      obtain ⟨t, ht⟩ := hev
      exact hB.exists_potential_of_eulerChar_eq_two hc (by omega)
        ⟨x, Setoid.refl' (flagSetoid P.arc P.flipPoint (surgeryGlue h hs)) x⟩ hψ hside
  let χ : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤˣ := fun u => φ u * ψ u
  refine ⟨fun u => decide (χ u = 1), fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have e : φ (r₀ u) * ψ (r₀ u) = φ u * ψ u := by
      have e' := hφ₀ u
      rw [Int.units_inv_eq_self, Int.units_inv_eq_self] at e'
      rcases Int.units_eq_one_or (φ u) with h1 | h1 <;>
        rcases Int.units_eq_one_or (φ (r₀ u)) with h2 | h2 <;>
        rcases Int.units_eq_one_or (ψ u) with h3 | h3 <;>
        rcases Int.units_eq_one_or (ψ (r₀ u)) with h4 | h4 <;>
        simp [h1, h2, h3, h4] at e' ⊢
    simp only [χ, e]
  · simp only [χ, hφ₁, hψ]
  · simp only [χ, hφ₂, hψ₂]
    split_ifs with hf <;> simp only [ne_eq, decide_eq_decide, hf, iff_false, not_not]
    rcases Int.units_eq_one_or (φ u * ψ u) with h1 | h1 <;> simp [h1]

include h hs in
/-- In a connected surface the gaps have a fold in every component of the folded surface. -/
theorem exists_fold_of_isConnected (hconn : P.IsConnected) (hne : ∃ g, K g) (x : Point P.count) :
    ∃ p, flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x p ∧
      K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p) := by
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  by_contra! hno
  have hall : ∀ p q, Relation.EqvGen
      (fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) p q →
      (S x p ↔ S x q) := by
    intro p q hpq
    induction hpq with
    | rel a b e =>
      rcases e with rfl | rfl | rfl
      · exact (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ _ _ _) x a).symm
      · exact (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) x a).symm
      · have step : ∀ a, S x a → S x (P.gluePoint a) := fun a ha => by
          rw [← surgeryGlue_of_not h hs fun e => hno a ha e.1 e.2]
          exact Setoid.trans' S ha (flagSetoid_apply₂ _ _ _ a)
        exact ⟨step a, fun e => P.gluePoint_gluePoint a ▸ step _ e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨g, hg⟩ := hne
  obtain ⟨g', hgg, hst⟩ := h.reaches_strip g hg
  have hK : P.gapSetoid ≤ Setoid.ker K := Setoid.eqvGen_le fun u v huv => by
    rcases huv with rfl | ⟨hk, rfl⟩
    · exact propext ⟨h.flip u, fun e => P.flipGap_flipGap u ▸ h.flip _ e⟩
    · have hk' : C.kind u.1 = .glued := (C.glue_ne_iff _).1 hk
      exact propext ⟨fun e => h.glue u e hk', fun e => P.glueGap_glueGap u ▸
        h.glue _ e (by rw [fst_glueGap, C.kind_glue, hk'])⟩
  have hg' : K g' := cast (hK hgg) hg
  obtain ⟨p, -, -, -, -, -, hp, -, -⟩ := (h.inward g' hg').eq_or_eq
  exact hno p ((hall x p (hconn x p)).1 (Setoid.refl' S x)) (hp.symm ▸ hg') (hp.symm ▸ hst)

include h hs in
/-- Two marked ends in the lakes lie at each marked point of a component in its boundary. -/
theorem two_mul_card_marked_le (hA : IsArcSystem P.arc) (x : Point P.count)
    (c : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤ) :
    2 * Nat.card {v : Quotient (circleSetoid
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)) //
        ∃ u, Quotient.mk _ u = v ∧ componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u = u ∧
          c u = 0 ∧ u ∈ {u : Component P.arc P.flipPoint (surgeryGlue h hs) x |
            surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true}} ≤
      Nat.card {y // flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x y ∧ surgeryPair h y = y ∧
        C.mark y.1 = true ∧ C.kind y.1 = .lake} := by
  classical
  have hF := h.isFolding_surgery hs hA
  set r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₂ := componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
  have hB : IsBorderedSurface (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x) r₁ r₂ :=
    (⟨hF.arc_arc, hF.flip_flip, hF.glue_glue, hF.arc_ne, hF.flip_ne, hF.arc_glue,
      hF.arc_ne_glue⟩ : IsBorderedSurface P.arc P.flipPoint (surgeryGlue h hs)).component x
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  let M : Set Φ := {u | surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true}
  have hM₁ : ∀ u, r₁ u ∈ M ↔ u ∈ M := fun u => by
    refine and_congr (hF.flip_kept u.1) ?_
    show C.mark (P.flipPoint u.1).1 = true ↔ _
    rw [fst_flipPoint, C.mark_flip]
  have hM₂ : ∀ u, r₂ u ∈ M ↔ u ∈ M := fun u => by
    have hne : ∀ v : Point P.count, surgeryPair h v = v → surgeryGlue h hs v = P.gluePoint v :=
      fun v e => surgeryGlue_of_not h hs fun e' => (surgeryPair_eq_self_iff h v).1 e e'.1
    refine and_congr_left' (hF.glue_kept u.1) |>.trans ?_
    refine and_congr_right fun e => ?_
    show C.mark (surgeryGlue h hs u.1).1 = true ↔ _
    rw [hne u.1 e, fst_gluePoint, C.mark_glue]
  have h2 := two_mul_card_fixed_classes (a := r₁.subtypePerm hM₁) (b := r₂.subtypePerm hM₂)
    (fun u => Subtype.ext (hB.invol₁ u.1)) (fun u e => hB.ne₁ u.1 (congrArg Subtype.val e))
    fun u => Subtype.ext (hB.invol₂ u.1)
  calc _ ≤ 2 * Nat.card {v // ∃ u : M, r₂.subtypePerm hM₂ u = u ∧
        Quotient.mk (circleSetoid (r₁.subtypePerm hM₁) (r₂.subtypePerm hM₂)) u = v} := by
        refine Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective
          (fun v => ⟨Quotient.mk _ ⟨v.2.choose, v.2.choose_spec.2.2.2⟩,
            ⟨v.2.choose, v.2.choose_spec.2.2.2⟩, Subtype.ext v.2.choose_spec.2.1, rfl⟩)
          fun v w e => Subtype.ext ?_)
        rw [← v.2.choose_spec.1, ← w.2.choose_spec.1]
        refine Quotient.sound ?_
        have e' : circleSetoid (r₁.subtypePerm hM₁) (r₂.subtypePerm hM₂)
            ⟨v.2.choose, v.2.choose_spec.2.2.2⟩ ⟨w.2.choose, w.2.choose_spec.2.2.2⟩ :=
          Quotient.exact (congrArg Subtype.val e)
        exact le_of_eq (FlagMove.circleSetoid_subtypePerm hM₁ hM₂) e'
    _ = Nat.card {u : M // r₂.subtypePerm hM₂ u = u} := h2
    _ ≤ _ := by
        refine Nat.card_le_card_of_injective
          (fun u => ⟨u.1.1.1, u.1.1.2, u.1.2.1, u.1.2.2, ?_⟩) fun u v e =>
            Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun y => y.1) e)))
        have hu : r₂ u.1.1 = u.1.1 := congrArg Subtype.val u.2
        cases hk : C.kind u.1.1.1.1 with
        | lake => rfl
        | cap => exact absurd hk (C.kind_ne_cap_of_mark _ u.1.2.2)
        | glued =>
          have e : surgeryGlue h hs u.1.1.1 = u.1.1.1 := congrArg Subtype.val hu
          rw [surgeryGlue_of_not h hs fun e' => (surgeryPair_eq_self_iff h _).1 u.1.2.1 e'.1] at e
          exact absurd (congrArg Sigma.fst e) ((P.fst_gluePoint _).symm ▸ (C.glue_ne_iff _).2 hk)

include h hs in
/-- A point and the sheet facing it are of two colours where a fold runs round the point. -/
theorem colour_pair_ne (hA : IsArcSystem P.arc) {x : Point P.count}
    {κ : Component P.arc P.flipPoint (surgeryGlue h hs) x → Bool}
    (hκ₁ : ∀ u, κ (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u)
    (hκ₂ : ∀ u, κ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) ≠ κ u ↔
      K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1))
    {u w : Component P.arc P.flipPoint (surgeryGlue h hs) x}
    (hwv : circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x) u w)
    (hwf : K (P.upperGap s w.1) ∧ P.IsStrip (P.upperGap s w.1))
    (hu : flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x (surgeryPair h u.1)) :
    κ ⟨surgeryPair h u.1, hu⟩ ≠ κ u := by
  have hF := h.isFolding_surgery hs hA
  let fold : Point P.count → Prop := fun p => K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  set r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₂ := componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
  -- a sheet and its mate have different colours
  let M' : Φ → Φ := fun w => ⟨surgeryPair h w.1, Setoid.trans' S w.2 (hF.flagSetoid_pair w.1)⟩
  let D : Φ → Prop := fun w => κ (M' w) ≠ κ w
  have hD : circleSetoid r₁ r₂ ≤ Setoid.ker D := circleSetoid_le (fun w => by
      refine congrArg₂ (· ≠ ·) ((hκ₁ (M' w)).symm.trans (congrArg κ ?_)) (hκ₁ w).symm
      exact Subtype.ext (hF.pair_flip w.1).symm) fun w => by
    have hM : M' (r₂ w) = r₂ (M' w) := Subtype.ext (hF.pair_glue w.1)
    have hfold' : fold (M' w).1 ↔ fold w.1 := by
      by_cases hKw : K (P.upperGap s w.1)
      · show fold (surgeryPair h w.1) ↔ _
        rw [surgeryPair_of_mem h hKw]
        simp only [fold, (upperMate_spec (h.inward _ hKw)).1]
      · show fold (surgeryPair h w.1) ↔ _
        rw [surgeryPair_of_notMem h hKw]
    have e₁ := hκ₂ (M' w)
    have e₂ := hκ₂ w
    refine propext ?_
    show D w ↔ κ (M' (r₂ w)) ≠ κ (r₂ w)
    rw [hM]
    by_cases hw' : fold w.1
    · have := e₁.2 (hfold'.2 hw')
      have := e₂.2 hw'
      revert this
      revert this
      simp only [D]
      cases κ (M' w) <;> cases κ w <;> cases κ (r₂ (M' w)) <;> cases κ (r₂ w) <;> simp
    · rw [not_not.1 fun e => hw' (hfold'.1 (e₁.1 e)), not_not.1 fun e => hw' (e₂.1 e)]
  have hDw : D w := fun e => by
    refine (hκ₂ w).2 hwf (Eq.trans (congrArg κ ?_) e)
    exact Subtype.ext ((surgeryGlue_eq_pair_iff h hs fun e' =>
      (surgeryPair_eq_self_iff h _).1 e' hwf.1).2 hwf.2)
  exact cast (hD hwv).symm hDw

include h hs in
/-- A component with a set of folded whole curves lies over product cells. -/
theorem isProductClass_of_forall_fold (hA : IsArcSystem P.arc) {A : Point P.count → Prop}
    (harc : ∀ p, A (P.arc p) ↔ A p) (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
    (hallA : ∀ p, A p → K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)) {x w : Point P.count}
    (hw : A w) (hwS : flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x w) :
    IsProductClass h hs x := by
  have hF := h.isFolding_surgery hs hA
  have hfold := fun p => h.fold_iff hs p
  let fold : Point P.count → Prop := fun p => K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let B : Point P.count → Prop := fun y => A y ∨ A (surgeryGlue h hs y)
  have hBfold : ∀ y, B y → fold y := fun y e =>
    e.elim (hallA y) fun e => (hfold y).2.2.1 (hallA _ e)
  have hpg : ∀ y, fold y → surgeryGlue h hs y = surgeryPair h y := fun y hy =>
    (surgeryGlue_eq_pair_iff h hs fun e => (surgeryPair_eq_self_iff h _).1 e hy.1).2 hy.2
  have hb₁ : ∀ y, B y → B (P.flipPoint y) := fun y e => by
    rcases e with e | e
    · exact Or.inl ((hflip y).2 e)
    · refine Or.inr ?_
      have hy := hBfold y (Or.inr e)
      have hy' : fold (P.flipPoint (surgeryGlue h hs y)) := hallA _ ((hflip _).2 e)
      have : surgeryGlue h hs (P.flipPoint y) = P.flipPoint (surgeryGlue h hs y) := by
        have he : P.flipPoint (surgeryGlue h hs y) = surgeryPair h (P.flipPoint y) := by
          rw [hpg y hy, hF.pair_flip]
        refine (hpg _ ?_).trans he.symm
        rw [he] at hy'
        have hyK : K (P.upperGap s (P.flipPoint y)) := (h.mem_flipPoint_iff hs y).2 hy.1
        rw [surgeryPair_of_mem h hyK] at hy'
        simpa only [fold, (upperMate_spec (h.inward _ hyK)).1] using hy'
      rw [this]
      exact (hflip _).2 e
  have hb₀ : ∀ y, B y → B (P.arc y) := fun y e => by
    rcases e with e | e
    · exact Or.inl ((harc y).2 e)
    · refine Or.inr ?_
      rw [← hF.arc_glue]
      exact (harc _).2 e
  have hb₂ : ∀ y, B y → B (surgeryGlue h hs y) := fun y e => by
    rcases e with e | e
    · exact Or.inr (by rwa [hF.glue_glue])
    · exact Or.inl e
  have hle : S ≤ Setoid.ker B := flagSetoid_le
    (fun y => propext ⟨hb₀ y, fun e => P.arc_arc y ▸ hb₀ _ e⟩)
    (fun y => propext ⟨hb₁ y, fun e => P.flipPoint_flipPoint y ▸ hb₁ _ e⟩)
    fun y => propext ⟨hb₂ y, fun e => hF.glue_glue y ▸ hb₂ _ e⟩
  exact fun y hy => hBfold y
    (cast (hle (Setoid.trans' S (Setoid.symm' S hwS) hy)) (Or.inl hw))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
