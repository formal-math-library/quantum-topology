/-
The pairing over the rings of the exponential of marked struts and graphs.
-/
import Canon.Lemmas.RingTheory.GradedCompletionExpMul
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.StrutPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.RingStruts
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Chain
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairedExp

/-!
# The pairing of an exponential of marked struts and graphs

At the rings a marked diagram stands for a series, and stacking multiplies the series.  So the
exponential of half the marked struts times a marked graph is the sum over the numbers and colours
of the struts of the series of the graph beside them, and its pairing over the rings has the total
value of the graph as loop parts.  If the logarithm is the struts plus marked graphs with
vertices, with as many as their degree less one, then the part with one loop is that of the closed
chains, and the part with more loops is a finite combination of total values.

## Main definitions

* `SkeinStructure.LoopExpansion.ringSeries T f`: the series of a marked diagram at the rings.
* `SkeinStructure.LoopExpansion.strutSum D`: half the sum of the struts marked by `D`.
* `SkeinStructure.LoopExpansion.vertexSpan k m M v`: the span of the series of the graphs with legs
  on vertices, at least `v` vertices and marks in `M`.

## Main results

* `SkeinStructure.LoopExpansion.pairedLoop_exp_strutSum_mul`: the graph beside the struts.
* `SkeinStructure.LoopExpansion.pairedLoop_exp_one`: the part with one loop.
* `SkeinStructure.LoopExpansion.exists_bound_pairedLoop_exp`: the parts with more loops.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- The series of a marked diagram at the rings. -/
def ringSeries (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k) :
    GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :=
  ⟨PowerSeries.mk (ringExpand T f), fun d => by
    rw [PowerSeries.coeff_mk, ringExpand_eq_sum]
    exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (Beads.degree_attach T n).trans (Beads.mem_degreeSet.1 hn), rfl⟩)⟩

omit [CharZero k] in
/-- The terms of the series of a marked diagram. -/
theorem component_ringSeries (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k)
    (d : ℕ) : GradedCompletion.component _ d (ringSeries T f) = ringExpand T f d :=
  PowerSeries.coeff_mk d (ringExpand T f)

omit [CharZero k] in
/-- Stacking is the product at the rings. -/
theorem castKinds_stack
    (hκ : ∀ s, Beads.withColour (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
      Beads.withColour (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk)
    (x y : TangleSpace k (Beads.withColour fun _ : Fin m => SiteKind.asterisk)) :
    castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm (stack k _ hκ x y) =
      castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm x *
        castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, add_mul, ha, hb]
  | hsmul r a ha => simp [map_smul, ha]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [map_smul, map_smul, ha, map_smul, mul_smul_comm]
    | hof E => rw [stack_of_of, castKinds_of, castKinds_of, castKinds_of, of_mul_of]

omit [CharZero k] in
/-- **Stacking multiplies the series.** -/
theorem ringSeries_mul (D E : TangleDiagram (Fin m)) (f : HalfEdge D.V D.L → PowerSeries k)
    (g : HalfEdge E.V E.L → PowerSeries k) :
    ringSeries D f * ringSeries E g =
      ringSeries (D.stack E) fun h => Sum.elim f g ((Beads.stackHalf D E).symm h) := by
  refine GradedCompletion.ext fun d => ?_
  have hκ : ∀ s, Beads.withColour (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
      Beads.withColour (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk := fun s => by
    cases s <;> exact Or.inr rfl
  simp only [GradedCompletion.component_mul, component_ringSeries, ringExpand,
    Beads.expand_stack k _ hκ, map_sum, castKinds_stack]

omit [CharZero k] in
/-- The empty diagram stands for `1`. -/
theorem ringSeries_empty (f : HalfEdge (TangleDiagram.empty (Fin m)).V
    (TangleDiagram.empty (Fin m)).L → PowerSeries k) :
    ringSeries (TangleDiagram.empty (Fin m)) f = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ringSeries, GradedCompletion.component_one, ringExpand_eq_sum]
  have : IsEmpty (HalfEdge (TangleDiagram.empty (Fin m)).V (TangleDiagram.empty (Fin m)).L) :=
    ⟨fun x => by rcases x with ⟨v, -⟩ | l <;> [exact v.elim; exact l.elim]⟩
  have hdeg : (TangleDiagram.empty (Fin m)).degree = 0 := by
    have : IsEmpty (TangleDiagram.empty (Fin m)).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty (Fin m)).L := inferInstanceAs (IsEmpty Empty)
    rw [TangleDiagram.degree, Fintype.card_eq_zero, Fintype.card_eq_zero]
  split_ifs with hd
  · subst hd
    rw [Finset.sum_eq_single 0 (fun n _ hn => absurd (Subsingleton.elim n 0) hn)
      fun h => absurd (Beads.mem_degreeSet.2 (by simp [hdeg])) h, Fintype.prod_empty, one_smul,
      stack_one_def]
    have : IsEmpty (Beads.attach (TangleDiagram.empty (Fin m)) 0).V :=
      inferInstanceAs (IsEmpty (Empty ⊕ Beads.Bead _))
    have : IsEmpty (Beads.attach (TangleDiagram.empty (Fin m)) 0).L :=
      inferInstanceAs (IsEmpty (Empty ⊕ Beads.Bead _))
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := TangleDiagram.empty _)
      (Equiv.equivOfIsEmpty Empty _) (Equiv.equivOfIsEmpty Empty _)
      (fun x => by rcases x with ⟨v, -⟩ | l <;> [exact v.elim; exact l.elim]) fun s => ?_)
    exact SiteKind.SameLegs.of_eq _
      ((List.eq_nil_iff_forall_not_mem.2 fun a _ => isEmptyElim a).trans List.map_nil.symm)
  · exact Finset.sum_eq_zero fun n hn =>
      absurd (by simpa [hdeg] using Beads.mem_degreeSet.1 hn) (Ne.symm hd)

omit [CharZero k] in
/-- Renamed marked diagrams stand for the same series. -/
theorem ringSeries_congr {D D' : TangleDiagram (Fin m)} (e : D.V ≃ D'.V) (g : D.L ≃ D'.L)
    (hG : ∀ h, D'.graph.pair (isoEquiv e g h) = isoEquiv e g (D.graph.pair h))
    (hs : ∀ l, D'.site (g l) = D.site l) (F : HalfEdge D'.V D'.L → PowerSeries k)
    {f : HalfEdge D.V D.L → PowerSeries k} (hf : ∀ h, f h = F (isoEquiv e g h)) :
    ringSeries D f = ringSeries D' F := by
  obtain rfl : f = fun h => F (isoEquiv e g h) := funext hf
  refine GradedCompletion.ext fun d => ?_
  rw [component_ringSeries, component_ringSeries, ringExpand, ringExpand,
    Beads.expand_iso e g ?_ ?_ ?_ F d]
  · refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (isoEquiv e g).surjective y
    rw [map_pair_apply, hG]
  · intro s
    change List.Perm _ _
    refine (List.perm_ext_iff_of_nodup (D'.legs_nodup s) ((D.legs_nodup s).map g.injective)).2
      fun a => ?_
    obtain ⟨l, rfl⟩ := g.surjective a
    rw [List.mem_map_of_injective g.injective]
    exact ⟨fun h => (show D.site l = s from (hs l).symm.trans (D'.site_eq_of_mem h)) ▸
        D.mem_legs_site l,
      fun h => (show D'.site (g l) = s from (hs l).trans (D.site_eq_of_mem h)) ▸
        D'.mem_legs_site (g l)⟩
  · rw [TangleDiagram.degree, TangleDiagram.degree, Fintype.card_congr e, Fintype.card_congr g]

omit [CharZero k] in
/-- Products at the rings commute. -/
theorem completion_mul_comm
    (x y : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) :
    x * y = y * x := by
  refine GradedCompletion.ext fun e => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => ringKinds_mul_comm k m _ _

variable (D : Matrix (Fin m) (Fin m) (PowerSeries k))

/-- The series of one strut. -/
def strutPiece (p : Fin m × Fin m) :
    GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :=
  ringSeries (strutsBeside (TangleDiagram.empty (Fin m)) fun _ : Fin 1 => p)
    (strutMarks D (fun _ : Fin 1 => p) fun _ => 1)

/-- Half the sum of the struts marked by `D`. -/
def strutSum : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :=
  (2 : k)⁻¹ • ∑ p, strutPiece D p

variable {D}

omit [CharZero k] in
/-- One strut more. -/
theorem ringSeries_strutsBeside_mul (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) {N : ℕ} (ξ : Fin N → Fin m × Fin m)
    (p : Fin m × Fin m) :
    ringSeries (strutsBeside T ξ) (strutMarks D ξ f) * strutPiece D p =
      ringSeries (strutsBeside T (Fin.snoc ξ p)) (strutMarks D (Fin.snoc ξ p) f) := by
  refine (ringSeries_mul (strutsBeside T ξ) _ (strutMarks D ξ f) _).trans ?_
  let E₀ := strutsBeside (TangleDiagram.empty (Fin m)) fun _ : Fin 1 => p
  let g : (T.L ⊕ Fin N × Bool) ⊕ (Empty ⊕ Fin 1 × Bool) ≃ T.L ⊕ Fin (N + 1) × Bool :=
    ((Equiv.refl _).sumCongr (Equiv.emptySum Empty _)).trans ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.refl _).sumCongr
        ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl Bool)))))
  refine ringSeries_congr (D := (strutsBeside T ξ).stack E₀)
    (D' := strutsBeside T (Fin.snoc ξ p)) (Equiv.sumEmpty T.V Empty) g (fun h => ?_) (fun l => ?_)
    _ fun h => ?_
  · obtain ⟨x | x, rfl⟩ := (Beads.stackHalf (strutsBeside T ξ) E₀).surjective h
    · refine Eq.trans ?_ (congrArg _ (stack_pair_inl (strutsBeside T ξ) E₀ x)).symm
      obtain ⟨y, rfl⟩ | ⟨u, b, rfl⟩ := keptHalf_or_end x
      · have h1 : ∀ y, isoEquiv (Equiv.sumEmpty T.V Empty) g
            (Beads.stackHalf (strutsBeside T ξ) E₀ (Sum.inl (keptHalf (Fin N) y))) =
              keptHalf (Fin (N + 1)) y := by
          rintro (⟨v, i⟩ | l') <;> rfl
        exact (congrArg _ (h1 y)).trans ((addStruts_keptHalf ..).trans ((h1 _).symm.trans
          (congrArg (fun z => isoEquiv (Equiv.sumEmpty T.V Empty) g
            (Beads.stackHalf (strutsBeside T ξ) E₀ (Sum.inl z)))
              (addStruts_keptHalf T.graph (Fin N) y).symm)))
      · rfl
    · refine Eq.trans ?_ (congrArg _ (stack_pair_inr (strutsBeside T ξ) E₀ x)).symm
      rcases x with ⟨v, i⟩ | v | ⟨u, b⟩
      · exact v.elim
      · exact v.elim
      · rfl
  · have hleft : ∀ y, ((strutsBeside T ξ).stack E₀).site (Sum.inl y) =
        (strutsBeside T ξ).site y := fun y => TangleDiagram.site_eq_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem ((strutsBeside T ξ).mem_legs_site y)))
    have hright : ∀ y, ((strutsBeside T ξ).stack E₀).site (Sum.inr y) = E₀.site y := fun y =>
      TangleDiagram.site_eq_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem (E₀.mem_legs_site y)))
    refine (congrFun (site_strutsBeside T _) (g l)).trans ?_
    rcases l with (l | ⟨u, b⟩) | v | ⟨u, b⟩
    · exact ((hleft _).trans (congrFun (site_strutsBeside T ξ) (Sum.inl l))).symm
    · refine Eq.trans ?_ ((hleft _).trans (congrFun (site_strutsBeside T ξ) (Sum.inr (u, b)))).symm
      change endColour (Fin.snoc ξ p) (Fin.castSucc u, b) = endColour ξ (u, b)
      simp [endColour]
    · exact v.elim
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      refine Eq.trans ?_ ((hright _).trans (congrFun
        (site_strutsBeside (TangleDiagram.empty (Fin m)) fun _ : Fin 1 => p) (Sum.inr (0, b)))).symm
      change endColour (Fin.snoc ξ p) (Fin.last N, b) = endColour (fun _ : Fin 1 => p) (0, b)
      simp [endColour]
  · obtain ⟨x | x, rfl⟩ := (Beads.stackHalf (strutsBeside T ξ) E₀).surjective h <;>
      rw [Equiv.symm_apply_apply]
    · rcases x with ⟨v, i⟩ | l | ⟨u, b⟩
      · rfl
      · rfl
      · change strutMarks D ξ f (Sum.inr (Sum.inr (u, b))) =
          strutMarks D (Fin.snoc ξ p) f (Sum.inr (Sum.inr (Fin.castSucc u, b)))
        cases b <;> simp [strutMarks]
    · rcases x with ⟨v, i⟩ | v | ⟨u, b⟩
      · exact v.elim
      · exact v.elim
      · obtain rfl : u = 0 := Subsingleton.elim _ _
        change strutMarks D (fun _ : Fin 1 => p) (fun _ => 1)
            (Sum.inr (Sum.inr (0, b)) : HalfEdge Empty (Empty ⊕ Fin 1 × Bool)) =
          strutMarks D (Fin.snoc ξ p) f (Sum.inr (Sum.inr (Fin.last N, b)))
        cases b <;> simp [strutMarks]

omit [CharZero k] in
/-- **The powers of the struts beside a graph.** -/
theorem ringSeries_mul_pow (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k)
    (N : ℕ) : ringSeries T f * (∑ p, strutPiece D p) ^ N =
      ∑ ξ : Fin N → Fin m × Fin m, ringSeries (strutsBeside T ξ) (strutMarks D ξ f) := by
  induction N with
  | zero =>
    rw [pow_zero, mul_one, Fintype.sum_unique]
    refine ringSeries_congr (D := T) (D' := strutsBeside T _) (Equiv.refl T.V)
      ((Equiv.sumEmpty T.L (Fin 0 × Bool)).symm : T.L ≃ T.L ⊕ Fin 0 × Bool) (fun h => ?_) (fun l =>
          ?_) _ fun h => ?_
    · have h1 : ∀ h : HalfEdge T.V T.L, isoEquiv (Equiv.refl T.V)
          (Equiv.sumEmpty T.L (Fin 0 × Bool)).symm h = keptHalf (Fin 0) h := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg _ (h1 h)).trans ((addStruts_keptHalf ..).trans (h1 _).symm)
    · exact congrFun (site_strutsBeside T _) (Sum.inl l)
    · rcases h with v | l <;> rfl
  | succ N ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    refine Eq.trans ?_ ((Fin.snocEquiv fun _ : Fin (N + 1) => Fin m × Fin m).sum_comp fun ξ =>
      ringSeries (strutsBeside T ξ) (strutMarks D ξ f))
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ξ _ =>
      ringSeries_strutsBeside_mul T f ξ p

omit [CharZero k] in
/-- A strut marked by a series without constant term has no term of degree zero. -/
theorem component_zero_strutPiece (p : Fin m × Fin m) :
    GradedCompletion.component _ 0 (strutPiece D p) = 0 := by
  refine (component_ringSeries (strutsBeside _ fun _ : Fin 1 => p) _ _).trans
    ((congrArg _ (Beads.expand_eq_zero_of_lt k _ (strutsBeside _ fun _ : Fin 1 => p) _ ?_)).trans
      (map_zero _))
  change 0 < (Fintype.card Empty + Fintype.card (Empty ⊕ Fin 1 × Bool)) / 2
  simp

omit [CharZero k] in
/-- The struts have no term of degree zero. -/
theorem component_zero_strutSum : GradedCompletion.component _ 0 (strutSum D) = 0 := by
  rw [strutSum, map_smul, map_sum, Finset.sum_eq_zero fun p _ => component_zero_strutPiece p,
    smul_zero]

variable (hD0 : ∀ i j, PowerSeries.X ∣ D i j)
include hD0

/-- More marked struts than the degree leave nothing for the pairing. -/
theorem pairRings_ringExpand_strutsBeside_eq_zero (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) {j d : ℕ} (hdj : d < j) (r : Fin m → ℕ)
    (ξ : Fin j → Fin m × Fin m) :
    pairRings SiteKind.asterisk (Or.inl rfl) r
      (ringExpand (strutsBeside T ξ) (strutMarks D ξ f) (d + ∑ i, r i)) = 0 := by
  suffices h : ∀ F : HalfEdge (strutsBeside T ξ).V (strutsBeside T ξ).L → PowerSeries k,
      (∀ u, PowerSeries.constantCoeff (F (Sum.inr (Sum.inr (u, false)))) = 0) →
        pairRings SiteKind.asterisk (Or.inl rfl) r
          (ringExpand (strutsBeside T ξ) F (d + ∑ i, r i)) = 0 from
    h _ fun u => PowerSeries.X_dvd_iff.1 (hD0 _ _)
  intro F hF
  rw [ringExpand_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  by_cases hr : ∀ i, (strutsBeside T ξ).numLegs i = 2 * r i
  swap
  · rw [map_smul, pairRings_of_eq_zero r (Beads.attach _ n) (fun h => hr fun i =>
      (Beads.numLegs_attach_some _ n i).symm.trans (h i)), smul_zero]
  have hdeg := Beads.mem_degreeSet.1 hn
  have hL : Fintype.card (strutsBeside T ξ).L = 2 * ∑ i, r i := by
    rw [Finset.mul_sum, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := (strutsBeside T ξ).site) (t := Finset.univ) (fun _ _ =>
        Finset.mem_coe.2 (Finset.mem_univ _))]
    exact Finset.sum_congr rfl fun i _ =>
      (numLegs_eq_card_filter (strutsBeside T ξ) i).symm.trans (hr i)
  rw [TangleDiagram.degree, hL] at hdeg
  by_cases h0 : ∃ u : Fin j, n (Sum.inr (Sum.inr (u, false))) = 0
  · obtain ⟨u, hu⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ
      (Sum.inr (Sum.inr (u, false)) : HalfEdge (strutsBeside T ξ).V (strutsBeside T ξ).L)),
      zero_smul, map_zero]
    rw [hu, PowerSeries.coeff_zero_eq_constantCoeff]
    exact hF u
  · push Not at h0
    have hsum : j ≤ ∑ h, n h := by
      calc j = ∑ _u : Fin j, 1 := by simp
        _ ≤ ∑ u : Fin j, n (Sum.inr (Sum.inr (u, false))) :=
          Finset.sum_le_sum fun u _ => Nat.one_le_iff_ne_zero.2 (h0 u)
        _ ≤ ∑ h, n h := by
          rw [← Finset.sum_image (g := fun u : Fin j =>
            (Sum.inr (Sum.inr (u, false)) : HalfEdge (strutsBeside T ξ).V (strutsBeside T ξ).L))
            (fun a _ b _ e => congrArg Prod.fst (Sum.inr_injective (Sum.inr_injective e)))]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- **The pairing of a marked graph beside the exponential of the struts** has its total values
as loop parts. -/
theorem pairedLoop_exp_strutSum_mul (ℓ : ℕ) (a : Fin m → k) (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) {N d : ℕ} (hN : Fintype.card T.L + d + 1 ≤ N) :
    pairedLoop a N ℓ d (GradedCompletion.exp (strutSum D) * ringSeries T f) =
      if Fintype.card T.V / 2 ≤ d then
        totalValue ℓ (Matrix.diagonal fun i => 2 * a i) D T.graph T.site f
          (d - Fintype.card T.V / 2)
      else 0 := by
  rw [← sum_loopComponent_ringPairing_strutsBeside ℓ T f a hD0 d (M := d + 1) (N' := N)
    (Nat.lt_succ_self d) (by omega)]
  simp only [pairedLoop_apply, ringPairing_apply, map_sum, map_smul, Finset.smul_sum]
  conv_rhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range (d + 1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [GradedCompletion.component_exp_mul component_zero_strutSum]
  simp only [map_sum, map_smul, Finset.smul_sum]
  have hterm : ∀ j, (GradedCompletion.component _ (d + ∑ i, r i))
      (strutSum D ^ j * ringSeries T f) = ((2 : k)⁻¹) ^ j • ∑ ξ : Fin j → Fin m × Fin m,
        ringExpand (strutsBeside T ξ) (strutMarks D ξ f) (d + ∑ i, r i) := fun j => by
    rw [completion_mul_comm, strutSum, smul_pow, mul_smul_comm, map_smul, ringSeries_mul_pow,
      map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ξ _ =>
      component_ringSeries (strutsBeside T ξ) _ _)
  simp only [hterm, map_smul, map_sum, Finset.smul_sum]
  refine ((Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ d + ∑ i, r i + 1))
    fun j _ hj => ?_).symm).trans (Finset.sum_congr rfl fun j _ => ?_)
  · refine Finset.sum_eq_zero fun ξ _ => ?_
    rw [pairRings_ringExpand_strutsBeside_eq_zero hD0 T f
      (by simpa using hj) r ξ, map_zero, smul_zero, smul_zero, smul_zero]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    rw [strutWeight, Nat.cast_mul, mul_inv, Nat.cast_pow, inv_pow, map_inv₀, map_natCast]
    push_cast
    ring

omit hD0

/-- The series at the rings of graphs with legs on vertices, at least `v` vertices and marks in
`M`, spanned. -/
def vertexSpan (k : Type*) [Field k] (m : ℕ) (M : Set (PowerSeries k)) (v : ℕ) :
    Submodule k
      (GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))) :=
  Submodule.span k {x | ∃ (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k),
    T.graph.LegsOnVertices ∧ v ≤ Fintype.card T.V ∧ (∀ h, f h ∈ M) ∧ x = ringSeries T f}

variable {M : Set (PowerSeries k)}

omit [CharZero k] in
/-- Fewer vertices are weaker. -/
theorem vertexSpan_anti {v w : ℕ} (h : v ≤ w) : vertexSpan k m M w ≤ vertexSpan k m M v :=
  Submodule.span_mono fun _ ⟨T, f, hT, hw, hf, hx⟩ => ⟨T, f, hT, h.trans hw, hf, hx⟩

omit [CharZero k] in
/-- The vertices add under products. -/
theorem mul_mem_vertexSpan {v w : ℕ}
    {x y : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ vertexSpan k m M v) (hy : y ∈ vertexSpan k m M w) :
    x * y ∈ vertexSpan k m M (v + w) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem x hx =>
    obtain ⟨T, f, hT, hv, hf, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem y hy =>
      obtain ⟨U, g, hU, hw, hg, rfl⟩ := hy
      refine Submodule.subset_span ⟨T.stack U, _, ?_, ?_, fun h => ?_, ringSeries_mul T U f g⟩
      · rintro (l | l)
        · obtain ⟨⟨q, i⟩, hq⟩ := hT l
          exact ⟨(Sum.inl q, i), (stack_pair_inl T U (Sum.inr l)).trans (by rw [hq]; rfl)⟩
        · obtain ⟨⟨q, i⟩, hq⟩ := hU l
          exact ⟨(Sum.inr q, i), (stack_pair_inr T U (Sum.inr l)).trans (by rw [hq]; rfl)⟩
      · change _ ≤ Fintype.card (T.V ⊕ U.V)
        rw [Fintype.card_sum]
        omega
      · rcases hh : (Beads.stackHalf T U).symm h with z | z
        · exact hf z
        · exact hg z

omit [CharZero k] in
/-- The powers of a span element. -/
theorem pow_mem_vertexSpan (h1 : (1 : PowerSeries k) ∈ M) {v : ℕ}
    {x : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
    (hx : x ∈ vertexSpan k m M v) (n : ℕ) : x ^ n ∈ vertexSpan k m M (n * v) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← ringSeries_empty (m := m) (k := k) fun _ => 1]
    exact Submodule.subset_span
      ⟨_, _, fun l => Empty.elim l, Nat.zero_le _, fun _ => h1, rfl⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_vertexSpan ih hx

omit [CharZero k] in
/-- The series of a marked diagram has at least the excess of its vertices. -/
theorem ringSeries_mem_excessSeries (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) :
    ringSeries T f ∈ excessSeries k m (Fintype.card T.V) := fun e => by
  rw [component_ringSeries, ringExpand_eq_sum]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨Beads.attach T n, ?_, rfl⟩)
  rw [Beads.numLegs_attach_none]
  change _ ≤ Fintype.card (T.V ⊕ Beads.Bead n)
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

omit [CharZero k] in
/-- A span element has at least the excess of its vertices. -/
theorem vertexSpan_le_excessSeries (v : ℕ) : vertexSpan k m M v ≤ excessSeries k m v :=
  Submodule.span_le.2 fun _ ⟨T, f, _, hv, _, hx⟩ =>
    hx ▸ excessSeries_anti hv (ringSeries_mem_excessSeries T f)

omit [CharZero k] in
/-- A connected diagram with a vertex has its legs on vertices. -/
theorem legsOnVertices_of_connected (T : TangleDiagram (Fin m)) (hc : T.graph.Connected)
    (hV : 0 < Fintype.card T.V) : T.graph.LegsOnVertices := fun l => by
  rcases hl : T.graph.pair (Sum.inr l) with p | l'
  · exact ⟨p, rfl⟩
  exfalso
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hV
  have key : ∀ b, T.graph.Linked (Sum.inr l) b → b = Sum.inr l ∨ b = Sum.inr l' := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rcases x with ⟨w, i⟩ | x
      · rcases ih with h | h <;> simp [vertexOf] at h
      · rcases ih with h | h
        · obtain rfl : x = l := by simpa [vertexOf] using h
          exact Or.inr (by rw [hl]; rfl)
        · obtain rfl : x = l' := by simpa [vertexOf] using h
          exact Or.inl (by rw [← hl, T.graph.pair_pair]; rfl)
  rcases key _ (hc.2 _ (Sum.inl v)) with h | h <;> exact Sum.inl_ne_inr h

omit [CharZero k] in
/-- **A combination of connected diagrams with a vertex** has at least one vertex and at most
one fewer than its degree. -/
theorem exists_mem_vertexSpan_of_mem_vertexMarkedSpan {δ : ℕ}
    {y : ℕ → TangleSpace k (Beads.withColour fun _ : Fin m => SiteKind.asterisk)}
    (hy : y ∈ vertexMarkedSpan k (fun _ : Fin m => SiteKind.asterisk) M δ) :
    ∃ x ∈ vertexSpan k m M (max 1 (δ - 1)), ∀ d, GradedCompletion.component _ d x =
      castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm (y d) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, f, hc, rfl, hV, hf, rfl⟩ := hy
    have := (Beads.card_legs_le_and_degree_le_of_connected T hc).2
    exact ⟨ringSeries T f, Submodule.subset_span ⟨T, f,
      legsOnVertices_of_connected T hc hV, by omega, hf, rfl⟩, component_ringSeries T f⟩
  | zero => exact ⟨0, zero_mem _, fun d => by rw [map_zero, Pi.zero_apply, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨z, hz, hz'⟩ := hb
    exact ⟨x + z, add_mem hx hz, fun d => by rw [map_add, hx', hz', Pi.add_apply, map_add]⟩
  | smul c a _ ha =>
    obtain ⟨x, hx, hx'⟩ := ha
    exact ⟨c • x, Submodule.smul_mem _ c hx,
      fun d => by rw [map_smul, hx', Pi.smul_apply, map_smul]⟩

omit [CharZero k] in
/-- Connected diagrams of degree at least two have a vertex. -/
theorem connectedMarkedSpan_le_vertexMarkedSpan {δ : ℕ} (hδ : 2 ≤ δ) :
    Beads.connectedMarkedSpan k (fun _ : Fin m => SiteKind.asterisk) M δ ≤
      vertexMarkedSpan k (fun _ : Fin m => SiteKind.asterisk) M δ :=
  Submodule.span_mono fun _ ⟨T, f, hc, hd, hf, hF⟩ =>
    ⟨T, f, hc, hd, by have := (Beads.card_legs_le_and_degree_le_of_connected T hc).2; omega, hf, hF⟩

omit [CharZero k] in
/-- Half the sum of the struts in the spelling with one mark on the first end. -/
theorem component_strutSum (d : ℕ) :
    GradedCompletion.component _ d (strutSum D) =
      castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
        (((2 : k)⁻¹ • ∑ i, ∑ j, strutExpand k i j (D i j)) d) := by
  rw [strutSum, map_smul, map_sum, Fintype.sum_prod_type, Pi.smul_apply, map_smul]
  simp only [Finset.sum_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  refine (component_ringSeries (ringStrut i j) _ d).trans ?_
  refine congrArg (fun f => castKinds k _ (Beads.expand k _ (ringStrut i j) f d))
    (funext fun x => ?_)
  rcases eq_strutEnd_or x with rfl | rfl
  · exact (Function.update_self (strutEnd i j) (D i j) fun _ => (1 : PowerSeries k)).symm
  · exact (Function.update_of_ne (strutFoot_ne i j) _ fun _ => (1 : PowerSeries k)).symm

section exponential

variable {R : ℕ → GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
  (hR : ∀ δ, R δ ∈ vertexSpan k m M (max 1 (δ - 1)))
  (hR0 : R 0 = 0) (hlow : ∀ δ e, e < δ → GradedCompletion.component _ e (R δ) = 0)
  {L : GradedCompletion (degreePart k (ringKinds m SiteKind.asterisk SiteKind.asterisk))}
  (hL : ∀ e, GradedCompletion.component _ e L = GradedCompletion.component _ e (strutSum D) +
    ∑ δ ∈ Finset.range (e + 1), GradedCompletion.component _ e (R δ))

omit [CharZero k] in
/-- The struts have excess zero. -/
theorem strutSum_mem_excessSeries (D : Matrix (Fin m) (Fin m) (PowerSeries k)) :
    strutSum D ∈ excessSeries k m 0 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ =>
    excessSeries_anti (Nat.zero_le _) (ringSeries_mem_excessSeries _ _))

include hR hR0 hlow hL in
/-- The finitely many terms of the exponential with `ℓ` loops. -/
theorem pairedLoop_exp_eq_sum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin m → k) (N d : ℕ) :
    pairedLoop a N ℓ d (GradedCompletion.exp L) = ∑ j ∈ Finset.range (2 * ℓ - 1),
      algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • pairedLoop a N ℓ d
        (GradedCompletion.exp (strutSum D) * (∑ δ ∈ Finset.range (2 * ℓ), R δ) ^ j) := by
  set Y := ∑ δ ∈ Finset.range (2 * ℓ), R δ with hY
  have hR0' : ∀ δ, GradedCompletion.component _ 0 (R δ) = 0 := fun δ => by
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · rw [hR0, map_zero]
    · exact hlow δ 0 hδ
  have hY0 : GradedCompletion.component _ 0 Y = 0 := by
    rw [hY, map_sum]
    exact Finset.sum_eq_zero fun δ _ => hR0' δ
  have hYe : Y ∈ excessSeries k m 1 := Submodule.sum_mem _ fun δ _ =>
    excessSeries_anti (le_max_left _ _) (vertexSpan_le_excessSeries _ (hR δ))
  have hZ : ∀ e, GradedCompletion.component _ e (L - strutSum D - Y) =
      ∑ δ ∈ Finset.range (e + 1) with 2 * ℓ ≤ δ, GradedCompletion.component _ e (R δ) := fun e => by
    rw [map_sub, map_sub, hL, add_sub_cancel_left, hY, map_sum, sub_eq_iff_eq_add,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (e + 1)) (2 * ℓ ≤ ·)]
    refine congrArg (_ + ·) (Finset.sum_subset (fun δ hδ => ?_) fun δ hδ hδ' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hδ ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not] at hδ hδ'
      exact hlow δ e (by omega)
  have hL' : L = strutSum D + Y + (L - strutSum D - Y) := by abel
  rw [hL', pairedLoop_exp a N hℓ component_zero_strutSum (strutSum_mem_excessSeries D) hY0 hYe
    (by
      rw [hZ]
      exact Finset.sum_eq_zero fun δ _ => hR0' δ) (fun e => by
      rw [hZ]
      exact Submodule.sum_mem _ fun δ hδ => excessPart_anti
        (by have := (Finset.mem_filter.1 hδ).2; omega) (vertexSpan_le_excessSeries _ (hR δ) e))]

include hD0 hR hR0 hlow hL in
/-- **The part with one loop** is that of the closed chains of struts. -/
theorem pairedLoop_exp_one (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i) (a : Fin m → k)
    {N d : ℕ} (hN : d + 1 ≤ N) :
    pairedLoop a N 1 d (GradedCompletion.exp L) =
      ((1 / 2 : k) * ∑ j ∈ Finset.range d, (((j + 1 : ℕ) : k))⁻¹ * PowerSeries.coeff d
        (((Matrix.diagonal fun i => 2 * a i).map PowerSeries.C * D) ^ (j + 1)).trace) •
          spokedWheel k d := by
  have : IsEmpty (TangleDiagram.empty (Fin m)).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Fin m)).L := inferInstanceAs (IsEmpty Empty)
  rw [pairedLoop_exp_eq_sum hR hR0 hlow hL le_rfl, show 2 * 1 - 1 = 1 from rfl,
      Finset.sum_range_one,
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul,
    ← ringSeries_empty (m := m) (k := k) fun _ => 1,
    pairedLoop_exp_strutSum_mul hD0 1 a _ _ (by simpa using hN)]
  simp only [Fintype.card_eq_zero, Nat.zero_div, Nat.zero_le, if_true, Nat.sub_zero]
  exact totalValue_one (Matrix.isSymm_diagonal _) hD d

include hD0 hR hR0 hlow hL in
/-- **The parts with `ℓ` loops** are, for bounds on the numbers of pairs that exceed the degree
by a constant, a combination of total values of graphs with legs on vertices. -/
theorem exists_bound_pairedLoop_exp (h1 : (1 : PowerSeries k) ∈ M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (a : Fin m → k) :
    ∃ B, ∀ N : ℕ → ℕ, (∀ d, d + B ≤ N d) →
      (fun d => pairedLoop a (N d) ℓ d (GradedCompletion.exp L)) ∈ Submodule.span k
        {F | ∃ (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k),
          T.graph.LegsOnVertices ∧ (∀ h, f h ∈ M) ∧ F = fun d => if Fintype.card T.V / 2 ≤ d then
            totalValue ℓ (Matrix.diagonal fun i => 2 * a i) D T.graph T.site f
              (d - Fintype.card T.V / 2) else 0} := by
  set P := Submodule.span k {F : ℕ → OpenSpace k |
    ∃ (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k),
      T.graph.LegsOnVertices ∧ (∀ h, f h ∈ M) ∧ F = fun d => if Fintype.card T.V / 2 ≤ d then
        totalValue ℓ (Matrix.diagonal fun i => 2 * a i) D T.graph T.site f
          (d - Fintype.card T.V / 2) else 0}
  have step : ∀ {x}, x ∈ vertexSpan k m M 0 → ∃ B, ∀ N : ℕ → ℕ, (∀ d, d + B ≤ N d) →
      (fun d => pairedLoop a (N d) ℓ d (GradedCompletion.exp (strutSum D) * x)) ∈ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T, f, hT, -, hf, rfl⟩ := hx
      refine ⟨Fintype.card T.L + 1, fun N hN => Submodule.subset_span ⟨T, f, hT, hf, ?_⟩⟩
      funext d
      exact pairedLoop_exp_strutSum_mul hD0 ℓ a T f (by have := hN d; omega)
    | zero =>
      exact ⟨0, fun N _ => by simp only [mul_zero, map_zero]; exact P.zero_mem⟩
    | add u v _ _ hu hv =>
      obtain ⟨B, hB⟩ := hu
      obtain ⟨B', hB'⟩ := hv
      refine ⟨B + B', fun N hN => ?_⟩
      simp only [mul_add, map_add]
      exact P.add_mem (hB N fun d => by have := hN d; omega)
        (hB' N fun d => by have := hN d; omega)
    | smul c u _ hu =>
      obtain ⟨B, hB⟩ := hu
      refine ⟨B, fun N hN => ?_⟩
      simp only [mul_smul_comm, map_smul]
      exact P.smul_mem c (hB N hN)
  have hY : ∑ δ ∈ Finset.range (2 * ℓ), R δ ∈ vertexSpan k m M 0 :=
    Submodule.sum_mem _ fun δ _ => vertexSpan_anti (Nat.zero_le _) (hR δ)
  choose B hB using fun j : ℕ => step (vertexSpan_anti (Nat.zero_le _)
    (pow_mem_vertexSpan h1 hY j))
  refine ⟨∑ j ∈ Finset.range (2 * ℓ - 1), B j, fun N hN => ?_⟩
  rw [show (fun d => pairedLoop a (N d) ℓ d (GradedCompletion.exp L)) =
    ∑ j ∈ Finset.range (2 * ℓ - 1), algebraMap ℚ k ((j.factorial : ℚ)⁻¹) •
      fun d => pairedLoop a (N d) ℓ d
        (GradedCompletion.exp (strutSum D) * (∑ δ ∈ Finset.range (2 * ℓ), R δ) ^ j) from
    funext fun d => by
      rw [pairedLoop_exp_eq_sum hR hR0 hlow hL hℓ, Finset.sum_apply]
      rfl]
  refine P.sum_mem fun j hj => P.smul_mem _ (hB j N fun d => ?_)
  have := hN d
  have := Finset.single_le_sum (fun i _ => Nat.zero_le (B i)) hj
  omega

end exponential

end SkeinStructure.LoopExpansion

end
