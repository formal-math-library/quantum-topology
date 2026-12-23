/-
The series of the marked closure with free legs is group-like.
-/
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.MarkedClosure
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.StrandSplit
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Product
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# The series of rings with free legs

A series of diagrams on the pieces of `m` strands, closed with the marks of the windings and
desymmetrised at the strands, is a series of diagrams with free legs at `m` colours beside the
colour of the beads.  Each of its parts from one degree on the pieces is a combination of series
of marked diagrams.  When the splittings send the series on the pieces to its square, as they do
the image of a group-like series of chord diagrams, so they do the series with free legs, which
is then the exponential of its connected part.

## Main definitions

* `SkeinStructure.LoopExpansion.IsSplitSquare y`: the splittings send `y` to its square.
* `SkeinStructure.LoopExpansion.ringSymm k m`: the symmetrisation at the rings.
* `SkeinStructure.LoopExpansion.closureSeries k hc P hy`: the marked closure of a series.
* `SkeinStructure.LoopExpansion.freeSeries k hc P hy`: the same with free legs at the rings.

## Main results

* `SkeinStructure.LoopExpansion.isSplitSquare_strandClassHom`: group-like series of chord diagrams
  give such series.
* `SkeinStructure.LoopExpansion.freeTerm_mem_markedSpan`: the parts are marked diagrams.
* `SkeinStructure.LoopExpansion.splitDouble_component_freeSeries`: the series is group-like.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram StrandChord Finset
open scoped TensorProduct

namespace SkeinStructure.LoopExpansion

open Beads ColouredPrimitive

variable (k : Type*) [Field k] [CharZero k] (m : ℕ)

/-- The rings as a list of sites beside the colour of the beads. -/
abbrev ringSites : List (Option (Fin m)) := (List.finRange m).map some

/-- The list of the rings has no repetition. -/
theorem nodup_ringSites : (ringSites m).Nodup :=
  (List.nodup_finRange m).map (Option.some_injective _)

/-- The rings are plain colours on the one side and strands on the other. -/
theorem kinds_ringSites : ∀ t ∈ ringSites m,
    withColour (fun _ : Fin m => SiteKind.asterisk) t = SiteKind.asterisk ∧
      withColour (fun _ : Fin m => SiteKind.interval) t = SiteKind.interval := fun t ht => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨rfl, rfl⟩

/-- The colour of the beads keeps its kind. -/
theorem kinds_notMem_ringSites : ∀ t, t ∉ ringSites m →
    withColour (fun _ : Fin m => SiteKind.interval) t =
      withColour (fun _ : Fin m => SiteKind.asterisk) t
  | none, _ => rfl
  | some i, h => absurd (List.mem_map_of_mem (List.mem_finRange i)) h

/-- Free colours carry no link relations. -/
theorem withColour_asterisk_ne {S : Type} (s : Option S) :
    withColour (fun _ : S => SiteKind.asterisk) s ≠ SiteKind.circledAsterisk := by
  cases s <;> simp [withColour]

/-- Beside the colour of the beads all colours are plain. -/
theorem withColour_asterisk_eq {S : Type} (s : Option S) :
    withColour (fun _ : S => SiteKind.asterisk) s = SiteKind.asterisk := by
  cases s <;> rfl

/-- The symmetrisation at the rings, beside the colour of the beads. -/
def ringSymm : TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk) ≃ₗ[k]
    TangleSpace k (withColour fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv k (ringSites m) _ _ (nodup_ringSites m) (kinds_ringSites m)
    (kinds_notMem_ringSites m) withColour_asterisk_ne

/-- The splittings send a series on strands to its square. -/
def IsSplitSquare {ι : Type} (y : ℕ → TangleSpace k fun _ : ι => SiteKind.interval) : Prop :=
  ∀ d, TangleSpace.splitMap (fun _ => by simp) (TensorProduct.mk k _ _) (y d) =
    ∑ p ∈ antidiagonal d, y p.1 ⊗ₜ[k] y p.2

omit [CharZero k] in
variable {k} in
/-- A group-like series of chord diagrams is sent to its square by the splittings. -/
theorem isSplitSquare_strandClassHom {ι : Type} [DecidableEq ι] {E : CompletedChordAlgebra k ι}
    (hE : CompletedChordAlgebra.IsComulSquare k E) :
    IsSplitSquare k fun d =>
      strandClassHom k ι (GradedCompletion.component (ChordAlgebra.degreePart k ι) d E) :=
  fun d => by
  refine (splitMap_strandClass (fun _ => Or.inl rfl) _ _ _).trans ?_
  rw [hE d, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rfl

variable {m} {ι : Type} [Fintype ι] [DecidableEq ι] {c : Fin m → List ι} (hc : IsCutting c)
  (P : ι → k) {y : ℕ → TangleSpace k fun _ : ι => SiteKind.interval}
  (hy : ∀ j, y j ∈ TangleSpace.degreePart k _ j)

variable (y) in
/-- The term of degree `j + N` from the term of degree `j` on the pieces. -/
abbrev closureTerm (j N : ℕ) : TangleSpace k (withColour fun _ : Fin m => SiteKind.interval) :=
  markedClosure k hc P N (y j)

/-- The marked closure of a series. -/
def closureSeries : GradedCompletion
    (TangleSpace.degreePart k (withColour fun _ : Fin m => SiteKind.interval)) :=
  ⟨PowerSeries.mk fun d => ∑ p ∈ antidiagonal d, closureTerm k hc P y p.1 p.2, fun d => by
    rw [PowerSeries.coeff_mk]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← mem_antidiagonal.1 hp]
    exact markedClosure_mem_degreePart k hc P (hy p.1) p.2⟩

/-- The terms of the closure. -/
theorem component_closureSeries (d : ℕ) :
    GradedCompletion.component _ d (closureSeries k hc P hy) =
      ∑ p ∈ antidiagonal d, closureTerm k hc P y p.1 p.2 :=
  PowerSeries.coeff_mk d fun d => ∑ p ∈ antidiagonal d, closureTerm k hc P y p.1 p.2

variable (y) in
/-- The part of the series with free legs from the term of degree `j` on the pieces. -/
def freeTerm (j : ℕ) : ℕ → TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk) :=
  fun d => if j ≤ d then (ringSymm k m).symm (closureTerm k hc P y j (d - j)) else 0

include hy in
/-- **The parts are combinations of series of marked diagrams.** -/
theorem freeTerm_mem_markedSpan {M : Set (PowerSeries k)} (h1 : 1 ∈ M)
    (hM : ∀ t, PowerSeries.rescale (P t) (PowerSeries.exp k) ∈ M) (j : ℕ) :
    freeTerm k hc P y j ∈ markedSpan k (fun _ : Fin m => SiteKind.asterisk) M j := by
  obtain ⟨F, hF, hFj⟩ := markedSpan_le_map_symmetrization h1 j (List.finRange m)
    (fun _ : Fin m => SiteKind.asterisk) (fun _ => SiteKind.interval) (nodup_ringSites m)
    (kinds_ringSites m) (kinds_notMem_ringSites m)
    (markedClosure_mem_markedSpan k hc P h1 hM (hy j))
  refine Set.mem_of_eq_of_mem (funext fun d => ?_) hF
  have h : ringSymm k m (F d) = if j ≤ d then closureTerm k hc P y j (d - j) else 0 :=
    congrFun hFj d
  rw [freeTerm, ← (ringSymm k m).symm_apply_apply (F d), h]
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- The series with free legs at the rings. -/
def freeSeries : GradedCompletion
    (TangleSpace.degreePart k (withColour fun _ : Fin m => SiteKind.asterisk)) :=
  ⟨PowerSeries.mk fun d => ∑ j ∈ range (d + 1), freeTerm k hc P y j d, fun d => by
    rw [PowerSeries.coeff_mk]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.span_induction (p := fun F _ => F d ∈ TangleSpace.degreePart k _ d) ?_
      (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun r _ _ ha => Submodule.smul_mem _ r ha)
      (freeTerm_mem_markedSpan k hc P hy (M := Set.univ) trivial (fun _ => trivial) j)
    rintro _ ⟨D, f, -, -, rfl⟩
    exact expand_mem_degreePart k _ D f d⟩

/-- The terms with free legs. -/
theorem component_freeSeries (d : ℕ) :
    GradedCompletion.component _ d (freeSeries k hc P hy) =
      ∑ j ∈ range (d + 1), freeTerm k hc P y j d :=
  PowerSeries.coeff_mk d fun d => ∑ j ∈ range (d + 1), freeTerm k hc P y j d

/-- The series with free legs in the degrees of the chord diagrams and the marks. -/
theorem component_freeSeries_eq_sum (d : ℕ) :
    GradedCompletion.component _ d (freeSeries k hc P hy) =
      ∑ p ∈ antidiagonal d, (ringSymm k m).symm (closureTerm k hc P y p.1 p.2) := by
  rw [component_freeSeries, Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => (ringSymm k m).symm (closureTerm k hc P y i j)]
  exact Finset.sum_congr rfl fun j hj => if_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))

/-- **Symmetrised at the rings it is the marked closure.** -/
theorem ringSymm_component_freeSeries (d : ℕ) :
    ringSymm k m (GradedCompletion.component _ d (freeSeries k hc P hy)) =
      GradedCompletion.component _ d (closureSeries k hc P hy) := by
  rw [component_freeSeries_eq_sum, component_closureSeries, map_sum]
  exact Finset.sum_congr rfl fun p _ => (ringSymm k m).apply_symm_apply _

/-- The empty diagram has only itself as a reordering. -/
theorem reorderings_empty {S : Type} [DecidableEq S] (l : List S) :
    (TangleDiagram.empty S).reorderings l = [TangleDiagram.empty S] := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h : ∀ p : List (TangleDiagram.empty S).L, p = (TangleDiagram.empty S).legs s := fun p =>
      (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).trans
        (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).symm
    rw [reorderings_cons, ih, List.flatMap_singleton, ← h [], List.permutations_nil,
      List.map_singleton, h [], setLegs_self]

/-- The empty diagram on the rings is the unit. -/
theorem ringSymm_one : ringSymm k m (1 : TangleSpace k _) = 1 := by
  change symmetrization k (ringSites m) (withColour fun _ : Fin m => SiteKind.asterisk)
    (withColour fun _ => SiteKind.interval) (nodup_ringSites m) (kinds_ringSites m)
    (kinds_notMem_ringSites m) (TangleSpace.of k _ (TangleDiagram.empty _)) = _
  refine (TangleSpace.lift_of _ _ _ _ _ _ (TangleDiagram.empty (Option (Fin m)))).trans ?_
  rw [reorderings_empty, List.map_singleton, List.sum_singleton,
    List.prod_eq_one fun x hx => ?_, one_smul]
  · rfl
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  rw [show (TangleDiagram.empty (Option (Fin m))).numLegs t = 0 from
    List.length_eq_zero_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim)]
  simp

/-- The series begins with one. -/
theorem component_zero_freeSeries
    (h0 : y 0 = TangleSpace.of k _ (TangleDiagram.empty ι)) :
    GradedCompletion.component _ 0 (freeSeries k hc P hy) = 1 := by
  refine (ringSymm k m).injective ?_
  rw [ringSymm_component_freeSeries, component_closureSeries, Nat.antidiagonal_zero, sum_singleton,
    closureTerm, h0, ringSymm_one]
  refine (markedClosure_empty k hc P 0).trans ?_
  rw [if_pos rfl]
  let D := (TangleDiagram.empty ι).join c hc
  have : IsEmpty (attach D 0).V :=
    ⟨fun x => x.elim (fun v => v.elim) fun b => b.2.elim0⟩
  have : IsEmpty (attach D 0).L :=
    ⟨fun x => x.elim (fun v => v.elim) fun b => b.2.elim0⟩
  have : IsEmpty (TangleDiagram.empty (Option (Fin m))).V := ⟨fun x => x.elim⟩
  have : IsEmpty (TangleDiagram.empty (Option (Fin m))).L := ⟨fun x => x.elim⟩
  exact (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := attach D 0)
    (E := TangleDiagram.empty (Option (Fin m))) (Equiv.equivOfIsEmpty _ _)
    (Equiv.equivOfIsEmpty _ _) (fun x => x.elim (fun v => isEmptyElim v.1) fun l => isEmptyElim l)
    fun _ => SiteKind.SameLegs.of_eq _ ((List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).trans
      (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).symm))).symm

/-- The part from degree zero has no higher terms. -/
theorem freeTerm_zero (h0 : y 0 = TangleSpace.of k _ (TangleDiagram.empty ι)) {d : ℕ}
    (hd : 0 < d) : freeTerm k hc P y 0 d = 0 := by
  rw [freeTerm, if_pos (Nat.zero_le d), closureTerm, h0]
  exact (congrArg _ ((markedClosure_empty k hc P (d - 0)).trans
    (if_neg (by omega)))).trans (map_zero _)

/-- **A group-like series gives a series with free legs that the splittings square.** -/
theorem splitDouble_component_freeSeries (hys : IsSplitSquare k y) (d : ℕ) :
    splitDouble k _ (GradedCompletion.component _ d (freeSeries k hc P hy)) =
      GradedCompletion.component _ d (freeSeries k hc P hy * freeSeries k hc P hy) := by
  classical
  let f := (ringSymm k m).symm.toLinearMap
  let β := (LinearMap.mul k (TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk))).compl₁₂
    f f
  have hχ : ∀ x, TangleSpace.splitMap withColour_interval_ne β (ringSymm k m x) =
      splitDouble k _ x := fun x => by
    have h := TangleSpace.splitMap_symmetrizationAlong (k := k)
      (κ := withColour fun _ : Fin m => SiteKind.asterisk)
      (κ' := withColour fun _ : Fin m => SiteKind.interval) (ringSites m) (nodup_ringSites m)
      (kinds_ringSites m) (kinds_notMem_ringSites m) withColour_asterisk_ne withColour_interval_ne
      β x
    rw [← symmetrization_eq_symmetrizationAlong] at h
    refine h.trans (congrArg (fun γ => TangleSpace.splitMap _ γ x) (LinearMap.ext₂ fun a b => ?_))
    exact congrArg₂ (· * ·) ((ringSymm k m).symm_apply_apply a)
      ((ringSymm k m).symm_apply_apply b)
  rw [← hχ, ringSymm_component_freeSeries, component_closureSeries, map_sum,
    GradedCompletion.component_mul]
  simp only [component_freeSeries_eq_sum, Finset.sum_mul_sum]
  have hterm : ∀ j N, TangleSpace.splitMap withColour_interval_ne β (closureTerm k hc P y j N) =
      ∑ q ∈ antidiagonal N, ∑ r ∈ antidiagonal j,
        f (closureTerm k hc P y r.1 q.1) * f (closureTerm k hc P y r.2 q.2) := fun j N => by
    rw [closureTerm, splitMap_markedClosure hc P β (fun _ => by simp) N]
    refine Finset.sum_congr rfl fun q _ => ?_
    set γ := β.compl₁₂ (markedClosure k hc P q.1) (markedClosure k hc P q.2) with hγ
    have h := TangleSpace.map_splitMap (fun _ => by simp) (TensorProduct.mk k _ _)
      (TensorProduct.lift γ) (y j)
    rw [hys j, map_sum] at h
    refine ((congrArg (fun δ => TangleSpace.splitMap _ δ (y j))
      (LinearMap.ext₂ fun _ _ => rfl)).trans h.symm).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [TensorProduct.lift.tmul]
    rfl
  simp only [hterm]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.2.1 + x.1.2.1, x.2.2 + x.1.2.2), (x.2.1, x.1.2.1)⟩, (x.2.2, x.1.2.2)⟩)
    (fun x => ⟨⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), (x.1.2.2, x.2.2)⟩, (x.1.2.1, x.2.1)⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x _ => rfl
  all_goals simp only [Finset.mem_sigma, mem_antidiagonal, and_true] at hx ⊢
  · omega
  · omega
  · obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, g⟩⟩ := x
    obtain ⟨⟨-, h1⟩, h2⟩ := hx
    simp only at h1 h2 ⊢
    subst h1 h2
    rfl
  · obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, g⟩⟩ := x
    obtain ⟨⟨-, h1⟩, h2⟩ := hx
    simp only at h1 h2 ⊢
    subst h1 h2
    rfl

end SkeinStructure.LoopExpansion

end
