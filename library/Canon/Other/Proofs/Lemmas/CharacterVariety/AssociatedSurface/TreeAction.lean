import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Splitting
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint

/-!
# The action on the tree at a lift of an ideal point

At a lift `(Q, y)` of an ideal point `x` a trace function is regular at `x` exactly when the
tautological trace is integral at `y`. A matrix in `SL₂` fixes a vertex of the tree exactly when
its trace is integral. As some trace function has a pole at `x`, no vertex is fixed by the group.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F}

/-- If the span over `O` of two independent vectors contains the images of both and their
preimages under `g`, its class is fixed by `g`. -/
theorem exists_fixed_of_span_pair {g : SL(2, F)} {e f : Fin 2 → F}
    (hef : LinearIndependent F ![e, f]) {r₁ s₁ r₂ s₂ r₃ s₃ r₄ s₄ : O}
    (he : matrixMap (O := O) g e = r₁ • e + s₁ • f) (hf : matrixMap (O := O) g f = r₂ • e + s₂ • f)
    (he' : matrixMap (O := O) g (r₃ • e + s₃ • f) = e)
    (hf' : matrixMap (O := O) g (r₄ • e + s₄ • f) = f) : ∃ v : Vertex O, g • v = v := by
  set L : Submodule O (Fin 2 → F) := Submodule.span O {e, f} with hL
  have hlat : Submodule.IsLattice F L := by
    refine ⟨Submodule.fg_span ((Set.finite_singleton f).insert e), ?_⟩
    refine top_le_iff.mp ?_
    rw [← hef.span_eq_top_of_card_eq_finrank (by simp), Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.singleton_union]
    exact Submodule.span_mono Submodule.subset_span
  refine ⟨Vertex.of ⟨L, hlat⟩, ?_⟩
  rw [smul_of]
  congr 2
  show L.map (matrixMap g) = L
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [hL, Submodule.map_span, Submodule.span_le, Set.image_pair]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_span_pair.mpr ⟨_, _, he.symm⟩
    · exact Submodule.mem_span_pair.mpr ⟨_, _, hf.symm⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, he'⟩
    · exact ⟨_, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, hf'⟩

/-- A matrix of determinant one whose trace lies in the valuation subring fixes a vertex. -/
theorem exists_fixed_of_trace_mem (g : SL(2, F))
    (h : (g : Matrix (Fin 2) (Fin 2) F).trace ∈ O) : ∃ v : Vertex O, g • v = v := by
  set a := g.1 0 0 with ha
  set b := g.1 0 1 with hb
  set c := g.1 1 0 with hc
  set d := g.1 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  set t : O := ⟨a + d, by rw [ha, hd, ← Matrix.trace_fin_two]; exact h⟩ with ht
  have happ : ∀ x y : F, matrixMap (O := O) g ![x, y] = ![a * x + b * y, c * x + d * y] := by
    intro x y
    rw [matrixMap_apply, Matrix.eta_fin_two g.1]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hb, hc, hd]
  have hs : ∀ (r : O) (x : F), r • x = (r : F) * x := fun _ _ => rfl
  by_cases hc0 : c = 0
  · by_cases hb0 : b = 0
    · -- a diagonal matrix with integral trace has integral entries
      have had : a * d = 1 := by linear_combination hdet + c * hb0
      have haO : a ∈ O := by
        rcases O.mem_or_inv_mem a with hm | hm
        · exact hm
        · have : a = (a + d) - a⁻¹ := by
            rw [eq_inv_of_mul_eq_one_right had]; ring
          rw [this]
          exact sub_mem t.2 hm
      have hdO : d ∈ O := by
        rw [show d = (a + d) - a by ring]
        exact sub_mem t.2 haO
      refine exists_fixed_of_span_pair (e := ![1, 0]) (f := ![0, 1]) ?_ (r₁ := ⟨a, haO⟩) (s₁ := 0)
        (r₂ := 0) (s₂ := ⟨d, hdO⟩) (r₃ := ⟨d, hdO⟩) (s₃ := 0) (r₄ := 0) (s₄ := ⟨a, haO⟩) ?_ ?_ ?_ ?_
      · exact LinearIndependent.pair_iff.mpr fun s u hsu => by simpa using hsu
      all_goals simp [happ, hb0, hc0, hs, had, mul_comm d a]
    · refine exists_fixed_of_span_pair (e := ![0, 1]) (f := ![b, d]) ?_ (r₁ := 0) (s₁ := 1)
        (r₂ := -1) (s₂ := t) (r₃ := t) (s₃ := -1) (r₄ := 1) (s₄ := 0) ?_ ?_ ?_ ?_
      · refine LinearIndependent.pair_iff.mpr fun s u hsu => ?_
        have h0 := congrFun hsu 0
        have h1 := congrFun hsu 1
        simp [hb0] at h0 h1
        exact ⟨by simpa [h0] using h1, h0⟩
      all_goals ext i; fin_cases i <;> simp [happ, ht, hs] <;>
        first | linear_combination hdet | linear_combination -hdet | ring
  · refine exists_fixed_of_span_pair (e := ![1, 0]) (f := ![a, c]) ?_ (r₁ := 0) (s₁ := 1)
      (r₂ := -1) (s₂ := t) (r₃ := t) (s₃ := -1) (r₄ := 1) (s₄ := 0) ?_ ?_ ?_ ?_
    · refine LinearIndependent.pair_iff.mpr fun s u hsu => ?_
      have h0 := congrFun hsu 0
      have h1 := congrFun hsu 1
      simp [hc0] at h0 h1
      exact ⟨by simpa [h1] using h0, h1⟩
    all_goals ext i; fin_cases i <;> simp [happ, ht, hs] <;>
        first | linear_combination hdet | linear_combination -hdet | ring

end Canon.BassSerreTree

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G] {P : Ideal (coordinateRing G)} [hP : P.IsPrime]
  {x : ValuationSubring P.ResidueField}
  {Q : Ideal (representationRing G)} [Q.IsPrime] {y : ValuationSubring Q.ResidueField}

/-- A trace function is regular at the point lifted exactly when the trace of the tautological
representation is integral at the lift. -/
theorem IsLift.isRegularAt_iff_trace_mem (h : IsLift P x Q y) (g : G) :
    IsRegularAt P x (regularTraceFunction G g) ↔
      (tautologicalRepresentation Q g).1.trace ∈ y := by
  have := h.lies_over (MvPolynomial.X g) 1
    (by rw [map_one]; exact fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))
  simp only [map_one, div_one] at this
  have htr : (tautologicalRepresentation Q g).1.trace =
      algebraMap _ Q.ResidueField (traceElement G g : representationRing G) :=
    (AddMonoidHom.map_trace
      (algebraMap (representationRing G) Q.ResidueField).toAddMonoidHom _).symm
  rw [htr]
  simpa [IsRegularAt, characterPolynomialMap, representationPolynomialMap] using this

/-- Some trace function has a pole at every ideal point of a curve of characters. -/
theorem IsIdealPoint.exists_regularTraceFunction_pole (h : IsIdealPoint P x) :
    ∃ g, ¬ IsRegularAt P x (regularTraceFunction G g) := by
  by_contra! hv
  obtain ⟨f, hf⟩ := h.exists_pole
  have hle : (⊤ : Subalgebra ℂ (coordinateRing G)) ≤
      (Algebra.adjoin ℂ (Set.range (regularTraceFunction G))) := by
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem f hm => obtain ⟨g, rfl⟩ := hm; exact Algebra.subset_adjoin ⟨g, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | mul a b _ _ iha ihb => exact mul_mem iha ihb
  refine hf ?_
  clear hf
  induction hle (Algebra.mem_top (x := f)) using Algebra.adjoin_induction with
  | mem f hm => obtain ⟨g, rfl⟩ := hm; exact hv g
  | algebraMap c =>
    rw [IsRegularAt, ← IsScalarTower.algebraMap_apply]
    exact h.algebraMap_mem c
  | add a b _ _ iha ihb => rw [IsRegularAt, map_add]; exact add_mem iha ihb
  | mul a b _ _ iha ihb => rw [IsRegularAt, map_mul]; exact mul_mem iha ihb

/-- An element whose trace is regular at the point lifted fixes a vertex of the tree of the
lift. -/
theorem IsLift.exists_fixed_of_isRegularAt (h : IsLift P x Q y) {g : G}
    (hg : IsRegularAt P x (regularTraceFunction G g)) :
    ∃ v : BassSerreTree.Vertex y, tautologicalRepresentation Q g • v = v :=
  BassSerreTree.exists_fixed_of_trace_mem _ ((h.isRegularAt_iff_trace_mem g).1 hg)

/-- An element with a vertex that it fixes in the tree of a lift has its trace function regular
at the point lifted. -/
theorem IsLift.isRegularAt_of_fixed (h : IsLift P x Q y) {g : G} {v : BassSerreTree.Vertex y}
    (hv : tautologicalRepresentation Q g • v = v) :
    IsRegularAt P x (regularTraceFunction G g) := by
  have := h.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible y
  exact (h.isRegularAt_iff_trace_mem g).2 (BassSerreTree.trace_mem_of_fixes hπ hv)

/-- The group fixes no vertex of the tree of a lift of an ideal point. -/
theorem IsLift.isNontrivialAction (h : IsLift P x Q y) :
    BassSerreTree.IsNontrivialAction y (tautologicalRepresentation Q) := by
  intro v
  obtain ⟨g, hg⟩ := h.isIdealPoint.exists_regularTraceFunction_pole
  exact ⟨g, fun hv => hg (h.isRegularAt_of_fixed hv)⟩

/-- At a lift of an ideal point the group splits nontrivially over the stabiliser of an edge. -/
theorem IsLift.hasNontrivialSplitting (h : IsLift P x Q y) :
    ∃ v w : BassSerreTree.Vertex y, (BassSerreTree.graph y).Adj v w ∧
      HasNontrivialSplittingOver G ((MulAction.stabilizer SL(2, Q.ResidueField) v ⊓
        MulAction.stabilizer SL(2, Q.ResidueField) w).comap (tautologicalRepresentation Q)) := by
  have := h.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨g, hg⟩ := h.isIdealPoint.exists_regularTraceFunction_pole
  exact BassSerreTree.hasNontrivialSplitting_of_trace_notMem (tautologicalRepresentation Q)
    fun hm => hg ((h.isRegularAt_iff_trace_mem g).2 hm)

end Canon.CharacterVariety
