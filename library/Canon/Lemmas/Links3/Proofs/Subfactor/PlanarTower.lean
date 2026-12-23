import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Vertices
import Canon.Other.Proofs.Lemmas.Subfactor.RowData

/-!
# The principal graph of a subfactor planar algebra and of its tower of algebras

`Canon.Subfactor.principalGraph` is the principal graph of a tracial Markov tower, a sequence of
finite-dimensional star-algebras with Jones projections and a trace. The spaces `P (+, 0)`,
`P (+, 1)`, … of a subfactor planar algebra are such a tower, and the graph of this tower is the
principal graph `ShadedPlanar.Operations.principalGraph` of the planar algebra.

## Main results

* `isTracialMarkovTower`: the spaces `P (+, k)` are a tracial Markov tower.
* `principalGraph_agreement`: the two principal graphs are isomorphic, by an isomorphism that
  keeps the depths of the vertices, the numbers of edges and the distinguished vertex.
-/

noncomputable section

open scoped ComplexOrder

open ShadedPlanar SharedLemmas.Subfactor

namespace Published3.Links.PlanarTower

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- The trace of the level `k`, normalised so that the unit has trace one. -/
def levelTrace (h : IsSubfactor O δ) (k : ℕ) : Level h k →ₗ[ℂ] ℂ :=
  ((δ⁻¹ ^ k : ℝ) : ℂ) • Level.tr h k

variable (h : IsSubfactor O δ)

/-- The levels of a subfactor planar algebra have the properties of a row of algebras with Jones
projections and a Markov trace. -/
theorem isRowData : Canon.Subfactor.IsRowData (A := Level h) (fun k => Level.jones h k)
    (fun _ => Level.incl) (levelTrace h) (δ⁻¹ ^ 2) where
  pos := pow_pos (inv_pos.2 h.pos_delta) 2
  trace_mul_comm k x y := congrArg (_ * ·) (Level.tr_mul_comm x y)
  trace_pos k x hx := by
    obtain ⟨r, hr, e⟩ := Level.exists_tr_star_mul_self hx
    have h0 : levelTrace h k (star x * x) = ((δ⁻¹ ^ k * r : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← e]
      rfl
    rw [h0]
    exact Complex.zero_lt_real.2 (mul_pos (pow_pos (inv_pos.2 h.pos_delta) k) hr)
  trace_map k x := by
    have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos_delta.ne'
    show ((δ⁻¹ ^ (k + 1) : ℝ) : ℂ) * Level.tr h (k + 1) (Level.incl x) =
      ((δ⁻¹ ^ k : ℝ) : ℂ) * Level.tr h k x
    rw [Level.tr_incl]
    push_cast
    rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ hδ]
  isStarProjection k := ⟨Level.jones_mul_jones, Level.star_jones⟩
  commute k r := Level.jones_mul_incl_incl r
  mul_succ_mul k := by
    rw [mul_assoc, Level.incl_jones_mul_jones_mul_incl_jones]
    push_cast
    rw [sq]
  pushdown k x := by
    obtain ⟨y, hy⟩ := Level.exists_jones_mul_eq (star x)
    refine ⟨star y, star_injective ?_⟩
    rw [star_mul, star_mul, Level.star_jones, hy, map_star, star_star]
  corner k y := Level.exists_jones_mul_incl_mul_jones y
  markov k y := by
    have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos_delta.ne'
    show ((δ⁻¹ ^ (k + 2) : ℝ) : ℂ) * Level.tr h (k + 2) (Level.incl y * Level.jones h k) =
      ((δ⁻¹ ^ 2 : ℝ) : ℂ) * (((δ⁻¹ ^ (k + 1) : ℝ) : ℂ) * Level.tr h (k + 1) y)
    rw [Level.tr_mul_comm, Level.tr_jones_mul_incl]
    push_cast
    ring

/-- The unit of the level zero has trace one. -/
theorem tr_one_zero : Level.tr h 0 1 = 1 := by
  rw [Level.tr_eq, Level.box_one]
  exact (PlanarEmbedding.subfactorCalculus h).coeff_unit false

/-- **The spaces `P (+, k)` of a subfactor planar algebra are a tracial Markov tower.** -/
theorem isTracialMarkovTower : Canon.Subfactor.IsTracialMarkovTower (A := Level h)
    (fun k => Level.jones h k) (fun _ => Level.incl) (levelTrace h) (δ⁻¹ ^ 2) where
  __ := isRowData h
  finiteDimensional _ := inferInstance
  trace_one k := by
    rw [(isRowData h).trace_one k]
    show ((δ⁻¹ ^ 0 : ℝ) : ℂ) * Level.tr h 0 1 = 1
    rw [tr_one_zero, pow_zero, Complex.ofReal_one, mul_one]
  succ_mul_succ := (isRowData h).proj_mul_map_proj_mul_proj
  proj_mul_mul_proj := (isRowData h).exists_expectation

/-- The minimal projections are the same. -/
theorem isMinimalProjection_iff {n : ℕ} (p : Level h n) :
    Canon.Subfactor.IsMinimalProjection p ↔ O.IsMinimalProjection p := by
  rw [Level.isMinimalProjection_iff]
  refine and_congr_right fun hp => and_congr_right fun _ => forall_congr' fun q =>
    imp_congr_right fun hq => imp_congr_left ?_
  have key : star (q * p) = p * q := by
    rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  rw [← key]
  constructor
  · intro e
    rw [e, hq.isSelfAdjoint.star_eq]
  · intro e
    rw [← star_inj, e, hq.isSelfAdjoint.star_eq]

/-- The unit of the level zero is a minimal projection. -/
theorem isMinimalProjection_one : Canon.Subfactor.IsMinimalProjection (1 : Level h 0) :=
  (isMinimalProjection_iff h 1).2 (Operations.isMinimalProjection_unit_zero h).1

/-- The ideals of the last Jones projections are the same. -/
theorem mem_basicIdeal_iff : ∀ {n : ℕ} (p : Level h n),
    p ∈ Canon.Subfactor.basicIdeal (fun k => Level.jones h k) n ↔ p ∈ O.basicIdeal n
  | 0, _ => Iff.rfl
  | 1, _ => Iff.rfl
  | m + 2, p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · refine (Submodule.span_le (p := Level.ideal h (m + 2))).2 ?_ hp
      rintro _ ⟨⟨a, b⟩, rfl⟩
      refine Level.mul_mem_ideal_right (Level.mul_mem_ideal_left ?_)
      simpa using Level.incl_mul_jones_mul_incl_mem (h := h) (m := m) 1 1
    · refine Submodule.span_le.2 ?_ (show p ∈ Level.ideal h (m + 2) from hp)
      rintro _ ⟨x, y, rfl⟩
      exact Submodule.subset_span ⟨(Level.incl x, Level.incl y), rfl⟩

/-- The dimension that counts the edges is the same. -/
theorem finrank_cornerSubspace_eq {n : ℕ} {p q : Level h n} (hp : star p = p) (hq : star q = q) :
    Module.finrank ℂ (Canon.Subfactor.cornerSubspace p q) = Level.mult q p := by
  rw [← Level.mult_comm hp hq, Level.mult]
  refine congrArg (fun S : Submodule ℂ (Level h n) => Module.finrank ℂ S) ?_
  rw [← Submodule.span_eq (Canon.Subfactor.cornerSubspace p q)]
  refine congrArg (Submodule.span ℂ) (Set.ext fun z => ?_)
  rw [SetLike.mem_coe, Canon.Subfactor.mem_cornerSubspace_iff]
  exact exists_congr fun x => by rw [mul_assoc]

/-- **Principal graphs agree**: for a subfactor planar algebra the principal graph
`Canon.Subfactor.principalGraph` of the tower of the spaces `P (+, k)` is the principal graph
`ShadedPlanar.Operations.principalGraph` of the planar algebra, by an isomorphism that keeps the
depths of the vertices, the distinguished vertex and the numbers of edges. -/
theorem principalGraph_agreement :
    ∃ f : (Canon.Subfactor.principalGraph (A := Level h) (fun k => Level.jones h k)
        (fun _ => Level.incl) (isMinimalProjection_one h) (isTracialMarkovTower h)).V ≃
          O.GraphVertex,
      (∀ v, (f v).1 = v.1) ∧
      f (Canon.Subfactor.principalGraph (A := Level h) (fun k => Level.jones h k)
        (fun _ => Level.incl) (isMinimalProjection_one h) (isTracialMarkovTower h)).base =
          (O.principalGraph h).2 ∧
      ∀ v w, (O.principalGraph h).1.adj (f v) (f w) =
        (Canon.Subfactor.principalGraph (A := Level h) (fun k => Level.jones h k)
          (fun _ => Level.incl) (isMinimalProjection_one h) (isTracialMarkovTower h)).mult v w := by
  let J : ∀ k, Level h (k + 2) := fun k => Level.jones h k
  let F : ∀ k, Canon.Subfactor.NewProjection J k ≃
      {p : P (false, k) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k} := fun k =>
    Equiv.subtypeEquivRight fun p =>
      and_congr (isMinimalProjection_iff h p) (not_congr (mem_basicIdeal_iff h p))
  let G : ∀ k, Quotient (Canon.Subfactor.equivalenceSetoid J k) ≃ O.Vertex k := fun k =>
    Quot.congr (F k) fun _ _ => Iff.rfl
  let H := Equiv.sigmaCongrRight G
  have hcount : ∀ v w, O.upEdges (H v) (H w) =
      Canon.Subfactor.upEdges J (fun _ => Level.incl) v w := by
    rintro ⟨k, x⟩ ⟨l, y⟩
    by_cases hl : l = k + 1
    · subst hl
      induction x using Quotient.ind with
      | _ p =>
        induction y using Quotient.ind with
        | _ q =>
          have h1 := Level.adj_vertexMk h (F k p).1 (F k p).2 (F (k + 1) q).1 (F (k + 1) q).2
          have h2 : O.upEdges (O.vertexMk (F (k + 1) q).1 (F (k + 1) q).2)
              (O.vertexMk (F k p).1 (F k p).2) = 0 :=
            Level.upEdges_eq_zero (show k ≠ k + 1 + 1 by omega)
          have h3 : (O.principalGraph h).1.adj (O.vertexMk (F k p).1 (F k p).2)
              (O.vertexMk (F (k + 1) q).1 (F (k + 1) q).2) =
              O.upEdges (O.vertexMk (F k p).1 (F k p).2)
                (O.vertexMk (F (k + 1) q).1 (F (k + 1) q).2) +
              O.upEdges (O.vertexMk (F (k + 1) q).1 (F (k + 1) q).2)
                (O.vertexMk (F k p).1 (F k p).2) := rfl
          rw [h2, add_zero] at h3
          refine (h3.symm.trans h1).trans ?_
          rw [Canon.Subfactor.upEdges, dif_pos rfl]
          exact (finrank_cornerSubspace_eq h
            (p.2.1.1.map (Level.incl (h := h))).isSelfAdjoint.star_eq
            q.2.1.1.isSelfAdjoint.star_eq).symm
    · rw [Canon.Subfactor.upEdges, dif_neg hl]
      exact Level.upEdges_eq_zero hl
  exact ⟨H, fun _ => rfl, rfl, fun v w => congrArg₂ (· + ·) (hcount v w) (hcount w v)⟩

end Published3.Links.PlanarTower

end
