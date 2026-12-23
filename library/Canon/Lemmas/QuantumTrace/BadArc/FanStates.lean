/-
The states of a lift of the half-circle around a cusp on the boundary.
-/
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Skein.Splitting
import Canon.Surface.IdealTriangulation.FaceMapFamily

/-!
# The states of a lift of the half-circle around a cusp on the boundary

Let `side` label the sides of finitely many ideal triangles and let the corners `(a j, k j)`,
`j < n`, be the fan of a cusp on the boundary of the glued space
(`Surface.IdealRealization.IsBoundaryFan`).  The half-circle of radius `ρ` around the centre of
the cusp, run through at constant speed and at the height `t`, is the arc of a stated tangle
with the state `-` at its first end and the state `+` at its last end.  It is cut by the edges
into `n` arcs, one in every corner of the fan: the arc of the corner `j` is the arc of the
circle of radius `ρ` around the vertex `k j` of the triangle `a j`, from the height `j / n` to
the height `(j + 1) / n`.

A lift of this stated tangle to the faces gives a state to every point where the half-circle
crosses an edge.  The first end has the state `-` and the last end has the state `+`, so in
every lift one of the `n` arcs enters its corner with the state `-` and leaves it with the
state `+`.

## Main statements

* `Surface.IdealRealization.IsBoundaryFan.exists_mem_ends_of_isFaceLift`: a lift of the
  half-circle to the faces has a corner whose arc goes from the state `-` to the state `+`.
-/

universe u v

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

namespace IdealRealization

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

omit [Nonempty F] in
/-- A map which reads the faces of a glued space of triangles on the model triangle takes the
arc of a circle around a vertex of the model triangle to the same arc in the face. -/
theorem apply_fanArc_of_isFaceMapFamily {hsurj : ∀ e : E, ∃ f k, side f k = e}
    {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    (f : F) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    χ f (fanArc modelTriangleSide.{u} PUnit.unit ρ i s) = fanArc side f ρ i s := by
  rw [fanArc_apply PUnit.unit hρ hρ' i hs', fanArc_apply f hρ hρ' i hs']
  exact hχ f _

/-- The start of the arc of a circle around the vertex `i` of the model triangle is a boundary
point, on the side `i`. -/
theorem fanArc_zero_mem_boundary {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) :
    fanArc modelTriangleSide.{u} PUnit.unit ρ i 0 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
  rw [fanArc_apply PUnit.unit hρ hρ' i ⟨le_rfl, zero_le_one⟩]
  exact (mk_mem_boundary_iff _ _).2
    ⟨i, fanPoint_zero_add_two ρ i, fun p _ => Prod.ext (Subsingleton.elim _ _) ‹_›⟩

namespace IsBoundaryFan

variable {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

/-- **A lift of the half-circle around a cusp on the boundary has a corner whose arc goes from
the state `-` to the state `+`.**  Let the corners `(a j, k j)`, `j < n`, be the fan of a cusp
on the boundary, and let `γ` run through the half-circle of radius `ρ` around the centre of the
cusp in the chart around the cusps, at constant speed.  Take the stated tangle of the band over
`γ` at the height `t`, with the state `-` at the start and the state `+` at the end, and a lift
`T₀` of it to the faces, read on the model triangle.  Then for some `j < n` the start of the arc
of the circle around the vertex `k j`, at the height `j / n`, is an end of the piece `T₀ (a j)`
with the state `-`, and the end of this arc, at the height `(j + 1) / n`, is an end of this
piece with the state `+`. -/
theorem exists_mem_ends_of_isFaceLift (hfan : IsBoundaryFan hs.out c₀ n a k)
    {hsurj : ∀ e : E, ∃ f k, side f k = e} {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out c₀ + ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w))
    {T₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hT₀ : StatedTangle.IsFaceLift χ (arcTangle h (-1) 1) T₀) :
    ∃ j < n,
      (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈ (T₀ (a j)).1.2 (-1) ∧
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1, ((j : ℝ) + 1) / n) ∈
          (T₀ (a j)).1.2 1 := by
  obtain ⟨hbands, hkeep, hglue⟩ := hT₀
  have hn : (0 : ℝ) < n := by exact_mod_cast hfan.pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the two ends of the arc of the corner `j`, in the glued space
  have hstart : ∀ j < n, χ (a j) (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0) =
      γ ((j : ℝ) / n) := by
    intro j hj
    rw [apply_fanArc_of_isFaceMapFamily hχ _ hρ hρ' _ h0, ← hfan.eq_fanArc hρ hρ' hγ hj h0,
      add_zero]
  have hend : ∀ j < n, χ (a j) (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1) =
      γ (((j : ℝ) + 1) / n) := by
    intro j hj
    rw [apply_fanArc_of_isFaceMapFamily hχ _ hρ hρ' _ h1, ← hfan.eq_fanArc hρ hρ' hγ hj h1]
  -- the points of the half-circle are points of the band
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t, t) ∈ (arcTangle h (-1 : ℤˣ) 1).1.1 := by
    intro t ht
    rw [arcTangle_verticalBand_bands hw]
    exact ⟨t, ht, rfl, by simpa using hw.le⟩
  have hjn : ∀ j < n, (j : ℝ) / n ∈ Icc (0 : ℝ) 1 ∧ ((j : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨⟨div_nonneg hj0 hn.le, (div_le_one hn).2 (by linarith)⟩,
      ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).2 hj'⟩⟩
  -- every end of an arc of a corner has a state
  have hlabel : ∀ j < n, ∀ l : ℤˣ,
      ((fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈ (T₀ (a j)).1.2 l ∨
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈
          (T₀ (a j)).1.2 (-l)) := by
    intro j hj l
    have hp : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈
        (T₀ (a j)).1.1 := by
      rw [hbands, mem_preimage, Prod.map_apply, hstart j hj]
      exact hmem _ (hjn j hj).1
    have hb : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (ModelTriangle.{u} × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨fanArc_zero_mem_boundary hρ hρ' _, mem_univ _⟩
    obtain ⟨l', hl', -⟩ := (T₀ (a j)).existsUnique_mem_ends hp hb
    rcases Int.units_eq_one_or l with rfl | rfl <;> rcases Int.units_eq_one_or l' with rfl | rfl
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exact Or.inr (by simpa using hl')
    · exact Or.inl hl'
  -- the first end has the state `-`
  have hfirst : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k 0) 0, ((0 : ℕ) : ℝ) / n) ∈
      (T₀ (a 0)).1.2 (-1) := by
    have e := hstart 0 hfan.pos
    have hX : χ (a 0) (fanArc modelTriangleSide.{u} PUnit.unit ρ (k 0) 0) ∈
        (𝓡∂ 2).boundary (IdealRealization side) := by
      rw [apply_fanArc_of_isFaceMapFamily hχ _ hρ hρ' _ h0, fanArc_apply _ hρ hρ' _ h0]
      exact (mk_mem_boundary_iff _ _).2 ⟨k 0, fanPoint_zero_add_two ρ _, hfan.first⟩
    refine (hkeep (a 0) (-1)
      (fanArc modelTriangleSide.{u} PUnit.unit ρ (k 0) 0, ((0 : ℕ) : ℝ) / n) hX).2 ?_
    rw [mem_arcTangle_verticalBand_ends hw]
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · change χ (a 0) _ = γ 0
      rw [e, Nat.cast_zero, zero_div]
    · change |((0 : ℕ) : ℝ) / n - 0| ≤ w
      rw [Nat.cast_zero, zero_div, sub_zero, abs_zero]
      exact hw.le
  -- the last end has the state `+`
  have hlast : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (n - 1)) 1,
      (((n - 1 : ℕ) : ℝ) + 1) / n) ∈ (T₀ (a (n - 1))).1.2 1 := by
    have hn1 : n - 1 < n := Nat.sub_lt hfan.pos one_pos
    have e := hend (n - 1) hn1
    have e1 : (((n - 1 : ℕ) : ℝ) + 1) / n = 1 := by
      rw [Nat.cast_sub hfan.pos, Nat.cast_one, sub_add_cancel, div_self hn.ne']
    have hX : χ (a (n - 1)) (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (n - 1)) 1) ∈
        (𝓡∂ 2).boundary (IdealRealization side) := by
      rw [apply_fanArc_of_isFaceMapFamily hχ _ hρ hρ' _ h1, fanArc_apply _ hρ hρ' _ h1]
      refine (mk_mem_boundary_iff _ _).2 ⟨k (n - 1) + 2, ?_, hfan.last⟩
      rw [add_two_add_two]
      exact fanPoint_one_add_one ρ _
    refine (hkeep (a (n - 1)) 1 (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (n - 1)) 1,
      (((n - 1 : ℕ) : ℝ) + 1) / n) hX).2 ?_
    rw [mem_arcTangle_verticalBand_ends hw]
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · change χ (a (n - 1)) _ = γ 1
      rw [e, e1]
    · change |(((n - 1 : ℕ) : ℝ) + 1) / n - 1| ≤ w
      rw [e1, sub_self, abs_zero]
      exact hw.le
  -- at a crossing, the arc which leaves a corner and the arc which enters the next one have
  -- the same state
  have hstep : ∀ j, j + 1 < n →
      (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (j + 1)) 0, ((j + 1 : ℕ) : ℝ) / n) ∈
          (T₀ (a (j + 1))).1.2 (-1) ∨
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1, ((j : ℝ) + 1) / n) ∈
          (T₀ (a j)).1.2 1 := by
    intro j hj
    rcases hlabel (j + 1) hj (-1) with hl | hl
    · exact Or.inl hl
    · right
      rw [neg_neg] at hl
      refine (hglue (a j) (a (j + 1)) 1
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1, ((j : ℝ) + 1) / n)
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (j + 1)) 0, ((j + 1 : ℕ) : ℝ) / n)
        ?_ ?_).2 hl
      · rw [hend j (by omega), hstart (j + 1) hj, Nat.cast_add, Nat.cast_one]
      · change ((j : ℝ) + 1) / n = ((j + 1 : ℕ) : ℝ) / n
        rw [Nat.cast_add, Nat.cast_one]
  -- the last corner which is entered with the state `-`
  have key : ∀ d j, j + d + 1 = n →
      (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈ (T₀ (a j)).1.2 (-1) →
      ∃ j < n,
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈
            (T₀ (a j)).1.2 (-1) ∧
          (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1, ((j : ℝ) + 1) / n) ∈
            (T₀ (a j)).1.2 1 := by
    intro d
    induction d with
    | zero =>
      intro j hj hA
      obtain rfl : j = n - 1 := by omega
      exact ⟨n - 1, by omega, hA, hlast⟩
    | succ d ih =>
      intro j hj hA
      rcases hstep j (by omega) with hA' | hB
      · exact ih (j + 1) (by omega) hA'
      · exact ⟨j, by omega, hA, hB⟩
  exact key (n - 1) 0 (by have := hfan.pos; omega) hfirst

end IsBoundaryFan

end IdealRealization

end Surface
