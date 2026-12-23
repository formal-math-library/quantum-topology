/-
The pants curves of the closed pants model are essential.
-/
import Canon.Lemmas.Covering.Annulus
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.PantsLoops
import Canon.Lemmas.Surface.IdealRealization.PantsPatternCyclic
import Canon.Lemmas.Surface.PuncturedFacewise

/-!
# The pants curves are essential

Let a surface be triangulated by closed triangles glued along their sides.  Integers at the
corners of the triangles whose differences along two glued sides are opposite define a
continuous function from the surface to the circle `ℝ / ℤ`: on every triangle, the class of
the affine function with these values at the corners.

For the triangulation of a surface by a pants pattern (`Surface.PantsPattern`), integers `ω`
on the pants curves which add up to zero around every pair of pants give in this way a
circle-valued function which winds `ω c` times along the pants curve `c`.  So no power of a
pants curve `c` with `ω c ≠ 0` is null-homotopic
(`Separation.not_homotopic_refl_of_addCircle`).  On the cyclic pants pattern every curve has
such integers.

## Main results

* `Surface.PuncturedIdealTriangulation.exists_circleFunction`: the circle-valued function of
  integers at the corners.
* `Surface.PuncturedIdealTriangulation.exists_pantsCircleFunction`: the circle-valued function
  of a pants pattern with given winding numbers along the pants curves.
* `Surface.PuncturedIdealTriangulation.not_homotopic_refl_of_pantsLoop`,
  `Surface.PuncturedIdealTriangulation.exists_pantsLoops_essential`: no power of a pants curve
  with a nonzero winding number is null-homotopic; the pants curves as essential simple closed
  curves.
* `Surface.PantsPattern.exists_winding_cyclic`: winding numbers for every curve of the cyclic
  pants pattern.
-/

open Set Sum

noncomputable section

namespace Surface

variable {F E Γ : Type*}

namespace PantsPattern

variable {P : Type*}

/-! ### Winding numbers on a pants pattern -/

/-- The integers at the corners of the five triangles of a pair of pants of the colour `c`
whose circle-valued function winds `w j` times along the boundary curve at the port `j`, seen
from the pair of pants: `0` at the corners of the triangle `inl c` and at the corners `0` and
`1` of the hole triangles, `± w j` at the corner `2` of the hole triangle at the port `j`, and
`0`, `± w 2`, `± (w 2 + w 1)` at the corners of the triangle `inl (!c)`, with the sign `+` for
the colour `false`. -/
private def localTurn (c : Bool) (w : Fin 3 → ℤ) : Bool ⊕ Fin 3 → Fin 3 → ℤ
  | .inl b, k => if b = c then 0 else (if c then -1 else 1) * ![0, w 2, w 2 + w 1] k
  | .inr j, k => (if c then -1 else 1) * ![0, 0, w j] k

/-- Along an arc of a pair of pants whose three winding numbers add up to zero, the corner
integers of the two triangles at the arc change by opposite amounts. -/
private theorem localTurn_arc (c : Bool) (w : Fin 3 → ℤ) (hw : w 0 + w 1 + w 2 = 0)
    (t t' : Bool ⊕ Fin 3) (k k' : Fin 3) (hne : (t, k) ≠ (t', k'))
    (h : localSide c t k = localSide c t' k') :
    localTurn c w t (k + 1) - localTurn c w t k =
      localTurn c w t' k' - localTurn c w t' (k' + 1) := by
  rcases t with b | j <;> rcases t' with b' | j'
  · exact absurd (localSide_injOn c (inl b) (inl b') k k' rfl h) hne
  · rcases c with _ | _ <;> rcases b with _ | _ <;> fin_cases j' <;> fin_cases k <;>
      fin_cases k' <;>
      first
      | exact absurd h (by decide)
      | (simp [localTurn]; omega)
      | simp [localTurn]
  · rcases c with _ | _ <;> rcases b' with _ | _ <;> fin_cases j <;> fin_cases k <;>
      fin_cases k' <;>
      first
      | exact absurd h (by decide)
      | (simp [localTurn]; omega)
      | simp [localTurn]
  · exact absurd (localSide_injOn c (inr j) (inr j') k k' rfl h) hne

/-- A boundary curve of a pair of pants is the side `1` of its hole triangle. -/
private theorem eq_inr_of_localSide_eq_inl :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k j : Fin 3), localSide c t k = inl j →
      t = inr j ∧ k = 1 := by
  decide

/-- **Winding numbers on the cyclic pants pattern.**  For every curve `i` of the cyclic pants
pattern there are integers on the curves, not zero on `i`, which add up to zero around every
pair of pants. -/
theorem exists_winding_cyclic (m : ℕ) (i : Fin m × Fin 3) :
    ∃ ω : Fin m × Fin 3 → ℤ, ω i ≠ 0 ∧ ∀ p,
      ω ((cyclic m).curve p 0) + ω ((cyclic m).curve p 1) + ω ((cyclic m).curve p 2) = 0 := by
  obtain ⟨x, j⟩ := i
  by_cases hj : j = 2
  · refine ⟨fun c => ![-1, 0, 1] c.2, by simp [hj], fun p => ?_⟩
    simp [cyclic]
  · refine ⟨fun c => ![1, -1, 0] c.2, ?_, fun p => ?_⟩
    · fin_cases j <;> simp at hj ⊢
    · simp [cyclic]

end PantsPattern

namespace PuncturedIdealTriangulation

variable {P : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

/-- **A circle-valued function from integers at the corners.**  Let the corners of the
triangles of a triangulation `T` of the surface `S` carry integers `a` whose differences along
two glued sides are opposite.  Then `S` carries a continuous function to the circle `ℝ / ℤ`
which is, on every triangle, the class of the affine function with the values `a` at the
corners. -/
theorem exists_circleFunction (T : PuncturedIdealTriangulation S V F E) (a : F → Fin 3 → ℤ)
    (ha : ∀ f k g l, (f, k) ≠ (g, l) → T.side f k = T.side g l →
      a f (k + 1) - a f k = a g l - a g (l + 1)) :
    ∃ θ : S → AddCircle (1 : ℝ), Continuous θ ∧
      ∀ f x, θ (T.faceMap f x) =
        ((∑ k, (x : Fin 3 → ℝ) k * a f k : ℝ) : AddCircle (1 : ℝ)) := by
  -- across a gluing the affine functions differ by an integer
  have key : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued T.side p q →
      ((∑ i, (p.2 : Fin 3 → ℝ) i * a p.1 i : ℝ) : AddCircle (1 : ℝ)) =
        ((∑ i, (q.2 : Fin 3 → ℝ) i * a q.1 i : ℝ) : AddCircle (1 : ℝ)) := by
    rintro p q ⟨k, l, hne, hside, hp, hq, h1, h2⟩
    have hsum : (p.2 : Fin 3 → ℝ) k + (p.2 : Fin 3 → ℝ) (k + 1) = 1 := by
      have h3 : ∑ i, (p.2 : Fin 3 → ℝ) i = 1 := p.2.2.2
      rw [IdealRealization.sum_cyclic _ k, hp, add_zero] at h3
      exact h3
    have h4 : (a p.1 (k + 1) : ℝ) = a p.1 k + a q.1 l - a q.1 (l + 1) := by
      have h5 : a p.1 (k + 1) = a p.1 k + a q.1 l - a q.1 (l + 1) := by
        have := ha p.1 k q.1 l hne hside
        omega
      rw [h5]
      push_cast
      ring
    have e : ∑ i, (p.2 : Fin 3 → ℝ) i * a p.1 i = ∑ i, (q.2 : Fin 3 → ℝ) i * a q.1 i +
        ((a p.1 k - a q.1 (l + 1) : ℤ) : ℝ) := by
      rw [IdealRealization.sum_cyclic _ k, IdealRealization.sum_cyclic _ l, hp, hq, h1, h2, h4]
      push_cast
      linear_combination ((a p.1 k : ℝ) - a q.1 (l + 1)) * hsum
    have hz : (((a p.1 k - a q.1 (l + 1) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨a p.1 k - a q.1 (l + 1), by simp⟩
    rw [e, AddCircle.coe_add, hz, add_zero]
  obtain ⟨Φ, hΦ, hΦf⟩ := T.exists_continuous_prod_of_faces (Y := Unit)
    (fun _ f x => ((∑ k, (x : Fin 3 → ℝ) k * a f k : ℝ) : AddCircle (1 : ℝ)))
    (fun f => (AddCircle.continuous_mk' 1).comp (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const))
    fun _ p q h => key p q h
  exact ⟨fun z => Φ ((), z), hΦ.comp (continuous_const.prodMk continuous_id),
    fun f x => hΦf _ f x⟩

/-- **A circle-valued function which winds along the pants curves.**  Let `T` be a
triangulation of the surface `S` by the pattern `Q` of pairs of pants and `ω` integers on the
pants curves which add up to zero around every pair of pants.  Then `S` carries a continuous
function to the circle `ℝ / ℤ` which, on the hole triangle at the port `j` of a pair of pants
`p`, is the class of `± x 2 * ω (Q.curve p j)`, with the sign `+` on the pants of the colour
`false`: along the side `1` of this triangle, the pants curve, it winds `ω (Q.curve p j)`
times. -/
theorem exists_pantsCircleFunction
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {ω : Γ → ℤ}
    (hω : ∀ p, ω (Q.curve p 0) + ω (Q.curve p 1) + ω (Q.curve p 2) = 0) :
    ∃ θ : S → AddCircle (1 : ℝ), Continuous θ ∧
      ∀ (p : P) (j : Fin 3) (x : stdSimplex ℝ (Fin 3)), θ (T.faceMap (p, .inr j) x) =
        (((if Q.colour p then -1 else 1) * ((x : Fin 3 → ℝ) 2 * ω (Q.curve p j)) : ℝ) :
          AddCircle (1 : ℝ)) := by
  let a : P × (Bool ⊕ Fin 3) → Fin 3 → ℤ := fun f k =>
    PantsPattern.localTurn (Q.colour f.1) (fun j => ω (Q.curve f.1 j)) f.2 k
  have ha : ∀ f k g l, (f, k) ≠ (g, l) → T.side f k = T.side g l →
      a f (k + 1) - a f k = a g l - a g (l + 1) := by
    rw [hT]
    rintro ⟨p, t⟩ k ⟨p', t'⟩ l hne h
    rcases PantsPattern.side_eq_side_iff.1 h with ⟨j, j', h1, h2, h3⟩ | ⟨h1, x, h2, h3⟩
    · -- a pants curve, seen from the two pairs of pants along it, of different colours
      simp only at h1 h2 h3
      obtain ⟨rfl, rfl⟩ := PantsPattern.eq_inr_of_localSide_eq_inl _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := PantsPattern.eq_inr_of_localSide_eq_inl _ _ _ _ h2
      have hcol : Q.colour p ≠ Q.colour p' := fun hc => by
        obtain ⟨rfl, rfl⟩ := Q.curve_injective hc h3
        exact hne rfl
      simp only [a, PantsPattern.localTurn]
      rw [h3]
      rcases hp : Q.colour p with _ | _ <;> rcases hp' : Q.colour p' with _ | _ <;>
        simp_all
    · -- an arc of a pair of pants
      simp only at h1 h2 h3
      subst h1
      refine PantsPattern.localTurn_arc _ _ (hω p) t t' k l (fun h0 => hne ?_)
        (h2.trans h3.symm)
      rw [Prod.mk.injEq] at h0
      rw [h0.1, h0.2]
  obtain ⟨θ, hθ, hθf⟩ := T.exists_circleFunction a ha
  refine ⟨θ, hθ, fun p j x => ?_⟩
  rw [hθf]
  congr 1
  simp only [a, PantsPattern.localTurn, Fin.sum_univ_three]
  split_ifs <;> simp

/-- **The pants curves are essential.**  Let `T` be a triangulation of the surface `S` by the
pattern `Q` of pairs of pants, `ω` integers on the pants curves which add up to zero around
every pair of pants, and `c` the loop which runs along the side `1` of the hole triangle at
the port `j` of a pair of pants `p` of the colour `false`: the pants curve `Q.curve p j`, as
in `Surface.PuncturedIdealTriangulation.exists_pantsLoops`.  If `ω (Q.curve p j) ≠ 0` then no
positive power `s ↦ c (n s)` of the loop is null-homotopic in `S`. -/
theorem not_homotopic_refl_of_pantsLoop
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {ω : Γ → ℤ}
    (hω : ∀ p, ω (Q.curve p 0) + ω (Q.curve p 1) + ω (Q.curve p 2) = 0) {p : P} {j : Fin 3}
    (hp : Q.colour p = false) (hj : ω (Q.curve p j) ≠ 0) {c : ℝ → S}
    (hc : ∀ (t : ℝ) (x : stdSimplex ℝ (Fin 3)),
      (x : Fin 3 → ℝ) = ![0, 1 - Int.fract t, Int.fract t] → c t = T.faceMap (p, .inr j) x)
    {n : ℕ} (hn : 0 < n) (γ : Path (c 0) (c 0)) (hγ : ∀ t, γ t = c (n * t)) :
    ¬ γ.Homotopic (Path.refl (c 0)) := by
  obtain ⟨θ, hθ, hθf⟩ := T.exists_pantsCircleFunction Q hT hω
  refine Separation.not_homotopic_refl_of_addCircle hθ (ω := (ω (Q.curve p j) : ℝ))
    (Int.cast_ne_zero.2 hj) (fun t => ?_) hn γ hγ
  -- the point of the loop at the time `t`
  let x : stdSimplex ℝ (Fin 3) := ⟨![0, 1 - Int.fract t, Int.fract t], by
    refine ⟨fun k => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases k <;> simp [Int.fract_nonneg, (Int.fract_lt_one t).le]⟩
  have hx2 : (x : Fin 3 → ℝ) 2 = Int.fract t := rfl
  rw [hc t x rfl, hθf, hp, hx2]
  have e : (ω (Q.curve p j) : ℝ) * t = (if false = true then -1 else 1) *
      (Int.fract t * ω (Q.curve p j)) + ((ω (Q.curve p j) * ⌊t⌋ : ℤ) : ℝ) := by
    have hf : Int.fract t + ⌊t⌋ = t := Int.fract_add_floor t
    push_cast
    linear_combination (-(ω (Q.curve p j) : ℝ)) * hf
  have hz : (((ω (Q.curve p j) * ⌊t⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨ω (Q.curve p j) * ⌊t⌋, by simp⟩
  rw [e, AddCircle.coe_add, hz, add_zero]

/-- **The pants curves are essential simple closed curves.**  Let `T` be a triangulation of
the surface `S` by the pattern `Q` of pairs of pants, `μ c` the mass at the vertex on the pants
curve `c`, and let every pants curve `i` have integers on the pants curves, not zero on `i`,
which add up to zero around every pair of pants.  Then the loops of
`Surface.PuncturedIdealTriangulation.exists_pantsLoops`, the pants curves as pairwise disjoint
simple closed curves of period `1`, are essential: no positive power `s ↦ c i (n s)` of a pants
curve is null-homotopic in `S`. -/
theorem exists_pantsLoops_essential [DecidableEq Γ]
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ : Γ → S → ℝ}
    (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)
    (hω : ∀ i, ∃ ω : Γ → ℤ, ω i ≠ 0 ∧
      ∀ p, ω (Q.curve p 0) + ω (Q.curve p 1) + ω (Q.curve p 2) = 0) :
    ∃ c : Γ → ℝ → S, (∀ i, Continuous (c i)) ∧ (∀ i t, c i (t + 1) = c i t) ∧
      (∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k) ∧
      (∀ i, range (c i) = {z | μ i z = 1}) ∧
      (∀ i, ∃ (p : P) (j : Fin 3), Q.colour p = false ∧ Q.curve p j = i ∧
        ∀ (t : ℝ) (x : stdSimplex ℝ (Fin 3)),
          (x : Fin 3 → ℝ) = ![0, 1 - Int.fract t, Int.fract t] →
            c i t = T.faceMap (p, .inr j) x) ∧
      ∀ i (n : ℕ), 0 < n → ∀ γ : Path (c i 0) (c i 0), (∀ t, γ t = c i (n * t)) →
        ¬ γ.Homotopic (Path.refl (c i 0)) := by
  obtain ⟨c, hc, hper, hinj, hrange, hform⟩ := T.exists_pantsLoops Q hT hμ
  refine ⟨c, hc, hper, hinj, hrange, hform, fun i n hn γ hγ => ?_⟩
  obtain ⟨ω, hi, hω'⟩ := hω i
  obtain ⟨p, j, hp, hj, hf⟩ := hform i
  exact T.not_homotopic_refl_of_pantsLoop Q hT hω' hp (hj ▸ hi) hf hn γ hγ

end PuncturedIdealTriangulation

end Surface
