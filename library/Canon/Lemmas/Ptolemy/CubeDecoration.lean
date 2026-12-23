/-
A decorated representation of a gluing of eight tetrahedra with a non-trivial representation.
-/
import Canon.Lemmas.Ptolemy.DecorationCoordinates

/-!
# A decoration on the cube gluing

Eight tetrahedra are indexed by the vertices of a cube; across the faces opposite the vertices
`0, 1, 2` one passes along an edge of the cube and across the face opposite `3` to the antipode,
keeping all the labels, so the gluing is ordered. The four
crossings in turn form a loop, on which the representation below takes the value `-1`, while the
cosets at the vertices are four lines in general position with signs.

Route: frames on the tetrahedra, as for the decoration of a point of the Ptolemy variety.

## Main results

* `Ptolemy.CubeDecoration.exists_decoration`: a generic decorated representation with
  non-trivial representation, moving every coset, whose coordinates differ between tetrahedra.
-/

open Matrix TetrahedralGluing
open scoped unitInterval

noncomputable section

namespace Ptolemy.CubeDecoration

/-- The vertices of the cube. -/
abbrev Cube : Type := Bool × Bool × Bool

/-- The neighbour across the face opposite a label. -/
def flip (a : Fin 4) (t : Cube) : Cube :=
  ![(!t.1, t.2.1, t.2.2), (t.1, !t.2.1, t.2.2), (t.1, t.2.1, !t.2.2), (!t.1, !t.2.1, !t.2.2)] a

lemma flip_flip : ∀ a t, flip a (flip a t) = t := by decide

lemma flip_ne : ∀ a t, flip a t ≠ t := by decide

/-- The gluing. -/
def gluing : TetrahedralGluing Cube where
  partner := fun f => (flip f.2 f.1, f.2)
  vertexMap _ := 1
  partner_partner _ := Prod.ext (flip_flip _ _) rfl
  partner_ne _ h := flip_ne _ _ (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

lemma gluing_isOrdered : gluing.IsOrdered := fun _ _ _ _ _ h => h

/-- Whether the coset at a vertex carries the sign `-1`. -/
def bit (t : Cube) (i : Fin 4) : Bool := ![t.1, t.2.1, t.2.2, false] i

/-- The sign of a bit. -/
def sign (b : Bool) : ℂ := cond b (-1) 1

/-- The matrix `-1`. -/
def signMatrix (b : Bool) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![sign b, 0; 0, sign b], by cases b <;> simp [sign, det_fin_two]⟩

lemma signMatrix_mul (b b' : Bool) : signMatrix b * signMatrix b' = signMatrix (xor b b') := by
  refine Subtype.ext ?_
  change (signMatrix b).1 * (signMatrix b').1 = _
  cases b <;> cases b' <;> simp [signMatrix, sign]

lemma signMatrix_false : signMatrix false = 1 :=
  Subtype.ext (by simp [signMatrix, sign, one_fin_two])

/-- The line through `(1, i)`, with its sign. -/
def line (b : Bool) (i : Fin 4) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![sign b, 0; sign b * (i : ℕ), sign b], by cases b <;> simp [sign, det_fin_two]⟩

lemma signMatrix_mul_line (b b' : Bool) (i : Fin 4) :
    signMatrix b * line b' i = line (xor b b') i := by
  refine Subtype.ext ?_
  change (signMatrix b).1 * (line b' i).1 = _
  cases b <;> cases b' <;> simp [signMatrix, line, sign]

/-- The cosets on a tetrahedron. -/
def frame (t : Cube) (i : Fin 4) : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2 :=
  line (bit t i) i

lemma mulVec_first_of_mem {g q : SpecialLinearGroup (Fin 2) ℂ}
    (h : g • (q : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = q) :
    g 0 0 * q 0 0 + g 0 1 * q 1 0 = q 0 0 ∧ g 1 0 * q 0 0 + g 1 1 * q 1 0 = q 1 0 := by
  change ((g * q : SpecialLinearGroup (Fin 2) ℂ) :
    SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = q at h
  obtain ⟨b, hb, hbe⟩ := QuotientGroup.eq.1 h.symm
  have e : g * q = q * b.1 := by rw [show b.1 = q⁻¹ * (g * q) from hbe, mul_inv_cancel_left]
  have e0 : ∀ i, (g.1 * q.1) i 0 = (q.1 * b.1.1) i 0 := fun i =>
    congrArg (fun m : SpecialLinearGroup (Fin 2) ℂ => m.1 i 0) e
  have h00 : b.1.1 0 0 = 1 := congrFun hb 0
  have h10 : b.1.1 1 0 = 0 := b.2 (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
  have := e0 0
  have := e0 1
  simp_all [Matrix.mul_apply, Fin.sum_univ_two]

lemma eq_one_of_fixed {t : Cube} {i j : Fin 4} (hij : i ≠ j)
    {g : SpecialLinearGroup (Fin 2) ℂ} (hi : g • frame t i = frame t i)
    (hj : g • frame t j = frame t j) : g = 1 := by
  have hs : ∀ b, sign b ≠ 0 := fun b => by cases b <;> simp [sign]
  have key : ∀ (b : Bool) (k : Fin 4),
      g • (line b k : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = line b k →
      g 0 0 + g 0 1 * (k : ℕ) = 1 ∧ g 1 0 + g 1 1 * (k : ℕ) = (k : ℕ) := by
    intro b k h
    obtain ⟨h1, h2⟩ := mulVec_first_of_mem h
    simp only [line, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      empty_val'] at h1 h2
    exact ⟨mul_left_cancel₀ (hs b) (by linear_combination h1),
      mul_left_cancel₀ (hs b) (by linear_combination h2)⟩
  obtain ⟨i1, i2⟩ := key _ _ hi
  obtain ⟨j1, j2⟩ := key _ _ hj
  have hne : ((i : ℕ) : ℂ) - (j : ℕ) ≠ 0 :=
    sub_ne_zero.2 fun e => hij (Fin.ext (by exact_mod_cast e))
  have h01 : g 0 1 = 0 := (mul_eq_zero.1 (by linear_combination i1 - j1 :
    g 0 1 * (((i : ℕ) : ℂ) - (j : ℕ)) = 0)).resolve_right hne
  have h11 : g 1 1 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination i2 - j2 :
    (g 1 1 - 1) * (((i : ℕ) : ℂ) - (j : ℕ)) = 0)).resolve_right hne)
  rw [h01] at i1
  rw [h11] at i2
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  fin_cases a <;> fin_cases b
  · simpa using i1
  · simpa using h01
  · simpa using i2
  · simpa using h11

lemma bit_flip : ∀ (t : Cube) (a i : Fin 4), i ≠ a →
    xor (decide (a = 3)) (bit (flip a t) i) = bit t i := by decide

/-- The change of frame across a face. -/
lemma signMatrix_smul_frame (t : Cube) {a i : Fin 4} (hi : i ≠ a) :
    signMatrix (decide (a = 3)) • frame (flip a t) i = frame t i := by
  rw [frame, frame]
  change ((signMatrix (decide (a = 3)) * line (bit (flip a t) i) i :
    SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = _
  rw [signMatrix_mul_line, bit_flip t a i hi]

/-- The frames. -/
def frames : gluing.FrameSystem (SpecialLinearGroup (Fin 2) ℂ)
    (SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) where
  frame := frame
  isOrdered := gluing_isOrdered
  exists_match f := ⟨_, fun _ hi => signMatrix_smul_frame f.1 hi⟩
  free _ _ _ hij _ hi hj := eq_one_of_fixed hij.ne hi hj

/-- The holonomy of the frames as a path transport. -/
def holonomy : PathTransport ↥(gluing.idealVerticesᶜ) (SpecialLinearGroup (Fin 2) ℂ) where
  toFun γ := frames.primitives.hol γ
  map_trans γ γ' := frames.primitives.hol_trans γ γ'
  map_homotopic h := frames.primitives.hol_eq_of_homotopic h

/-- The base point: the barycentre of one tetrahedron. -/
abbrev base : ↥(gluing.idealVerticesᶜ) := gluing.centre (false, false, false)

/-- The decorated representation of the frames, for the identity of the complement of the
vertices. -/
def cubeDecoration : DecoratedRepresentation gluing (ContinuousMap.id _) base 2 :=
  decoration holonomy frames fun _ => congrArg _ (Path.ext rfl)

lemma exists_smul_frame (t : Cube) (ξ : Path.Homotopic.Quotient base (gluing.centre t)) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ i, cubeDecoration.coset t ξ i = g • frame t i :=
  ⟨_, fun _ => rfl⟩

/-- Across a face the change of frame is `1`, across a face opposite `3` it is `-1`. -/
lemma coset_step (t : Cube) (a : Fin 4)
    (ξ : Path.Homotopic.Quotient base (gluing.centre t)) {g : SpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ i, cubeDecoration.coset t ξ i = g • frame t i) :
    ∃ ξ' : Path.Homotopic.Quotient base (gluing.centre (flip a t)),
      ∀ i, cubeDecoration.coset (flip a t) ξ' i =
        (g * signMatrix (decide (a = 3))) • frame (flip a t) i := by
  refine ⟨ξ.trans ⟦(gluing.crossing (t, a)).map (ContinuousMap.id _).continuous⟧, ?_⟩
  obtain ⟨g', hg'⟩ := exists_smul_frame (flip a t)
    (ξ.trans ⟦(gluing.crossing (t, a)).map (ContinuousMap.id _).continuous⟧)
  have key : ∀ i, i ≠ a → g' • frame (flip a t) i =
      (g * signMatrix (decide (a = 3))) • frame (flip a t) i := fun i hi => by
    rw [mul_smul, signMatrix_smul_frame t hi, ← h, ← hg']
    exact cubeDecoration.coset_crossing (t, a) ξ i hi
  obtain ⟨i, j, -, hij, -, hi, hj, -, -⟩ := exists_three a
  have e : (g * signMatrix (decide (a = 3)))⁻¹ * g' = 1 :=
    eq_one_of_fixed hij.ne (by rw [mul_smul, key i hi, inv_smul_smul])
      (by rw [mul_smul, key j hj, inv_smul_smul])
  intro l
  rw [hg' l, inv_mul_eq_one.1 e]

/-- The representation takes the value `-1`. -/
lemma exists_rep_eq : ∃ p, cubeDecoration.rep p = signMatrix true := by
  obtain ⟨g, h⟩ := exists_smul_frame (false, false, false) (Path.Homotopic.Quotient.refl base)
  obtain ⟨ξ₁, h₁⟩ := coset_step _ 0 _ h
  obtain ⟨ξ₂, h₂⟩ := coset_step _ 1 _ h₁
  obtain ⟨ξ₃, h₃⟩ := coset_step _ 2 _ h₂
  obtain ⟨ξ₄, h₄⟩ := coset_step _ 3 _ h₃
  simp only [show decide ((0 : Fin 4) = 3) = false from rfl,
    show decide ((1 : Fin 4) = 3) = false from rfl,
    show decide ((2 : Fin 4) = 3) = false from rfl,
    signMatrix_false, mul_one] at h₄
  let z : FundamentalGroup ↥(gluing.idealVerticesᶜ) base := (FundamentalGroup.fromPath ξ₄)⁻¹
  have e : (FundamentalGroup.toPath z⁻¹).trans (Path.Homotopic.Quotient.refl base) = ξ₄ := by
    simp only [z, inv_inv]
    exact Path.Homotopic.Quotient.trans_refl _
  refine ⟨z, ?_⟩
  have hc : ∀ i, (cubeDecoration.rep z * g) • frame (false, false, false) i =
      (signMatrix true * g) • frame (false, false, false) i := fun i => by
    rw [mul_smul, ← h]
    refine (cubeDecoration.coset_equivariant z _ _ i).symm.trans ?_
    refine (congrArg (fun x => cubeDecoration.coset (false, false, false) x i) e).trans ?_
    refine (h₄ i).trans (congrArg (· • _) (Subtype.ext ?_))
    change g.1 * (signMatrix true).1 = (signMatrix true).1 * g.1
    rw [eta_fin_two g.1]
    simp [signMatrix, sign, mul_comm]
  have hone := eq_one_of_fixed (show (0 : Fin 4) ≠ 1 by decide)
    (show ((signMatrix true * g)⁻¹ * (cubeDecoration.rep z * g)) •
        frame (false, false, false) 0 = _ by rw [mul_smul, hc, inv_smul_smul])
    (show ((signMatrix true * g)⁻¹ * (cubeDecoration.rep z * g)) •
        frame (false, false, false) 1 = _ by rw [mul_smul, hc, inv_smul_smul])
  exact (mul_right_cancel (inv_mul_eq_one.1 hone)).symm

lemma signMatrix_smul_ne (q : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) :
    signMatrix true • q ≠ q := by
  induction q using QuotientGroup.induction_on with
  | _ q =>
    intro h
    obtain ⟨h1, h2⟩ := mulVec_first_of_mem h
    have hd : q.1 0 0 * q.1 1 1 - q.1 0 1 * q.1 1 0 = 1 := by
      rw [← det_fin_two]
      exact q.2
    have e : (signMatrix true).1 = !![-1, 0; 0, -1] := by simp [signMatrix, sign]
    simp only [e, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      empty_val'] at h1 h2
    have h0 : q.1 0 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    have h10 : q.1 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    rw [h0, h10] at hd
    simp at hd

lemma exists_two (a b c d : Fin 3) : (a : ℕ) + b + c + d = 2 →
    (∃ i : Fin 4, ![(a : ℕ), b, c, d] = Pi.single i 2) ∨
      ∃ i j : Fin 4, i < j ∧ ![(a : ℕ), b, c, d] = Pi.single i 1 + Pi.single j 1 := by
  revert a b c d
  decide

/-- The coordinates of the decoration. -/
def coordinates (t : Cube) (p : Index 2) : ℂ := cosetDet (frame t) p.1

lemma cosetDet_frame_pair (t : Cube) {i j : Fin 4} (hij : i < j) :
    cosetDet (frame t) (Pi.single i 1 + Pi.single j 1) =
      sign (bit t i) * sign (bit t j) * ((j : ℕ) - (i : ℕ)) := by
  have hs : ∑ l, (Pi.single i 1 + Pi.single j 1 : Fin 4 → ℕ) l = 2 := by
    simp [Finset.sum_add_distrib]
  rw [← cosetDet_eq (q := frame t) (A := fun l => line (bit t l) l) (fun _ _ => rfl) hs,
    ← det_columnsMatrix _ hs, show columnsMatrix (fun l => (line (bit t l) l).1) _ hs =
      !![(line (bit t i) i).1 0 0, (line (bit t j) j).1 0 0;
        (line (bit t i) i).1 1 0, (line (bit t j) j).1 1 0] from ?_]
  · simp [line, det_fin_two]
    ring
  · ext r k
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (fin_cases r <;> fin_cases k <;> rfl)

lemma cosetDet_frame_ne_zero (t : Cube) {p : Fin 4 → ℕ} (hp : ∑ i, p i = 2) :
    cosetDet (frame t) p ≠ 0 := by
  have hle : ∀ i, p i < 3 := fun i => Nat.lt_succ_of_le
    (hp ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have e : p = ![p 0, p 1, p 2, p 3] := by ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four] at hp
  rcases exists_two ⟨_, hle 0⟩ ⟨_, hle 1⟩ ⟨_, hle 2⟩ ⟨_, hle 3⟩ hp with
    ⟨i, hi⟩ | ⟨i, j, hij, hi⟩
  · rw [e.trans hi, cosetDet_single]
    exact one_ne_zero
  · rw [e.trans hi, cosetDet_frame_pair t hij]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.2 fun h => ?_)
    · cases bit t i <;> simp [sign]
    · cases bit t j <;> simp [sign]
    · exact absurd (Fin.ext (Nat.cast_injective h).symm) hij.ne

/-- A generic decorated representation with non-trivial representation, moving every coset by a
loop, with coordinates that differ between tetrahedra. -/
theorem exists_decoration :
    ∃ d : DecoratedRepresentation gluing (ContinuousMap.id ↥(gluing.idealVerticesᶜ)) base 2,
      d.IsGeneric ∧ d.HasCoordinates coordinates ∧
      (∃ p, d.rep p ≠ 1 ∧ ∀ t ξ i,
        d.coset t ((FundamentalGroup.toPath p⁻¹).trans ξ) i ≠ d.coset t ξ i) ∧
      ∃ t t' p, coordinates t p ≠ coordinates t' p := by
  have hdet : ∀ (t : Cube) (ξ : Path.Homotopic.Quotient base (gluing.centre t))
      {p : Fin 4 → ℕ} (_ : ∑ i, p i = 2),
      cosetDet (cubeDecoration.coset t ξ) p = cosetDet (frame t) p := by
    intro t ξ p hp
    obtain ⟨g, hg⟩ := exists_smul_frame t ξ
    rw [show cubeDecoration.coset t ξ = fun i => g • frame t i from funext hg,
      cosetDet_smul _ hp]
  refine ⟨cubeDecoration, ?_, ?_, ?_, ?_⟩
  · exact DecoratedRepresentation.isGeneric_iff.2 fun t ξ p hp => by
      rw [hdet t ξ hp]
      exact cosetDet_frame_ne_zero t hp
  · exact DecoratedRepresentation.hasCoordinates_iff.2 fun t ξ p => (hdet t ξ p.2.1).symm
  · obtain ⟨p, hp⟩ := exists_rep_eq
    refine ⟨p, fun h => ?_, fun t ξ i => ?_⟩
    · have := congrArg (fun g : SpecialLinearGroup (Fin 2) ℂ => g 0 0) (hp.symm.trans h)
      norm_num [signMatrix, sign] at this
    · rw [cubeDecoration.coset_equivariant, hp]
      exact signMatrix_smul_ne _
  · refine ⟨(false, false, false), (true, false, false),
      ⟨Pi.single 0 1 + Pi.single 1 1, by simp [Finset.sum_add_distrib], by decide⟩, ?_⟩
    simp only [coordinates, cosetDet_frame_pair _ (show (0 : Fin 4) < 1 by decide)]
    norm_num [bit, sign]

end Ptolemy.CubeDecoration

end
