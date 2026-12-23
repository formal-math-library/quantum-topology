/-
Height functions on the tetrahedra, and the forms and the phase of the partition function.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Rigid
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Faces
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Height functions and the linear algebra of the partition function

A height function gives numbers to the vertices of every tetrahedron, such that the differences
agree on glued sides and vanish on the sides in the boundary.  Its differences along the edges are
the coefficients of a cycle of dual cells in the complement of the vertices.  On a rigid
triangulation there are no height functions but those constant on every tetrahedron, so the forms
of the delta factors are independent, and the quadratic phase pairs non-degenerately the directions
in which the modulus of the integrand and the boundary values are constant.

## Main results

* `OrderedTriangulation.IsRigid.surjective_faceForms`
* `OrderedTriangulation.IsRigid.eq_zero_of_pairing`
-/

noncomputable section

open TuraevViro Finset

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X : OrderedTriangulation}

/-- A function on the vertices of the tetrahedra is a **height function** if its differences agree
on glued sides and vanish on the sides in the boundary. -/
def IsHeight {A : Type*} [AddCommGroup A] (X : OrderedTriangulation) (h : X.Tet → Fin 4 → A) :
    Prop :=
  ∀ s : X.Tet × Fin 4,
    (∀ j k : Fin 3, h (X.partner s).1 ((X.partner s).2.succAbove j) -
        h (X.partner s).1 ((X.partner s).2.succAbove k) =
      h s.1 (s.2.succAbove j) - h s.1 (s.2.succAbove k)) ∧
    (X.partner s = s → ∀ j k : Fin 3, h s.1 (s.2.succAbove j) = h s.1 (s.2.succAbove k))

/-- The difference of a function on the vertices along an edge of a tetrahedron, from the lower to
the higher vertex. -/
def rise {A : Type*} [AddCommGroup A] (h : X.Tet → Fin 4 → A) (x : X.Tet × TetEdge) : A :=
  h x.1 (x.2.1.max' (card_pos.1 (by rw [x.2.2]; exact two_pos))) -
    h x.1 (x.2.1.min' (card_pos.1 (by rw [x.2.2]; exact two_pos)))

/-- The difference along the edge from `a` to `b`. -/
theorem rise_eq {A : Type*} [AddCommGroup A] (h : X.Tet → Fin 4 → A) {x : X.Tet × TetEdge}
    {a b : Fin 4} (hab : a < b) (hx : x.2.1 = {a, b}) : rise h x = h x.1 b - h x.1 a := by
  have h1 : ({a, b} : Finset (Fin 4)).max' ⟨a, mem_insert_self _ _⟩ = b :=
    (max'_eq_iff _ _ _).2 ⟨by simp, by simp [hab.le]⟩
  have h2 : ({a, b} : Finset (Fin 4)).min' ⟨a, mem_insert_self _ _⟩ = a :=
    (min'_eq_iff _ _ _).2 ⟨by simp, by simp [hab.le]⟩
  simp only [rise, hx, h1, h2]

/-- The edges of a side join two of its vertices. -/
theorem exists_succAbove_of_card {i : Fin 4} {s : Finset (Fin 4)} (hs : s.card = 2) (hi : i ∉ s) :
    ∃ j k : Fin 3, j < k ∧ s = {i.succAbove j, i.succAbove k} := by
  revert i s
  decide

/-- On a rigid triangulation, integral height functions are constant on each tetrahedron. -/
theorem IsRigid.eq_of_isHeight_int (hX : X.IsRigid) {h : X.Tet → Fin 4 → ℤ} (hh : X.IsHeight h)
    (t : X.Tet) (i j : Fin 4) : h t i = h t j := by
  have hs : ∀ x y, X.EdgeStep x y → rise h x = rise h y := by
    rintro x y ⟨i, j, k, -, hy, hx2, hy2⟩
    have hjk : j ≠ k := by
      rintro rfl
      have := x.2.2
      simp [hx2] at this
    rcases hjk.lt_or_gt with hlt | hlt
    · rw [rise_eq h (Fin.succAbove_lt_succAbove_iff.2 hlt) hx2,
        rise_eq h (Fin.succAbove_lt_succAbove_iff.2 hlt) hy2, hy, (hh (x.1, i)).1 k j]
    · rw [pair_comm] at hx2 hy2
      rw [rise_eq h (Fin.succAbove_lt_succAbove_iff.2 hlt) hx2,
        rise_eq h (Fin.succAbove_lt_succAbove_iff.2 hlt) hy2, hy, (hh (x.1, i)).1 j k]
  have h0 := hX (Quot.lift (rise h) hs) (fun e he => ?_) fun t i j k hij hjk => ?_
  · have key : ∀ a b : Fin 4, a < b → h t b = h t a := fun a b hab => by
      have h1 : rise h (t, ⟨{a, b}, card_pair hab.ne⟩) = 0 :=
        congrFun h0 (X.edge t ⟨{a, b}, card_pair hab.ne⟩)
      rwa [rise_eq h hab rfl, sub_eq_zero] at h1
    rcases lt_trichotomy i j with hij | rfl | hij
    exacts [(key i j hij).symm, rfl, key j i hij]
  · simp only [IsInternalEdge, not_forall, not_not] at he
    obtain ⟨t, i, s, hi, his, rfl⟩ := he
    obtain ⟨j, k, hjk, hs'⟩ := exists_succAbove_of_card s.2 his
    change rise h (t, s) = 0
    rw [rise_eq h (Fin.succAbove_lt_succAbove_iff.2 hjk) hs', (hh (t, i)).2 hi k j, sub_self]
  · change rise h (t, _) + rise h (t, _) = rise h (t, _)
    rw [rise_eq h hij rfl, rise_eq h hjk rfl, rise_eq h (hij.trans hjk) rfl]
    abel

/-- On a rigid triangulation, real height functions are constant on each tetrahedron. -/
theorem IsRigid.eq_of_isHeight (hX : X.IsRigid) {h : X.Tet → Fin 4 → ℝ} (hh : X.IsHeight h)
    (t : X.Tet) (i j : Fin 4) : h t i = h t j := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro f
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun x : X.Tet × Fin 4 => f (h x.1 x.2)
  choose k hk using hd
  have hk' : ∀ t i, ((k (t, i) : ℤ) : ℚ) = (d : ℤ) * f (h t i) := fun t i => by
    simpa [Algebra.smul_def] using hk (t, i)
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
  have key : X.IsHeight fun t i => k (t, i) := fun s => by
    refine ⟨fun j k => Int.cast_injective (α := ℚ) ?_, fun hs j k => Int.cast_injective (α := ℚ) ?_⟩
    · simp only [Int.cast_sub, hk', ← mul_sub, ← map_sub, (hh s).1 j k]
    · simp only [hk', (hh s).2 hs j k]
  have h1 : ((k (t, i) : ℤ) : ℚ) = k (t, j) := congrArg _ (hX.eq_of_isHeight_int key t i j)
  rw [hk', hk'] at h1
  rw [map_sub, mul_left_cancel₀ hd0 h1, sub_self]

/-- A function on the vertices of the tetrahedra is a height function as soon as its two successive
differences on the sides agree on glued sides and vanish in the boundary. -/
theorem isHeight_of_successive {A : Type*} [AddCommGroup A] {h : X.Tet → Fin 4 → A}
    {d e : X.Tet × Fin 4 → A} (hd : ∀ s, h s.1 (s.2.succAbove 1) = h s.1 (s.2.succAbove 0) + d s)
    (he : ∀ s, h s.1 (s.2.succAbove 2) = h s.1 (s.2.succAbove 1) + e s)
    (hd' : ∀ s, d (X.partner s) = d s) (he' : ∀ s, e (X.partner s) = e s)
    (hd₀ : ∀ s, X.partner s = s → d s = 0) (he₀ : ∀ s, X.partner s = s → e s = 0) :
    X.IsHeight h := by
  have key : ∀ s (j : Fin 3), h s.1 (s.2.succAbove j) =
      h s.1 (s.2.succAbove 0) + ![0, d s, d s + e s] j := fun s j => by
    fin_cases j
    · exact (add_zero _).symm
    · exact hd s
    · exact (he s).trans (by rw [hd, add_assoc]; rfl)
  refine fun s => ⟨fun j k => ?_, fun hs j k => ?_⟩
  · rw [key (X.partner s) j, key (X.partner s) k, key s j, key s k, hd', he',
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  · rw [key s j, key s k, hd₀ s hs, he₀ s hs, add_zero]
    fin_cases j <;> fin_cases k <;> rfl

/-- The coefficients of a linear form in the sides which vanishes on all functions of the faces
are opposite on glued sides and zero on the sides in the boundary. -/
theorem coeff_partner {c : X.Tet × Fin 4 → ℝ}
    (hc : ∀ x : X.Face → ℝ, ∑ s : X.Tet × Fin 4, c s * x (X.face s.1 s.2) = 0)
    (s : X.Tet × Fin 4) :
    (X.partner s = s → c s = 0) ∧ (X.partner s ≠ s → c (X.partner s) = -c s) := by
  classical
  have h := hc (Pi.single (X.face s.1 s.2) 1)
  have hsub : ∀ s', s' ∉ ({s, X.partner s} : Finset (X.Tet × Fin 4)) →
      c s' * (Pi.single (X.face s.1 s.2) 1 : X.Face → ℝ) (X.face s'.1 s'.2) = 0 := fun s' hs' => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hs'
    rw [Pi.single_eq_of_ne fun h => hs' (eq_or_eq_partner_of_face_eq h.symm), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ {s, X.partner s}) fun s' _ => hsub s'] at h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · simpa [hs] using h
  · rw [Finset.sum_pair hs.symm, face_partner, Pi.single_eq_same, mul_one, mul_one] at h
    linarith

/-- On a rigid triangulation let `n` be a function of the faces that vanishes on the boundary, lies
in the kernel of the face forms and has the same values at the sides `2` and `3` of every
tetrahedron.  If its pairing with all functions of the faces, by the quadratic phase of the
integrand, is a combination of the face forms, then `n` and the combination are zero. -/
theorem IsRigid.eq_zero_of_pairing_eq (hX : X.IsRigid) {n : X.Face → ℝ}
    (hn : X.boundaryValues n = 0) (hf : X.faceForms n = 0)
    (h32 : ∀ t, n (X.face t 3) = n (X.face t 2)) {l : X.Tet → ℝ}
    (hl : ∀ v : X.Face → ℝ, ∑ t, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) *
      (v (X.face t 3) - v (X.face t 2))) = ∑ t, l t * X.faceForms v t) :
    n = 0 ∧ l = 0 := by
  have hε : ∀ t, ((X.sign t : ℤ) : ℝ) * ((X.sign t : ℤ) : ℝ) = 1 := fun t => by
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
  have hf' : ∀ t, n (X.face t 1) = n (X.face t 0) + n (X.face t 2) := fun t => by
    have := congrFun hf t
    change n (X.face t 0) - n (X.face t 1) + n (X.face t 2) = 0 at this
    linarith
  -- the second difference on the sides
  set r : X.Tet × Fin 4 → ℝ := fun s => ![((X.sign s.1 : ℤ) : ℝ) * l s.1,
    ((X.sign s.1 : ℤ) : ℝ) * l s.1, n (X.face s.1 0) + ((X.sign s.1 : ℤ) : ℝ) * l s.1,
    n (X.face s.1 0)] s.2 with hr
  have hc := coeff_partner (X := X) (c := fun s => ((X.sideSign s : ℤ) : ℝ) * r s) fun x => by
    rw [Fintype.sum_prod_type, ← neg_eq_zero, ← Finset.sum_neg_distrib]
    have h1 := hl x
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h1
    have h2 : X.faceForms x t = x (X.face t 0) - x (X.face t 1) + x (X.face t 2) := rfl
    rw [h2, Fin.sum_univ_four]
    simp only [hr, sideSign]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, pow_zero, one_mul, Matrix.cons_val]
    push_cast
    linear_combination (-(l t) * (x (X.face t 0) - x (X.face t 1) + x (X.face t 2))) * hε t
  -- the height function
  have key : X.IsHeight fun t => ![0, n (X.face t 2), n (X.face t 2) + n (X.face t 0),
      n (X.face t 2) + n (X.face t 0) + ((X.sign t : ℤ) : ℝ) * l t] := by
    refine isHeight_of_successive (d := fun s => n (X.face s.1 s.2)) (e := r) ?_ ?_
      (fun s => congrArg n (face_partner s)) (fun s => ?_) (fun s hs => congrFun hn ⟨s, hs⟩)
      fun s hs => ?_
    · rintro ⟨t, i⟩
      fin_cases i
      · exact rfl
      · exact (add_comm _ _).trans ((hf' t).symm.trans (zero_add _).symm)
      · exact (zero_add _).symm
      · exact (h32 t).symm.trans (zero_add _).symm
    · rintro ⟨t, i⟩
      fin_cases i
      · exact rfl
      · exact rfl
      · exact add_assoc _ _ _
      · exact rfl
    · rcases eq_or_ne (X.partner s) s with hs | hs
      · rw [hs]
      · have h1 := (hc s).2 hs
        have h2 : X.sideSign (X.partner s) = -X.sideSign s := X.sign_partner s hs
        rw [h2] at h1
        rcases Int.units_eq_one_or (X.sideSign s) with h | h <;> simpa [h] using h1
    · have h1 := (hc s).1 hs
      rcases Int.units_eq_one_or (X.sideSign s) with h | h <;> simpa [h] using h1
  have h0 := fun t i => hX.eq_of_isHeight key t i 0
  have hn2 : ∀ t, n (X.face t 2) = 0 := fun t => h0 t 1
  have hn0 : ∀ t, n (X.face t 0) = 0 := fun t => by simpa [hn2] using h0 t 2
  refine ⟨funext fun f => ?_, funext fun t => ?_⟩
  · induction f using Quot.ind with | mk s
    obtain ⟨t, i⟩ := s
    change n (X.face t i) = 0
    fin_cases i
    · exact hn0 t
    · exact (hf' t).trans (by rw [hn0, hn2, add_zero])
    · exact hn2 t
    · exact (h32 t).trans (hn2 t)
  · have h3 := h0 t 3
    have h4 : ((X.sign t : ℤ) : ℝ) * l t = 0 := by simpa [hn2, hn0] using h3
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simpa [h] using h4

/-- On a rigid triangulation the forms of the delta factors are independent. -/
theorem IsRigid.surjective_faceForms (hX : X.IsRigid) : Function.Surjective X.faceForms := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  have key : ∀ y : X.Tet → ℝ, f y = ∑ t, f (fun t' => if t = t' then 1 else 0) * y t := fun y =>
    (LinearMap.pi_apply_eq_sum_univ f y).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  have h0 := (hX.eq_zero_of_pairing_eq (n := 0) rfl (map_zero _) (fun _ => rfl)
    (l := fun t => f fun t' => if t = t' then 1 else 0) fun v => by
      rw [← key, LinearMap.mem_ker.1 (hle (LinearMap.mem_range_self _ v))]
      exact Finset.sum_eq_zero fun t _ => by simp).2
  refine hf (LinearMap.ext fun y => (key y).trans (Finset.sum_eq_zero fun t _ => ?_))
  rw [show f (fun t' => if t = t' then 1 else 0) = 0 from congrFun h0 t, zero_mul]

/-- On a rigid triangulation the quadratic phase of the integrand pairs non-degenerately the
functions of the faces which vanish on the boundary and along which the modulus of the integrand is
constant. -/
theorem IsRigid.eq_zero_of_pairing (hX : X.IsRigid) {n : X.Face → ℝ}
    (hn : X.boundaryValues n = 0) (hf : X.faceForms n = 0)
    (h32 : ∀ t, n (X.face t 3) = n (X.face t 2))
    (hp : ∀ v : X.Face → ℝ, X.faceForms v = 0 → ∑ t, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) *
      (v (X.face t 3) - v (X.face t 2))) = 0) : n = 0 := by
  classical
  let F : (X.Face → ℝ) →ₗ[ℝ] ℝ := ∑ t, (((X.sign t : ℤ) : ℝ) * n (X.face t 0)) •
    ((LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 2))
  have hF : ∀ v, F v = ∑ t, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) *
      (v (X.face t 3) - v (X.face t 2))) := fun v => by
    simp [F, LinearMap.sum_apply, mul_assoc]
  have hmem : F ∈ LinearMap.range X.faceForms.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun v hv => (hF v).trans (hp v hv)
  obtain ⟨g, hg⟩ := hmem
  refine (hX.eq_zero_of_pairing_eq hn hf h32
    (l := fun t => g fun t' => if t = t' then 1 else 0) fun v => ?_).1
  rw [← hF, ← hg, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ g]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end OrderedTriangulation

end QuantumTeichmuller

end
