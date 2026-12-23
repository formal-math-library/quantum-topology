import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Faces
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.RelativeCocycle

/-!
# The phase of the integrand of a partition function

On the common zero set of the delta factors the modulus of the integrand of a partition function is
constant in the flat directions, in which the arguments of the dilogarithms and the boundary values
vanish.  In a triangulation without relative cocycles the delta factors are independent, and the
integrand oscillates in every flat direction.

## Main definitions

* `StatementNotions.phaseForm X`: the bilinear form of the phase.
* `StatementNotions.flatDirections X`: the flat directions.

## Main results

* `StatementNotions.surjective_faceForms`
* `StatementNotions.eq_zero_of_phaseForm`
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation TuraevViro

namespace StatementNotions

variable {X : OrderedTriangulation}

/-- The bilinear form of the phase of the integrand: the sum over the tetrahedra of
`ε_t k(∂₀t) (x(∂₃t) - x(∂₂t))`. -/
def phaseForm (X : OrderedTriangulation) : (X.Face → ℝ) →ₗ[ℝ] (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun k x => ∑ t, ((X.sign t : ℤ) : ℝ) * (k (X.face t 0) * X.shearVar x t))
    (fun _ _ _ => by simp [add_mul, mul_add, Finset.sum_add_distrib])
    (fun c _ _ => by simp [Finset.mul_sum, mul_assoc, mul_left_comm])
    (fun _ _ _ => by simp [shearVar, ← Finset.sum_add_distrib, ← mul_add, add_sub_add_comm])
    (fun c _ _ => by simp [shearVar, Finset.mul_sum, ← mul_sub, mul_left_comm])

/-- The values of the bilinear form of the phase. -/
theorem phaseForm_apply (k x : X.Face → ℝ) :
    phaseForm X k x = ∑ t, ((X.sign t : ℤ) : ℝ) * (k (X.face t 0) * X.shearVar x t) :=
  rfl

variable (X) in
/-- The **flat directions**: the values of the face variables at which the forms of the delta
factors, the arguments of the dilogarithms and the boundary values vanish. -/
def flatDirections : Submodule ℝ (X.Face → ℝ) where
  carrier := {k | X.faceForms k = 0 ∧ X.shearVar k = 0 ∧ X.boundaryValues k = 0}
  add_mem' := by
    rintro k l ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨by rw [map_add, h1, h1', add_zero], funext fun t => ?_, funext fun s => ?_⟩
    · have e := congrFun h2 t
      have e' := congrFun h2' t
      simp only [shearVar, Pi.zero_apply, Pi.add_apply] at e e' ⊢
      linarith
    · have e := congrFun h3 s
      have e' := congrFun h3' s
      simp only [boundaryValues, Pi.zero_apply, Pi.add_apply] at e e' ⊢
      linarith
  zero_mem' := ⟨map_zero _, funext fun t => by simp [shearVar], rfl⟩
  smul_mem' := by
    rintro c k ⟨h1, h2, h3⟩
    refine ⟨by rw [map_smul, h1, smul_zero], funext fun t => ?_, funext fun s => ?_⟩
    · have e := congrFun h2 t
      simp only [shearVar, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub] at e ⊢
      rw [e, mul_zero]
    · have e := congrFun h3 s
      simp only [boundaryValues, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [e, mul_zero]

/-- A real function on the edges that adds up on every side and vanishes on the boundary is zero if
all integral ones are. -/
theorem eq_zero_of_real_cocycle (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0)
    {w : X.Edge → ℝ}
    (hw : ∀ (t : X.Tet) (a b c : Fin 4) (hab : a < b) (hbc : b < c),
      w (X.edge t ⟨{a, c}, Finset.card_pair (hab.trans hbc).ne⟩) =
        w (X.edge t ⟨{a, b}, Finset.card_pair hab.ne⟩) +
          w (X.edge t ⟨{b, c}, Finset.card_pair hbc.ne⟩))
    (hb : ∀ e, ¬ X.IsInternalEdge e → w e = 0) : w = 0 := by
  funext e
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (w e)).1 fun φ => ?_
  -- a common denominator of the values
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun e => φ (w e))
  choose z hz using hD
  have hD0 : ((D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero D
  have hz' : ∀ e, (z e : ℚ) = (D : ℤ) * φ (w e) := fun e => by
    have := hz e
    simpa [Algebra.smul_def] using this
  have hzero : z = 0 := hX z ⟨fun t a b c hab hbc => ?_, fun e he => ?_⟩
  · have := hz' e
    rw [hzero] at this
    simpa [hD0] using this.symm
  · have : ((z (X.edge t ⟨{a, c}, Finset.card_pair (hab.trans hbc).ne⟩) : ℤ) : ℚ) =
        ((z (X.edge t ⟨{a, b}, Finset.card_pair hab.ne⟩) +
          z (X.edge t ⟨{b, c}, Finset.card_pair hbc.ne⟩) : ℤ) : ℚ) := by
      push_cast
      rw [hz', hz', hz', hw t a b c hab hbc, map_add, mul_add]
    exact_mod_cast this
  · have := hz' e
    rw [hb e he, map_zero, mul_zero] at this
    exact_mod_cast this

/-- A function on the vertices of a tetrahedron: its differences along the edges `01`, `02`, `23`
are `k(∂₂t)`, `k(∂₁t)` and `ε_t c_t`. -/
def vertexPotential (k : X.Face → ℝ) (c : X.Tet → ℝ) (t : X.Tet) : Fin 4 → ℝ :=
  ![0, k (X.face t 2), k (X.face t 1), k (X.face t 1) + ((X.sign t : ℤ) : ℝ) * c t]

/-- The coefficient at the variable of the side `s` in the difference of the form of the phase of
`k` and the combination of the forms of the delta factors with the coefficients `c`. -/
def sideCoefficient (k : X.Face → ℝ) (c : X.Tet → ℝ) (s : X.Tet × Fin 4) : ℝ :=
  (![-c s.1, c s.1, -c s.1 - ((X.sign s.1 : ℤ) : ℝ) * k (X.face s.1 0),
    ((X.sign s.1 : ℤ) : ℝ) * k (X.face s.1 0)] : Fin 4 → ℝ) s.2

section Cochain

variable {k : X.Face → ℝ} {c : X.Tet → ℝ}

/-- If the form of the phase of `k` is the combination of the forms of the delta factors with the
coefficients `c`, the coefficients of the sides add up to zero at every variable. -/
theorem sum_sideCoefficient (h : ∀ x, phaseForm X k x = ∑ t, c t * X.faceForms x t)
    (x : X.Face → ℝ) : ∑ s : X.Tet × Fin 4, sideCoefficient k c s * x (X.face s.1 s.2) = 0 := by
  have h0 := h x
  rw [phaseForm_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h0
  rw [← h0, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Fin.sum_univ_four, sideCoefficient, shearVar, faceForms]
  ring

/-- The coefficients of glued sides are opposite. -/
theorem sideCoefficient_partner (h : ∀ x, phaseForm X k x = ∑ t, c t * X.faceForms x t)
    {s : X.Tet × Fin 4} (hs : X.partner s ≠ s) :
    sideCoefficient k c (X.partner s) = -sideCoefficient k c s := by
  classical
  have h0 := sum_sideCoefficient h (Pi.single (X.face s.1 s.2) 1)
  rw [Fintype.sum_eq_add (X.partner s) s hs fun s' hs' => ?_] at h0
  · rw [face_partner] at h0
    simpa [eq_neg_iff_add_eq_zero] using h0
  · rw [Pi.single_eq_of_ne, mul_zero]
    intro he
    rcases eq_or_eq_partner_of_face_eq he.symm with rfl | rfl
    · exact hs'.2 rfl
    · exact hs'.1 rfl

/-- The coefficient of a side in the boundary is zero. -/
theorem sideCoefficient_eq_zero (h : ∀ x, phaseForm X k x = ∑ t, c t * X.faceForms x t)
    {s : X.Tet × Fin 4} (hs : X.partner s = s) : sideCoefficient k c s = 0 := by
  classical
  have h0 := sum_sideCoefficient h (Pi.single (X.face s.1 s.2) 1)
  rw [Fintype.sum_eq_single s fun s' hs' => ?_] at h0
  · simpa using h0
  · rw [Pi.single_eq_of_ne, mul_zero]
    intro he
    rcases eq_or_eq_partner_of_face_eq he.symm with rfl | rfl
    · exact hs' rfl
    · exact hs' hs

/-- The differences of the function on the vertices along the sides. -/
theorem vertexPotential_sub (hk : X.faceForms k = 0) (hk' : X.shearVar k = 0)
    (s : X.Tet × Fin 4) :
    vertexPotential k c s.1 (s.2.succAbove 1) - vertexPotential k c s.1 (s.2.succAbove 0) =
        k (X.face s.1 s.2) ∧
      vertexPotential k c s.1 (s.2.succAbove 2) - vertexPotential k c s.1 (s.2.succAbove 1) =
        -(((X.sideSign s : ℤˣ) : ℤ) : ℝ) * sideCoefficient k c s := by
  obtain ⟨t, i⟩ := s
  have h1 : k (X.face t 0) - k (X.face t 1) + k (X.face t 2) = 0 := congrFun hk t
  have h2 : k (X.face t 3) - k (X.face t 2) = 0 := congrFun hk' t
  have he : (((X.sign t : ℤˣ) : ℤ) : ℝ) * (((X.sign t : ℤˣ) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
  have hs : ∀ i : Fin 4, (((X.sideSign (t, i) : ℤˣ) : ℤ) : ℝ) =
      (-1) ^ (i : ℕ) * ((X.sign t : ℤ) : ℝ) := fun i => by simp [sideSign]
  rw [hs]
  fin_cases i
  · exact ⟨show k (X.face t 1) - k (X.face t 2) = k (X.face t 0) by linarith,
      show k (X.face t 1) + _ * c t - k (X.face t 1) = -((-1) ^ 0 * _) * -c t by ring⟩
  · exact ⟨show k (X.face t 1) - 0 = k (X.face t 1) by ring,
      show k (X.face t 1) + _ * c t - k (X.face t 1) = -((-1) ^ 1 * _) * c t by ring⟩
  · exact ⟨show k (X.face t 2) - 0 = k (X.face t 2) by ring,
      show k (X.face t 1) + _ * c t - k (X.face t 2) =
        -((-1) ^ 2 * _) * (-c t - _ * k (X.face t 0)) by
        linear_combination -h1 - k (X.face t 0) * he⟩
  · exact ⟨show k (X.face t 2) - 0 = k (X.face t 3) by linarith,
      show k (X.face t 1) - k (X.face t 2) = -((-1) ^ 3 * _) * (_ * k (X.face t 0)) by
        linear_combination -h1 - k (X.face t 0) * he⟩

/-- If the form of the phase of a flat direction is a combination of the forms of the delta
factors, the flat direction and the coefficients are zero. -/
theorem eq_zero_of_phaseForm_eq (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0)
    (hk : k ∈ flatDirections X) (h : ∀ x, phaseForm X k x = ∑ t, c t * X.faceForms x t) :
    k = 0 ∧ c = 0 := by
  obtain ⟨hk1, hk2, hk3⟩ := hk
  have hp := vertexPotential_sub (c := c) hk1 hk2
  have hconst : ∀ f : Fin 3 → ℝ, f 1 - f 0 = 0 → f 2 - f 1 = 0 → ∀ a, f a = f 0 := by
    intro f h1 h2 a
    match a with
    | 0 => rfl
    | 1 => linarith
    | 2 => linarith
  -- the differences along an edge
  let d : X.Tet × TetEdge → ℝ := fun x =>
    vertexPotential k c x.1 (x.2.1.sup id) - vertexPotential k c x.1 (x.2.1.inf id)
  have hd : ∀ (s : X.Tet × Fin 4) (j l : Fin 3) (hjl),
      d (s.1, ⟨{s.2.succAbove j, s.2.succAbove l}, hjl⟩) =
      vertexPotential k c s.1 (s.2.succAbove (j ⊔ l)) -
        vertexPotential k c s.1 (s.2.succAbove (j ⊓ l)) := fun s j l hjl => by
    simp only [d, Finset.sup_insert, Finset.sup_singleton, Finset.inf_insert, Finset.inf_singleton,
      id]
    rw [(Fin.strictMono_succAbove s.2).monotone.map_sup,
      (Fin.strictMono_succAbove s.2).monotone.map_inf]
  have hstep : ∀ x y, X.EdgeStep x y → d x = d y := by
    rintro ⟨t, e, he⟩ ⟨t', e', he'⟩ ⟨i, j, l, hne, ht, h1, h2⟩
    simp only at hne ht h1 h2
    subst h1 h2 ht
    rw [hd (t, i), hd (X.partner (t, i))]
    obtain ⟨p1, p2⟩ := hp (t, i)
    obtain ⟨q1, q2⟩ := hp (X.partner (t, i))
    have hs : X.sideSign (X.partner (t, i)) = -X.sideSign (t, i) := X.sign_partner _ hne
    rw [face_partner, ← p1] at q1
    rw [hs, sideCoefficient_partner h hne, Units.val_neg, Int.cast_neg, neg_neg, mul_neg, ← neg_mul,
      ← p2] at q2
    have hc := hconst (fun a =>
      vertexPotential k c (X.partner (t, i)).1 ((X.partner (t, i)).2.succAbove a) -
        vertexPotential k c t (i.succAbove a)) (by linarith) (by linarith)
    linarith [hc (j ⊔ l), hc (j ⊓ l)]
  -- the cocycle
  have hw : (fun e => Quot.lift d hstep e : X.Edge → ℝ) = 0 := by
    refine eq_zero_of_real_cocycle hX (fun t a b c hab hbc => ?_) fun e he => ?_
    · change d (t, _) = d (t, _) + d (t, _)
      simp only [d, Finset.sup_insert, Finset.sup_singleton, Finset.inf_insert,
        Finset.inf_singleton, id, sup_of_le_right hab.le, sup_of_le_right hbc.le,
        sup_of_le_right (hab.trans hbc).le, inf_of_le_left hab.le, inf_of_le_left hbc.le,
        inf_of_le_left (hab.trans hbc).le]
      ring
    · simp only [IsInternalEdge, not_forall, not_not] at he
      obtain ⟨t, i, s, hti, his, rfl⟩ := he
      obtain ⟨p1, p2⟩ := hp (t, i)
      rw [show k (X.face (t, i).1 (t, i).2) = 0 from congrFun hk3 ⟨(t, i), hti⟩] at p1
      rw [sideCoefficient_eq_zero h hti, mul_zero] at p2
      have hc := hconst (fun a => vertexPotential k c t (i.succAbove a)) p1 p2
      have hs : ∀ v ∈ s.1, vertexPotential k c t v = vertexPotential k c t (i.succAbove 0) := by
        intro v hv
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (x := v) (y := i) fun h => his (h ▸ hv)
        exact hc a
      have hne : s.1.Nonempty := Finset.card_pos.1 (by rw [s.2]; norm_num)
      obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_sup s.1 hne id
      obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_inf s.1 hne id
      change d (t, s) = 0
      simp only [d]
      rw [hv', hu', id, id, hs v hv, hs u hu, sub_self]
  have hd0 : ∀ x, d x = 0 := fun x => congrFun hw (Quot.mk _ x)
  have h2 : ∀ t, k (X.face t 2) = 0 := fun t => by
    have : k (X.face t 2) - 0 = 0 := hd0 (t, ⟨{0, 1}, rfl⟩)
    linarith
  have h1 : ∀ t, k (X.face t 1) = 0 := fun t => by
    have : k (X.face t 1) - 0 = 0 := hd0 (t, ⟨{0, 2}, rfl⟩)
    linarith
  refine ⟨funext fun f => ?_, funext fun t => ?_⟩
  · induction f using Quot.ind with | mk s => ?_
    obtain ⟨t, i⟩ := s
    have e0 : k (X.face t 0) - k (X.face t 1) + k (X.face t 2) = 0 := congrFun hk1 t
    have e3 : k (X.face t 3) - k (X.face t 2) = 0 := congrFun hk2 t
    change k (X.face t i) = 0
    fin_cases i
    · change k (X.face t 0) = 0
      linarith [h1 t, h2 t]
    · exact h1 t
    · exact h2 t
    · change k (X.face t 3) = 0
      linarith [h2 t]
  · have : k (X.face t 1) + ((X.sign t : ℤ) : ℝ) * c t - k (X.face t 1) = 0 :=
      hd0 (t, ⟨{2, 3}, rfl⟩)
    rw [add_sub_cancel_left] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]

end Cochain

/-- A linear map to the functions on a finite type is onto if no combination of its entries is
zero. -/
theorem surjective_of_forall_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (L : E →ₗ[ℝ] ι → ℝ) (h : ∀ c : ι → ℝ, (∀ x, ∑ i, c i * L x i = 0) → c = 0) :
    Function.Surjective L := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have h0 := h (fun i => f fun j => if i = j then 1 else 0) fun x => by
    have hx : f (L x) = 0 := hf' ⟨x, rfl⟩
    rw [f.pi_apply_eq_sum_univ] at hx
    simpa only [smul_eq_mul, mul_comm] using hx
  refine hf (LinearMap.ext fun y => ?_)
  rw [f.pi_apply_eq_sum_univ]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (f fun j => if i = j then 1 else 0) = 0 from congrFun h0 i, smul_zero]

/-- Without relative cocycles the forms of the delta factors are independent. -/
theorem surjective_faceForms (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) :
    Function.Surjective X.faceForms :=
  surjective_of_forall_sum _ fun _ hc =>
    (eq_zero_of_phaseForm_eq (k := 0) hX (Submodule.zero_mem _) fun x => by
      rw [map_zero, LinearMap.zero_apply, hc]).2

/-- Without relative cocycles the integrand oscillates in every flat direction. -/
theorem eq_zero_of_phaseForm (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0)
    {k : X.Face → ℝ} (hk : k ∈ flatDirections X)
    (h : ∀ x, X.faceForms x = 0 → phaseForm X k x = 0) : k = 0 := by
  classical
  obtain ⟨s, hs⟩ := X.faceForms.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_faceForms hX))
  refine (eq_zero_of_phaseForm_eq (c := fun t => phaseForm X k (s fun j => if t = j then 1 else 0))
    hX hk fun x => ?_).1
  have h0 := h (x - s (X.faceForms x)) (by
    rw [map_sub, show X.faceForms (s (X.faceForms x)) = X.faceForms x from
      LinearMap.congr_fun hs _, sub_self])
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  refine ((phaseForm X k ∘ₗ s).pi_apply_eq_sum_univ _).trans ?_
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end StatementNotions

end
