/-
The plane diagram of a cup closure of a tangle in generic position.
-/
import Canon.Lemmas.Tangle.ClosureGeometry
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# The plane diagram of a cup closure

Let `T` be a tangle in generic position all of whose end points lie on the bottom face, collared
there (`TangleB.IsBottomCollared`), and let `L` be a cup closure of `T` (`TangleB.IsCupClosure`).
Seen from above, `L` is the tangle seen from the front, with its arcs closed up inside the plane
of the diagram.  This file shows that the vertical projection of `L` is a plane diagram whose
crossings are the crossings of the diagram of `T`.

Above half the height of the collar the closure is the tangle; below the height of the collar it
lies in the plane of the diagram, where no two of its points lie over each other.

## Main definitions and results

* `TangleB.cupPar`: the parameter on a cup closure of a point of the tangle.
* `TangleB.IsCupClosure.exists_curve`: a point of a cup closure above half the height of the
  collar is a point of the tangle.
* `TangleB.IsCupClosure.planeDiagram`: the plane diagram of a cup closure, with
  `TangleB.IsCupClosure.isProjectionOf_planeDiagram`.
* `TangleB.IsCupClosure.crossings_planeDiagram`: its crossings are those of the tangle.
* `TangleB.IsCupClosure.mem_crossings_iff`, `TangleB.IsCupClosure.exists_of_mem_crossings`: the
  points of the closure over crossings.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {N l : ℕ}

/-! ### Coordinates -/

/-- The first coordinate of the point `(x, z, -y)`. -/
@[simp]
theorem toDiagramSpace_apply_zero (p : ℝ × ℝ × ℝ) : toDiagramSpace p 0 = p.1 := by
  simp [toDiagramSpace]

/-- The second coordinate of the point `(x, z, -y)`. -/
@[simp]
theorem toDiagramSpace_apply_one (p : ℝ × ℝ × ℝ) : toDiagramSpace p 1 = p.2.2 := by
  simp [toDiagramSpace]

/-- The third coordinate of the point `(x, z, -y)`. -/
@[simp]
theorem toDiagramSpace_apply_two (p : ℝ × ℝ × ℝ) : toDiagramSpace p 2 = -p.2.1 := by
  simp [toDiagramSpace]

/-- The passage to Euclidean space, in which the plane of the diagram is horizontal, as a
continuous linear map. -/
noncomputable def toDiagramSpaceL : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := toDiagramSpace
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [toDiagramSpace]
        ring
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [toDiagramSpace] }

/-- Different points of the box give different points of Euclidean space. -/
theorem toDiagramSpace_injective : Function.Injective toDiagramSpace := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [toDiagramSpace_apply_zero, toDiagramSpace_apply_one, toDiagramSpace_apply_two,
    neg_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h2 h1)

/-- Seen from above, a point of the box lies over the point of the plane of the diagram to which
it projects. -/
theorem vertProj_toDiagramSpace (p : ℝ × ℝ × ℝ) :
    Diagram.vertProj (toDiagramSpace p) = planeEquiv (proj p) := by
  ext i
  fin_cases i <;> simp [Diagram.vertProj, proj]

/-- The vertical projection of a multiple of a vector of the box. -/
theorem vertProj_smul_toDiagramSpace (c : ℝ) (v : ℝ × ℝ × ℝ) :
    Diagram.vertProj (c • toDiagramSpace v) = c • planeEquiv (proj v) := by
  ext i
  fin_cases i <;> simp [Diagram.vertProj, proj]

/-- The second coordinate of a point of Euclidean space is the second coordinate of its vertical
projection. -/
theorem apply_one_eq_of_vertProj_eq {p q : EuclideanSpace ℝ (Fin 3)}
    (h : Diagram.vertProj p = Diagram.vertProj q) : p 1 = q 1 := by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simpa [Diagram.vertProj] using this

/-- The velocity of a curve of the box, run at the speed `1 / a` and seen in Euclidean space. -/
theorem hasDerivAt_toDiagramSpace_comp {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s => toDiagramSpace (γ ((s - b) / a))) ((1 / a) • toDiagramSpace (deriv γ t))
      (a * t + b) := by
  have hin : HasDerivAt (fun s : ℝ => (s - b) / a) (1 / a) (a * t + b) := by
    simpa using ((hasDerivAt_id (a * t + b)).sub_const b).div_const a
  have ht : (a * t + b - b) / a = t := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ t ha]
  have hγ' : HasDerivAt γ (deriv γ t) ((a * t + b - b) / a) := by
    rw [ht]
    exact hγ.hasDerivAt
  have h := toDiagramSpaceL.hasFDerivAt.comp_hasDerivAt (a * t + b) (hγ'.scomp (a * t + b) hin)
  rw [map_smul] at h
  exact h

/-! ### Tangles collared at the bottom face -/

section Collared

variable {T : TangleB N l} {η ζ : ℝ}

/-- The height below which a tangle collared at the bottom face is vertical is positive. -/
theorem IsBottomCollared.pos (hT : T.IsBottomCollared η ζ) : 0 < ζ := hT.2.2.1

/-- An arc of a tangle collared at the bottom face starts on the bottom face. -/
theorem IsBottomCollared.arc_zero (hT : T.IsBottomCollared η ζ) (i : Fin N) :
    (T.arc i 0).2.1 = 0 ∧ (T.arc i 0).2.2 = 0 := by
  obtain ⟨p, q, -, -, h0, -⟩ := hT.2.2.2.2.1 i
  rw [h0]
  exact ⟨rfl, rfl⟩

/-- An arc of a tangle collared at the bottom face ends on the bottom face. -/
theorem IsBottomCollared.arc_one (hT : T.IsBottomCollared η ζ) (i : Fin N) :
    (T.arc i 1).2.1 = 0 ∧ (T.arc i 1).2.2 = 0 := by
  obtain ⟨p, q, -, -, -, h1⟩ := hT.2.2.2.2.1 i
  rw [h1]
  exact ⟨rfl, rfl⟩

/-- The closed components of a tangle collared at the bottom face stay above the collar. -/
theorem IsBottomCollared.le_circle (hT : T.IsBottomCollared η ζ) (j : Fin l) (t : ℝ) :
    ζ ≤ (T.circle j t).2.2 := hT.2.2.2.2.2.2.1 j t

/-- A point of an arc of a tangle collared at the bottom face that lies below the height of the
collar is a point of the plane `y = 0` over one of the two end points of the arc. -/
theorem IsBottomCollared.arc_of_lt (hT : T.IsBottomCollared η ζ) {i : Fin N} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (T.arc i t).2.2 < ζ) :
    (T.arc i t).2.1 = 0 ∧ ((T.arc i t).1 = (T.arc i 0).1 ∨ (T.arc i t).1 = (T.arc i 1).1) := by
  obtain ⟨-, -, -, -, -, hmid, -, hstart, hend⟩ := hT
  rcases le_or_gt t η with h1 | h1
  · obtain ⟨e1, e2, -⟩ := hstart i t ⟨ht.1, h1⟩ h.le
    exact ⟨e2, Or.inl e1⟩
  · rcases le_or_gt (1 - η) t with h2 | h2
    · obtain ⟨e1, e2, -⟩ := hend i t ⟨h2, ht.2⟩ h.le
      exact ⟨e2, Or.inr e1⟩
    · exact absurd (hmid i t ⟨h1.le, h2.le⟩) (not_le.2 h)

/-- A point of a tangle collared at the bottom face that lies below the height of the collar
lies in the plane `y = 0`. -/
theorem IsBottomCollared.snd_fst_eq_zero (hT : T.IsBottomCollared η ζ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.carrier) (h : p.2.2 < ζ) : p.2.1 = 0 := by
  rcases hp with hp | hp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hi
    exact (hT.arc_of_lt ht h).1
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hj
    exact absurd (hT.le_circle j t) (not_le.2 h)

/-- Below the height of the collar, a tangle collared at the bottom face has no two points over
one point of the plane of the diagram. -/
theorem IsBottomCollared.eq_of_proj_eq (hT : T.IsBottomCollared η ζ) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ T.carrier) (hq : q ∈ T.carrier) (h : proj p = proj q) (hlt : p.2.2 < ζ) :
    p = q := by
  have h1 : (proj p).1 = (proj q).1 := congrArg Prod.fst h
  have h2 : (proj p).2 = (proj q).2 := congrArg Prod.snd h
  have hy := hT.snd_fst_eq_zero hp hlt
  have hy' := hT.snd_fst_eq_zero hq (h2 ▸ hlt)
  exact Prod.ext h1 (Prod.ext (hy.trans hy'.symm) h2)

/-- The crossings of the diagram of a tangle collared at the bottom face lie above the
collar. -/
theorem IsBottomCollared.le_of_mem_crossings (hT : T.IsBottomCollared η ζ) {c : ℝ × ℝ}
    (hc : c ∈ T.crossings) : ζ ≤ c.2 := by
  obtain ⟨p, hp, q, hq, hne, rfl, h⟩ := hc
  by_contra hlt
  exact hne (hT.eq_of_proj_eq hp hq h.symm (not_le.1 hlt))

/-- A point of a component of a tangle, with the velocity there, is a jet of the tangle. -/
theorem curve_mem_jets (T : TangleB N l) (x : Fin N ⊕ Fin l) {t : ℝ}
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) :
    (T.curve x t, deriv (T.curve x) t) ∈ T.jets := by
  rcases x with i | j
  · exact Or.inl ⟨i, t, ht i rfl, rfl⟩
  · exact Or.inr ⟨j, t, rfl⟩

end Collared

/-! ### The parametrisation of a cup closure -/

section CupClosure

variable {T : TangleB N l} {η ζ : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l)}

/-- The parameter on a cup closure of the point of parameter `t` of the component `x` of the
tangle: an arc is run during the times `0` to `π`, and a closed curve during the times `0` to
`2 π`. -/
noncomputable def cupPar (x : Fin N ⊕ Fin l) (t : ℝ) : ℝ :=
  Sum.elim (fun _ => Real.pi * t) (fun _ => 2 * Real.pi * t) x

/-- The closed components of a cup closure are the closed components of the tangle. -/
theorem IsCupClosure.apply_natAdd (hL : T.IsCupClosure ζ L) (j : Fin l) (s : ℝ) :
    L (Fin.natAdd N j) s = toDiagramSpace (T.circle j (s / (2 * Real.pi))) :=
  hL.2.2.2 j s

/-- A point of the tangle above half the height of the collar, as a point of a cup closure. -/
theorem IsCupClosure.apply_cupPar (hL : T.IsCupClosure ζ L) (x : Fin N ⊕ Fin l) {t : ℝ} (k : ℤ)
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) (hh : ζ / 2 ≤ (T.curve x t).2.2) :
    L (finSumFinEquiv x) (cupPar x t + k * (2 * Real.pi)) = toDiagramSpace (T.curve x t) := by
  rw [(L.periodic _).int_mul k]
  rcases x with i | j
  · exact hL.1 i t (ht i rfl) hh
  · have h := hL.apply_natAdd j (2 * Real.pi * t)
    rw [mul_div_cancel_left₀ t (by positivity : (2 * Real.pi) ≠ 0)] at h
    exact h

/-- A point of a cup closure above half the height of the collar is a point of the tangle: a
point of an arc, not an end point, or a point of a closed component. -/
theorem IsCupClosure.exists_curve (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    (κ : Fin (N + l)) (s : ℝ) (h : ζ / 2 ≤ L κ s 1) :
    ∃ (x : Fin N ⊕ Fin l) (t : ℝ) (k : ℤ), finSumFinEquiv x = κ ∧
      s = cupPar x t + k * (2 * Real.pi) ∧ (∀ i, x = Sum.inl i → t ∈ Ioo (0 : ℝ) 1) ∧
      L κ s = toDiagramSpace (T.curve x t) := by
  have hpi := Real.pi_pos
  induction κ using Fin.addCases with
  | left i =>
    have hper : L (Fin.castAdd l i) (s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) =
        L (Fin.castAdd l i) s := (L.periodic _).sub_int_mul_eq _
    have h0 : 0 ≤ s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      have := Int.floor_le (s / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h1 : s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi) < 2 * Real.pi := by
      have := Int.lt_floor_add_one (s / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    obtain ⟨hs0, he⟩ := hL.2.1 i _ ⟨h0, h1⟩ (by rw [hper]; exact h)
    have hpos : 0 < (T.arc i ((s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) / Real.pi)).2.2 := by
      have h' := h
      rw [← hper, he, toDiagramSpace_apply_one] at h'
      linarith [hT.pos]
    refine ⟨Sum.inl i, (s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) / Real.pi,
      ⌊s / (2 * Real.pi)⌋, by simp, ?_, ?_, ?_⟩
    · show s = Real.pi * ((s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) / Real.pi) + _
      rw [mul_div_cancel₀ _ hpi.ne']
      ring
    · intro i' _
      refine ⟨lt_of_le_of_ne (div_nonneg h0 hpi.le) fun e => ?_,
        lt_of_le_of_ne ((div_le_one hpi).2 hs0) fun e => ?_⟩
      · rw [← e, (hT.arc_zero i).2] at hpos
        exact lt_irrefl _ hpos
      · rw [e, (hT.arc_one i).2] at hpos
        exact lt_irrefl _ hpos
    · rw [← hper, he]
      rfl
  | right j =>
    refine ⟨Sum.inr j, s / (2 * Real.pi), 0, by simp, ?_, fun i hi => absurd hi Sum.inr_ne_inl,
      hL.apply_natAdd j s⟩
    show s = 2 * Real.pi * (s / (2 * Real.pi)) + _
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    simp

/-- Below the height of the collar a cup closure lies in the plane of the diagram. -/
theorem IsCupClosure.apply_two_eq_zero (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    {κ : Fin (N + l)} {s : ℝ} (h : L κ s 1 < ζ) : L κ s 2 = 0 := by
  rcases lt_or_ge (L κ s 1) (ζ / 2) with h1 | h1
  · induction κ using Fin.addCases with
    | left i => exact hL.2.2.1 i s h1
    | right j =>
      rw [hL.apply_natAdd, toDiagramSpace_apply_one] at h
      exact absurd (hT.le_circle j _) (not_le.2 h)
  · obtain ⟨x, t, k, rfl, -, ht, he⟩ := hL.exists_curve hT κ s h1
    rw [he] at h ⊢
    rw [toDiagramSpace_apply_one] at h
    rw [toDiagramSpace_apply_two, hT.snd_fst_eq_zero
      (curve_mem_carrier T x fun i hi => Ioo_subset_Icc_self (ht i hi)) h, neg_zero]

/-- Two points of a cup closure that lie over each other below the height of the collar are the
same point. -/
theorem IsCupClosure.sameParam_of_lt (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    {κ κ' : Fin (N + l)} {s s' : ℝ}
    (h : Diagram.vertProj (L κ s) = Diagram.vertProj (L κ' s')) (hlt : L κ s 1 < ζ) :
    Diagram.SameParam κ κ' s s' := by
  have h1 := apply_one_eq_of_vertProj_eq h
  have z := hL.apply_two_eq_zero hT hlt
  have z' := hL.apply_two_eq_zero hT (h1 ▸ hlt)
  exact L.injective (Diagram.eq_of_vertProj_eq_of_apply_two_eq h (z.trans z'.symm))

/-- The velocity of a cup closure at a point of the tangle strictly above half the height of the
collar is a positive multiple of the velocity of the tangle. -/
theorem IsCupClosure.exists_deriv_eq (hL : T.IsCupClosure ζ L) (x : Fin N ⊕ Fin l) {t : ℝ}
    (k : ℤ) (ht : ∀ i, x = Sum.inl i → t ∈ Ioo (0 : ℝ) 1) (hh : ζ / 2 < (T.curve x t).2.2) :
    ∃ c : ℝ, 0 < c ∧ deriv (L (finSumFinEquiv x)) (cupPar x t + k * (2 * Real.pi)) =
      c • toDiagramSpace (deriv (T.curve x) t) := by
  have hpi := Real.pi_pos
  rcases x with i | j
  · refine ⟨1 / Real.pi, by positivity, ?_⟩
    have hg := hasDerivAt_toDiagramSpace_comp (γ := T.arc i) (t := t)
      (((T.arc_contDiff i).differentiable (by simp)).differentiableAt) (k * (2 * Real.pi))
      hpi.ne'
    have hc : Continuous fun s : ℝ => (s - k * (2 * Real.pi)) / Real.pi := by fun_prop
    have hopen : IsOpen {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ ζ / 2 < (T.arc i u).2.2} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const
        (continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)))
    have ht' : (Real.pi * t + k * (2 * Real.pi) - k * (2 * Real.pi)) / Real.pi = t := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ t hpi.ne']
    have hev : ∀ᶠ s in nhds (Real.pi * t + k * (2 * Real.pi)),
        (s - k * (2 * Real.pi)) / Real.pi ∈
          {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ ζ / 2 < (T.arc i u).2.2} :=
      hc.continuousAt.eventually (hopen.mem_nhds (by
        show (Real.pi * t + k * (2 * Real.pi) - k * (2 * Real.pi)) / Real.pi ∈ _
        rw [ht']
        exact ⟨ht i rfl, hh⟩))
    have heq : L (Fin.castAdd l i) =ᶠ[nhds (Real.pi * t + k * (2 * Real.pi))]
        fun s => toDiagramSpace (T.arc i ((s - k * (2 * Real.pi)) / Real.pi)) := by
      filter_upwards [hev] with s hs
      have h1 := hL.1 i _ (Ioo_subset_Icc_self hs.1) hs.2.le
      rw [mul_div_cancel₀ _ hpi.ne', (L.periodic _).sub_int_mul_eq k] at h1
      exact h1
    exact (hg.congr_of_eventuallyEq heq).deriv
  · refine ⟨1 / (2 * Real.pi), by positivity, ?_⟩
    have hg := hasDerivAt_toDiagramSpace_comp (γ := T.circle j) (t := t)
      (((T.circle_contDiff j).differentiable (by simp)).differentiableAt) (k * (2 * Real.pi))
      (by positivity : (2 * Real.pi) ≠ 0)
    have heq : L (Fin.natAdd N j) =
        fun s => toDiagramSpace (T.circle j ((s - k * (2 * Real.pi)) / (2 * Real.pi))) := by
      funext s
      rw [hL.apply_natAdd, sub_div, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
      have := (T.circle_periodic j).sub_int_mul_eq (x := s / (2 * Real.pi)) k
      rw [mul_one] at this
      rw [this]
    have hg' : HasDerivAt (L (Fin.natAdd N j))
        ((1 / (2 * Real.pi)) • toDiagramSpace (deriv (T.circle j) t))
        (2 * Real.pi * t + k * (2 * Real.pi)) := by
      rw [heq]
      exact hg
    exact hg'.deriv

/-- A point of a cup closure above the height of the collar is a point of the tangle, and the
velocity there is a positive multiple of the velocity of the tangle. -/
theorem IsCupClosure.exists_jet (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    (κ : Fin (N + l)) (s : ℝ) (h : ζ ≤ L κ s 1) :
    ∃ j ∈ T.jets, j.1 ∈ T.carrier ∧ L κ s = toDiagramSpace j.1 ∧
      ∃ c : ℝ, 0 < c ∧ deriv (L κ) s = c • toDiagramSpace j.2 := by
  have hζ := hT.pos
  obtain ⟨x, t, k, rfl, rfl, ht, he⟩ := hL.exists_curve hT κ s (by linarith)
  have hh : ζ / 2 < (T.curve x t).2.2 := by
    rw [he, toDiagramSpace_apply_one] at h
    linarith
  obtain ⟨c, hc, hd⟩ := hL.exists_deriv_eq x k ht hh
  exact ⟨(T.curve x t, deriv (T.curve x) t),
    curve_mem_jets T x fun i hi => Ioo_subset_Icc_self (ht i hi),
    curve_mem_carrier T x fun i hi => Ioo_subset_Icc_self (ht i hi), he, c, hc, hd⟩

/-! ### The plane diagram of a cup closure -/

/-- The vertical projection of a cup closure of a tangle in generic position is an immersed
curve. -/
theorem IsCupClosure.vertProj_deriv_ne_zero (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (κ : Fin (N + l)) (s : ℝ) :
    Diagram.vertProj (deriv (L κ) s) ≠ 0 := by
  have hd : DifferentiableAt ℝ (L κ) s := (L.contDiff κ).differentiable (by simp) s
  rcases lt_or_ge (L κ s 1) ζ with h | h
  · intro h0
    have hcont : Continuous fun u => L κ u 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (L.contDiff κ).continuous
    have hev : (fun u => L κ u 2) =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds h)] with u hu
      exact hL.apply_two_eq_zero hT hu
    have h2 : deriv (L κ) s 2 = 0 := by
      rw [deriv_euclidean_apply hd, hev.deriv_eq, deriv_const]
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp only [Diagram.vertProj] at e0 e1
    apply L.deriv_ne_zero κ s
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · exact h2
  · obtain ⟨j, hj, -, -, c, hc, hd'⟩ := hL.exists_jet hT κ s h
    rw [hd', vertProj_smul_toDiagramSpace]
    exact smul_ne_zero hc.ne' fun e => hg.1 j hj (planeEquiv.injective (e.trans (map_zero _).symm))

/-- Two distinct points of a cup closure that lie over each other are points of the tangle above
the collar. -/
theorem IsCupClosure.exists_jets_of_vertProj_eq (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) {κ κ' : Fin (N + l)} {s s' : ℝ}
    (h : Diagram.vertProj (L κ s) = Diagram.vertProj (L κ' s'))
    (hne : ¬ Diagram.SameParam κ κ' s s') :
    ∃ j ∈ T.jets, ∃ j' ∈ T.jets, j.1 ∈ T.carrier ∧ j'.1 ∈ T.carrier ∧ j.1 ≠ j'.1 ∧
      proj j.1 = proj j'.1 ∧ L κ s = toDiagramSpace j.1 ∧ L κ' s' = toDiagramSpace j'.1 ∧
      ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ deriv (L κ) s = c • toDiagramSpace j.2 ∧
        deriv (L κ') s' = c' • toDiagramSpace j'.2 := by
  have h1 : ζ ≤ L κ s 1 := by
    by_contra hlt
    exact hne (hL.sameParam_of_lt hT h (not_le.1 hlt))
  have h2 : ζ ≤ L κ' s' 1 := apply_one_eq_of_vertProj_eq h ▸ h1
  obtain ⟨j, hj, hjc, he, c, hc, hd⟩ := hL.exists_jet hT κ s h1
  obtain ⟨j', hj', hjc', he', c', hc', hd'⟩ := hL.exists_jet hT κ' s' h2
  refine ⟨j, hj, j', hj', hjc, hjc', fun e => hne (L.injective ?_), ?_, he, he', c, c', hc, hc',
    hd, hd'⟩
  · rw [he, he', e]
  · rw [he, he', vertProj_toDiagramSpace, vertProj_toDiagramSpace] at h
    exact planeEquiv.injective h

/-- The two branches of the vertical projection of a cup closure through a double point are
transversal. -/
theorem IsCupClosure.linearIndependent_deriv (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (κ κ' : Fin (N + l)) (s s' : ℝ)
    (h : Diagram.vertProj (L κ s) = Diagram.vertProj (L κ' s'))
    (hne : ¬ Diagram.SameParam κ κ' s s') :
    LinearIndependent ℝ
      ![Diagram.vertProj (deriv (L κ) s), Diagram.vertProj (deriv (L κ') s')] := by
  obtain ⟨j, hj, j', hj', -, -, hjj, hp, -, -, c, c', hc, hc', hd, hd'⟩ :=
    hL.exists_jets_of_vertProj_eq hT h hne
  apply Diagram.linearIndependent_of_planeDet_ne_zero
  rw [hd, hd', vertProj_smul_toDiagramSpace, vertProj_smul_toDiagramSpace, ← map_smul, ← map_smul,
    planeDet_planeEquiv]
  have hdet := hg.2.1 j hj j' hj' hjj hp
  have e : det2 (c • proj j.2) (c' • proj j'.2) = c * c' * det2 (proj j.2) (proj j'.2) := by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero hc.ne' hc'.ne') hdet

/-- No three distinct points of a cup closure lie over each other. -/
theorem IsCupClosure.no_triple (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    (hg : T.HasGenericProjection) (κ κ' κ'' : Fin (N + l)) (s s' s'' : ℝ)
    (h : Diagram.vertProj (L κ s) = Diagram.vertProj (L κ' s'))
    (h' : Diagram.vertProj (L κ' s') = Diagram.vertProj (L κ'' s'')) :
    Diagram.SameParam κ κ' s s' ∨ Diagram.SameParam κ' κ'' s' s'' ∨
      Diagram.SameParam κ κ'' s s'' := by
  rcases lt_or_ge (L κ s 1) ζ with hlt | hge
  · exact Or.inl (hL.sameParam_of_lt hT h hlt)
  · have hge' : ζ ≤ L κ' s' 1 := apply_one_eq_of_vertProj_eq h ▸ hge
    have hge'' : ζ ≤ L κ'' s'' 1 := apply_one_eq_of_vertProj_eq h' ▸ hge'
    obtain ⟨j, -, hjc, he, -⟩ := hL.exists_jet hT κ s hge
    obtain ⟨j', -, hjc', he', -⟩ := hL.exists_jet hT κ' s' hge'
    obtain ⟨j'', -, hjc'', he'', -⟩ := hL.exists_jet hT κ'' s'' hge''
    have hp : proj j.1 = proj j'.1 := by
      rw [he, he', vertProj_toDiagramSpace, vertProj_toDiagramSpace] at h
      exact planeEquiv.injective h
    have hp' : proj j'.1 = proj j''.1 := by
      rw [he', he'', vertProj_toDiagramSpace, vertProj_toDiagramSpace] at h'
      exact planeEquiv.injective h'
    rcases hg.2.2 j.1 hjc j'.1 hjc' j''.1 hjc'' hp hp' with e | e | e
    · exact Or.inl (L.injective (by rw [he, he', e]))
    · exact Or.inr (Or.inl (L.injective (by rw [he', he'', e])))
    · exact Or.inr (Or.inr (L.injective (by rw [he, he'', e])))

/-- The plane diagram of a cup closure of a tangle in generic position that is collared at the
bottom face: the closure seen from above, which is the tangle seen from the front with its arcs
closed up in the plane of the diagram. -/
noncomputable def IsCupClosure.planeDiagram (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) : Diagram.PlaneDiagram (N + l) :=
  Diagram.PlaneDiagram.ofLink L (hL.vertProj_deriv_ne_zero hT hg) (hL.linearIndependent_deriv hT hg)
    (hL.no_triple hT hg)

/-- The curves of the plane diagram of a cup closure. -/
theorem IsCupClosure.planeDiagram_apply (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    (hg : T.HasGenericProjection) (κ : Fin (N + l)) (s : ℝ) :
    hL.planeDiagram hT hg κ s = Diagram.vertProj (L κ s) := rfl

/-- The plane diagram of a cup closure is the vertical projection of the closure. -/
theorem IsCupClosure.isProjectionOf_planeDiagram (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) :
    (hL.planeDiagram hT hg).IsProjectionOf L :=
  Diagram.PlaneDiagram.isProjectionOf_ofLink L _ _ _

/-- The plane diagram of a cup closure is a diagram of the closure. -/
theorem IsCupClosure.isDiagramOf_planeDiagram (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) :
    (hL.planeDiagram hT hg).IsDiagramOf L :=
  Diagram.PlaneDiagram.isDiagramOf_ofLink L _ _ _

/-- The crossings of the plane diagram of a cup closure are the crossings of the diagram of the
tangle. -/
theorem IsCupClosure.crossings_planeDiagram (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) :
    (hL.planeDiagram hT hg).crossings = planeEquiv '' T.crossings := by
  have hζ := hT.pos
  ext q
  constructor
  · rintro ⟨κ, κ', s, s', h1, h2, hne⟩
    rw [hL.planeDiagram_apply] at h1 h2
    obtain ⟨j, -, j', -, hjc, hjc', hjj, hp, he, -, -⟩ :=
      hL.exists_jets_of_vertProj_eq hT (h1.trans h2.symm) hne
    refine ⟨proj j.1, ⟨j.1, hjc, j'.1, hjc', hjj, rfl, hp.symm⟩, ?_⟩
    rw [← h1, he, vertProj_toDiagramSpace]
  · rintro ⟨c, ⟨p, hp, p', hp', hne, rfl, hpp⟩, rfl⟩
    have hlift : ∀ r ∈ T.carrier, ζ ≤ r.2.2 → ∃ κ s, L κ s = toDiagramSpace r := by
      intro r hr hge
      rcases hr with hr | hr
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hr
        obtain ⟨t, ht, rfl⟩ := hi
        exact ⟨_, _, hL.apply_cupPar (Sum.inl i) 0 (fun _ _ => ht) (by
          show ζ / 2 ≤ (T.arc i t).2.2
          linarith)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hr
        obtain ⟨t, rfl⟩ := hj
        exact ⟨_, _, hL.apply_cupPar (Sum.inr j) 0 (fun _ h => absurd h Sum.inr_ne_inl) (by
          show ζ / 2 ≤ (T.circle j t).2.2
          linarith)⟩
    have hge : ζ ≤ p.2.2 := by
      by_contra hlt
      exact hne (hT.eq_of_proj_eq hp hp' hpp.symm (not_le.1 hlt))
    have hge' : ζ ≤ p'.2.2 := by
      have : (proj p').2 = (proj p).2 := congrArg Prod.snd hpp
      exact this ▸ hge
    obtain ⟨κ, s, he⟩ := hlift p hp hge
    obtain ⟨κ', s', he'⟩ := hlift p' hp' hge'
    refine ⟨κ, κ', s, s', ?_, ?_, fun hsame => hne (toDiagramSpace_injective ?_)⟩
    · rw [hL.planeDiagram_apply, he, vertProj_toDiagramSpace]
    · rw [hL.planeDiagram_apply, he', vertProj_toDiagramSpace, hpp]
    · rw [← he, ← he']
      exact Diagram.PlaneDiagram.link_apply_eq_of_sameParam L hsame

/-- A point of a cup closure below the height of the collar is not over a crossing. -/
theorem IsCupClosure.not_mem_crossings_of_lt (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) {κ : Fin (N + l)} {s : ℝ}
    (h : L κ s 1 < ζ) : hL.planeDiagram hT hg κ s ∉ (hL.planeDiagram hT hg).crossings := by
  rw [hL.crossings_planeDiagram hT hg, hL.planeDiagram_apply]
  rintro ⟨c, hc, he⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
  simp only [planeEquiv_apply_one, Diagram.vertProj] at h1
  have h2 : c.2 = L κ s 1 := by simpa using h1
  exact absurd (hT.le_of_mem_crossings hc) (not_le.2 (h2 ▸ h))

/-- At the time of a point of an arc below half the height of the collar, a cup closure is below
that height. -/
theorem IsCupClosure.apply_one_lt (hL : T.IsCupClosure ζ L) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (T.arc i t).2.2 < ζ / 2) (k : ℤ) :
    L (Fin.castAdd l i) (Real.pi * t + k * (2 * Real.pi)) 1 < ζ / 2 := by
  have hpi := Real.pi_pos
  rw [(L.periodic _).int_mul k]
  by_contra hge
  obtain ⟨-, he⟩ := hL.2.1 i (Real.pi * t) ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩
    (not_lt.1 hge)
  rw [he, mul_div_cancel_left₀ t hpi.ne', toDiagramSpace_apply_one] at hge
  exact hge h

/-- A point of the tangle, seen on a cup closure, is over a crossing of the diagram of the
closure exactly when it is over a crossing of the diagram of the tangle. -/
theorem IsCupClosure.mem_crossings_iff (hL : T.IsCupClosure ζ L) (hT : T.IsBottomCollared η ζ)
    (hg : T.HasGenericProjection) (x : Fin N ⊕ Fin l) {t : ℝ} (k : ℤ)
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) :
    hL.planeDiagram hT hg (finSumFinEquiv x) (cupPar x t + k * (2 * Real.pi)) ∈
        (hL.planeDiagram hT hg).crossings ↔ proj (T.curve x t) ∈ T.crossings := by
  have hζ := hT.pos
  rcases lt_or_ge (T.curve x t).2.2 (ζ / 2) with hlt | hge
  · have hno : proj (T.curve x t) ∉ T.crossings := fun hc => by
      have := hT.le_of_mem_crossings hc
      have e : (proj (T.curve x t)).2 = (T.curve x t).2.2 := rfl
      linarith
    refine iff_of_false (hL.not_mem_crossings_of_lt hT hg ?_) hno
    rcases x with i | j
    · have := hL.apply_one_lt i (ht i rfl) hlt k
      have e : finSumFinEquiv (Sum.inl i : Fin N ⊕ Fin l) = Fin.castAdd l i := by simp
      rw [e]
      exact this.trans (by linarith)
    · exact absurd (hT.le_circle j t) (not_le.2 (hlt.trans (by linarith)))
  · rw [hL.planeDiagram_apply, hL.apply_cupPar x k ht hge, vertProj_toDiagramSpace,
      hL.crossings_planeDiagram hT hg, planeEquiv.injective.mem_set_image]

/-- A point of a cup closure over a crossing of its diagram is a point of the tangle over a
crossing of the diagram of the tangle. -/
theorem IsCupClosure.exists_of_mem_crossings (hL : T.IsCupClosure ζ L)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) {κ : Fin (N + l)} {s : ℝ}
    (h : hL.planeDiagram hT hg κ s ∈ (hL.planeDiagram hT hg).crossings) :
    ∃ (x : Fin N ⊕ Fin l) (t : ℝ) (k : ℤ), finSumFinEquiv x = κ ∧
      s = cupPar x t + k * (2 * Real.pi) ∧ (∀ i, x = Sum.inl i → t ∈ Ioo (0 : ℝ) 1) ∧
      proj (T.curve x t) ∈ T.crossings := by
  have hζ := hT.pos
  have hge : ζ ≤ L κ s 1 := by
    by_contra hlt
    exact hL.not_mem_crossings_of_lt hT hg (not_le.1 hlt) h
  obtain ⟨x, t, k, rfl, rfl, ht, -⟩ := hL.exists_curve hT κ s (by linarith)
  exact ⟨x, t, k, rfl, rfl, ht,
    (hL.mem_crossings_iff hT hg x k fun i hi => Ioo_subset_Icc_self (ht i hi)).1 h⟩

end CupClosure

end TangleB
