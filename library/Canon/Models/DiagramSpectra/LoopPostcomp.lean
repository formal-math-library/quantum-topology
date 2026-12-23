import Canon.Models.WeakEquivalence.SimplexHelp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Loops of a weak homotopy equivalence

A weak homotopy equivalence has the lifting property for cubes relative to their boundaries, and
conversely this property gives a weak homotopy equivalence.  The property passes to spaces of
based maps out of the circle, so a weak homotopy equivalence gives one on loop spaces.
-/

open scoped unitInterval Topology Topology.Homotopy OnePoint
open WeakEquivalence

noncomputable section

namespace DiagramSpectraModels

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pair (cube, boundary) is homeomorphic to the pair (closed ball, sphere). -/
theorem exists_cube_homeomorph_ball (n : ℕ) :
    ∃ e : (Fin n → I) ≃ₜ Ball n, ∀ s, s ∈ Cube.boundary (Fin n) ↔ e s ∈ ballSphere n := by
  let ℓ : Fin n ⊕ Fin n → (Fin n → ℝ) → ℝ := Sum.elim (fun j y => y j) (fun j y => 1 - y j)
  have hb : Bornology.IsBounded {y : Fin n → ℝ | ∀ j, 0 ≤ ℓ j y} := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : 0 ≤ y j := hy (Sum.inl j)
    have h2 : 0 ≤ 1 - y j := hy (Sum.inr j)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨e, he⟩ := exists_homeomorph_ball_of_affine ℓ
    (fun j => by cases j <;> simp only [ℓ, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    (fun j y z a b hab => by
      cases j <;> simp only [ℓ, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-1 : ℝ) * hab)
    (fun _ => 1 / 2) (fun j => by cases j <;> norm_num [ℓ]) hb
  let E : (Fin n → I) ≃ₜ {y : Fin n → ℝ | ∀ j, 0 ≤ ℓ j y} :=
    { toFun := fun s => ⟨fun j => s j, fun j => by
        cases j with
        | inl j => exact (s j).2.1
        | inr j => exact sub_nonneg.2 (s j).2.2⟩
      invFun := fun y j => ⟨(y : Fin n → ℝ) j, y.2 (Sum.inl j), sub_nonneg.1 (y.2 (Sum.inr j))⟩
      left_inv := fun s => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun j =>
        ((continuous_apply j).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨E.trans e, fun s => Iff.trans ?_ (he (E s))⟩
  constructor
  · rintro ⟨j, hj | hj⟩
    · exact ⟨Sum.inl j, show ((s j : I) : ℝ) = 0 by rw [hj]; rfl⟩
    · exact ⟨Sum.inr j, show 1 - ((s j : I) : ℝ) = 0 by rw [hj, Set.Icc.coe_one, sub_self]⟩
  · rintro ⟨j | j, hj⟩
    · exact ⟨j, Or.inl (Subtype.ext hj)⟩
    · exact ⟨j, Or.inr (Subtype.ext (sub_eq_zero.1 hj).symm)⟩

/-- A weak homotopy equivalence lifts maps of cubes relative to their boundaries. -/
theorem help_cube {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    Help f (Fin n → I) (Cube.boundary (Fin n)) := by
  obtain ⟨e, he⟩ := exists_cube_homeomorph_ball n
  exact (help_ball hf n).of_homeomorph e he

/-- The boundary of the cube is closed. -/
theorem isClosed_boundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have h : Cube.boundary (Fin n) = ⋃ j : Fin n, {y : Fin n → I | y j = 0 ∨ y j = 1} := by
    ext y
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun j => (isClosed_eq (continuous_apply j) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const)

open Classical in
/-- The map on the boundary of `I × Iⁿ` that is `p` at `t = 0`, `q` at `t = 1` and `x` elsewhere. -/
def endsMap {n : ℕ} {x : X} (p q : Ω^ (Fin n) X x) (z : Fin (n + 1) → I) : X :=
  if z 0 = 0 then p (Fin.tail z) else if z 0 = 1 then q (Fin.tail z) else x

/-- `endsMap` is continuous on the boundary. -/
theorem continuousOn_endsMap {n : ℕ} {x : X} (p q : Ω^ (Fin n) X x) :
    ContinuousOn (endsMap p q) (Cube.boundary (Fin (n + 1))) := by
  let S₀ : Set (Fin (n + 1) → I) := {z | z 0 = 0}
  let S₁ : Set (Fin (n + 1) → I) := {z | z 0 = 1}
  let S : Set (Fin (n + 1) → I) := Fin.tail ⁻¹' Cube.boundary (Fin n)
  have h₀ : IsClosed S₀ := isClosed_eq (continuous_apply 0) continuous_const
  have h₁ : IsClosed S₁ := isClosed_eq (continuous_apply 0) continuous_const
  have hS : IsClosed S := (isClosed_boundary n).preimage continuous_tail
  have h01 : (0 : I) ≠ 1 := zero_ne_one
  have c₀ : ContinuousOn (endsMap p q) S₀ :=
    ((map_continuous p).comp continuous_tail).continuousOn.congr fun z hz => if_pos hz
  have c₁ : ContinuousOn (endsMap p q) S₁ :=
    ((map_continuous q).comp continuous_tail).continuousOn.congr fun z hz => by
      change z 0 = 1 at hz
      simp [endsMap, hz, h01.symm]
  have cS : ContinuousOn (endsMap p q) S :=
    continuousOn_const.congr fun z hz => by
      unfold endsMap
      split_ifs
      · exact GenLoop.boundary p _ hz
      · exact GenLoop.boundary q _ hz
      · rfl
  refine ((c₀.union_of_isClosed c₁ h₀ h₁).union_of_isClosed cS (h₀.union h₁) hS).mono ?_
  intro z hz
  rcases mem_boundary_succ hz with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A map that lifts maps of cubes relative to their boundaries is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_help {f : C(X, Y)}
    (h : ∀ n, Help f (Fin n → I) (Cube.boundary (Fin n))) : f.IsWeakHomotopyEquiv := by
  have surj0 : ∀ y, ∃ x, Joined (f x) y := by
    intro y
    have he : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z => z.2.choose.elim0⟩
    obtain ⟨c, -, ⟨F⟩⟩ := h 0 ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩
      (ContinuousMap.const _ y) (fun z => isEmptyElim z)
    exact ⟨c Fin.elim0, ⟨F.evalAt Fin.elim0⟩⟩
  have inj : ∀ (n : ℕ) (x : X) (p q : Ω^ (Fin n) X x) (u : C(Fin (n + 1) → I, Y)),
      (∀ z ∈ Cube.boundary (Fin (n + 1)), u z = f (endsMap p q z)) → GenLoop.Homotopic p q := by
    intro n x p q u hu
    obtain ⟨c, hc, -⟩ := h (n + 1)
      ⟨fun z => endsMap p q z, (continuousOn_endsMap p q).domRestrict⟩ u fun z => (hu z z.2).symm
    refine ⟨{ toFun := fun w => c (Fin.cons w.1 w.2)
              continuous_toFun := c.continuous.comp continuous_cons
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun t s hs => ?_ }⟩
    · refine (hc ⟨_, cons_mem_boundary_of_eq (Or.inl rfl) s⟩).trans ?_
      simp [endsMap]
    · refine (hc ⟨_, cons_mem_boundary_of_eq (Or.inr rfl) s⟩).trans ?_
      simp [endsMap]
    · change c (Fin.cons t s) = p s
      refine (hc ⟨_, cons_mem_boundary_of_mem hs t⟩).trans ?_
      have hp : p s = x := GenLoop.boundary p s hs
      have hq : q s = x := GenLoop.boundary q s hs
      rw [hp]
      simp only [ContinuousMap.coe_mk, endsMap, Fin.cons_zero, Fin.tail_cons, hp, hq, ite_self]
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
      induction b using ZerothHomotopy.rec with
      | mk b =>
        intro hab
        obtain ⟨γ⟩ := Quotient.exact hab
        refine ZerothHomotopy.sound (Classical.choice ?_)
        let e : C(Fin 1 → I, Y) := ⟨fun z => γ (z 0), γ.continuous.comp (continuous_apply 0)⟩
        have hA : ContinuousOn (fun z : Fin 1 → I => if z 0 = 0 then a else b)
            (Cube.boundary (Fin 1)) := by
          have h₀ : IsClosed {z : Fin 1 → I | z 0 = 0} :=
            isClosed_eq (continuous_apply 0) continuous_const
          have h₁ : IsClosed {z : Fin 1 → I | z 0 = 1} :=
            isClosed_eq (continuous_apply 0) continuous_const
          have c₁ : ContinuousOn (fun z : Fin 1 → I => if z 0 = 0 then a else b)
              {z | z 0 = 1} :=
            continuousOn_const.congr fun z hz => if_neg (by rw [show z 0 = 1 from hz]; exact one_ne_zero)
          have c₀ : ContinuousOn (fun z : Fin 1 → I => if z 0 = 0 then a else b)
              {z | z 0 = 0} := continuousOn_const.congr fun z hz => if_pos hz
          refine (c₀.union_of_isClosed c₁ h₀ h₁).mono ?_
          rintro z ⟨j, hj⟩
          rw [Subsingleton.elim j 0] at hj
          exact hj
        obtain ⟨c, hc, -⟩ := h 1 ⟨_, hA.domRestrict⟩ e (fun z => by
          obtain ⟨j, hj | hj⟩ := z.2 <;>
            simp [e, show (z : Fin 1 → I) 0 = _ from Subsingleton.elim j 0 ▸ hj])
        refine ⟨⟨⟨fun t => c fun _ => t, by fun_prop⟩, ?_, ?_⟩⟩
        · exact (hc ⟨_, 0, Or.inl rfl⟩).trans (by simp)
        · exact (hc ⟨_, 0, Or.inr rfl⟩).trans (by simp)
  · intro y
    induction y using ZerothHomotopy.rec with
    | mk y =>
      obtain ⟨x, ⟨γ⟩⟩ := surj0 y
      exact ⟨ZerothHomotopy.mk x, ZerothHomotopy.sound γ⟩
  · intro a b
    refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun p q hpq => ?_
    obtain ⟨H⟩ := Quotient.exact hpq
    refine Quotient.sound (inj n x p q
      ⟨fun z => H (z 0, Fin.tail z), H.continuous.comp
        ((continuous_apply 0).prodMk continuous_tail)⟩ fun z hz => ?_)
    change H (z 0, Fin.tail z) = f (endsMap p q z)
    unfold endsMap
    split_ifs with h0 h1
    · rw [h0]; exact H.apply_zero _
    · rw [h1]; exact H.apply_one _
    · rcases mem_boundary_succ hz with (h' | h') | h'
      · exact absurd h' h0
      · exact absurd h' h1
      · exact (H.eq_fst (z 0) h').trans (congrArg f (GenLoop.boundary p _ h'))
  · intro w
    refine Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (f x)) w fun γ => ?_
    obtain ⟨c, hc, hH⟩ := h n (ContinuousMap.const _ x) γ.1 fun z => (γ.2 z z.2).symm
    exact ⟨Quotient.mk _ ⟨c, fun s hs => hc ⟨s, hs⟩⟩, Quotient.sound hH⟩

/-- The identification of `ℝ¹ ∪ {∞}` with the unit circle of `ℂ`. -/
def circleEquiv : OnePoint (Fin 1 → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- A point of the unit circle of `ℝ²` has norm one as a complex number. -/
theorem norm_repr_symm (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖Complex.orthonormalBasisOneI.repr.symm (v : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 v.2)

/-- The collapse `I → ℝ¹ ∪ {∞}` of the ends of the interval to `∞`. -/
def collapse : C(I, OnePoint (Fin 1 → ℝ)) :=
  ⟨fun t => circleEquiv.symm
    ⟨Complex.orthonormalBasisOneI.repr ((Circle.exp (2 * Real.pi * t) : ℂ) *
      Complex.orthonormalBasisOneI.repr.symm (circleEquiv ∞)), mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, one_mul, norm_repr_symm])⟩,
    by fun_prop⟩

/-- The collapse sends both ends to `∞`. -/
theorem collapse_ends {t : I} (ht : t = 0 ∨ t = 1) : collapse t = ∞ := by
  refine circleEquiv.symm_apply_eq.2 (Subtype.ext ?_)
  have h : Circle.exp (2 * Real.pi * t) = 1 := by
    rcases ht with rfl | rfl
    · rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
    · rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi]
  change Complex.orthonormalBasisOneI.repr (_ * _) = _
  rw [h, Circle.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply]

/-- Two points with the same collapse are equal or are both ends. -/
theorem eq_of_collapse_eq {s t : I} (h : collapse s = collapse t) :
    s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
  have h1 := congrArg Subtype.val (circleEquiv.symm.injective h)
  have h2 : (Circle.exp (2 * Real.pi * s) : ℂ) = Circle.exp (2 * Real.pi * t) :=
    mul_right_cancel₀ (norm_ne_zero_iff.1 (by rw [norm_repr_symm]; exact one_ne_zero))
      (Complex.orthonormalBasisOneI.repr.injective h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h2)
  have hst : (s : ℝ) = t + m := by
    have hpi := Real.pi_pos
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination hm
  have hs := s.2
  have ht := t.2
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
  have hm2 : (-1 : ℝ) ≤ m := by linarith [hs.1, ht.2]
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hst
    exact Or.inr ⟨Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith [hs.1, ht.2])),
      Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith [hs.1, ht.2]))⟩
  · exact Or.inl (Subtype.ext (by simpa using hst))
  · push_cast at hst
    exact Or.inr ⟨Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith [hs.2, ht.1])),
      Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith [hs.2, ht.1]))⟩

/-- The collapse is surjective. -/
theorem collapse_surjective : Function.Surjective collapse := by
  intro v
  let w : ℂ := Complex.orthonormalBasisOneI.repr.symm (circleEquiv ∞)
  have hw : ‖w‖ = 1 := norm_repr_symm _
  let z : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm (circleEquiv v) * w⁻¹,
    mem_sphere_zero_iff_norm.2 (by rw [norm_mul, norm_inv, hw, norm_repr_symm, inv_one, one_mul])⟩
  let θ : ℝ := Complex.arg (z : ℂ) / (2 * Real.pi)
  refine ⟨⟨Int.fract θ, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    circleEquiv.symm_apply_eq.2 (Subtype.ext ?_)⟩
  have hexp : Circle.exp (2 * Real.pi * Int.fract θ) = z := by
    rw [show 2 * Real.pi * Int.fract θ = Complex.arg (z : ℂ) + (-⌊θ⌋ : ℤ) * (2 * Real.pi) by
      rw [Int.fract]; simp only [θ]; push_cast; field_simp; ring]
    exact (Circle.exp_eq_exp.2 ⟨_, rfl⟩).trans (Circle.exp_arg z)
  change Complex.orthonormalBasisOneI.repr ((Circle.exp (2 * Real.pi * Int.fract θ) : ℂ) * w) = _
  rw [hexp]
  change Complex.orthonormalBasisOneI.repr (_ * w⁻¹ * w) = _
  rw [inv_mul_cancel_right₀ (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero))]
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- The based maps `S¹ → (X, x)`. -/
abbrev BasedLoops (X : Type) [TopologicalSpace X] (x : X) : Type :=
  {φ : C(OnePoint (Fin 1 → ℝ), X) // φ ∞ = x}

/-- The map on based loops given by composition with `f`. -/
def loopsPostcomp (f : C(X, Y)) {x : X} {y : Y} (hxy : f x = y) :
    C(BasedLoops X x, BasedLoops Y y) :=
  ⟨fun φ => ⟨f.comp φ.1, (congrArg f φ.2).trans hxy⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

open Classical in
/-- The map on the boundary of `I × Iⁿ` assembled from a family of loops on the boundary of `Iⁿ`. -/
def sideMap {n : ℕ} {x : X} (a : C(Cube.boundary (Fin n), BasedLoops X x))
    (z : Fin (n + 1) → I) : X :=
  if h : Fin.tail z ∈ Cube.boundary (Fin n) then (a ⟨_, h⟩).1 (collapse (z 0)) else x

/-- `sideMap` is continuous on the boundary. -/
theorem continuousOn_sideMap {n : ℕ} {x : X} (a : C(Cube.boundary (Fin n), BasedLoops X x)) :
    ContinuousOn (sideMap a) (Cube.boundary (Fin (n + 1))) := by
  let S : Set (Fin (n + 1) → I) := Fin.tail ⁻¹' Cube.boundary (Fin n)
  let S' : Set (Fin (n + 1) → I) := {z | z 0 = 0 ∨ z 0 = 1}
  have hS : IsClosed S := (isClosed_boundary n).preimage continuous_tail
  have hS' : IsClosed S' := (isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq (continuous_apply 0) continuous_const)
  have cS : ContinuousOn (sideMap a) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : S =>
        (a ⟨Fin.tail z.1, z.2⟩).1 (collapse (z.1 0)) :=
      (continuous_subtype_val.comp (a.continuous.comp
        ((continuous_tail.comp continuous_subtype_val).subtype_mk _))).eval
        (collapse.continuous.comp ((continuous_apply 0).comp continuous_subtype_val))
    convert h1 using 1
    funext z
    exact dif_pos z.2
  have cS' : ContinuousOn (sideMap a) S' := continuousOn_const.congr fun z hz => by
    unfold sideMap
    split_ifs
    · rw [collapse_ends hz]; exact (a _).2
    · rfl
  refine (cS.union_of_isClosed cS' hS hS').mono fun z hz => ?_
  rcases mem_boundary_succ hz with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- A weak homotopy equivalence gives one on based loop spaces. -/
theorem isWeakHomotopyEquiv_loopsPostcomp {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) {x : X}
    {y : Y} (hxy : f x = y) : (loopsPostcomp f hxy).IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_of_help fun n a b hab => ?_
  let u : C(Fin (n + 1) → I, Y) := ⟨fun z => (b (Fin.tail z)).1 (collapse (z 0)),
    (continuous_subtype_val.comp (b.continuous.comp continuous_tail)).eval
      (collapse.continuous.comp (continuous_apply 0))⟩
  obtain ⟨c, hc, ⟨H⟩⟩ := help_cube hf (n + 1) ⟨_, (continuousOn_sideMap a).domRestrict⟩ u fun z => by
    change f (sideMap a z) = (b (Fin.tail (z : Fin (n + 1) → I))).1 (collapse _)
    unfold sideMap
    split_ifs with h
    · exact congrArg (fun φ : BasedLoops Y y => φ.1 _) (hab ⟨_, h⟩)
    · rcases mem_boundary_succ z.2 with h' | h'
      · rw [collapse_ends h', (b _).2]; exact hxy
      · exact absurd h' h
  have hcAt : ∀ (t : I) (s : Fin n → I), (t = 0 ∨ t = 1) → c (Fin.cons t s) = x := by
    intro t s ht
    refine (hc ⟨_, cons_mem_boundary_of_eq ht s⟩).trans ?_
    change sideMap a (Fin.cons t s) = x
    unfold sideMap
    split_ifs
    · rw [Fin.cons_zero, collapse_ends ht]; exact (a _).2
    · rfl
  let Q : C(I × (Fin n → I), OnePoint (Fin 1 → ℝ) × (Fin n → I)) :=
    collapse.prodMap (ContinuousMap.id _)
  have hQ : Topology.IsQuotientMap Q :=
    ((collapse.continuous.prodMap continuous_id).isClosedMap).isQuotientMap
      (collapse.continuous.prodMap continuous_id) (collapse_surjective.prodMap Function.surjective_id)
  let C₀ : C(I × (Fin n → I), X) :=
    ⟨fun w => c (Fin.cons w.1 w.2), c.continuous.comp continuous_cons⟩
  have hfib : Function.FactorsThrough C₀ Q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    obtain rfl : s = s' := congrArg Prod.snd h
    rcases eq_of_collapse_eq (congrArg Prod.fst h) with rfl | ⟨ht, ht'⟩
    · rfl
    · exact (hcAt t s ht).trans (hcAt t' s ht').symm
  let C₁ : C(OnePoint (Fin 1 → ℝ) × (Fin n → I), X) := hQ.lift C₀ hfib
  have hC₁ : ∀ t s, C₁ (collapse t, s) = c (Fin.cons t s) := fun t s =>
    ContinuousMap.congr_fun (hQ.lift_comp C₀ hfib) (t, s)
  let C₂ : C((Fin n → I) × OnePoint (Fin 1 → ℝ), X) := C₁.comp ⟨Prod.swap, continuous_swap⟩
  have hinf : ∀ s, C₂ (s, ∞) = x := fun s => by
    change C₁ (∞, s) = x
    rw [← collapse_ends (Or.inl (rfl : (0 : I) = 0)), hC₁]
    exact hcAt 0 s (Or.inl rfl)
  refine ⟨⟨fun s => ⟨C₂.curry s, hinf s⟩, C₂.curry.continuous.subtype_mk _⟩, fun s => ?_, ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    obtain ⟨t, rfl⟩ := collapse_surjective v
    refine (hC₁ t (s : Fin n → I)).trans ((hc ⟨_, cons_mem_boundary_of_mem s.2 t⟩).trans ?_)
    change sideMap a (Fin.cons t (s : Fin n → I)) = _
    unfold sideMap
    rw [dif_pos (by rw [Fin.tail_cons]; exact s.2)]
    simp only [Fin.cons_zero, Fin.tail_cons]
  · let P : C(I × I × (Fin n → I), (I × (Fin n → I)) × OnePoint (Fin 1 → ℝ)) :=
      ⟨fun w => ((w.1, w.2.2), collapse w.2.1),
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
          (collapse.continuous.comp (continuous_fst.comp continuous_snd))⟩
    have hPc : Continuous P := P.continuous
    have hP : Topology.IsQuotientMap P := hPc.isClosedMap.isQuotientMap hPc fun w => by
      obtain ⟨t, ht⟩ := collapse_surjective w.2
      exact ⟨(w.1.1, t, w.1.2), Prod.ext rfl ht⟩
    let H₀ : C(I × I × (Fin n → I), Y) := ⟨fun w => H (w.1, Fin.cons w.2.1 w.2.2),
      H.continuous.comp (continuous_fst.prodMk (continuous_cons.comp continuous_snd))⟩
    have hHAt : ∀ (r t : I) (s : Fin n → I), (t = 0 ∨ t = 1) → H (r, Fin.cons t s) = y := by
      intro r t s ht
      refine (H.eq_fst r (cons_mem_boundary_of_eq ht s)).trans ?_
      exact (congrArg f (hcAt t s ht)).trans hxy
    have hPfib : Function.FactorsThrough H₀ P := by
      rintro ⟨r, t, s⟩ ⟨r', t', s'⟩ h
      obtain rfl : r = r' := congrArg (fun w => w.1.1) h
      obtain rfl : s = s' := congrArg (fun w => w.1.2) h
      rcases eq_of_collapse_eq (congrArg Prod.snd h) with rfl | ⟨ht, ht'⟩
      · rfl
      · exact (hHAt r t s ht).trans (hHAt r t' s ht').symm
    let H₁ : C((I × (Fin n → I)) × OnePoint (Fin 1 → ℝ), Y) := hP.lift H₀ hPfib
    have hH₁ : ∀ r t s, H₁ ((r, s), collapse t) = H (r, Fin.cons t s) := fun r t s =>
      ContinuousMap.congr_fun (hP.lift_comp H₀ hPfib) (r, t, s)
    have hHinf : ∀ w, H₁.curry w ∞ = y := fun w => by
      change H₁ (w, ∞) = y
      rw [← collapse_ends (Or.inl (rfl : (0 : I) = 0))]
      exact (hH₁ w.1 0 w.2).trans (hHAt _ _ _ (Or.inl rfl))
    refine ⟨{ toFun := fun w => ⟨H₁.curry w, hHinf w⟩
              continuous_toFun := H₁.curry.continuous.subtype_mk hHinf
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun r s hs => ?_ }⟩
    · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
      obtain ⟨t, rfl⟩ := collapse_surjective v
      exact ((hH₁ 0 t s).trans (H.apply_zero _)).trans (congrArg f (hC₁ t s).symm)
    · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
      obtain ⟨t, rfl⟩ := collapse_surjective v
      refine ((hH₁ 1 t s).trans (H.apply_one _)).trans ?_
      change (b (Fin.tail (Fin.cons t s : Fin (n + 1) → I))).1 (collapse _) = _
      rw [Fin.tail_cons, Fin.cons_zero]
    · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
      obtain ⟨t, rfl⟩ := collapse_surjective v
      exact ((hH₁ r t s).trans (H.eq_fst r (cons_mem_boundary_of_mem hs t))).trans
        (congrArg f (hC₁ t s).symm)

end DiagramSpectraModels
