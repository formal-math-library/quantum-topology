/-
Families of simple closed curves with connected complement.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.TorusSeparation
import Mathlib.Data.Set.Finite.Lattice

/-!
# Disjoint curves that together do not separate

* `Surface.IsSimpleClosedCurve.interior_eq_empty`: a simple closed curve of a surface without
  boundary has no interior points.
* `Surface.not_boundsDisk_of_isConnected_compl_iUnion`: in a finite family of curves of such a
  surface with connected complement no curve bounds a disc.
* `Surface.IsSimpleClosedCurve.isOfType_compl_torus`: the complement of a curve of the torus
  that bounds no disc is a sphere without two points.
-/

open Topology Set Metric Function

namespace Surface

/-- A simple closed curve of a surface without boundary has empty interior. -/
theorem IsSimpleClosedCurve.interior_eq_empty {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, IsPlanarAt x) {C : Set X} (hC : IsSimpleClosedCurve C) : interior C = ∅ := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact eq_empty_of_forall_notMem fun p hp =>
    (hX p).not_subset_range (mem_interior_iff_mem_nhds.1 hp) hγ Subset.rfl

/-- In a finite family of simple closed curves of a surface without boundary whose complement is
connected no curve bounds a disc. -/
theorem not_boundsDisk_of_isConnected_compl_iUnion {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : ∀ x : X, IsPlanarAt x) {ι : Type*} [Finite ι] {c : ι → Set X}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hconn : IsConnected (⋃ i, c i)ᶜ) (i : ι) :
    ¬ BoundsDisk (c i) := by
  rintro ⟨f, hf, hci⟩
  have hcl : ∀ j, IsClosed (c j) := fun j => (hc j).isCompact.isClosed
  have hint : ∀ s : Set ι, IsClosed (⋃ j ∈ s, c j) ∧ interior (⋃ j ∈ s, c j) = ∅ := by
    intro s
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => simp
    | @insert a s _ _ ih =>
      rw [biUnion_insert]
      refine ⟨(hcl a).union ih.1, ?_⟩
      rw [interior_union_isClosed_of_interior_empty (hcl a) ih.2, (hc a).interior_eq_empty hX]
  have hdense : Dense (⋃ j, c j)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    simpa using (hint univ).2
  -- the closed disc lies around the points of the open disc, and around no others
  have hp : ∀ z : closedBall (0 : ℂ) 1, f z ∈ interior (range f) ↔ ‖(z : ℂ)‖ < 1 := fun z => by
    rw [← mem_ball_zero_iff, ← interior_closedBall _ one_ne_zero,
      ← image_isPlanarAt_eq_interior fun x _ => hX x,
      ← image_isPlanarAt_eq_interior fun x _ => isPlanarAt_complex x]
    exact (Subtype.val_injective.mem_set_image (a := hf.toHomeomorph z)).trans
      ((isPlanarAt_homeomorph_iff _).trans
        (Subtype.val_injective.mem_set_image (s := {z | IsPlanarAt z})).symm)
  have hcover : (⋃ j, c j)ᶜ ⊆ interior (range f) ∪ (range f)ᶜ := fun y hy => by
    refine or_iff_not_imp_right.2 fun hr => ?_
    obtain ⟨z, rfl⟩ := not_not.1 hr
    exact (hp z).2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 =>
      hy (mem_iUnion.2 ⟨i, hci ▸ ⟨z, h1, rfl⟩⟩))
  have hV : IsOpen (range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hVne : ((range f)ᶜ).Nonempty := nonempty_compl.2 fun h => by
    simpa using (hp ⟨1, by simp⟩).1 (by rw [h, interior_univ]; trivial)
  obtain ⟨y, -, hy, hy'⟩ := hconn.isPreconnected _ _ isOpen_interior hV hcover
    ((hdense.inter_open_nonempty _ isOpen_interior ⟨_, (hp ⟨0, by simp⟩).2 (by simp)⟩).mono
      (inter_comm _ _).subset)
    ((hdense.inter_open_nonempty _ hV hVne).mono (inter_comm _ _).subset)
  exact hy' (interior_subset hy)

/-- In a finite family of simple closed curves of the torus whose complement is connected no curve
bounds a disc. -/
theorem not_boundsDisk_torus_of_isConnected_compl_iUnion {ι : Type*} [Finite ι]
    {c : ι → Set (Circle × Circle)} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hconn : IsConnected (⋃ i, c i)ᶜ) (i : ι) : ¬ BoundsDisk (c i) :=
  not_boundsDisk_of_isConnected_compl_iUnion isPlanarAt_circle_prod_circle hc hconn i

/-- The circle without the point `1` is the line: `t ↦ exp (i (2 arctan t + π))`. -/
noncomputable def circleComplOneHomeomorph : ℝ ≃ₜ {u : Circle // u ≠ 1} where
  toFun t := ⟨Circle.exp (2 * Real.arctan t + Real.pi), fun h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have h4 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h3' : (0 : ℤ) < m := by exact_mod_cast h3
    have h4' : m < 1 := by exact_mod_cast h4
    omega⟩
  invFun u := Real.tan (Complex.arg (-((u : Circle) : ℂ)) / 2)
  left_inv t := by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    show Real.tan (Complex.arg (-((Circle.exp (2 * Real.arctan t + Real.pi) : Circle) : ℂ)) / 2) = t
    have he : -((Circle.exp (2 * Real.arctan t + Real.pi) : Circle) : ℂ) =
        Circle.exp (2 * Real.arctan t) := by
      rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I]
      ring
    rw [he, Circle.arg_exp (by linarith) (by linarith), mul_div_cancel_left₀ _ two_ne_zero,
      Real.tan_arctan]
  right_inv u := by
    have hu : ((u : Circle) : ℂ) ≠ 1 := fun h => u.2 (Circle.ext h)
    have h1 := Complex.neg_pi_lt_arg (-((u : Circle) : ℂ))
    have h2 : Complex.arg (-((u : Circle) : ℂ)) < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun he => hu ?_
      have h := Complex.norm_mul_exp_arg_mul_I (-((u : Circle) : ℂ))
      rw [he, norm_neg, Circle.norm_coe, Complex.exp_pi_mul_I] at h
      simpa using h.symm
    refine Subtype.ext (Circle.ext ?_)
    show ((Circle.exp (2 * Real.arctan (Real.tan (_ / 2)) + Real.pi) : Circle) : ℂ) = _
    rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero,
      Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have h := Complex.norm_mul_exp_arg_mul_I (-((u : Circle) : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [h]
    ring
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have hu : ((u : Circle) : ℂ) ≠ 1 := fun h => u.2 (Circle.ext h)
    have hslit : -((u : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      simp only [Complex.neg_re, Complex.neg_im, neg_pos, not_or, not_lt, ne_eq,
        neg_eq_zero, not_not] at hcon
      refine hu (Complex.ext ?_ hcon.2)
      have hn := Circle.normSq_coe (u : Circle)
      rw [Complex.normSq_apply, hcon.2] at hn
      show _ = (1 : ℝ)
      nlinarith
    have h1 := Complex.neg_pi_lt_arg (-((u : Circle) : ℂ))
    have h2 : Complex.arg (-((u : Circle) : ℂ)) < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)
    have hcos : Real.cos (Complex.arg (-((u : Circle) : ℂ)) / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    exact ContinuousAt.comp
      (f := fun v : {v : Circle // v ≠ 1} => Complex.arg (-((v : Circle) : ℂ)) / 2)
      (Real.continuousAt_tan.2 hcos)
      (((Complex.continuousAt_arg hslit).comp
        (f := fun v : {v : Circle // v ≠ 1} => -((v : Circle) : ℂ))
        (by fun_prop)).div_const 2)

/-- **Cutting the torus.** The complement of a simple closed curve of the torus that bounds no
disc is a sphere without two points. -/
theorem IsSimpleClosedCurve.isOfType_compl_torus {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) : IsOfType ↥Cᶜ 0 0 2 := by
  obtain ⟨e, rfl⟩ := h.exists_homeomorph_image_torus hC
  refine isOfType_circle_prod_real.of_homeomorph ?_
  let k : Circle × {u : Circle // u ≠ 1} ≃ₜ ↥({p : Circle × Circle | p.2 = 1}ᶜ) :=
    { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ((Homeomorph.refl Circle).prodCongr circleComplOneHomeomorph).trans
    (k.trans ((e.image _).trans (Homeomorph.setCongr (e.image_compl _))))

end Surface
