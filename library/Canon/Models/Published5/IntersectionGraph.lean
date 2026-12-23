/-
First properties of the intersection graphs of meridional surfaces.
-/
import Canon.Knot.LabelledGraph
import Canon.Lemmas.Published5.TransverseArcs
import Canon.Models.Published5.MeridionalSurface

/-!
# First properties of intersection graphs

## Main results

* `Published5.MeridionalSurface.IntersectionGraph.injective_endpoint`: different endpoints are
  different points.
* `Published5.MeridionalSurface.IntersectionGraph.not_isInessential_of_fst_ne`,
  `Published5.MeridionalSurface.IntersectionGraph.not_isInessential_of_label_ne`: an arc is
  essential in a surface if it joins two different boundary circles.
* `Published5.MeridionalSurface.IntersectionGraph.exists_add_of_range_eq`: two enumerations of a set
  of real numbers in increasing order differ by a shift.
-/

open Set Topology

namespace Published5.MeridionalSurface.IntersectionGraph

variable {M M' X V : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'} {P : MeridionalSurface ν X}
  {Q : MeridionalSurface ν' X}
  {m : ℕ}

theorem angle_add_mul {θ : ℤ → ℝ} (hθ : ∀ k : ℤ, θ (k + m) = θ k + 2 * Real.pi) (k n : ℤ) :
    θ (k + n * m) = θ k + n * (2 * Real.pi) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := hθ (k + n * m)
    rw [ih] at h
    rw [add_mul, one_mul, ← add_assoc, h]
    push_cast
    ring
  | pred n ih =>
    have h := hθ (k + (-n - 1) * m)
    have h1 : k + (-(n : ℤ) - 1) * m + m = k + -n * m := by ring
    rw [h1, ih] at h
    push_cast at h ⊢
    linarith

/-- Two enumerations of a set of real numbers in increasing order differ by a shift. -/
theorem exists_add_of_range_eq {θ θ' : ℤ → ℝ} (hθ : StrictMono θ) (hθ' : StrictMono θ')
    (h : range θ' = range θ) : ∃ c : ℤ, ∀ k, θ' k = θ (k + c) := by
  choose σ hσ using fun k => h.le (mem_range_self k)
  have hmono : ∀ {k l}, σ k < σ l ↔ k < l := fun {k l} => by
    rw [← hθ.lt_iff_lt, hσ, hσ, hθ'.lt_iff_lt]
  have hstep : ∀ k, σ (k + 1) = σ k + 1 := fun k => by
    obtain ⟨j, hj⟩ := h.ge (mem_range_self (σ k + 1))
    rw [← hσ] at hj
    have hj' := hθ.injective hj
    have h1 : k < j := hmono.1 (by rw [hj']; exact Int.lt_succ _)
    have h2 : ¬ k + 1 < j := fun hlt => by
      have h3 := hmono.2 hlt
      have h4 := hmono.2 (Int.lt_succ k)
      rw [hj'] at h3
      change σ k < σ (k + 1) at h4
      omega
    have h5 : j = k + 1 := by omega
    rw [← h5, hj']
  refine ⟨σ 0, fun k => ?_⟩
  rw [← hσ]
  congr 1
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep, ih]; ring
  | pred k ih =>
    have h1 := hstep (-k - 1)
    rw [sub_add_cancel, ih] at h1
    omega

variable (Γ Γ' : IntersectionGraph P Q V m)

/-- Different endpoints are different points. -/
theorem injective_endpoint : Function.Injective Γ.endpoint := by
  rintro ⟨v, i⟩ ⟨v', i'⟩ h
  obtain ⟨θ, hmono, hθ⟩ := Γ.exists_angle v
  obtain ⟨θ', -, hθ'⟩ := Γ.exists_angle v'
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨k', rfl⟩ := ZMod.intCast_surjective i'
  have h1 := P.injective_torus (((hθ k).2.symm.trans h).trans (hθ' k').2)
  have hv : v = v' := Γ.puncture.injective (Subtype.ext (congrArg Prod.fst h1))
  subst hv
  have h2 := P.injective_torus (((hθ k).2.symm.trans h).trans (hθ k').2)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h2)
  rw [← angle_add_mul fun k => (hθ k).1] at hn
  rw [hmono.injective hn]
  simp

theorem endpoint_mem (d : V × ZMod m) :
    Γ.endpoint d ∈ P.surface ∩ Q.surface ∩ TopManifold.boundary 3 X :=
  Γ.range_endpoint.le (mem_range_self d)

/-- The points where the other surface meets the boundary circle at a vertex, as angles. -/
theorem range_angle {v : V} {θ : ℤ → ℝ} (hθ : ∀ k : ℤ, θ (k + m) = θ k + 2 * Real.pi ∧
    Γ.endpoint (v, k) = P.torus (Γ.puncture v, Circle.exp (θ k))) :
    range θ = {t | P.torus (Γ.puncture v, Circle.exp t) ∈ Q.surface} := by
  ext t
  constructor
  · rintro ⟨k, rfl⟩
    show P.torus (Γ.puncture v, Circle.exp (θ k)) ∈ Q.surface
    rw [← (hθ k).2]
    exact (Γ.endpoint_mem _).1.2
  · intro ht
    have hP : P.torus (Γ.puncture v, Circle.exp t) ∈ P.surface :=
      (P.torus_mem_surface_iff _ _).2 (Γ.puncture v).2
    obtain ⟨⟨v', i⟩, hd⟩ := Γ.range_endpoint.ge ⟨⟨hP, ht⟩, P.torus_mem_boundary _⟩
    obtain ⟨θ', -, hθ'⟩ := Γ.exists_angle v'
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have h1 := P.injective_torus ((hθ' k).2.symm.trans hd)
    have hv : v' = v := Γ.puncture.injective (Subtype.ext (congrArg Prod.fst h1))
    subst hv
    have h2 := P.injective_torus ((hθ k).2.symm.trans hd)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h2)
    refine ⟨k + (-n) * m, ?_⟩
    rw [angle_add_mul fun k => (hθ k).1, hn]
    push_cast
    ring

/-- The endpoints lie on the boundary circles at their vertices. -/
theorem exists_eq_torus_puncture (d : V × ZMod m) :
    ∃ w, Γ.endpoint d = P.torus (Γ.puncture d.1, w) := by
  obtain ⟨v, i⟩ := d
  obtain ⟨θ, -, hθ⟩ := Γ.exists_angle v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  exact ⟨_, (hθ k).2⟩

/-- The other end of the other end is the end itself. -/
theorem partner_partner (d : V × ZMod m) : Γ.partner (Γ.partner d) = d := by
  have h1 := (Γ.component_inter d).ge (Or.inr rfl)
  have h2 := Γ.component_inter (Γ.partner d)
  rw [component, ← connectedComponentIn_eq h1.1] at h2
  have h3 := (h2.symm.trans (Γ.component_inter d)).le (Or.inr rfl)
  refine Γ.injective_endpoint (h3.resolve_right fun h4 => ?_)
  exact Γ.partner_ne _ (Γ.injective_endpoint h4)

/-- An intersection graph of cooriented surfaces with the parity rule as a labelled graph. -/
noncomputable def toLabelledGraph (c : P.Coorientation) (c' : Q.Coorientation)
    (h : ∀ d, P.sign c (Γ.puncture (Γ.partner d).1) * Q.sign c' (Γ.label (Γ.partner d).2) =
    -(P.sign c (Γ.puncture d.1) * Q.sign c' (Γ.label d.2))) : Knot.LabelledGraph V m where
  partner := Function.Involutive.toPerm Γ.partner Γ.partner_partner
  partner_partner := Γ.partner_partner
  vertexSign v := P.sign c (Γ.puncture v)
  labelSign i := Q.sign c' (Γ.label i)
  parity_rule := h

/-- The two ends of an edge are joined by a path in the arc. -/
theorem joinedIn_component (d : V × ZMod m) :
    JoinedIn (component P Q (Γ.endpoint d)) (Γ.endpoint d) (Γ.endpoint (Γ.partner d)) := by
  have hd := mem_connectedComponentIn (Γ.endpoint_mem d).1
  obtain ⟨γ, hγ⟩ := joinedIn_of_isPreconnected (L := P.surface ∩ Q.surface) (fun x hx => by
    obtain ⟨Φ, hΦ, h⟩ := Γ.isTransverse x hx
    exact ⟨Φ, hΦ, fun y hy => and_congr (h y hy).1 (h y hy).2⟩) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hd ((Γ.component_inter d).ge (Or.inr rfl)).1
  exact ⟨γ, fun t => (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
    (range_subset_iff.2 hγ) (mem_range_self t)⟩

/-- An edge between two different vertices is essential. -/
theorem not_isInessential_of_fst_ne {d : V × ZMod m} (h : (Γ.partner d).1 ≠ d.1) :
    ¬ P.IsInessential (component P Q (Γ.endpoint d)) := by
  obtain ⟨w, hw⟩ := Γ.exists_eq_torus_puncture d
  obtain ⟨w', hw'⟩ := Γ.exists_eq_torus_puncture (Γ.partner d)
  exact P.not_isInessential_of_ne (fun y hy => (connectedComponentIn_subset _ _ hy).1)
    (Γ.joinedIn_component d) hw hw' fun h1 => h (Γ.puncture.injective (Subtype.ext h1)).symm

/-- An edge with two different labels is essential in the other surface. -/
theorem not_isInessential_of_label_ne {d : V × ZMod m} (h : Γ.label (Γ.partner d).2 ≠ Γ.label d.2) :
    ¬ Q.IsInessential (component P Q (Γ.endpoint d)) := by
  obtain ⟨w, hw⟩ := Γ.exists_eq_torus d.1 d.2
  obtain ⟨w', hw'⟩ := Γ.exists_eq_torus (Γ.partner d).1 (Γ.partner d).2
  exact Q.not_isInessential_of_ne (fun y hy => (connectedComponentIn_subset _ _ hy).2)
    (Γ.joinedIn_component d) hw hw' fun h1 => h (Subtype.ext h1).symm

end Published5.MeridionalSurface.IntersectionGraph
