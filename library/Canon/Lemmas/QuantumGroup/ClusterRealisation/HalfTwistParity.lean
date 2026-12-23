import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistGeometry

/-!
# The integral columns of the quiver of the twice punctured disc

An arrow has odd doubled weight only along a side of a triangle.  At a mutable vertex the sides
come in glued pairs, so the doubled exchange matrix is even in its column.

## Main result

* `twiceExchange_integral`: the rows of mutable vertices are integral.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

variable {n : ℕ}

/-- The point `r` is one step of the quiver after `p`. -/
def IsStep (p r : TriangleVertex (n + 1)) : Prop :=
  (r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z) ∨ (r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1) ∨
    (r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z)

/-- Two neighbouring points on the side where the weight `c` vanishes. -/
def OnSide (c : TriangleVertex (n + 1) → ℕ) (p r : TriangleVertex (n + 1)) : Prop :=
  c p = 0 ∧ c r = 0 ∧ (IsStep p r ∨ IsStep r p)

/-- Being a step is decided by equations. -/
instance decidableIsStep (p r : TriangleVertex (n + 1)) : Decidable (IsStep p r) := by
  unfold IsStep
  infer_instance

/-- Lying on a side is decided by equations. -/
instance decidableOnSide (c : TriangleVertex (n + 1) → ℕ) (p r : TriangleVertex (n + 1)) :
    Decidable (OnSide c p r) := by
  unfold OnSide
  infer_instance

/-- The number of odd arrows between the images of two vertices along one side of a triangle. -/
def sideSum (T : TriangleVertex (n + 1) → TwiceVertex n) (c : TriangleVertex (n + 1) → ℕ)
    (a w : TwiceVertex n) : ℤ :=
  ∑ p, ∑ r, if T p = a ∧ T r = w ∧ OnSide c p r then 1 else 0

/-- The odd part of the matrix of a triangle is carried by its three sides. -/
theorem two_dvd_triangleMatrix_sub_sides (p r : TriangleVertex (n + 1)) :
    (2 : ℤ) ∣ triangleMatrix (n + 1) p r - ((if OnSide TriangleVertex.x p r then 1 else 0) +
      (if OnSide TriangleVertex.y p r then 1 else 0) +
        if OnSide TriangleVertex.z p r then 1 else 0) := by
  have := p.sum_eq
  have := r.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  have key : ∀ u w : TriangleVertex (n + 1), triangleArrow u w =
      if IsStep u w then (if (u.x = 0 ∧ w.x = 0) ∨ (u.y = 0 ∧ w.y = 0) ∨ (u.z = 0 ∧ w.z = 0) then 1
        else 2) else 0 := fun u w => rfl
  simp only [triangleMatrix_apply, key, OnSide]
  by_cases hf : IsStep p r <;> by_cases hb : IsStep r p <;>
    simp only [hf, hb, if_true, if_false, or_true, true_or, or_self, and_true, and_false] <;>
    simp only [IsStep] at hf hb <;> by_cases hx : p.x = 0 ∧ r.x = 0 <;>
    by_cases hy : p.y = 0 ∧ r.y = 0 <;> by_cases hz : p.z = 0 ∧ r.z = 0 <;>
    (try simp (disch := omega) only [if_pos, if_neg]) <;> omega

/-- The odd part of the quiver of a triangle is carried by its three sides. -/
theorem two_dvd_triangleQuiver_sub_sides (T : TriangleVertex (n + 1) → TwiceVertex n)
    (a w : TwiceVertex n) :
    (2 : ℤ) ∣ triangleQuiver T a w - (sideSum T TriangleVertex.x a w +
      sideSum T TriangleVertex.y a w + sideSum T TriangleVertex.z a w) := by
  simp only [triangleQuiver, amalgamate, Matrix.of_apply, sideSum, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun p _ => ?_
  by_cases hp : T p = a
  · simp only [hp, if_true, true_and, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ => ?_
    by_cases hr : T r = w
    · simpa [hr] using two_dvd_triangleMatrix_sub_sides p r
    · simp [hr]
  · simp [hp]

/-- The reflection of a triangle that exchanges the corners `B` and `C`. -/
def swapBC : TriangleVertex (n + 1) ≃ TriangleVertex (n + 1) where
  toFun p := .of p.x p.z p.y ⟨by have := p.sum_eq; omega, p.x_lt, p.z_lt, p.y_lt⟩
  invFun p := .of p.x p.z p.y ⟨by have := p.sum_eq; omega, p.x_lt, p.z_lt, p.y_lt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first weight after the reflection. -/
@[simp] theorem swapBC_x (p : TriangleVertex (n + 1)) : (swapBC p).x = p.x := rfl

/-- The second weight after the reflection. -/
@[simp] theorem swapBC_y (p : TriangleVertex (n + 1)) : (swapBC p).y = p.z := rfl

/-- The third weight after the reflection. -/
@[simp] theorem swapBC_z (p : TriangleVertex (n + 1)) : (swapBC p).z = p.y := rfl

/-- The reflection carries neighbours on one side to neighbours on the other. -/
theorem onSide_swapBC {c d : TriangleVertex (n + 1) → ℕ} (hc : ∀ p, d (swapBC p) = c p)
    (p r : TriangleVertex (n + 1)) : OnSide c p r ↔ OnSide d (swapBC p) (swapBC r) := by
  have key : ∀ u w : TriangleVertex (n + 1), IsStep (swapBC u) (swapBC w) ↔ IsStep w u := by
    intro u w
    show (w.x + 1 = u.x ∧ w.z = u.z + 1 ∧ w.y = u.y) ∨ (w.x = u.x ∧ w.z + 1 = u.z ∧ w.y = u.y + 1) ∨
      (w.x = u.x + 1 ∧ w.z = u.z ∧ w.y + 1 = u.y) ↔ IsStep w u
    unfold IsStep
    omega
  rw [OnSide, OnSide, hc, hc, key, key, or_comm]

/-- Glued sides carry the same odd arrows. -/
theorem sideSum_glue {T S : TriangleVertex (n + 1) → TwiceVertex n}
    {c d : TriangleVertex (n + 1) → ℕ} (hc : ∀ p, d (swapBC p) = c p)
    (h : ∀ p, c p = 0 → T p = S (swapBC p)) (a w : TwiceVertex n) :
    sideSum T c a w = sideSum S d a w := by
  refine Fintype.sum_equiv swapBC _ _ fun p => Fintype.sum_equiv swapBC _ _ fun r => ?_
  refine if_congr ?_ rfl rfl
  have e := onSide_swapBC hc p r
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(h p h₃.1) ▸ h₁, (h r h₃.2.1) ▸ h₂, e.1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have h₄ := e.2 h₃
    exact ⟨(h p h₄.1).trans h₁, (h r h₄.2.1).trans h₂, h₄⟩

/-- A side of frozen vertices has no arrows into a mutable vertex. -/
theorem sideSum_eq_zero {T : TriangleVertex (n + 1) → TwiceVertex n}
    {c : TriangleVertex (n + 1) → ℕ} (h : ∀ p, c p = 0 → IsFrozen (T p)) {a w : TwiceVertex n}
    (hw : ¬ IsFrozen w) : sideSum T c a w = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ =>
    if_neg fun ⟨_, h₂, h₃⟩ => hw (h₂ ▸ h r h₃.2.1)

/-- The vertices on a glued side: left lower. -/
theorem initialTriangle_glue_left_lower (p : TriangleVertex (n + 1)) (hp : p.y = 0) :
    initialTriangle n 0 p = initialTriangle n 1 (swapBC p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  refine vertexCode_injective ?_
  simp only [code_initial_zero, code_initial_one, swapBC_x, swapBC_y, swapBC_z, hp]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The vertices on a glued side: left upper. -/
theorem initialTriangle_glue_left_upper (p : TriangleVertex (n + 1)) (hp : p.z = 0) :
    initialTriangle n 0 p = initialTriangle n 1 (swapBC p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  refine vertexCode_injective ?_
  simp only [code_initial_zero, code_initial_one, swapBC_x, swapBC_y, swapBC_z, hp]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The vertices on a glued side: arc. -/
theorem initialTriangle_glue_arc (p : TriangleVertex (n + 1)) (hp : p.x = 0) :
    initialTriangle n 1 p = initialTriangle n 2 (swapBC p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  refine vertexCode_injective ?_
  simp only [code_initial_one, code_initial_two, swapBC_x, swapBC_y, swapBC_z, hp]
  split_ifs <;> simp [Prod.ext_iff]; omega

/-- The vertices on a glued side: right lower. -/
theorem initialTriangle_glue_right_lower (p : TriangleVertex (n + 1)) (hp : p.y = 0) :
    initialTriangle n 2 p = initialTriangle n 3 (swapBC p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  refine vertexCode_injective ?_
  simp only [code_initial_two, code_initial_three, swapBC_x, swapBC_y, swapBC_z, hp]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The vertices on a glued side: right upper. -/
theorem initialTriangle_glue_right_upper (p : TriangleVertex (n + 1)) (hp : p.z = 0) :
    initialTriangle n 2 p = initialTriangle n 3 (swapBC p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.y_lt
  have := p.z_lt
  refine vertexCode_injective ?_
  simp only [code_initial_two, code_initial_three, swapBC_x, swapBC_y, swapBC_z, hp]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The glued sides of the four initial triangles carry the same odd arrows. -/
theorem sideSum_glued (a w : TwiceVertex n) :
    sideSum (initialTriangle n 0) TriangleVertex.y a w =
        sideSum (initialTriangle n 1) TriangleVertex.z a w ∧
    sideSum (initialTriangle n 0) TriangleVertex.z a w =
        sideSum (initialTriangle n 1) TriangleVertex.y a w ∧
    sideSum (initialTriangle n 1) TriangleVertex.x a w =
        sideSum (initialTriangle n 2) TriangleVertex.x a w ∧
    sideSum (initialTriangle n 2) TriangleVertex.y a w =
        sideSum (initialTriangle n 3) TriangleVertex.z a w ∧
    sideSum (initialTriangle n 2) TriangleVertex.z a w =
        sideSum (initialTriangle n 3) TriangleVertex.y a w :=
  ⟨sideSum_glue (T := initialTriangle n 0) (c := TriangleVertex.y)
      swapBC_z initialTriangle_glue_left_lower a w,
    sideSum_glue (T := initialTriangle n 0) (c := TriangleVertex.z)
      swapBC_y initialTriangle_glue_left_upper a w,
    sideSum_glue (T := initialTriangle n 1) (c := TriangleVertex.x)
      swapBC_x initialTriangle_glue_arc a w,
    sideSum_glue (T := initialTriangle n 2) (c := TriangleVertex.y)
      swapBC_z initialTriangle_glue_right_lower a w,
    sideSum_glue (T := initialTriangle n 2) (c := TriangleVertex.z)
      swapBC_y initialTriangle_glue_right_upper a w⟩

/-- **The rows of mutable vertices are integral.** -/
theorem twiceExchange_integral {w : TwiceVertex n} (hw : ¬ IsFrozen w) (a : TwiceVertex n) :
    ∃ e : ℤ, twiceExchange n w a = e := by
  have h := congrFun (congrFun (twiceMatrix_eq_sum n) a) w
  simp only [Matrix.add_apply] at h
  obtain ⟨e₀, d₀⟩ := two_dvd_triangleQuiver_sub_sides (initialTriangle n 0) a w
  obtain ⟨e₁, d₁⟩ := two_dvd_triangleQuiver_sub_sides (initialTriangle n 1) a w
  obtain ⟨e₂, d₂⟩ := two_dvd_triangleQuiver_sub_sides (initialTriangle n 2) a w
  obtain ⟨e₃, d₃⟩ := two_dvd_triangleQuiver_sub_sides (initialTriangle n 3) a w
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := sideSum_glued (n := n) a w
  have f₀ : sideSum (initialTriangle n 0) TriangleVertex.x a w = 0 := by
    refine sideSum_eq_zero (fun p hp => Or.inl ?_) hw
    have hy : 0 < p.y := by have := p.sum_eq; have := p.z_lt; omega
    exact ⟨⟨false, p, hy⟩, by simp [initialTriangle, amalgMap, discLabel, hy], rfl, hp⟩
  have f₃ : sideSum (initialTriangle n 3) TriangleVertex.x a w = 0 := by
    refine sideSum_eq_zero (fun p hp => Or.inr ?_) hw
    have hy : 0 < p.y := by have := p.sum_eq; have := p.z_lt; omega
    exact ⟨⟨true, p, hy⟩, by simp [initialTriangle, amalgMap, discLabel, hy], rfl, hp⟩
  refine ⟨e₀ + e₁ + e₂ + e₃ + sideSum (initialTriangle n 0) TriangleVertex.y a w +
    sideSum (initialTriangle n 0) TriangleVertex.z a w +
    sideSum (initialTriangle n 1) TriangleVertex.x a w +
    sideSum (initialTriangle n 2) TriangleVertex.y a w +
    sideSum (initialTriangle n 2) TriangleVertex.z a w, ?_⟩
  rw [twiceExchange, div_eq_iff two_ne_zero]
  exact_mod_cast (show twiceMatrix n a w = _ * 2 by omega)

end QuantumGroup.ClusterRealisation
