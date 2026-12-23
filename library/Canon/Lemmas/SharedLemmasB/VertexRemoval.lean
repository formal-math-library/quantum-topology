/-
Removing the vertices of a triangulated surface leaves an ideal triangulation, and every ideal
triangulation arises so.
-/
import Canon.Skein.Teichmuller.Bonahon.Triangulation
import Canon.Surface.IdealTriangulation

/-!
# Triangulations with vertices and ideal triangulations

`CombinatorialTriangulation.Realization` glues closed triangles, with their vertices, along a
gluing pattern; `Surface.IdealTriangulation` glues triangles without vertices.  Taking the vertices
away turns the first into the second, with the same pattern and the same characteristic maps of
the triangles, and every ideal triangulation with this pattern is obtained so.

## Main results

* `SharedLemmasB.VertexRemoval.exists_idealTriangulation`: the complement of the vertices.
* `SharedLemmasB.VertexRemoval.exists_realization`: filling in the vertices.
-/

open CombinatorialTriangulation (triangleEdge)
open Surface (IdealTriangulation idealTriangle SideGlued)
open Topology unitInterval

namespace SharedLemmasB.VertexRemoval

variable {Δ : CombinatorialTriangulation} {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- The relation that glues the sides of closed triangles along a gluing pattern: two sides with
the same label are identified with their directions opposed. -/
def ClosedGlued (Δ : CombinatorialTriangulation) (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) :
    Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2 = triangleEdge i t ∧
    y.1 = g ∧ y.2 = triangleEdge j (σ t)

/-- The three barycentric coordinates, taken from any vertex on, have sum `1`. -/
theorem coordinate_sum (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    x.1 k + x.1 (k + 1) + x.1 (k + 2) = 1 := by
  have h : x.1 0 + x.1 1 + x.1 2 = 1 := by
    simpa only [Fin.sum_univ_three] using x.2.2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  · exact h
  · exact (by linarith : x.1 1 + x.1 2 + x.1 0 = 1)
  · exact (by linarith : x.1 2 + x.1 0 + x.1 1 = 1)

/-- The coordinates of the point at the parameter `t` of the side `k`. -/
theorem triangleEdge_apply (k : Fin 3) (t : I) :
    (triangleEdge k t).1 k = 1 - t ∧ (triangleEdge k t).1 (k + 1) = t ∧
      (triangleEdge k t).1 (k + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases k <;> simp [triangleEdge]

/-- Every vertex is the vertex `k` or one of the two that follow it. -/
theorem eq_or_eq_add (j k : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  revert j k
  decide

/-- A point lies at the parameter `t` of the side `k` exactly when its coordinate at `k + 2` is
zero and that at `k + 1` is `t`. -/
theorem eq_triangleEdge_iff (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) (t : I) :
    x = triangleEdge k t ↔ x.1 (k + 2) = 0 ∧ x.1 (k + 1) = t := by
  obtain ⟨h0, h1, h2⟩ := triangleEdge_apply k t
  refine ⟨?_, fun ⟨hx2, hx1⟩ => Subtype.ext (funext fun j => ?_)⟩
  · rintro rfl
    exact ⟨h2, h1⟩
  · have hsum := coordinate_sum x k
    obtain rfl | rfl | rfl := eq_or_eq_add j k <;> linarith

/-- The point at the parameter `t` of a side is a vertex exactly at the two ends. -/
theorem exists_triangleEdge_eq_one_iff (k : Fin 3) (t : I) :
    (∃ j, (triangleEdge k t).1 j = 1) ↔ t = 0 ∨ t = 1 := by
  obtain ⟨h0, h1, h2⟩ := triangleEdge_apply k t
  constructor
  · rintro ⟨j, hj⟩
    obtain rfl | rfl | rfl := eq_or_eq_add j k
    · exact .inl (Subtype.ext (by change (t : ℝ) = 0; linarith))
    · exact .inr (Subtype.ext (by change (t : ℝ) = 1; linarith))
    · linarith
  · rintro (rfl | rfl)
    · exact ⟨k, by simp [h0]⟩
    · exact ⟨k + 1, by simp [h1]⟩

/-- Vertices are glued to vertices only. -/
theorem exists_eq_one_iff_of_eqvGen {x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)}
    (h : Relation.EqvGen (ClosedGlued Δ) x y) : (∃ k, x.2.1 k = 1) ↔ ∃ k, y.2.1 k = 1 := by
  induction h with
  | rel x y h =>
    obtain ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩ := h
    rw [hx, hy, exists_triangleEdge_eq_one_iff, exists_triangleEdge_eq_one_iff,
      unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Two points of triangles without vertices are glued in the closed triangles exactly when they
are glued in the triangles without vertices. -/
theorem eqvGen_iff (x y : (_ : Δ.Face) × idealTriangle) :
    Relation.EqvGen (ClosedGlued Δ) ⟨x.1, x.2.1, x.2.2.1⟩ ⟨y.1, y.2.1, y.2.2.1⟩ ↔
      Relation.EqvGen (SideGlued Δ.side) x y := by
  constructor
  · suffices H : ∀ a b, Relation.EqvGen (ClosedGlued Δ) a b → ∀ (ha : ∀ k, a.2.1 k ≠ 1)
        (hb : ∀ k, b.2.1 k ≠ 1), Relation.EqvGen (SideGlued Δ.side) ⟨a.1, a.2.1, a.2.2, ha⟩
          ⟨b.1, b.2.1, b.2.2, hb⟩ from
      fun h => H _ _ h x.2.2.2 y.2.2.2
    intro a b h
    induction h with
    | rel a b h =>
      intro ha hb
      obtain ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩ := h
      obtain ⟨hx2, hx1⟩ := (eq_triangleEdge_iff _ _ _).1 hx
      obtain ⟨hy2, hy1⟩ := (eq_triangleEdge_iff _ _ _).1 hy
      have hsx := coordinate_sum a.2 i
      have hsy := coordinate_sum b.2 j
      rw [unitInterval.coe_symm_eq] at hy1
      exact .rel _ _ ⟨i, j, hne, hs, hx2, hy2, by change b.2.1 j = a.2.1 (i + 1); linarith,
        by change b.2.1 (j + 1) = a.2.1 i; linarith⟩
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ ih => exact fun ha hb => .symm _ _ (ih hb ha)
    | trans a b c hab _ h₁ h₂ =>
      intro ha hc
      have hb : ∀ k, b.2.1 k ≠ 1 := fun k hk => by
        obtain ⟨l, hl⟩ := (exists_eq_one_iff_of_eqvGen hab).2 ⟨k, hk⟩
        exact ha l hl
      exact .trans _ _ _ (h₁ ha hb) (h₂ hb hc)
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨k, l, hne, hs, hx, hy, h0, h1⟩ := h
      let p : stdSimplex ℝ (Fin 3) := ⟨x.2.1, x.2.2.1⟩
      let t : I := ⟨p.1 (k + 1), p.2.1 _, stdSimplex.le_one p _⟩
      have hsum := coordinate_sum p k
      refine .rel _ _ ⟨x.1, y.1, k, l, t, hne, hs, rfl, (eq_triangleEdge_iff _ _ _).2 ⟨hx, rfl⟩,
        rfl, (eq_triangleEdge_iff _ _ _).2 ⟨hy, ?_⟩⟩
      change y.2.1 (l + 1) = 1 - x.2.1 (k + 1)
      change x.2.1 k + x.2.1 (k + 1) + x.2.1 (k + 2) = 1 at hsum
      linarith
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- Removing the vertices from a realisation of a gluing pattern by closed triangles leaves an ideal
triangulation with the same pattern and the same characteristic maps. -/
theorem exists_idealTriangulation (R : Δ.Realization X) :
    ∃ T : IdealTriangulation ↥(R.toFun '' {x | ∃ k, x.2.1 k = 1})ᶜ Δ.Face Δ.Edge,
      T.side = Δ.side ∧ ∀ f (x : idealTriangle), (T.faceMap f x : X) = R.toFun ⟨f, x.1, x.2.1⟩ := by
  set V : Set X := R.toFun '' {x | ∃ k, x.2.1 k = 1}
  have hpre : ∀ x, R.toFun x ∈ Vᶜ ↔ ∀ k, x.2.1 k ≠ 1 := by
    refine fun x => ⟨fun h k hk => h ⟨x, ⟨k, hk⟩, rfl⟩, ?_⟩
    rintro h ⟨y, hy, hxy⟩
    obtain ⟨k, hk⟩ := (exists_eq_one_iff_of_eqvGen ((R.apply_eq_iff _ _).1 hxy)).1 hy
    exact h k hk
  have hopen : IsOpen Vᶜ := by
    rw [← R.isQuotientMap.isOpen_preimage, isOpen_sigma_iff]
    intro f
    have : Sigma.mk f ⁻¹' (R.toFun ⁻¹' Vᶜ) = ⋂ k, {x : stdSimplex ℝ (Fin 3) | x.1 k ≠ 1} := by
      ext x
      simpa using hpre ⟨f, x⟩
    rw [this]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const
  let j : ((_ : Δ.Face) × idealTriangle) ≃ R.toFun ⁻¹' Vᶜ :=
    { toFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, (hpre _).2 x.2.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, (hpre _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hj : IsInducing j := by
    let i : idealTriangle → stdSimplex ℝ (Fin 3) := fun x => ⟨x.1, x.2.1⟩
    have hi : IsInducing i := (IsInducing.of_comp_iff .subtypeVal).1 .subtypeVal
    exact (IsInducing.of_comp_iff .subtypeVal).1 ((isInducing_sigmaMap (f₁ := @id Δ.Face)
      (τ := fun _ => stdSimplex ℝ (Fin 3)) (f₂ := fun _ => i) Function.injective_id).2 fun _ => hi)
  have hq : IsQuotientMap (Vᶜ.restrictPreimage R.toFun ∘ j) :=
    (R.isQuotientMap.restrictPreimage_isOpen hopen).comp
      (j.toHomeomorphOfIsInducing hj).isQuotientMap
  have hglue : ∀ x y, (Vᶜ.restrictPreimage R.toFun ∘ j) x = (Vᶜ.restrictPreimage R.toFun ∘ j) y ↔
      Relation.EqvGen (SideGlued Δ.side) x y := fun x y =>
    Subtype.ext_iff.trans ((R.apply_eq_iff _ _).trans (eqvGen_iff x y))
  let φ : Surface.IdealRealization Δ.side → ↥Vᶜ :=
    Quot.lift (Vᶜ.restrictPreimage R.toFun ∘ j) fun x y h => (hglue x y).2 (.rel _ _ h)
  have hφ : Function.Bijective φ := by
    refine ⟨?_, fun y => (hq.surjective y).imp' (Quot.mk _) fun _ h => h⟩
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.eqvGen_sound ((hglue x y).1 h)
  refine ⟨⟨Δ.side, inferInstance, fun e => ?_, fun p q r hpq hqr => ?_,
    (Equiv.ofBijective φ hφ).toHomeomorph fun s =>
      isQuotientMap_quot_mk.isOpen_preimage.symm.trans hq.isOpen_preimage⟩, rfl, fun _ _ => rfl⟩
  · have h : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} ≠ 0 := by
      rcases List.mem_pair.1 (Δ.card_side e) with h | h <;> omega
    obtain ⟨p, hp⟩ := (Nat.card_ne_zero.1 h).1
    exact ⟨p.1, p.2, hp⟩
  · by_contra! h
    have h2 : Nat.card {a : Δ.Face × Fin 3 // Δ.side a.1 a.2 = Δ.side r.1 r.2} ≤ 2 := by
      rcases List.mem_pair.1 (Δ.card_side (Δ.side r.1 r.2)) with h | h <;> omega
    have h3 : Fintype.card (Fin 3) ≤ Nat.card
        {a : Δ.Face × Fin 3 // Δ.side a.1 a.2 = Δ.side r.1 r.2} := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective ![⟨p, hpq.trans hqr⟩, ⟨q, hqr⟩, ⟨r, rfl⟩] ?_
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Subtype.ext_iff, eq_comm]
    exact absurd (h3.trans h2) (by decide)

/-- Every ideal triangulation with the pattern `Δ` arises by removing the vertices from a
realisation of `Δ` by closed triangles. -/
theorem exists_realization (T : IdealTriangulation S Δ.Face Δ.Edge) (hT : T.side = Δ.side) :
    ∃ (X : Type) (_ : TopologicalSpace X) (R : Δ.Realization X)
      (e : S ≃ₜ ↥(R.toFun '' {x | ∃ k, x.2.1 k = 1})ᶜ),
      ∀ f (x : idealTriangle), (e (T.faceMap f x) : X) = R.toFun ⟨f, x.1, x.2.1⟩ := by
  let R : Δ.Realization (Quot (ClosedGlued Δ)) :=
    ⟨⟨Quot.mk _, continuous_quot_mk⟩, isQuotientMap_quot_mk, fun _ _ => Quot.eq⟩
  obtain ⟨T', hT', hface⟩ := exists_idealTriangulation R
  obtain ⟨side, h₁, h₂, h₃, e⟩ := T
  obtain ⟨side', h₁', h₂', h₃', e'⟩ := T'
  obtain rfl : side = Δ.side := hT
  obtain rfl : side' = Δ.side := hT'
  refine ⟨_, _, R, e.symm.trans e', fun f x => (congrArg _ ?_).trans (hface f x)⟩
  exact congrArg e' (e.symm_apply_apply _)

end SharedLemmasB.VertexRemoval
